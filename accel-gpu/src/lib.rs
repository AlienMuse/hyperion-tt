//! GPU backend of the Hyperion-TT boundary filter (wgpu compute shader).
//!
//! Untrusted and outside the kernel's workspace. It implements the same
//! [`Backend`] as the CPU filters of `hyperion-accel` and must return exactly
//! their indices; the test suite and the benchmark check this on every run.
//! Each invocation tests 32 tables and writes one word of a bitmap, so the
//! shader needs no atomics and the host expands the bitmap in index order.

use hyperion_accel::{Backend, Constraint};
// `create_buffer_init`.
use wgpu::util::DeviceExt;

/// Tables per dispatch: 2^23 tables are 64 MiB, inside the default
/// storage-binding limit (128 MiB) of every wgpu backend.
const BATCH: usize = 1 << 23;
const WORKGROUP: u32 = 64;
const MAX_GROUPS: u32 = 65_535;

pub struct Gpu {
    device: wgpu::Device,
    queue: wgpu::Queue,
    pipeline: wgpu::ComputePipeline,
    /// Adapter name and backend, for reports.
    pub adapter: String,
}

impl Gpu {
    /// The default adapter, or `None` when the machine has no usable GPU.
    pub fn new() -> Option<Self> {
        pollster::block_on(Self::init())
    }

    async fn init() -> Option<Self> {
        let instance = wgpu::Instance::default();
        let adapter = instance
            .request_adapter(&wgpu::RequestAdapterOptions {
                power_preference: wgpu::PowerPreference::HighPerformance,
                ..Default::default()
            })
            .await
            .ok()?;
        let info = adapter.get_info();
        let (device, queue) = adapter
            .request_device(&wgpu::DeviceDescriptor::default())
            .await
            .ok()?;
        let module = device.create_shader_module(wgpu::ShaderModuleDescriptor {
            label: Some("boundary filter"),
            source: wgpu::ShaderSource::Wgsl(include_str!("filter.wgsl").into()),
        });
        let pipeline = device.create_compute_pipeline(&wgpu::ComputePipelineDescriptor {
            label: Some("boundary filter"),
            layout: None,
            module: &module,
            entry_point: Some("main"),
            compilation_options: Default::default(),
            cache: None,
        });
        Some(Self {
            device,
            queue,
            pipeline,
            adapter: format!("{} ({:?})", info.name, info.backend),
        })
    }

    /// Upload tables once; [`Gpu::select_resident`] then filters them under
    /// any number of constraints, reading back only a bitmap each time.
    pub fn upload(&self, tables: &[u64]) -> Resident {
        let batches = tables
            .chunks(BATCH)
            .map(|slice| {
                let bytes: Vec<u8> = slice.iter().flat_map(|t| t.to_le_bytes()).collect();
                let buffer = self
                    .device
                    .create_buffer_init(&wgpu::util::BufferInitDescriptor {
                        label: Some("tables"),
                        contents: &bytes,
                        usage: wgpu::BufferUsages::STORAGE,
                    });
                (buffer, slice.len())
            })
            .collect();
        Resident { batches }
    }

    /// Indices of the resident tables kept by `constraint`, increasing.
    pub fn select_resident(&self, resident: &Resident, constraint: Constraint) -> Vec<u32> {
        let mut out = Vec::new();
        for (batch, (buffer, len)) in resident.batches.iter().enumerate() {
            let base = (batch * BATCH) as u32;
            for (w, mut word) in self
                .bitmap(buffer, *len, constraint)
                .into_iter()
                .enumerate()
            {
                while word != 0 {
                    out.push(base + 32 * w as u32 + word.trailing_zeros());
                    word &= word - 1;
                }
            }
        }
        out
    }

    fn bitmap(&self, input: &wgpu::Buffer, len: usize, c: Constraint) -> Vec<u32> {
        let words = len.div_ceil(32);
        let groups = (words as u32).div_ceil(WORKGROUP).max(1);
        let (gx, gy) = (groups.min(MAX_GROUPS), groups.div_ceil(MAX_GROUPS));
        let params: [u32; 8] = [
            c.mask as u32,
            (c.mask >> 32) as u32,
            c.value as u32,
            (c.value >> 32) as u32,
            len as u32,
            gx * WORKGROUP,
            0,
            0,
        ];
        let bytes = |words: &[u32]| {
            words
                .iter()
                .flat_map(|w| w.to_le_bytes())
                .collect::<Vec<u8>>()
        };
        let storage = wgpu::BufferUsages::STORAGE;
        let params = self
            .device
            .create_buffer_init(&wgpu::util::BufferInitDescriptor {
                label: Some("params"),
                contents: &bytes(&params),
                usage: storage,
            });
        let size = (words.max(1) * 4) as u64;
        let output = self.device.create_buffer(&wgpu::BufferDescriptor {
            label: Some("bits"),
            size,
            usage: storage | wgpu::BufferUsages::COPY_SRC,
            mapped_at_creation: false,
        });
        let readback = self.device.create_buffer(&wgpu::BufferDescriptor {
            label: Some("readback"),
            size,
            usage: wgpu::BufferUsages::MAP_READ | wgpu::BufferUsages::COPY_DST,
            mapped_at_creation: false,
        });
        let group = self.device.create_bind_group(&wgpu::BindGroupDescriptor {
            label: None,
            layout: &self.pipeline.get_bind_group_layout(0),
            entries: &[
                wgpu::BindGroupEntry {
                    binding: 0,
                    resource: input.as_entire_binding(),
                },
                wgpu::BindGroupEntry {
                    binding: 1,
                    resource: output.as_entire_binding(),
                },
                wgpu::BindGroupEntry {
                    binding: 2,
                    resource: params.as_entire_binding(),
                },
            ],
        });
        let mut encoder = self.device.create_command_encoder(&Default::default());
        {
            let mut pass = encoder.begin_compute_pass(&Default::default());
            pass.set_pipeline(&self.pipeline);
            pass.set_bind_group(0, &group, &[]);
            pass.dispatch_workgroups(gx, gy, 1);
        }
        encoder.copy_buffer_to_buffer(&output, 0, &readback, 0, size);
        self.queue.submit(Some(encoder.finish()));
        let slice = readback.slice(..);
        slice.map_async(wgpu::MapMode::Read, |_| {});
        self.device
            .poll(wgpu::PollType::wait_indefinitely())
            .expect("GPU poll");
        let data = slice.get_mapped_range().expect("mapped readback");
        let out = data
            .as_chunks::<4>()
            .0
            .iter()
            .take(words)
            .map(|b| u32::from_le_bytes(*b))
            .collect();
        drop(data);
        readback.unmap();
        out
    }
}

impl Backend for Gpu {
    fn name(&self) -> &'static str {
        "gpu"
    }

    /// One-shot: upload, filter, read back.
    fn select(&self, tables: &[u64], constraint: Constraint) -> Vec<u32> {
        self.select_resident(&self.upload(tables), constraint)
    }
}

/// Tables resident on the GPU, in batches of at most [`BATCH`].
pub struct Resident {
    batches: Vec<(wgpu::Buffer, usize)>,
}
