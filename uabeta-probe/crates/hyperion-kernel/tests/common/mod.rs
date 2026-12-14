use hyperion_kernel::{Failure, Limits, Snapshot, replay};

pub struct Builder {
    nodes: Vec<(u8, Vec<u32>)>,
    decls: Vec<(String, u32, u32)>,
}

impl Builder {
    pub fn new() -> Self {
        Self {
            nodes: Vec::new(),
            decls: Vec::new(),
        }
    }

    pub fn node(&mut self, tag: u8, fields: &[u32]) -> u32 {
        assert!(fields.len() <= 4);
        let id = self.nodes.len() as u32;
        self.nodes.push((tag, fields.to_vec()));
        id
    }

    pub fn decl(&mut self, name: &str, ty: u32, body: u32) {
        self.decls.push((name.to_owned(), ty, body));
    }

    pub fn bytes(&self) -> Vec<u8> {
        let mut out = Vec::new();
        out.extend_from_slice(b"HYTT");
        out.extend_from_slice(&1u16.to_le_bytes());
        out.extend_from_slice(&3u16.to_le_bytes());
        out.extend_from_slice(&(self.nodes.len() as u32).to_le_bytes());
        out.extend_from_slice(&(self.decls.len() as u32).to_le_bytes());
        for (tag, fields) in &self.nodes {
            out.push(*tag);
            for field in fields {
                out.extend_from_slice(&field.to_le_bytes());
            }
        }
        for (name, ty, body) in &self.decls {
            out.extend_from_slice(&(name.len() as u32).to_le_bytes());
            out.extend_from_slice(name.as_bytes());
            out.extend_from_slice(&ty.to_le_bytes());
            out.extend_from_slice(&body.to_le_bytes());
        }
        out
    }
}

#[allow(dead_code)]
pub fn run(builder: &Builder) -> Result<Snapshot, Failure> {
    replay(&builder.bytes(), &Limits::default())
}
