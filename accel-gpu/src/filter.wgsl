// Boundary filter: bit k of word w is set when table 32w + k satisfies
// ((table ^ value) & mask) == 0. A u64 table is a vec2<u32> (low, high).

struct Params {
    mask_lo: u32,
    mask_hi: u32,
    value_lo: u32,
    value_hi: u32,
    count: u32,
    row: u32,
    pad0: u32,
    pad1: u32,
}

@group(0) @binding(0) var<storage, read> tables: array<vec2<u32>>;
@group(0) @binding(1) var<storage, read_write> bits: array<u32>;
@group(0) @binding(2) var<storage, read> p: Params;

@compute @workgroup_size(64)
fn main(@builtin(global_invocation_id) g: vec3<u32>) {
    let word = g.x + g.y * p.row;
    let base = word * 32u;
    if (base >= p.count) {
        return;
    }
    var out = 0u;
    for (var k = 0u; k < 32u; k = k + 1u) {
        let i = base + k;
        if (i < p.count) {
            let t = tables[i];
            let d = ((t.x ^ p.value_lo) & p.mask_lo) | ((t.y ^ p.value_hi) & p.mask_hi);
            out = out | select(0u, 1u << k, d == 0u);
        }
    }
    bits[word] = out;
}
