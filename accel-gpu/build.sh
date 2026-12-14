#!/usr/bin/env sh
# Build, test or benchmark the GPU backend. On Windows (x86_64-pc-windows-gnu host) the
# workarounds below are applied; on Linux the script runs cargo with no special setup.
#
#   sh accel-gpu/build.sh test        # agreement test against the scalar reference
#   sh accel-gpu/build.sh bench       # gpu-bench table
#
# The `windows` crates under wgpu need an import-library tool that works with
# the linker: llvm-mingw's llvm-dlltool and lld (GNU ld mis-links the short
# import libraries llvm-dlltool writes; the bundled GNU dlltool needs `as`).
# Rust's libgcc.a and libgcc_eh.a, copied to work/toolchain/gcclibs, supply
# the two libraries the windows-gnu target always links. Nothing here touches
# the system; the main workspace builds without any of it.
set -e
here="$(cd "$(dirname "$0")" && pwd)"
root="$(dirname "$here")"
case "$(uname -s 2>/dev/null)" in
  MINGW* | MSYS* | CYGWIN*)
    llvm="$root/work/toolchain/llvm-mingw-20261202-msvcrt-x86_64/bin"
    gcc="$root/work/toolchain/gcclibs"
    if command -v cygpath >/dev/null 2>&1; then gcc="$(cygpath -m "$gcc")"; fi
    PATH="$llvm:$PATH"
    CARGO_ENCODED_RUSTFLAGS="$(printf -- '-L\037native=%s' "$gcc")"
    export PATH CARGO_ENCODED_RUSTFLAGS
    ;;
  *)
    # Linux and other hosts: the system linker and the platform GPU driver (Vulkan) are used
    # as they are; none of the Windows workarounds above apply. Not run by the authors on Linux.
    ;;
esac
cd "$here"
case "${1:-test}" in
  test) cargo test --release -- --nocapture ;;
  bench) cargo run --release --bin gpu-bench ;;
  clippy) cargo clippy --release --all-targets -- -D warnings ;;
  *) echo "usage: build.sh [test|bench|clippy]" >&2; exit 2 ;;
esac
