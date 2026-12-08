# `bonsaix` — SIMD-Optimized Rust Implementation (`PID = 0x61`)

Zero-dependency, `#![no_std]`-verifier-capable Rust implementation of **BonsaiX**
(`BonsaiX-BLAKE2-q2e28-160-w4c-f16a10-t5-8-8-16`) with dual-interleaved `aarch64`
NEON 8-way BLAKE2s-256 and 4-way BLAKE2b-512 kernels (plus portable scalar fallback).

## Quick Start

```bash
cargo check --no-default-features       # zero-alloc #![no_std] verifier
cargo test                              # RFC 7693 + SIMD diff + 2 E2E KATs + 16 bit-flip negative tests
cargo run --release --example bench     # Apple Silicon benchmark
```

## Measured Apple M6 Performance (single-threaded)

| Metric | Bonsai Custody (`ZPQ-B2SB-160`) | **BonsaiX (`bonsaix` Rust NEON)** | Speedup / Delta |
|---|---:|---:|---:|
| Public key | `40 B` | **`40 B`** | equal |
| Signature | `11,264 B` | **`9,088 B`** | **`−19.3%`** |
| **Verify (64 B)** | `43.3 µs` | **`15.42 µs`** | **`2.81×` faster** |
| **Sign (64 B)** | `17.7 ms` | **`5.43 ms`** | **`3.26×` faster** |
| **KeyGen (2.5 MiB L2)** | `1,770 ms` | **`514.4 ms`** | **`3.44×` faster** |

## Conformance

Matches `../bonsaix_ref.c` bit-for-bit on:
- `PK` (`5045c995...5de02`)
- KAT 0 (`""`, `BLAKE2s(sig) = 5ee06a65...`)
- KAT 1 (`"BonsaiX-0x61"`, `BLAKE2s(sig) = 7c2ecf81...`)
- 16 single-bit-flip negative tests across every wire region
