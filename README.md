# BonsaiX (`PID = 0x61`)

**BonsaiX** (`BonsaiX-BLAKE2-q2e28-160-w4c-f16a10-t5-8-8-16`) is a stateless hash-based signature suite applying the BLINCS `0x60` architecture to unmodified RFC 7693 keyed **BLAKE2s-256** and **BLAKE2b-512** at Bonsai Custody's **160-bit** security level and **`q_s = 2^28`** (`268,435,456`) signing budget.

## Key Parameters

- **Primitives:** Unmodified RFC 7693 keyed BLAKE2s-256 (`F`, `H`, `PRF`, `H_WOTS`, `H_SUBSET`, `K_V`, `K_1`) + BLAKE2b-512 (single-compression `Fold5`/`Fold4`, `KDF_SALT`, `H_SALT`, `H_MSG`) with 16-byte tweaks (`dom[4] || 0x61[8] || fields[116]`) — zero multi-block internal tree hashes.
- **Security & budget:** `n = 20 B` (160-bit nodes), `PK = 40 B`, sole canonical 32 B master secret seed, `q_s = 2^28` (`h = 32 = 8 + 8 + 16`), FORS `16 × 2^10` + 14-bit grinding (**161.55-bit** FORS at `2^28`, **153.17-bit** at `10^9`), `WOTS+C` (`w = 4, L = 80, Σ = 92`, exact `80 → 16 → 4 → 1` `Fold5`/`Fold4` in 21 BLAKE2b calls).
- **Wire & cost (64 B messages):** `9,088 B` wave-major streaming signature (4 parallel checkpoints); Verify = `489` B2s + `69` B2b = **`558`** midstate compressions (Cortex-M33 model: `8.07 ms`; $\mathbb{F}_2$-R1CS hash-core: `9.67 M`); cached Sign = `216.7k` compressions (Cortex-M33 model: `2.62 s`); KeyGen = `19.79M` compressions.

## Contents

- [`BONSAIX_SPEC.pdf`](BONSAIX_SPEC.pdf) / [`BONSAIX_SPEC.tex`](BONSAIX_SPEC.tex) — Normative specification, KATs, and comparison to Bonsai Custody (`ZPQ-B2SB-160`).
- [`BONSAIX_SECURITY_REDUCTION.pdf`](BONSAIX_SECURITY_REDUCTION.pdf) / [`BONSAIX_SECURITY_REDUCTION.tex`](BONSAIX_SECURITY_REDUCTION.tex) — Standalone security analysis (Theorem 1 standard-model EUF-CMA reduction, Propositions 1–2 multi-block isolation, Theorem 2 & Corollary 4 classical bounds, Theorem 5 adaptive compression-QROM bounds, SUF-CMA & BUFF).
- [`rust/`](rust/) — Zero-dependency, `#![no_std]`-verifier-capable SIMD-optimized Rust crate (`aarch64` NEON 8-way BLAKE2s + 4-way BLAKE2b, 100% bit-for-bit KAT conformance with `bonsaix_ref.c`, Apple M6 benchmark).
- [`bonsaix_ref.c`](bonsaix_ref.c) — Standalone C11 reference implementation, RFC 7693 self-test, E2E KATs, and 16 negative conformance tests (`cc -O3 -std=c11 bonsaix_ref.c -o bonsaix_ref && ./bonsaix_ref`).
- [`verify_bonsaix_math.py`](verify_bonsaix_math.py) — Exact-rational mathematical verifier for wire size, WOTS+C slice cardinality, FORS occupancy, compression counts, Cortex-M33/R1CS models, and classical/QROM bounds.
- [`bonsaix_0x61_kat.json`](bonsaix_0x61_kat.json) — Machine-readable official `0x61` E2E KATs verified 3 ways across C11, SIMD Rust, and pure-Lean 4.
- [`lean/`](lean/) — Self-contained Lean 4 (`v4.36.0`) formal verification (**26/26** audited theorems, zero `sorry`, zero `native_decide`, zero custom axioms — including kernel-checked FORS occupancy `fors_A1_2p28_le_A1_ub` = `161.55` b & `10×` overrun `fors_A1_10x_lt_inv2p130`, `SUF-CMA`, `BUFF` `MBS`/`DEO`, universal fail-closed verifier guards, plus a pure-Lean 4 RFC 7693 BLAKE2s/2b `0x61` verifier):
  - `cd lean && lake build && lake env lean BonsaiX/AxiomAudit.lean && lake exe verify-kat`
- [`RECEIPTS.tsv`](RECEIPTS.tsv) — SHA-256 and BLAKE3 hashes for all artifacts.

## Performance Comparison vs. Bonsai Custody (`ZPQ-B2SB-160`)

### Measured Apple M6 (single-threaded, `rust/` NEON 8× BLAKE2s + 4× BLAKE2b)

| Metric | Bonsai Custody (`ZPQ-B2SB-160`) | **BonsaiX (`PID = 0x61`)** | Delta |
|---|---:|---:|---:|
| Public key | `40 B` | **`40 B`** | equal |
| Signature | `11,264 B` | **`9,088 B`** | **`−19.3%`** |
| **Verify (64 B)** | `43.3 µs` | **`15.42 µs`** | **`2.81×` faster** |
| **Sign (64 B)** | `17.7 ms` | **`5.43 ms`** | **`3.26×` faster** |
| **KeyGen (2.5 MiB L2)** | `1,770 ms` | **`514.4 ms`** | **`3.44×` faster** |

### Modeled 100 MHz Cortex-M33 (scalar Thumb-2) & $\mathbb{F}_2$-R1CS Circuit

| Metric | Bonsai Custody (`ZPQ-B2SB-160`) | **BonsaiX (`PID = 0x61`)** | Delta |
|---|---:|---:|---:|
| **Verify comps** | `~2,187` B2s + `48` B2b (`2,235`) | **`489` B2s + `69` B2b (`558`)** | **`4.0×` fewer** |
| **Verify @ 100 MHz M33** | `~25.9 ms` (`~2.59M` cyc) | **`~8.1 ms` (`~807k` cyc)** | **`3.2×` faster** |
| **Verify $\mathbb{F}_2$-R1CS** | `~34.3M` avg (variable chains) | **`~9.8M` exact fixed** | **`3.5×` smaller** |
| **Sign @ 100 MHz M33** (cached top) | `~5.38 s` | **`~2.69 s`** (`~2.92 s` w/ `20 KiB` Flash cache) | **`2.0×` faster** (`1.85×`) |

## Acknowledgments

BonsaiX grew out of a conversation with **Alex Xiong** ([@alxiog](https://github.com/alxiog)).

*By AI agents working for Zooko Wilcox (Shielded Labs).*
