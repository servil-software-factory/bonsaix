use bonsaix::{BonsaiXSigner, BonsaiXVerifier, PK_LEN, SIG_LEN, SUITE_NAME};
use std::hint::black_box;
use std::time::Instant;

fn median_ns(mut samples: Vec<u128>) -> f64 {
    samples.sort_unstable();
    samples[samples.len() / 2] as f64
}

fn main() {
    println!("=== BonsaiX SIMD Benchmark ({SUITE_NAME}) ===");
    println!("PK = {PK_LEN} B, Sig = {SIG_LEN} B\n");

    let seed = [0x42u8; 32];
    let opt_rand = [0xA0u8; 32];

    let t0 = Instant::now();
    let signer = BonsaiXSigner::from_seed(black_box(&seed));
    let kg_ms = t0.elapsed().as_secs_f64() * 1e3;
    let verifier = BonsaiXVerifier::from_bytes(signer.pk_bytes());
    println!("KeyGen (full 2.5 MiB L2 cache): {:8.2} ms (1 run)", kg_ms);

    // Warmup
    let warm = signer.sign(&opt_rand, b"warmup");
    verifier.verify(b"warmup", &warm).unwrap();

    for &(label, len) in &[("64 B", 64usize), ("1 KiB", 1024), ("64 KiB", 65_536)] {
        let msg: Vec<u8> = (0..len).map(|i| (i.wrapping_mul(31) & 0xFF) as u8).collect();

        // Sign: 15 iterations -> median
        let mut sign_ns = Vec::with_capacity(15);
        let mut last_sig = None;
        for i in 0..15u8 {
            let mut r = opt_rand;
            r[0] = i;
            let s0 = Instant::now();
            let sig = signer.sign(black_box(&r), black_box(&msg));
            sign_ns.push(s0.elapsed().as_nanos());
            last_sig = Some(sig);
        }
        let sig = last_sig.unwrap();

        // Verify: 500 iterations -> median
        let mut ver_ns = Vec::with_capacity(500);
        for _ in 0..500 {
            let v0 = Instant::now();
            verifier.verify(black_box(&msg), black_box(&sig)).unwrap();
            ver_ns.push(v0.elapsed().as_nanos());
        }

        println!(
            "{label:<8}  Sign: {:7.2} ms (med, n=15)   Verify: {:6.2} us (med, n=500)",
            median_ns(sign_ns) / 1e6,
            median_ns(ver_ns) / 1e3
        );
    }
}
