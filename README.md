# perm-combiner

Lean 4 formal verification and Apple Silicon ARMv8 hardware benchmarks for
**sequential unwrapped permutation combiners** vs. **salted XOR hash combiners**
for post-quantum hash-based signatures.

Motivated by the Dec 8, 2026 discussion between Arthur Breitman (`@ArthurB`),
Vitalik Buterin (`@VitalikButerin`), and `@0xikaros` on future-proofing hash-based
signatures against single-family cryptanalytic breaks or trapdoors.

## Key Results

1. **Vitalik's core security claim holds with zero loss (`PermCombiner/Composition.lean`):**
   Composing `k` bijections `P_k ∘ ... ∘ P_1` preserves the exact uniform
   ideal-permutation distribution and transfers any adaptive two-sided oracle
   adversary 1-to-1 (zero query overhead, zero advantage loss) as long as at
   least one `P_i` is an ideal random permutation independent of the other `k - 1`
   bijections (even if those `k - 1` have arbitrary non-adaptive trapdoors).
2. **Vitalik's hardware-acceleration claim holds on real silicon (`bench/`):**
   On an Apple M2 Pro (`ARMv8 sha2 + sha3/sha512`, median of 7 trials),
   unwrapping the inner compression permutation preserves full hardware speed:
   - `SHA-256` 64-round inner permutation: **29.5 ns** HW (`vsha256hq_u32` / `vsha256h2q_u32`) vs 266.2 ns portable (**9.01x** speedup).
   - `SHA-512` 80-round inner permutation: **99.3 ns** HW (`vsha512hq_u64` / `vsha512h2q_u64`) vs 373.1 ns portable (**3.76x** speedup).
3. **Two real catches exposed by formal verification (`PermCombiner/FailureModes.lean`):**
   - **Trap A (Bijectivity is mandatory):** Unlike salted XOR (`H_1 ⊕ H_2` stays
     uniform even if `H_1` is identically constant), a single non-bijective or
     colliding step in a sequential chain propagates collisions through every
     subsequent ideal permutation. Formal verification must therefore prove
     bijectivity of *each unwrapped inner permutation*, not only the outer
     Sponge / feed-forward wrapper. `PermCombiner/UnwrappedBijections.lean` proves full
     multi-round bijectivity for SHA-256 (256-bit), SHA-512 (512-bit), BLAKE2b
     (1,024-bit), Threefish-512 (512-bit), and Keccak-f[1600] (1,600-bit).
   - **Trap B (Heterogeneous permutation widths are the real cost driver):**
     SHA-256 (256-bit), SHA-512 / Threefish-512 (512-bit), BLAKE2b (1,024-bit),
     and Keccak-f[1600] (1,600-bit) have four different native widths. Applying
     narrower permutations in parallel lanes inside a wider state fails
     full-width indifferentiability once a trapdoored wider layer is peeled off
     (proven deterministically as a 2-query distinguisher and complete sponge
     rate/capacity separation). Truncating wider permutations breaks Trap A.
     Bridging widths safely via unkeyed Feistel-512 requires at least **4 rounds**
     for an SPRP (Luby-Rackoff 1988, resisting inverse queries), **6 rounds** to
     clear the 5-round indifferentiability attack (Coron-Patarin-Seurin), and
     **8 to 10+ rounds** for provable full indifferentiability from an ideal
     512-bit permutation (Dai-Steinberger 2016; 14 rounds originally in
     Holenstein-Kunzler-Tessaro 2011). On a 64-byte PQ Merkle node
     (single-permutation feed-forward, DM/MMO-style, 1 call), this costs
     **1,615.0 ns** (4r SPRP, 1.80x XOR4) or **2,285.8 ns** (6r unbroken
     threshold, 2.55x XOR4) vs **896.6 ns** for 4-way salted XOR, whereas
     composing **width-matched** unwrapped 512-bit permutations
     (`SHA-512 perm ∘ Threefish-512`) takes **285.9 ns** (faster than standalone
     Skein-512-256 at 311.7 ns).

## Lean 4 Formalization (Zero External Dependencies, Zero `sorry`)

Built with Lean `v4.36.0` (core library only, no Mathlib download required, no
`bv_decide` or `native_decide`, standard axioms only):

| Module | Main Theorems / Constructions | Verified Axioms |
|---|---|---|
| [Composition.lean](PermCombiner/Composition.lean) | `Bijection.composeList_isolate`, `uniform_chain_preserves_event_count`, `evalTree_reduce_exact`, `queryCount_reduce_exact` | `propext`, `Quot.sound` (+ `Classical.choice` in `Filter`) |
| [FailureModes.lean](PermCombiner/FailureModes.lean) | `non_bijective_collision_propagates`, `constant_component_collapses_chain`, `xor_combiner_survives_constant_trapdoor`, `peeled_lane_parallel_distinguisher`, `lane_parallel_sponge_rate_independent`, `feistelRound`, `feistel1_fst_independent`, `feistelChain`, `adaptive_trapdoor_breaks_sequential`, `adaptive_trapdoor_breaks_xor` | `[]` / `propext`, `Quot.sound` (+ `Classical.choice` in `xor_combiner_survives_constant_trapdoor`) |
| [UnwrappedBijections.lean](PermCombiner/UnwrappedBijections.lean) | `sha256PermBij` (256b), `sha512PermBij` (512b), `blake2bRoundBij` / `blake2bPermBij` (1024b), `threefish512RoundBij` / `threefish512PermBij` (512b), `keccakChiRowBij` (`χ⁴ = id`), `keccakThetaM_192` (`M¹⁹² = id` via GF(2) Frobenius `M⁶⁴ = N`, `N³ = id`), `keccakThetaBij`, `keccakRoundBij`, `keccakFPermBij` (1600b) | `propext`, `Quot.sound` (+ `Classical.choice` in `keccakFPermBij`) |
| [QuantumAndTweak.lean](PermCombiner/QuantumAndTweak.lean) | `evalQuantum_reduce_exact`, `quantumQueryCount_reduce_exact`, `evalQuantum_chain_isolate`, `simXorOracleFwd_exact_clean_ancilla`, `simXorOracleFwd_eq_on_clean_ancilla`, `simXorOracleBwd_exact_clean_ancilla`, `simXorOracleBwd_eq_on_clean_ancilla`, `tweakable_evalQuantum_chain_isolate`, `xmssSeq512TweakBij`, `truncFeedForward_inverse_relation` | `propext`, `Quot.sound` (no `Classical.choice`) |
| [XmssQicmLemmas.lean](PermCombiner/XmssQicmLemmas.lean) | `truncMMO_eq_truncDM_xor_iv`, `truncDM_fwd_fiber_left/right`, `truncDM_bwd_fiber_left/right`, `distinct_tweaks_unique_target`, `distinct_tweaks_filter_length_le_one`, `fixedPointQuotientEquiv`, `reprogramBij_at_x₀`, `reprogramBij_fwd_agree`, `reprogramBij_bwd_agree`, `reprogramBij_preimage_equiv` | `propext`, `Quot.sound` (no `Classical.choice`) |

For the full explicit-constant QICM post-quantum security proof of `SM-DT-TCR` (hence `SM-DT-eSPR`) and `SM-DT-UD` built on `QuantumAndTweak.lean`, `XmssQicmLemmas.lean`, and Carolan-Majenz (`arXiv:2609.28469`), see [docs/XMSS_T_QICM_PROOF.md](docs/XMSS_T_QICM_PROOF.md).

Reproduce:

```bash
lake build --wfail
```

## Hardware Benchmarks (Apple M2 Pro, `aarch64`, `FEAT_SHA256=1`, `FEAT_SHA512=1`, `FEAT_SHA3=1`)

![Sequential Unwrapped Permutation Combiners on Apple M2 Pro](assets/perm_combiner_bench.png)

Zero-dependency Rust crate under `bench/`, verified bit-for-bit against official
NIST FIPS 180-4 (`SHA-256`, `SHA-512`), FIPS 202 (`SHA3-256`), RFC 7693
(`BLAKE2b-256`), and Skein 1.3 (`Skein-512-256`) test vectors plus a 1-of-4
full-input absorption test, XOR2 batch-equivalence test, and ILP/XMSS-tweaked
bit-for-bit equivalence test (8/8 tests pass on native ARMv8 hardware). All timings
are **median of 7 trials** after a 250 ms CPU frequency warmup.

### 1. Raw Unwrapped Inner Permutation Latency (ns / call)

| Inner Permutation | Width | Portable | ARMv8 HW | Speedup |
|---|---:|---:|---:|---:|
| SHA-256 64-round inner perm | 256 bit | 266.2 ns | **29.5 ns** | **9.01x** |
| SHA-512 80-round inner perm | 512 bit | 373.1 ns | **99.3 ns** | **3.76x** |
| BLAKE2b 12-round inner perm | 1024 bit | 123.1 ns | n/a | 1.00x |
| Threefish-512 72-round perm | 512 bit | 151.7 ns | n/a | 1.00x |
| Keccak-f[1600] 24-round perm | 1600 bit | **209.6 ns** | 444.1 ns* | 0.47x* |

\* On Apple M2 Pro, ARMv8.2-SHA3 (`EOR3`/`RAX1`/`BCAX`) operates on 128-bit NEON
registers, so a single unbatched Keccak state is faster in 64-bit scalar GPRs
(209.6 ns) than crossing GP/NEON domains; end-to-end benchmarks use the faster
209.6 ns path for Keccak.

### 2. Fixed-Size 64-Byte PQ Merkle Node (1-Call Feed-Forward vs. Salted XOR4)

In single-permutation feed-forward (DM/MMO-style: `Trunc_256(Q(IV ⊕ m) ⊕ m)`),
all 64 bytes are XORed into the 512-bit state before invoking the unkeyed
sequential permutation `Q`, so every component permutation sees the entire input
even if the other `k - 1` components are replaced by the identity permutation.

| Construction (64-byte Merkle node, HW enabled) | Latency | vs. XOR4 (SHA-256) |
|---|---:|---:|
| Salted XOR4 (`SHA-256 + SHA3 + BLAKE2b + Skein`) | 896.6 ns | 1.00x |
| Salted XOR4 (`SHA-512 + SHA3 + BLAKE2b + Skein`) | 997.7 ns | 1.11x |
| Seq4 1x/family Sponge (width-mismatched)* | 642.2 ns | 0.72x |
| Seq512 Feed-Forward + 4r Feistel (Luby-Rackoff SPRP) | 1,615.0 ns | 1.80x |
| Seq512 Feed-Forward + 6r Feistel (past 5r indiff attack; 8-10r provable) | 2,285.8 ns | 2.55x |
| Seq512 Feed-Forward Native 2x512b (`SHA-512 + Threefish-512`) | **285.9 ns** | **0.32x** |

### 3. Variable-Length Hash Combiners (Sponge-512 `r=32B / c=32B` vs. Salted XOR4, ns / hash)

| Input | SHA-256 | SHA-512 | SHA3-256 | BLAKE2b | Skein-256 | XOR4 (S256) | Seq4 (1x Raw)* | Sponge512 (F4) | Sponge512 (F6) | Sponge512 (2Nat) |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| 32 B | 21.9 | 102.2 | 219.5 | 129.3 | 312.7 | 700.0 | 633.1 | 3,227.6 | 4,565.9 | **559.3** |
| 64 B | 47.4 | 115.9 | 216.7 | 122.4 | 311.7 | 885.7 | 629.7 | 4,830.8 | 6,826.1 | **836.0** |
| 128 B | 71.5 | 196.9 | 222.6 | 125.6 | 472.7 | 1,198.7 | 1,262.3 | 8,280.5 | 11,390.6 | 1,379.7 |
| 1024 B | 457.6 | 868.2 | 1,717.0 | 983.7 | 2,614.2 | 6,120.7 | 5,587.5 | 52,815.2 | 74,615.1 | 9,066.3 |

\* `Seq4 (1x Raw)` runs 1 call of each unwrapped permutation inside a single 1600-bit
sponge (rate 128 B): it beats `XOR4` by 28% at 64 B by eliminating 3 extra
padding/finalization wrappers, but applying 512-bit/1024-bit permutations to
sub-slices of a 1600-bit state hits Trap B if Keccak-f[1600] is trapdoored.
`Sponge512` absorbs 32-byte blocks (`c = 256` bits, 128-bit collision security)
into an unkeyed 512-bit state before applying `Q`, so arbitrary-length inputs
require `ceil((len + 1) / 32)` calls of `Q`.

### 4. Batched 64-Byte PQ Merkle Layer (`Salted XOR2` vs. `Seq512 Native Pair`, ns / node)

Head-to-head comparison of 2-family salted XOR (`SHA-512` + `Skein-512-256`)
against the width-matched 2x512-bit unwrapped feed-forward pair
(`SHA-512 perm ∘ Threefish-512`) on a 16,384-node height-14 Merkle subtree
(measured in one native Apple M2 Pro run, 12 cores). Appending a 5-byte domain
salt (`"skein"`) pushes 64-byte nodes to 69 bytes and crosses Skein-512's
64-byte block boundary (3 Threefish-512 calls instead of 2), so both
suffix-salted (69 B) and zero-spill IV/personalization-salted (64 B) baselines
are shown:

| Mode | XOR2 (IV salt, 64 B) | XOR2 (suffix salt, 69 B) | Seq512 Native Pair | Ratio (IV / suffix) |
|---|---:|---:|---:|---:|
| Single node (1T latency) | 475.0 ns | 657.7 ns | **317.4 ns** | **1.50x / 2.07x** |
| Batch 16,384 nodes, **1T** | 470.8 ns/node | 653.6 ns/node | **302.2 ns/node** | **1.56x / 2.16x** |
| Batch 16,384 nodes, **2T split** (`1T SHA-512 + 1T Skein`) | 319.3 ns/node | 478.6 ns/node | *(157.2 ns/node node-parallel 2T)* | **2.03x / 3.04x** |
| Batch 16,384 nodes, **2T node-parallel** | 243.8 ns/node | 334.1 ns/node | **157.2 ns/node** | **1.55x / 2.13x** |
| Batch 16,384 nodes, **12T node-parallel** (all cores) | 75.9 ns/node | 104.5 ns/node | **51.1 ns/node** | **1.49x / 2.04x** |

(1,024-node 1T batching gives the same ratio: 656.4 ns/node 1-pass and
628.6 ns/node 2-pass for suffix-salted XOR2 vs. 303.8 ns/node for Seq512,
2.07x to 2.16x.)

### 5. Intra-Core ILP & XMSS-T Tweaked Mode (16,384 Nodes, Native `aarch64`, ns / node)

Because ARMv8.2 `SHA-512` executes on NEON/crypto SIMD pipes (`v0-v31`) while
`Threefish-512` executes on scalar integer ALU pipes (`x0-x30`), interleaving
independent nodes within a single core overlaps both units with zero register
conflict. Furthermore, injecting a 32-byte `PK.seed` + 32-byte per-node `ADRS`
directly into `SHA-512`'s 128-byte block and `Threefish-512`'s 64-byte key gives
a 1-call tweaked XMSS-T permutation `Q_T` at ~0 ns overhead (all rows below
freshly measured in the same run; the 1T serial ratio matches Section 4 at ~1.57x):

| Mode (16,384-node height-14 layer) | XOR2 (IV salt, 64 B) | Seq512 Native Pair | Ratio |
|---|---:|---:|---:|
| 1T serial (baseline) | 422.5 ns/node | **269.9 ns/node** | **1.57x** |
| 1T 2-way interleaved HW `SHA-512` | 365.1 ns/node | **213.2 ns/node** | **1.71x** |
| 1T 4-way shared-schedule HW `SHA-512` | n/a (per-node msg) | **194.8 ns/node** | n/a |
| 1T NEON `SHA-512` \|\| Scalar `Threefish` fused/pipelined | 328.8 ns/node | **176.1 ns/node** | **1.87x** |
| 12T node-parallel + intra-core fused/pipelined | 55.8 ns/node | **32.4 ns/node** | **1.72x** |

| XMSS-T Tweaked Mode (unique 32 B `ADRS` per node) | XOR2 Tweaked IV (96 B) | Seq512 Tweaked `Q_T` | Ratio |
|---|---:|---:|---:|
| Single node (1T serial) | 581.3 ns | **275.7 ns** | **2.11x** |
| 16,384 nodes (1T serial) | 579.4 ns/node | **279.2 ns/node** | **2.08x** |
| 16,384 nodes (1T NEON \|\| Scalar fused/pipelined) | 496.7 ns/node | **193.2 ns/node** | **2.57x** |
| 16,384 nodes (12T NEON \|\| Scalar fused/pipelined) | 78.9 ns/node | **35.8 ns/node** | **2.20x** |

Reproduce:

```bash
cargo test --release --manifest-path bench/Cargo.toml
cargo run --release --manifest-path bench/Cargo.toml
```
