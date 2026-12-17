<p align="center">
  <picture>
    <source media="(prefers-color-scheme: dark)" srcset="assets/hero-dark.svg">
    <source media="(prefers-color-scheme: light)" srcset="assets/hero-light.svg">
    <img alt="safefficert-frontier — Verified Results Overview" src="assets/hero-light.svg" width="100%">
  </picture>
</p>

<!-- fleet:constellation:start -->
> **[@inSeas0n Research Constellation](https://github.com/inSeas0n)** · [Pillar III · Formal Verification & Silicon](https://jordanendres.com/systems) · `Systems & Hardware Verifiers` · Related: [`kernelguard-frontier`](https://github.com/inSeas0n/kernelguard-frontier) · [`bpfcert-frontier`](https://github.com/inSeas0n/bpfcert-frontier) · [`simdcert-frontier`](https://github.com/inSeas0n/simdcert-frontier) · [`weakmemcert-frontier`](https://github.com/inSeas0n/weakmemcert-frontier) · [Agent Index](llms.txt) · [Full Catalog](https://github.com/inSeas0n/inSeas0n/blob/main/docs/CATALOG.md)
<!-- fleet:constellation:end -->

> **Preprint (7 pp, CC-BY-4.0):** [Preprint PDF (v1.0.0)](https://github.com/inSeas0n/safefficert-frontier/releases/download/v1.0.0/safefficert-frontier-v1.0.0.pdf) · TeX in [`paper/`](paper/main.tex) · [`LICENSE-DOCS-CC-BY-4.0`](LICENSE-DOCS-CC-BY-4.0)

# SafeFFICert (`v1.0.0`)

**Proof-Carrying Safe Rust/Python FFI Contracts, R2C2 LLVM-IR Refinement, View-Typed Partial Borrows and `sail-x86` Win64/SysV ABI Certifier**

[![CI](https://github.com/inSeas0n/safefficert-frontier/actions/workflows/ci.yml/badge.svg)](https://github.com/inSeas0n/safefficert-frontier/actions/workflows/ci.yml)
[![C++20 AVX-512](https://img.shields.io/badge/C%2B%2B20-AVX--512F%20Zero--FMA-orange.svg)](csrc/safefficert_avx512.h)
[![License: MIT](https://img.shields.io/badge/Code-MIT-blue.svg)](LICENSE)
[![Proofs & Vectors: CC0-1.0](https://img.shields.io/badge/Proofs%20%26%20Vectors-CC0--1.0-lightgrey.svg)](LICENSE-DATA-CC0)
[![Lean 4.37.0](https://img.shields.io/badge/Lean-4.37.0%20Pure--Init-success.svg)](lean/lean-toolchain)
[![Z3 5.5.0](https://img.shields.io/badge/Z3-24%2F24%20Verified-success.svg)](proofs/symbolic/verify_safefficert_z3.py)

**Author:** Jordan D. Endres (Independent Researcher · [ORCID 0009-0007-1081-324X](https://orcid.org/0009-0007-1081-324X) · [jordanendres.com](https://jordanendres.com))

---

## Overview

`SafeFFICert` pairs a Pure-`Init` Lean `4.37.0` proof tower with a separated `QF_LIA`/`QF_BV` Z3 verifier and a zero-dependency zero-FMA `C++20/AVX-512F` batch engine (`0 B` GPU) across four FFI safety law families:

1. **SF1 (`WrapperSoundness.lean`, `ffi_layout.py`):** C-ABI `alignUp`/`layoutStruct` bijection, `bool` niche (`{0, 1}`), 64-bit unsigned no-wrap & disjoint mutable slices, plus `BUG1a`/`BUG1b` refutations.
2. **SF2 (`R2C2Refinement.lean`, `r2c2_refiner.py`):** `BitVec 32/64` R2C2 LLVM-IR refinement (`SignExt`/`ZeroExt`, guarded `nsw`/`nuw`/`shl`/`sdiv`, transitive chains) plus `BUG2a`/`BUG2b` refutations.
3. **SF3 (`PartialBorrows.lean`, `partial_borrow.py`):** 64-bit view-typed partial borrows (`&mut` disjointness, `&` shared overlap), callee view containment (`Access ⊆ V_decl`), lifetime transitivity, plus `BUG3a`/`BUG3b`.
4. **SF4 (`SailX86ABI.lean`, `sail_x86_abi.py`):** Straight-line x86-64 ALU + `RFLAGS`, branchless `umin`/`umax`/`select`, Win64 (`0xF0F8`) vs. SysV (`0xF038`) callee-saved masks, 16-byte stack alignment, plus `BUG4a`/`BUG4b`.

---

## Verification Receipts (`v1.0.0`, Strictly `0 B` GPU)

| Gate | Result | Artifact |
| :--- | :--- | :--- |
| **Pure-`Init` Lean `4.37.0`** | **78 / 78 thms** (6 modules, `0` Mathlib/`sorryAx`/`native_decide`; `0 Classical.choice` in SF1/refinement/lifetime core) | [`VerifyAxioms.lean`](lean/VerifyAxioms.lean) |
| **Palomar & Neg Controls** | **33 headline pins** (`#guard_msgs`) + **10 / 10** negative controls fail (`rc = 1`) | [`Challenge.lean`](lean/Challenge.lean) |
| **Separated Z3 (`QF_LIA`/`QF_BV`)** | **24 / 24 PASS** (`bv2int_used = false`, `unknown = 0`, `SAT` anti-vacuity before `UNSAT`, `342 ms`) | [`verify_safefficert_z3.py`](proofs/symbolic/verify_safefficert_z3.py) |
| **3-Way Golden Parity** | **35 / 35 vectors** (`Lean 4.37.0` ↔ Python/Z3 ↔ `C++20/AVX-512`, `0` mismatches, `sizeof` `24`/`136` B) | [`golden_vectors.json`](artifacts/golden_vectors.json) |
| **Cohort A Suites** | **24 / 24 (`100%` recall)**: `13` valid passed + `11` buggy rejected fail-closed (`0` FP, `0` FN) | [`phase1_report.json`](artifacts/phase1_report.json) |
| **Cohort B Channel-1 Audit** | **13 / 13 repos** (`17` structs, `169` fns, `0` drift) + self (`2`/`15`) + KeyMend Rust (`21` `.rs`, `124` `unsafe`, `0` writes) | [`channel1_audit.py`](src/safefficert/channel1_audit.py) |
| **Cohort C Red-Team** | **12 / 12 blocked** (`ATK-01..ATK-12`: drift, niche `0x40`, slice/R2C2/borrow/x86, Z3 timeout, vacuity, tamper) | [`run_all_cohorts.py`](bench/run_all_cohorts.py) |
| **Tests & Hygiene** | **28 / 28 `pytest`**, `0` `ruff check`, `0` `ty check`, portable Linux `.so` & Windows AVX-512 `.dll` | [`tests/`](tests) |

---

## Quiescent Ryzen 7 9800X3D Benchmark (`200,000` Records, `0` Mismatches)

Branchless zero-FMA `C++20/AVX-512F` vs. `C++20 Scalar` vs. pure `Python` (`20` paired trials, `5,000` bootstrap resamples, `artifacts/phase1_report.json`):

| Kernel (`n = 200,000`) | AVX-512 | Throughput | Scalar | AVX-512 / Scalar (95% CI) | vs. Python |
| :--- | ---: | ---: | ---: | ---: | ---: |
| `sf1_abi_layouts` | `0.158 ms` | `1,263.4 M/s` | `0.213 ms` | **1.74x** `[1.31x, 1.77x]` | **122.5x** |
| `sf1_slice_overlaps` | `0.086 ms` | `2,322.9 M/s` | `0.180 ms` | **2.29x** `[2.04x, 2.44x]` | **200.3x** |
| `sf3_partial_borrows` | `0.088 ms` | `2,270.2 M/s` | `0.955 ms` | **11.64x** `[9.83x, 14.49x]` | **249.7x** |
| `sf4_x86_blocks_and_abi` | `0.097 ms` | `2,055.5 M/s` | `0.212 ms` | **2.16x** `[1.77x, 2.29x]` | **228.7x** |

---

## Quickstart & Reproduction

```bash
CUDA_VISIBLE_DEVICES=-1 uv sync --locked --extra dev
lake -d lean build
lake -d lean env lean -D warningAsError=true -D warn.sorry=true lean/Challenge.lean
lake -d lean env lean -D warningAsError=true -D warn.sorry=true lean/VerifyAxioms.lean
(cd lean && lake env lean -D warningAsError=true -D warn.sorry=true --run EmitGoldenVectors.lean)
mkdir -p artifacts/build && g++ -O2 -std=c++20 -ffp-contract=off -Wall -Wextra -shared -fPIC csrc/safefficert_avx512.cpp -o artifacts/build/safefficert_avx512.so
CUDA_VISIBLE_DEVICES=-1 uv run --no-sync python proofs/symbolic/verify_safefficert_z3.py
CUDA_VISIBLE_DEVICES=-1 uv run --no-sync safefficert verify-golden && uv run --no-sync pytest -v
```

---

## Licensing, Attribution & Disclaimer

- **Licenses:** Code (`src/`, `csrc/`, `bench/`, `tests/`): [MIT](LICENSE). Proofs & Golden Vectors (`lean/`, `proofs/`, `artifacts/`): [CC0-1.0](LICENSE-DATA-CC0). Technical Monograph (`paper/`): [CC-BY-4.0](LICENSE-DOCS-CC-BY-4.0).
- **AI Assistance:** Developed by Jordan D. Endres with AI coding and formalization assistance from Gemini 4 Neon xHigh (Google Antigravity). All theorems are machine-checked by Lean `4.37.0` and Z3 `5.5.0`; all empirical claims are verified by the reproducible test and benchmark suite.
- **Affiliation Disclaimer:** This work is independent research by Jordan D. Endres and is not affiliated with, endorsed by, sponsored by, or officially connected to Google LLC, Google DeepMind, Alphabet Inc., or Springer Nature / Nature Portfolio. Preprints are self-published independent technical reports; references to Gemini or Google products denote third-party tools used or evaluated, and all trademarks belong to their respective owners.
