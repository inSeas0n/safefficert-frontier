# SafeFFICert: Proof-Carrying Safe Rust/Python FFI Contracts, R2C2 LLVM-IR Refinement, View-Typed Partial Borrows and sail-x86 Win64/SysV ABI Certifier

[![Lean 4.37.0](https://img.shields.io/badge/Lean-4.37.0_Pure_Init-blue)](lean/lean-toolchain)
[![Z3 5.5.0](https://img.shields.io/badge/Z3-24%2F24_QF__LIA%2FQF__BV-brightgreen)](proofs/symbolic/verify_safefficert_z3.py)
[![C++20 AVX-512](https://img.shields.io/badge/C%2B%2B20-AVX--512F_Zero--FMA-orange)](csrc/safefficert_avx512.h)
[![License: MIT / CC0](https://img.shields.io/badge/License-MIT_%2F_CC0--1.0-lightgrey)](LICENSE)

**Version:** `1.0.0` · **Author:** Jordan D. Endres ([ORCID 0009-0007-1081-324X](https://orcid.org/0009-0007-1081-324X), [jordanendres.com](https://jordanendres.com)) · **Licenses:** MIT (code), CC0-1.0 (Lean proofs & golden vectors).

> **Affiliation Disclaimer:** This work is independent research by Jordan D. Endres and is not affiliated with, endorsed by, sponsored by, or officially connected to Google LLC, Google DeepMind, Alphabet Inc., or Springer Nature / Nature Portfolio. Preprints are self-published independent technical reports; any references to Gemini or Google products denote third-party tools used or evaluated, and all trademarks belong to their respective owners.

---

## Overview

`SafeFFICert` pairs a Pure-Init Lean `4.37.0` proof tower with a separated `QF_LIA`/`QF_BV` Z3 verifier and a zero-dependency zero-FMA `C++20/AVX-512` batch engine across four FFI safety law families:

1. **SF1 (`WrapperSoundness.lean`, `ffi_layout.py`):** Natural/packed C-ABI `alignUp` & `layoutStruct` bijection, `bool` niche (`raw ∈ {0, 1}`), 64-bit unsigned no-wrap & disjoint mutable slices, plus `BUG1a`/`BUG1b` refutations.
2. **SF2 (`R2C2Refinement.lean`, `r2c2_refiner.py`):** `BitVec 32/64` R2C2 LLVM-IR refinement (`SignExt`/`ZeroExt`, guarded `nsw`/`nuw`/`shl`/`sdiv`, transitive chains) plus `BUG2a` (`0x80000000`) & `BUG2b` (`INT32_MAX + 1`) refutations.
3. **SF3 (`PartialBorrows.lean`, `partial_borrow.py`):** 64-bit view-typed partial borrows (`&mut` disjointness, `&` shared overlap), callee view containment (`Access(body) ⊆ V_decl`), transitive lifetime outlives, plus `BUG3a`/`BUG3b` refutations.
4. **SF4 (`SailX86ABI.lean`, `sail_x86_abi.py`):** Straight-line x86-64 ALU + `RFLAGS.{CF,ZF,SF,OF}`, branchless `umin`/`umax`/`select`, Win64 (`0xF0F8`) vs. SysV (`0xF038`) callee-saved preservation, 16-byte stack alignment, plus `BUG4a`/`BUG4b` refutations.

---

## Machine-Checked Verification Summary

| Verification Gate | Result | Details |
| :--- | :--- | :--- |
| **Pure-Init Lean `4.37.0` Tower** | **78 / 78 theorems** | 6 core modules (`lean/SafeFFICert/`), `0` Mathlib, `0` `sorryAx`, `0` `native_decide`, `0` `Lean.ofReduceBool`, `0` `bv_decide`, `0` `grind`; axioms `<= {propext, Classical.choice, Quot.sound}` (`0 Classical.choice` across constructive SF1/layout/refinement/lifetime core). |
| **Palomar `Challenge.lean` & Kernels** | **33 headline / 5-kernel** | Day-0 `lean/Challenge.lean` (`#guard_msgs` exact axiom pins), `formalization.yaml` (v0.4), `comparator.json`; 5/5 paranoid kernels pass. |
| **Lean Negative Controls** | **10 / 10 fail (`rc = 1`)** | `lean/neg/neg_01..neg_10.lean` fail on genuine kernel disproof. |
| **Pure Separated Z3 (`QF_LIA`/`QF_BV`)** | **24 / 24 PASS** | `proofs/symbolic/verify_safefficert_z3.py` (`bv2int_used = False`, `unknown_count = 0`, mandatory `SAT` anti-vacuity before `UNSAT`, `342 ms`). |
| **3-Way Semantic-Fidelity Parity** | **35 / 35 vectors** | `Lean 4.37.0` `artifacts/golden_vectors.json` == Python/Z3 == `C++20/AVX-512` DLL (`0` mismatches, SHA-256 `d54f003ec77d2aef...`). |
| **Cohort A Structured Suites** | **24 / 24 (100% recall)** | 13 valid passed + 11 buggy rejected fail-closed (`0` false accepts, `0` false rejects). |
| **Cohort B Channel-1 Read-Only Audit** | **13 / 13 repos + self** | 13 settled Constellation `csrc/*.h` <-> `ctypes` bridges (`17` structs, `169` functions, `0` mismatches) + `safefficert-frontier` self-audit (`2` structs, `15` functions) + read-only KeyMend Rust audit (`21` `.rs` files, `124` `unsafe` sites, `0` sibling writes). |
| **Cohort C Adversarial Red-Team** | **12 / 12 blocked** | `ATK-01..ATK-12` (packed drift, niche `0x40`, slice overlap/wrap, R2C2 `BUG2a`/`BUG2b`, borrow overlap/escape, `BUG4a`/`BUG4b`, Z3 timeout, vacuous `SAT(H)`, unknown key, SHA-256 tamper). |
| **Test & Static Hygiene** | **28 / 28 pytest** | `pytest -v`, `ruff check .`, `ruff format --check .`, `ty check`, zero-warning C++20/AVX-512 MSVC build, `0 B` GPU. |

---

## Quiescent Ryzen 7 9800X3D Benchmark (`200,000` Records, `0` Mismatches)

Branchless zero-FMA `C++20/AVX-512F` vs. non-vectorized `C++20 Scalar` vs. pure `Python` (`20` interleaved paired trials, `5,000` paired cluster-bootstrap resamples, `artifacts/phase1_report.json`):

| Kernel (`n = 200,000`) | AVX-512 Median | Throughput | Scalar Median | AVX-512 / Scalar (95% CI) | AVX-512 / Python |
| :--- | ---: | ---: | ---: | ---: | ---: |
| `sf1_abi_layouts` | `0.158 ms` | `1,263.4 M rec/s` | `0.213 ms` | **1.74x** `[1.31x, 1.77x]` | **122.5x** |
| `sf1_slice_overlaps` | `0.086 ms` | `2,322.9 M rec/s` | `0.180 ms` | **2.29x** `[2.04x, 2.44x]` | **200.3x** |
| `sf3_partial_borrows` | `0.088 ms` | `2,270.2 M rec/s` | `0.955 ms` | **11.64x** `[9.83x, 14.49x]` | **249.7x** |
| `sf4_x86_blocks_and_abi` | `0.097 ms` | `2,055.5 M rec/s` | `0.212 ms` | **2.16x** `[1.77x, 2.29x]` | **228.7x** |

---

## Quickstart & Reproduction

```bash
# 1. Install Python dependencies (CPU-only, 0 B GPU)
uv sync --extra dev

# 2. Build & audit Pure-Init Lean 4.37.0 proof tower sequentially
lake -d lean build
lake -d lean env lean -D warningAsError=true -D warn.sorry=true VerifyAxioms.lean
lake -d lean env lean -D warningAsError=true -D warn.sorry=true --run EmitGoldenVectors.lean

# 3. Run separated QF_LIA/QF_BV Z3 suite, 3-way golden parity, and pytest
uv run --no-sync python proofs/symbolic/verify_safefficert_z3.py
uv run --no-sync safefficert verify-golden
uv run --no-sync python -m pytest -v

# 4. Run full Phase-1 Cohorts A/B/C benchmark & red-team matrix
uv run --no-sync python bench/run_all_cohorts.py
```

---

## Repository Layout

- `lean/` — 6-module Pure-Init Lean `4.37.0` tower (`SafeFFICert/`), `Challenge.lean`, `VerifyAxioms.lean`, `EmitGoldenVectors.lean`, and `neg/neg_01..neg_10.lean`.
- `proofs/symbolic/verify_safefficert_z3.py` — Pure separated `QF_LIA`/`QF_BV` Z3 verifier (`24/24` checks).
- `csrc/safefficert_avx512.{h,cpp}` — Zero-dependency zero-FMA `C++20/AVX-512F` + scalar fallback engine (`artifacts/build/safefficert_avx512.dll`).
- `src/safefficert/` — `ir`, `ffi_layout`, `r2c2_refiner`, `partial_borrow`, `sail_x86_abi`, `channel1_audit`, `lean_emitter`, `native_bridge`, `verify`, `shim`, and `cli`.
- `bench/run_all_cohorts.py` — Phase-1 Cohort A/B/C verification & 200k-record benchmark suite (`artifacts/phase1_report.json`).
- `tests/` — 28-test pytest suite covering Lean axioms/neg controls, Z3, 3-way parity, Channel-1 read-only auditing, CLI/shim, and 12/12 red-team attacks.
