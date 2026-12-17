# safefficert-frontier — Agent Build & Verification Invariants
<!-- governance: audience=agent authority=normative lifecycle=current mutation=human-approved -->

- **Primary Verification:** Run `CUDA_VISIBLE_DEVICES=-1 HIPPO_TELEMETRY=0 PYTHONUTF8=1 uv run --no-sync pytest -v`, `ruff check .`, `ty check`, and `safefficert verify-golden` before committing (`0 B` GPU).
- **Lean Kernel Gate (`leanprover/lean4:v4.37.0`):** Run `lake -d lean build`, `Challenge.lean`, `VerifyAxioms.lean`, `EmitGoldenVectors.lean`, and 10/10 `lean/neg/neg_*.lean` controls sequentially (`concurrency = 1`); forbid `sorryAx`, `admit`, `native_decide`, `Lean.ofReduceBool`, `Lean.trustCompiler`, and custom axioms.
- **Portable Native Build:** Keep `csrc/safefficert_avx512.{h,cpp}` zero-dependency, zero-FMA, and warning-free under both Windows MSVC (`/arch:AVX512 /fp:precise /std:c++20 /W3`) and portable Linux `g++ -O2 -std=c++20 -ffp-contract=off -Wall -Wextra -shared -fPIC`.
- **Archival Checksums & Line Endings:** Keep tracked text files LF-only (`\n`), never commit ephemeral `paper/main.pdf` or `.bbl`, and refresh `SHA256SUMS.txt` via `agy-verify.exe publish-audit --write-sha256sums --repo safefficert-frontier`.
- **UX Gate:** Keep `README.md` `<= 8,192 B`, prose paragraphs `<= 100` words, badges `<= 6`, dual-theme `assets/hero-{light,dark}.svg`, and Constellation sentinels intact.
- **Zenodo Archival Safety:** Commit README/docs/SVG/DOI-stamp updates to `main` only; never mint a second tag for metadata stamps.
- **Machine Index:** See `llms.txt` for epistemic tiers, exact paths, and Constellation links.
