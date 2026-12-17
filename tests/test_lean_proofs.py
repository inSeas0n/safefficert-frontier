"""Sequential Lean 4.37.0 kernel axiom audit & 10/10 failing negative-control tests."""

from __future__ import annotations

import shutil
import subprocess

import pytest

from safefficert.native_bridge import default_repo_root


def test_lean_verify_axioms_and_10_negative_controls() -> None:
    if shutil.which("lake") is None:
        pytest.fail("`lake` executable not found on PATH")

    lean_dir = default_repo_root() / "lean"
    proc = subprocess.run(
        [
            "lake",
            "env",
            "lean",
            "-D",
            "warningAsError=true",
            "-D",
            "warn.sorry=true",
            "VerifyAxioms.lean",
        ],
        cwd=str(lean_dir),
        capture_output=True,
        text=True,
        encoding="utf-8",
        check=False,
    )
    assert proc.returncode == 0, f"VerifyAxioms failed:\n{proc.stdout}\n{proc.stderr}"
    axiom_lines = [ln.strip() for ln in proc.stdout.splitlines() if ln.startswith("'SafeFFICert.")]
    assert len(axiom_lines) == 78, f"Expected 78 audited theorems, got {len(axiom_lines)}"
    allowed = {"propext", "Classical.choice", "Quot.sound"}
    for ln in axiom_lines:
        assert "sorryAx" not in ln and "ofReduceBool" not in ln and "trustCompiler" not in ln
        if "depends on axioms: [" in ln:
            raw_axs = ln.split("depends on axioms: [", 1)[1].rstrip("]")
            axs = {a.strip() for a in raw_axs.split(",") if a.strip()}
            assert axs <= allowed, f"Forbidden axiom in {ln}"

    neg_files = sorted((lean_dir / "neg").glob("neg_*.lean"))
    assert len(neg_files) == 10
    for nf in neg_files:
        neg_proc = subprocess.run(
            ["lake", "env", "lean", str(nf.relative_to(lean_dir))],
            cwd=str(lean_dir),
            capture_output=True,
            text=True,
            encoding="utf-8",
            check=False,
        )
        combined = f"{neg_proc.stdout}\n{neg_proc.stderr}"
        assert neg_proc.returncode != 0, f"Negative control {nf.name} unexpectedly passed!"
        assert "unknown identifier" not in combined.lower(), (
            f"Negative control {nf.name} failed due to bad identifier, not genuine disproof:\n"
            f"{combined}"
        )
        assert "no such file" not in combined.lower()
