"""SafeFFICert v1.0.0 Command-Line Interface."""

from __future__ import annotations

import argparse
import json
import sys
from dataclasses import asdict
from pathlib import Path

from . import __version__
from .channel1_audit import audit_constellation_readonly, audit_keymend_rust_readonly
from .ir import (
    BorrowMode,
    PartialBorrow,
    PartialBorrowQuery,
    R2C2Obligation,
    SafeFFIError,
    TargetABI,
)
from .native_bridge import NativeSafeFFIBridge
from .partial_borrow import verify_partial_borrow_query
from .r2c2_refiner import verify_r2c2_obligation
from .sail_x86_abi import abi_clobber_safe, stack_aligned_16
from .shim import certify_ffi_layout
from .verify import verify_three_way_golden


def _build_parser() -> argparse.ArgumentParser:
    p = argparse.ArgumentParser(
        prog="safefficert",
        description="SafeFFICert v1.0.0 — Proof-Carrying Safe Rust/Python FFI & ABI Certifier",
    )
    sub = p.add_subparsers(dest="command", required=True)

    sub.add_parser("info", help="Print SafeFFICert version and native AVX-512 capability")

    p_vg = sub.add_parser("verify-golden", help="Run 3-way Lean <-> Python/Z3 <-> C++ parity")
    p_vg.add_argument("--golden", type=Path, default=None)
    p_vg.add_argument("--json", action="store_true")

    p_lay = sub.add_parser("check-layout", help="Verify C <-> target struct layout from JSON")
    p_lay.add_argument("--spec", type=str, required=True, help="JSON string or file path")

    p_r2 = sub.add_parser("check-r2c2", help="Verify R2C2 C-to-Rust LLVM-IR refinement in QF_BV")
    p_r2.add_argument(
        "--op",
        required=True,
        choices=("add_nsw", "sub_nsw", "uadd_nuw", "sext_vs_zext", "shl", "sdiv"),
    )
    p_r2.add_argument("--unguarded", action="store_true")
    p_r2.add_argument("--timeout-ms", type=int, default=10_000)

    p_pb = sub.add_parser("check-borrow", help="Verify view-typed partial-borrow safety")
    p_pb.add_argument("--m1", required=True, choices=("mut", "shared"))
    p_pb.add_argument("--v1", required=True, help="64-bit view mask (hex or decimal)")
    p_pb.add_argument("--m2", required=True, choices=("mut", "shared"))
    p_pb.add_argument("--v2", required=True, help="64-bit view mask (hex or decimal)")
    p_pb.add_argument("--access", required=True, help="Callee access bitmask")

    p_x86 = sub.add_parser("check-x86", help="Verify Win64/SysV clobber mask and 16 B RSP")
    p_x86.add_argument("--abi", required=True, choices=("win64", "sysv"))
    p_x86.add_argument("--clobber", required=True, help="16-bit clobber bitmask")
    p_x86.add_argument("--rsp", default="0x7FFFFFFFE000", help="RSP entry pointer")

    p_c1 = sub.add_parser("audit-channel1", help="Strictly read-only Channel-1 FFI audit")
    p_c1.add_argument("--constellation-root", type=Path, default=None)
    p_c1.add_argument("--keymend-root", type=Path, default=None)
    p_c1.add_argument("--json", action="store_true")

    return p


def main(argv: list[str] | None = None) -> int:
    parser = _build_parser()
    args = parser.parse_args(argv)

    try:
        if args.command == "info":
            dll_info: dict[str, object] = {"dll_loaded": False}
            try:
                bridge = NativeSafeFFIBridge()
                dll_info = {
                    "dll_loaded": True,
                    "dll_path": str(bridge.dll_path),
                    "abi_version": bridge.abi_version(),
                    "avx512f": bridge.has_avx512f(),
                }
            except FileNotFoundError:
                pass
            print(json.dumps({"version": __version__, **dll_info}, indent=2))
            return 0

        if args.command == "verify-golden":
            rep = verify_three_way_golden(golden_path=args.golden, fail_closed=True)
            if args.json:
                print(json.dumps(asdict(rep), indent=2))
            else:
                print(
                    f"PASS: {rep.total_vectors}/{rep.total_vectors} 3-way vectors verified "
                    f"(sha256={rep.sha256_expected[:16]}...)"
                )
            return 0

        if args.command == "check-layout":
            spec_p = Path(args.spec)
            payload = (
                json.loads(spec_p.read_text(encoding="utf-8"))
                if spec_p.exists()
                else json.loads(args.spec)
            )
            rep = certify_ffi_layout(payload, fail_closed=True)
            print(
                json.dumps(
                    {
                        "ok": rep.ok,
                        "sizeof": rep.c_layout.size,
                        "alignof": rep.c_layout.align,
                    },
                    indent=2,
                )
            )
            return 0

        if args.command == "check-r2c2":
            rec = verify_r2c2_obligation(
                R2C2Obligation(name=f"cli_{args.op}", op=args.op, guarded=not args.unguarded),
                timeout_ms=args.timeout_ms,
                fail_closed=True,
            )
            print(json.dumps(asdict(rec), indent=2))
            return 0

        if args.command == "check-borrow":
            q = PartialBorrowQuery(
                name="cli_borrow",
                b1=PartialBorrow(BorrowMode(args.m1), int(args.v1, 0)),
                b2=PartialBorrow(BorrowMode(args.m2), int(args.v2, 0)),
                callee_access_mask=int(args.access, 0),
            )
            rec = verify_partial_borrow_query(q, fail_closed=True)
            print(json.dumps(asdict(rec), indent=2))
            return 0

        if args.command == "check-x86":
            abi = TargetABI(args.abi)
            cmask = int(args.clobber, 0)
            rsp = int(args.rsp, 0)
            ok_abi = abi_clobber_safe(abi, cmask)
            ok_rsp = stack_aligned_16(rsp)
            out = {
                "abi": abi.value,
                "clobber_mask": hex(cmask),
                "abi_safe": ok_abi,
                "stack_aligned_16": ok_rsp,
                "passed": ok_abi and ok_rsp,
            }
            print(json.dumps(out, indent=2))
            return 0 if out["passed"] else 1

        if args.command == "audit-channel1":
            bridges = audit_constellation_readonly(args.constellation_root)
            km = audit_keymend_rust_readonly(args.keymend_root) if args.keymend_root else None
            payload_out = {
                "constellation_repos": len(bridges),
                "constellation_all_passed": all(b.passed for b in bridges),
                "bridges": [asdict(b) for b in bridges],
                "keymend": asdict(km) if km is not None else None,
            }
            if args.json:
                print(json.dumps(payload_out, indent=2))
            else:
                passed_cnt = sum(1 for b in bridges if b.passed)
                print(f"Constellation Channel-1: {passed_cnt}/{len(bridges)} repos passed")
                if km is not None:
                    print(
                        f"KeyMend Read-Only Audit: {km.files_scanned} .rs files, "
                        f"{km.total_unsafe_lines} unsafe lines, read_only={km.read_only_verified}"
                    )
            return 0 if all(b.passed for b in bridges) else 1

    except SafeFFIError as exc:
        print(f"SAFEFFICERT FAIL-CLOSED: {exc}", file=sys.stderr)
        return 1

    return 0


if __name__ == "__main__":
    raise SystemExit(main())
