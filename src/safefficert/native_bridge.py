"""Typed ctypes bridge to the compiled zero-dep C++20/AVX-512 SafeFFICert DLL."""

from __future__ import annotations

import ctypes
import os
import shutil
import subprocess
import sys
import tempfile
from collections.abc import Sequence
from pathlib import Path

from .ir import (
    LayoutMismatchError,
    SafeFFIError,
    X86Instr,
    X86RegState,
)


class SfcX86Instr(ctypes.Structure):
    """Exact 24-byte C-ABI mirror of `struct SfcX86Instr` in `csrc/safefficert_avx512.h`."""

    _fields_ = [
        ("opcode", ctypes.c_uint32),
        ("dst", ctypes.c_uint32),
        ("src", ctypes.c_uint32),
        ("_pad", ctypes.c_uint32),
        ("imm", ctypes.c_uint64),
    ]


class SfcX86State(ctypes.Structure):
    """Exact 136-byte C-ABI mirror of `struct SfcX86State` in `csrc/safefficert_avx512.h`."""

    _fields_ = [
        ("regs", ctypes.c_uint64 * 16),
        ("cf", ctypes.c_uint8),
        ("zf", ctypes.c_uint8),
        ("sf", ctypes.c_uint8),
        ("of", ctypes.c_uint8),
        ("_pad", ctypes.c_uint8 * 4),
    ]


def default_repo_root() -> Path:
    return Path(__file__).resolve().parents[2]


def default_dll_path(repo_root: Path | None = None) -> Path:
    env_override = os.environ.get("SAFEFFICERT_DLL_PATH")
    if env_override:
        return Path(env_override)
    root = repo_root if repo_root is not None else default_repo_root()
    ext = ".dll" if sys.platform == "win32" else ".so"
    return root / "artifacts" / "build" / f"safefficert_avx512{ext}"


def build_native_dll(repo_root: Path | None = None) -> Path:
    """Compile `csrc/safefficert_avx512.cpp` into `artifacts/build/safefficert_avx512.{dll,so}`."""
    root = repo_root if repo_root is not None else default_repo_root()
    src = root / "csrc" / "safefficert_avx512.cpp"
    out = default_dll_path(root)
    out.parent.mkdir(parents=True, exist_ok=True)
    if not src.exists():
        raise FileNotFoundError(f"Missing C++20 source file: {src}")

    if sys.platform == "win32":
        cl_exe = shutil.which("cl")
        if cl_exe is not None:
            cmd = [
                cl_exe,
                "/nologo",
                "/O2",
                "/arch:AVX512",
                "/fp:precise",
                "/std:c++20",
                "/LD",
                "/W3",
                "/DSAFEFFICERT_BUILD_DLL",
                str(src),
                f"/Fe:{out}",
            ]
            subprocess.run(cmd, cwd=str(out.parent), check=True)
            return out

        vswhere = Path(os.environ.get("PROGRAMFILES(X86)", "")) / (
            "Microsoft Visual Studio/Installer/vswhere.exe"
        )
        if not vswhere.exists():
            raise SafeFFIError("Neither `cl.exe` on PATH nor Visual Studio `vswhere.exe` found")
        install_dir = subprocess.check_output(
            [
                str(vswhere),
                "-latest",
                "-products",
                "*",
                "-requires",
                "Microsoft.VisualStudio.Component.VC.Tools.x86.x64",
                "-property",
                "installationPath",
            ],
            text=True,
        ).strip()
        vcvars = Path(install_dir) / "VC" / "Auxiliary" / "Build" / "vcvars64.bat"
        if not vcvars.exists():
            raise SafeFFIError(f"Missing vcvars64.bat at {vcvars}")
        with tempfile.TemporaryDirectory() as td:
            bat = Path(td) / "build_safefficert.cmd"
            bat.write_text(
                "\r\n".join(
                    [
                        "@echo off",
                        f'call "{vcvars}" >nul || exit /b 1',
                        (
                            "cl /nologo /O2 /arch:AVX512 /fp:precise /std:c++20 /LD /W3 "
                            f'/DSAFEFFICERT_BUILD_DLL "{src}" /Fe:"{out}"'
                        ),
                    ]
                )
                + "\r\n",
                encoding="utf-8",
            )
            subprocess.run(["cmd.exe", "/d", "/c", str(bat)], cwd=str(out.parent), check=True)
        return out

    cxx = shutil.which("g++") or shutil.which("clang++")
    if cxx is None:
        raise SafeFFIError("No C++20 compiler (g++ or clang++) found on PATH")
    subprocess.run(
        [
            cxx,
            "-O3",
            "-std=c++20",
            "-shared",
            "-fPIC",
            "-ffp-contract=off",
            "-Wall",
            "-Wextra",
            str(src),
            "-o",
            str(out),
        ],
        check=True,
    )
    return out


class NativeSafeFFIBridge:
    """Fail-closed typed ctypes wrapper around `safefficert_avx512.{dll,so}`."""

    def __init__(self, dll_path: Path | None = None) -> None:
        path = dll_path if dll_path is not None else default_dll_path()
        if not path.exists():
            raise FileNotFoundError(f"Native SafeFFICert library not found at {path}")
        self.dll_path = path
        lib = ctypes.CDLL(str(path))
        self._lib = lib
        self._bind_signatures()
        self._verify_abi_handshake()

    def _bind_signatures(self) -> None:
        lib = self._lib
        u64_p = ctypes.POINTER(ctypes.c_uint64)
        u32_p = ctypes.POINTER(ctypes.c_uint32)
        u16_p = ctypes.POINTER(ctypes.c_uint16)
        u8_p = ctypes.POINTER(ctypes.c_uint8)

        lib.sfc_abi_version.argtypes = []
        lib.sfc_abi_version.restype = ctypes.c_uint32

        lib.sfc_has_avx512f.argtypes = []
        lib.sfc_has_avx512f.restype = ctypes.c_int32

        lib.sfc_sizeof_x86_instr.argtypes = []
        lib.sfc_sizeof_x86_instr.restype = ctypes.c_size_t

        lib.sfc_sizeof_x86_state.argtypes = []
        lib.sfc_sizeof_x86_state.restype = ctypes.c_size_t

        lib.sfc_compute_struct_layout.argtypes = [
            u32_p,
            u32_p,
            ctypes.c_uint32,
            ctypes.c_int32,
            u64_p,
            u64_p,
            u64_p,
        ]
        lib.sfc_compute_struct_layout.restype = ctypes.c_int32

        abi_layout_args = [
            u64_p,
            u64_p,
            u64_p,
            u8_p,
            u64_p,
            u64_p,
            u64_p,
            u8_p,
            ctypes.c_size_t,
            u8_p,
            u64_p,
        ]
        lib.sfc_verify_abi_layouts_avx512.argtypes = abi_layout_args
        lib.sfc_verify_abi_layouts_avx512.restype = ctypes.c_int32
        lib.sfc_verify_abi_layouts_scalar.argtypes = abi_layout_args
        lib.sfc_verify_abi_layouts_scalar.restype = ctypes.c_int32

        slice_args = [u64_p, u64_p, u64_p, u64_p, ctypes.c_size_t, u8_p, u64_p]
        lib.sfc_scan_slice_overlaps_avx512.argtypes = slice_args
        lib.sfc_scan_slice_overlaps_avx512.restype = ctypes.c_int32
        lib.sfc_scan_slice_overlaps_scalar.argtypes = slice_args
        lib.sfc_scan_slice_overlaps_scalar.restype = ctypes.c_int32

        borrow_args = [u8_p, u64_p, u8_p, u64_p, u64_p, ctypes.c_size_t, u8_p, u64_p]
        lib.sfc_check_partial_borrows_avx512.argtypes = borrow_args
        lib.sfc_check_partial_borrows_avx512.restype = ctypes.c_int32
        lib.sfc_check_partial_borrows_scalar.argtypes = borrow_args
        lib.sfc_check_partial_borrows_scalar.restype = ctypes.c_int32

        lib.sfc_eval_x86_block.argtypes = [
            ctypes.POINTER(SfcX86State),
            ctypes.POINTER(SfcX86Instr),
            ctypes.c_size_t,
            ctypes.POINTER(SfcX86State),
            u16_p,
        ]
        lib.sfc_eval_x86_block.restype = ctypes.c_int32

        x86_batch_args = [
            u64_p,
            u64_p,
            u64_p,
            u16_p,
            u8_p,
            ctypes.c_size_t,
            u64_p,
            u8_p,
            u64_p,
        ]
        lib.sfc_eval_x86_blocks_and_abi_avx512.argtypes = x86_batch_args
        lib.sfc_eval_x86_blocks_and_abi_avx512.restype = ctypes.c_int32
        lib.sfc_eval_x86_blocks_and_abi_scalar.argtypes = x86_batch_args
        lib.sfc_eval_x86_blocks_and_abi_scalar.restype = ctypes.c_int32

        lib.sfc_sha256_canonical.argtypes = [u8_p, ctypes.c_size_t, ctypes.c_char_p]
        lib.sfc_sha256_canonical.restype = None

    def _verify_abi_handshake(self) -> None:
        abi_ver = int(self._lib.sfc_abi_version())
        if abi_ver != 1:
            raise LayoutMismatchError(f"Expected SafeFFICert DLL ABI v1, got v{abi_ver}")
        c_instr_sz = int(self._lib.sfc_sizeof_x86_instr())
        py_instr_sz = ctypes.sizeof(SfcX86Instr)
        if c_instr_sz != py_instr_sz:
            raise LayoutMismatchError(
                f"SfcX86Instr sizeof mismatch: C={c_instr_sz} vs ctypes={py_instr_sz}"
            )
        c_state_sz = int(self._lib.sfc_sizeof_x86_state())
        py_state_sz = ctypes.sizeof(SfcX86State)
        if c_state_sz != py_state_sz:
            raise LayoutMismatchError(
                f"SfcX86State sizeof mismatch: C={c_state_sz} vs ctypes={py_state_sz}"
            )

    @property
    def lib(self) -> ctypes.CDLL:
        return self._lib

    def abi_version(self) -> int:
        return int(self._lib.sfc_abi_version())

    def has_avx512f(self) -> bool:
        return bool(self._lib.sfc_has_avx512f())

    def compute_struct_layout(
        self,
        field_sizes: Sequence[int],
        field_aligns: Sequence[int],
        *,
        packed: bool = False,
    ) -> tuple[list[int], int, int]:
        n = len(field_sizes)
        if n != len(field_aligns):
            raise ValueError("field_sizes and field_aligns must have identical lengths")
        if n == 0:
            return [], 0, 1
        sz_arr = (ctypes.c_uint32 * n)(*field_sizes)
        al_arr = (ctypes.c_uint32 * n)(*field_aligns)
        off_arr = (ctypes.c_uint64 * n)()
        out_sz = ctypes.c_uint64(0)
        out_al = ctypes.c_uint64(0)
        rc = int(
            self._lib.sfc_compute_struct_layout(
                sz_arr,
                al_arr,
                n,
                1 if packed else 0,
                off_arr,
                ctypes.byref(out_sz),
                ctypes.byref(out_al),
            )
        )
        if rc != 0:
            raise LayoutMismatchError(f"sfc_compute_struct_layout failed with rc={rc}")
        return [int(off_arr[i]) for i in range(n)], int(out_sz.value), int(out_al.value)

    def verify_abi_layouts_batch(
        self,
        c_offs: Sequence[int],
        c_sizes: Sequence[int],
        c_aligns: Sequence[int],
        c_signed: Sequence[int],
        r_offs: Sequence[int],
        r_sizes: Sequence[int],
        r_aligns: Sequence[int],
        r_signed: Sequence[int],
        *,
        use_avx512: bool = True,
    ) -> tuple[list[int], int]:
        n = len(c_offs)
        out_ok = (ctypes.c_uint8 * n)()
        mism = ctypes.c_uint64(0)
        fn = (
            self._lib.sfc_verify_abi_layouts_avx512
            if use_avx512
            else self._lib.sfc_verify_abi_layouts_scalar
        )
        rc = int(
            fn(
                (ctypes.c_uint64 * n)(*c_offs),
                (ctypes.c_uint64 * n)(*c_sizes),
                (ctypes.c_uint64 * n)(*c_aligns),
                (ctypes.c_uint8 * n)(*c_signed),
                (ctypes.c_uint64 * n)(*r_offs),
                (ctypes.c_uint64 * n)(*r_sizes),
                (ctypes.c_uint64 * n)(*r_aligns),
                (ctypes.c_uint8 * n)(*r_signed),
                n,
                out_ok,
                ctypes.byref(mism),
            )
        )
        if rc < 0:
            raise SafeFFIError(f"sfc_verify_abi_layouts failed with rc={rc}")
        return [int(out_ok[i]) for i in range(n)], int(mism.value)

    def scan_slice_overlaps_batch(
        self,
        base1: Sequence[int],
        len1: Sequence[int],
        base2: Sequence[int],
        len2: Sequence[int],
        *,
        use_avx512: bool = True,
    ) -> tuple[list[int], int]:
        n = len(base1)
        out_safe = (ctypes.c_uint8 * n)()
        fails = ctypes.c_uint64(0)
        fn = (
            self._lib.sfc_scan_slice_overlaps_avx512
            if use_avx512
            else self._lib.sfc_scan_slice_overlaps_scalar
        )
        rc = int(
            fn(
                (ctypes.c_uint64 * n)(*base1),
                (ctypes.c_uint64 * n)(*len1),
                (ctypes.c_uint64 * n)(*base2),
                (ctypes.c_uint64 * n)(*len2),
                n,
                out_safe,
                ctypes.byref(fails),
            )
        )
        if rc < 0:
            raise SafeFFIError(f"sfc_scan_slice_overlaps failed with rc={rc}")
        return [int(out_safe[i]) for i in range(n)], int(fails.value)

    def check_partial_borrows_batch(
        self,
        m1_mut: Sequence[int],
        v1: Sequence[int],
        m2_mut: Sequence[int],
        v2: Sequence[int],
        access: Sequence[int],
        *,
        use_avx512: bool = True,
    ) -> tuple[list[int], int]:
        n = len(m1_mut)
        out_safe = (ctypes.c_uint8 * n)()
        fails = ctypes.c_uint64(0)
        fn = (
            self._lib.sfc_check_partial_borrows_avx512
            if use_avx512
            else self._lib.sfc_check_partial_borrows_scalar
        )
        rc = int(
            fn(
                (ctypes.c_uint8 * n)(*m1_mut),
                (ctypes.c_uint64 * n)(*v1),
                (ctypes.c_uint8 * n)(*m2_mut),
                (ctypes.c_uint64 * n)(*v2),
                (ctypes.c_uint64 * n)(*access),
                n,
                out_safe,
                ctypes.byref(fails),
            )
        )
        if rc < 0:
            raise SafeFFIError(f"sfc_check_partial_borrows failed with rc={rc}")
        return [int(out_safe[i]) for i in range(n)], int(fails.value)

    def eval_x86_block(
        self,
        init_state: X86RegState,
        instrs: Sequence[X86Instr],
    ) -> tuple[X86RegState, int]:
        st_in = SfcX86State()
        for i in range(16):
            st_in.regs[i] = init_state.regs[i]
        st_in.cf = 1 if init_state.cf else 0
        st_in.zf = 1 if init_state.zf else 0
        st_in.sf = 1 if init_state.sf else 0
        st_in.of = 1 if init_state.of else 0

        n = len(instrs)
        arr = (SfcX86Instr * max(n, 1))()
        for i, ins in enumerate(instrs):
            arr[i].opcode = int(ins.opcode)
            arr[i].dst = ins.dst
            arr[i].src = ins.src
            arr[i]._pad = 0
            arr[i].imm = ins.imm

        st_out = SfcX86State()
        cmask = ctypes.c_uint16(0)
        rc = int(
            self._lib.sfc_eval_x86_block(
                ctypes.byref(st_in),
                arr,
                n,
                ctypes.byref(st_out),
                ctypes.byref(cmask),
            )
        )
        if rc != 0:
            raise SafeFFIError(f"sfc_eval_x86_block failed with rc={rc}")
        out_state = X86RegState(
            regs=tuple(int(st_out.regs[i]) for i in range(16)),
            cf=bool(st_out.cf),
            zf=bool(st_out.zf),
            sf=bool(st_out.sf),
            of=bool(st_out.of),
        )
        return out_state, int(cmask.value)

    def eval_x86_blocks_and_abi_batch(
        self,
        rax_in: Sequence[int],
        rcx_in: Sequence[int],
        rsp_in: Sequence[int],
        clobber_masks: Sequence[int],
        is_win64: Sequence[int],
        *,
        use_avx512: bool = True,
    ) -> tuple[list[int], list[int], int]:
        n = len(rax_in)
        out_umin = (ctypes.c_uint64 * n)()
        out_ok = (ctypes.c_uint8 * n)()
        fails = ctypes.c_uint64(0)
        fn = (
            self._lib.sfc_eval_x86_blocks_and_abi_avx512
            if use_avx512
            else self._lib.sfc_eval_x86_blocks_and_abi_scalar
        )
        rc = int(
            fn(
                (ctypes.c_uint64 * n)(*rax_in),
                (ctypes.c_uint64 * n)(*rcx_in),
                (ctypes.c_uint64 * n)(*rsp_in),
                (ctypes.c_uint16 * n)(*clobber_masks),
                (ctypes.c_uint8 * n)(*is_win64),
                n,
                out_umin,
                out_ok,
                ctypes.byref(fails),
            )
        )
        if rc < 0:
            raise SafeFFIError(f"sfc_eval_x86_blocks_and_abi failed with rc={rc}")
        return (
            [int(out_umin[i]) for i in range(n)],
            [int(out_ok[i]) for i in range(n)],
            int(fails.value),
        )

    def sha256_canonical(self, data: bytes) -> str:
        n = len(data)
        buf = (ctypes.c_uint8 * max(n, 1)).from_buffer_copy(data if n > 0 else b"\x00")
        out_hex = ctypes.create_string_buffer(65)
        self._lib.sfc_sha256_canonical(buf, n, out_hex)
        return out_hex.value.decode("ascii")
