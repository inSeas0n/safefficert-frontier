"""Core SafeFFIIR data structures, fail-closed exceptions, and strict schema validation."""

from __future__ import annotations

from collections.abc import Mapping, Sequence
from dataclasses import dataclass, field
from enum import IntEnum, StrEnum
from typing import Any

U64_LIMIT: int = 1 << 64
U64_MASK: int = (1 << 64) - 1
U32_MASK: int = (1 << 32) - 1
INT32_MIN: int = -(1 << 31)
INT32_MAX: int = (1 << 31) - 1

SYSV_CALLEE_SAVED_MASK: int = 0xF038
WIN64_CALLEE_SAVED_MASK: int = 0xF0F8


class SafeFFIError(Exception):
    """Base fail-closed exception for all SafeFFICert contract/proof violations."""


class SchemaValidationError(SafeFFIError):
    """Raised fail-closed on unknown schema keys or malformed IR payloads."""


class LayoutMismatchError(SafeFFIError):
    """Raised fail-closed on C <-> Rust/Python struct layout or signature ABI drift (SF1)."""


class NicheViolationError(SafeFFIError):
    """Raised fail-closed when a raw FFI value violates its target niche domain (SF1)."""


class SliceAliasingError(SafeFFIError):
    """Raised fail-closed on overlapping or 64-bit-wrapping FFI byte slices (SF1)."""


class R2C2RefinementError(SafeFFIError):
    """Raised fail-closed when C-to-Rust LLVM-IR refinement fails or Z3 returns unknown (SF2)."""


class PartialBorrowError(SafeFFIError):
    """Raised fail-closed on overlapping mutable views or callee view-escape (SF3)."""


class X86ABIViolationError(SafeFFIError):
    """Raised fail-closed on x86-64 equivalence divergence, ABI clobber, or RSP drift (SF4)."""


class CertificateTamperError(SafeFFIError):
    """Raised fail-closed on golden-vector SHA-256 tamper or 3-way parity mismatch."""


class PrimitiveKind(StrEnum):
    U8 = "u8"
    I8 = "i8"
    U16 = "u16"
    I16 = "i16"
    U32 = "u32"
    I32 = "i32"
    U64 = "u64"
    I64 = "i64"
    F32 = "f32"
    F64 = "f64"
    BOOL = "bool"
    PTR = "ptr"
    VOID = "void"


_PRIMITIVE_PROPS: dict[PrimitiveKind, tuple[int, int, bool]] = {
    PrimitiveKind.U8: (1, 1, False),
    PrimitiveKind.I8: (1, 1, True),
    PrimitiveKind.U16: (2, 2, False),
    PrimitiveKind.I16: (2, 2, True),
    PrimitiveKind.U32: (4, 4, False),
    PrimitiveKind.I32: (4, 4, True),
    PrimitiveKind.U64: (8, 8, False),
    PrimitiveKind.I64: (8, 8, True),
    PrimitiveKind.F32: (4, 4, True),
    PrimitiveKind.F64: (8, 8, True),
    PrimitiveKind.BOOL: (1, 1, False),
    PrimitiveKind.PTR: (8, 8, False),
    PrimitiveKind.VOID: (0, 1, False),
}


@dataclass(frozen=True)
class ABIType:
    """Exact C-ABI type specification matching Lean `SafeFFICert.ABIType`."""

    kind: PrimitiveKind
    array_len: int | None = None

    @classmethod
    def scalar(cls, name: str) -> ABIType:
        return cls(kind=PrimitiveKind(name.lower()), array_len=None)

    @classmethod
    def array(cls, elem_name: str, count: int) -> ABIType:
        if count < 0:
            raise SchemaValidationError(f"Array length must be non-negative, got {count}")
        return cls(kind=PrimitiveKind(elem_name.lower()), array_len=count)

    @property
    def byte_size(self) -> int:
        base_sz = _PRIMITIVE_PROPS[self.kind][0]
        if self.array_len is not None:
            return base_sz * self.array_len
        return base_sz

    @property
    def byte_align(self) -> int:
        return _PRIMITIVE_PROPS[self.kind][1]

    @property
    def is_signed(self) -> bool:
        return _PRIMITIVE_PROPS[self.kind][2]

    def niche_valid(self, raw: int) -> bool:
        if raw < 0:
            return False
        if self.array_len is not None:
            return True
        if self.kind is PrimitiveKind.BOOL:
            return raw in (0, 1)
        if self.kind in (PrimitiveKind.U8, PrimitiveKind.I8):
            return raw < (1 << 8)
        if self.kind in (PrimitiveKind.U16, PrimitiveKind.I16):
            return raw < (1 << 16)
        if self.kind in (PrimitiveKind.U32, PrimitiveKind.I32, PrimitiveKind.F32):
            return raw < (1 << 32)
        if self.kind in (
            PrimitiveKind.U64,
            PrimitiveKind.I64,
            PrimitiveKind.F64,
            PrimitiveKind.PTR,
        ):
            return raw < U64_LIMIT
        return True


@dataclass(frozen=True)
class FieldSpec:
    name: str
    ty: ABIType


@dataclass(frozen=True)
class PlacedField:
    name: str
    ty: ABIType
    offset: int
    size: int
    align: int


@dataclass(frozen=True)
class StructLayout:
    fields: tuple[PlacedField, ...]
    size: int
    align: int
    packed: bool = False


@dataclass(frozen=True)
class FFISignature:
    name: str
    argtypes: tuple[ABIType, ...]
    restype: ABIType


@dataclass(frozen=True)
class SliceInterval64:
    base: int
    length: int

    def no_wrap(self) -> bool:
        return (
            0 <= self.base < U64_LIMIT
            and 0 <= self.length < U64_LIMIT
            and (self.base + self.length < U64_LIMIT)
        )

    def disjoint(self, other: SliceInterval64) -> bool:
        return (self.base + self.length <= other.base) or (other.base + other.length <= self.base)


@dataclass(frozen=True)
class FFIContract:
    name: str
    c_fields: tuple[FieldSpec, ...]
    target_fields: tuple[FieldSpec, ...]
    c_packed: bool = False
    target_packed: bool = False
    niche_samples: tuple[tuple[ABIType, int], ...] = ()
    slice_pairs: tuple[tuple[SliceInterval64, SliceInterval64], ...] = ()
    c_signature: FFISignature | None = None
    target_signature: FFISignature | None = None


@dataclass(frozen=True)
class R2C2Obligation:
    name: str
    op: str  # "add_nsw" | "sub_nsw" | "uadd_nuw" | "sext_vs_zext" | "shl" | "sdiv"
    guarded: bool = True
    extra_assumptions: tuple[str, ...] = ()


class BorrowMode(StrEnum):
    SHARED = "shared"
    MUT = "mut"


@dataclass(frozen=True)
class PartialBorrow:
    mode: BorrowMode
    view_mask: int
    label: str = ""


@dataclass(frozen=True)
class PartialBorrowQuery:
    name: str
    b1: PartialBorrow
    b2: PartialBorrow
    callee_access_mask: int


class TargetABI(StrEnum):
    WIN64 = "win64"
    SYSV = "sysv"

    @property
    def callee_saved_mask(self) -> int:
        return WIN64_CALLEE_SAVED_MASK if self is TargetABI.WIN64 else SYSV_CALLEE_SAVED_MASK


class X86Opcode(IntEnum):
    MOV = 0
    MOV_IMM = 1
    ADD = 2
    ADD_IMM = 3
    INC = 4
    SUB = 5
    SUB_IMM = 6
    CMP = 7
    CMOVB = 8
    CMOVA = 9
    CMOVL = 10
    CMOVG = 11
    XOR = 12
    AND = 13
    OR = 14


REG_NAMES: tuple[str, ...] = (
    "rax",
    "rcx",
    "rdx",
    "rbx",
    "rsp",
    "rbp",
    "rsi",
    "rdi",
    "r8",
    "r9",
    "r10",
    "r11",
    "r12",
    "r13",
    "r14",
    "r15",
)
REG_INDEX: dict[str, int] = {name: idx for idx, name in enumerate(REG_NAMES)}


@dataclass(frozen=True)
class X86Instr:
    opcode: X86Opcode
    dst: int
    src: int = 0
    imm: int = 0


@dataclass(frozen=True)
class X86RegState:
    regs: tuple[int, ...]
    cf: bool = False
    zf: bool = False
    sf: bool = False
    of: bool = False

    @classmethod
    def default_aligned(
        cls,
        *,
        rax: int = 0,
        rcx: int = 0,
        rdx: int = 0,
        rsp: int = 0x00007FFFFFFFE000,
        cf: bool = False,
    ) -> X86RegState:
        regs = [0] * 16
        regs[0] = rax & U64_MASK
        regs[1] = rcx & U64_MASK
        regs[2] = rdx & U64_MASK
        regs[4] = rsp & U64_MASK
        return cls(regs=tuple(regs), cf=cf)


@dataclass(frozen=True)
class X86Block:
    name: str
    instrs: tuple[X86Instr, ...]
    abi: TargetABI = TargetABI.WIN64
    live_out_regs: tuple[int, ...] = (2,)
    live_out_flags: tuple[str, ...] = ("cf", "zf", "sf", "of")


@dataclass(frozen=True)
class SafeFFIIR:
    """Unified SafeFFIIR container across SF1-SF4 obligations."""

    contracts: tuple[FFIContract, ...] = field(default_factory=tuple)
    r2c2_obligations: tuple[R2C2Obligation, ...] = field(default_factory=tuple)
    borrow_queries: tuple[PartialBorrowQuery, ...] = field(default_factory=tuple)
    x86_blocks: tuple[X86Block, ...] = field(default_factory=tuple)


def validate_schema_keys(
    payload: Mapping[str, Any],
    allowed_keys: Sequence[str],
    required_keys: Sequence[str] = (),
    *,
    context: str = "payload",
) -> None:
    """Fail-closed schema key validator rejecting unknown keys (allowing `_meta`/`toolSummary`)."""
    allowed = set(allowed_keys) | {"_meta", "toolSummary"}
    unknown = sorted(k for k in payload if k not in allowed)
    if unknown:
        raise SchemaValidationError(f"Unknown schema keys in {context}: {unknown}")
    missing = sorted(k for k in required_keys if k not in payload)
    if missing:
        raise SchemaValidationError(f"Missing required schema keys in {context}: {missing}")
