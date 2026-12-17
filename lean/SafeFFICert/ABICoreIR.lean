/-!
# SafeFFICert.ABICoreIR — Core Pure-`Init` IR & Constructive Inhabitation Witnesses

Unified mathematical IR for:
- `SF1`: Natural C-ABI `#[repr(C)]` / `ctypes.Structure` layouts, niche domains, and 64-bit byte slices.
- `SF2`: `R2C2` abstract-value 32/64-bit signed/unsigned LLVM-IR refinement.
- `SF3`: View-typed partial borrows (`Shared`/`Mut`) and field bitmasks.
- `SF4`: `sail-x86` straight-line register+flag machine state and Win64/SysV ABI.

100% Pure `Init` Lean 4.37.0: zero Mathlib, zero `sorry`, zero `Classical.choice` on `SF1` layout/slice witnesses.
-/

namespace SafeFFICert

/-- Primitive and fixed-array C-ABI field types with exact size, alignment, signedness, and niche. -/
inductive ABIType where
  | u8
  | i8
  | u16
  | i16
  | u32
  | i32
  | u64
  | i64
  | f32
  | f64
  | bool
  | ptr
  | array (elem : ABIType) (count : Nat)
  deriving Repr, DecidableEq

namespace ABIType

/-- Exact ABI size in bytes (LP64 / LLP64 64-bit pointer width = 8 B). -/
def byteSize : ABIType → Nat
  | .u8 => 1
  | .i8 => 1
  | .u16 => 2
  | .i16 => 2
  | .u32 => 4
  | .i32 => 4
  | .u64 => 8
  | .i64 => 8
  | .f32 => 4
  | .f64 => 8
  | .bool => 1
  | .ptr => 8
  | .array elem count => elem.byteSize * count

/-- Exact natural C-ABI alignment in bytes (always in `{1, 2, 4, 8}`). -/
def byteAlign : ABIType → Nat
  | .u8 => 1
  | .i8 => 1
  | .u16 => 2
  | .i16 => 2
  | .u32 => 4
  | .i32 => 4
  | .u64 => 8
  | .i64 => 8
  | .f32 => 4
  | .f64 => 8
  | .bool => 1
  | .ptr => 8
  | .array elem _ => elem.byteAlign

/-- Whether the ABI scalar type is signed. -/
def isSigned : ABIType → Bool
  | .i8 | .i16 | .i32 | .i64 | .f32 | .f64 => true
  | .u8 | .u16 | .u32 | .u64 | .bool | .ptr => false
  | .array elem _ => elem.isSigned

/-- Type-level niche validity for raw unsigned byte/word values crossing FFI. -/
def nicheValid (ty : ABIType) (raw : Nat) : Bool :=
  match ty with
  | .bool => decide (raw = 0 ∨ raw = 1)
  | .u8 | .i8 => decide (raw < 256)
  | .u16 | .i16 => decide (raw < 65536)
  | .u32 | .i32 | .f32 => decide (raw < 4294967296)
  | .u64 | .i64 | .f64 | .ptr => decide (raw < 18446744073709551616)
  | .array _ _ => true

end ABIType

/-- A named struct field declaration. -/
structure FieldSpec where
  name : String
  ty : ABIType
  deriving Repr, DecidableEq

/-- A concrete field placement inside a struct layout. -/
structure PlacedField where
  name : String
  ty : ABIType
  offset : Nat
  size : Nat
  align : Nat
  deriving Repr, DecidableEq

/-- Complete computed C-ABI struct layout. -/
structure StructLayout where
  fields : List PlacedField
  size : Nat
  align : Nat
  deriving Repr, DecidableEq

/-- Natural alignment rounding `⌈offset / align⌉ * align` for `align > 0`. -/
def alignUp (offset align : Nat) : Nat :=
  if align = 0 then offset else ((offset + align - 1) / align) * align

/-- Left-to-right natural C-ABI field layout accumulator. -/
def layoutFieldsAux (curOffset curMaxAlign : Nat) :
    List FieldSpec → List PlacedField × Nat × Nat
  | [] => ([], curOffset, curMaxAlign)
  | f :: rest =>
      let a := f.ty.byteAlign
      let sz := f.ty.byteSize
      let off := alignUp curOffset a
      let nextMax := max curMaxAlign a
      let (placedRest, endOff, finalAlign) := layoutFieldsAux (off + sz) nextMax rest
      ({ name := f.name, ty := f.ty, offset := off, size := sz, align := a } :: placedRest,
        endOff, finalAlign)

/-- Natural `#[repr(C)]` / C-ABI struct layout computation with tail padding. -/
def layoutStruct (fields : List FieldSpec) : StructLayout :=
  let (placed, endOff, maxAlign) := layoutFieldsAux 0 1 fields
  { fields := placed, size := alignUp endOff maxAlign, align := maxAlign }

/-- Packed (`#[repr(C, packed)]`) field layout accumulator (alignment forced to 1). -/
def layoutFieldsPackedAux (curOffset : Nat) : List FieldSpec → List PlacedField × Nat
  | [] => ([], curOffset)
  | f :: rest =>
      let sz := f.ty.byteSize
      let (placedRest, endOff) := layoutFieldsPackedAux (curOffset + sz) rest
      ({ name := f.name, ty := f.ty, offset := curOffset, size := sz, align := 1 } :: placedRest,
        endOff)

/-- Packed struct layout (`align = 1`, zero inter-field or tail padding). -/
def layoutStructPacked (fields : List FieldSpec) : StructLayout :=
  let (placed, endOff) := layoutFieldsPackedAux 0 fields
  { fields := placed, size := endOff, align := 1 }

/-- 64-bit unsigned address-space ceiling `2^64`. -/
def u64Limit : Nat := 18446744073709551616

/-- Byte slice `[base, base + len)` in a 64-bit flat address space. -/
structure SliceInterval64 where
  base : Nat
  len : Nat
  deriving Repr, DecidableEq

namespace SliceInterval64

/-- Strict 64-bit unsigned pointer-arithmetic no-wrap predicate (`base + len < 2^64`). -/
def noWrap (s : SliceInterval64) : Prop :=
  s.base + s.len < u64Limit

/-- Executable 64-bit no-wrap checker. -/
def noWrapBool (s : SliceInterval64) : Bool :=
  decide (s.base + s.len < u64Limit)

/-- Address membership `addr ∈ [base, base + len)`. -/
def contains (s : SliceInterval64) (addr : Nat) : Prop :=
  s.base ≤ addr ∧ addr < s.base + s.len

/-- Disjointness of two half-open byte intervals. -/
def disjoint (s1 s2 : SliceInterval64) : Prop :=
  s1.base + s1.len ≤ s2.base ∨ s2.base + s2.len ≤ s1.base

/-- Executable disjointness checker. -/
def disjointBool (s1 s2 : SliceInterval64) : Bool :=
  decide (s1.base + s1.len ≤ s2.base ∨ s2.base + s2.len ≤ s1.base)

end SliceInterval64

/-- Rust borrow mutability mode for partial view borrows (`SF3`). -/
inductive BorrowMode where
  | shared
  | mut
  deriving Repr, DecidableEq

/-- A view-typed partial borrow carrying borrow mode and 64-bit field subset mask (`SF3`). -/
structure PartialBorrow where
  mode : BorrowMode
  viewMask : BitVec 64
  deriving Repr, DecidableEq

/-- Target x86-64 calling convention (`SF4`). -/
inductive TargetABI where
  | win64
  | sysV
  deriving Repr, DecidableEq

/-- Straight-line x86-64 machine register and RFLAGS state (`SF4`). -/
structure X86RegState where
  regs : Fin 16 → BitVec 64
  cf : Bool
  zf : Bool
  sf : Bool
  of : Bool

/-- Zero-initialized default x86-64 state with 16-byte aligned `RSP`. -/
def X86RegState.defaultAligned : X86RegState :=
  { regs := fun r => if r.val = 4 then 0x00007FFFFFFFE000#64 else 0#64
    cf := false
    zf := false
    sf := false
    of := false }

/-! ## Core Invariants & Constructive Anti-Vacuity Inhabitation Witnesses -/

theorem abiType_align_pos : ∀ ty : ABIType, 0 < ty.byteAlign
  | .u8 | .i8 | .u16 | .i16 | .u32 | .i32 | .u64 | .i64 | .f32 | .f64 | .bool | .ptr => by
      decide
  | .array elem _ => abiType_align_pos elem

theorem abiType_align_dvd_size : ∀ ty : ABIType, ty.byteAlign ∣ ty.byteSize
  | .u8 | .i8 | .u16 | .i16 | .u32 | .i32 | .u64 | .i64 | .f32 | .f64 | .bool | .ptr => by
      decide
  | .array elem count => by
      have h := abiType_align_dvd_size elem
      exact Nat.dvd_trans h (Nat.dvd_mul_right elem.byteSize count)

/-- Canonical `{u8, u64}` struct used in `SF1` and `BUG1a`. -/
def structU8U64 : List FieldSpec :=
  [{ name := "tag", ty := .u8 }, { name := "val", ty := .u64 }]

/-- Live Constellation `VistaFacetAccum40B` (`5 x double`, `40 B`, `align = 8`). -/
def structVistaFacetAccum : List FieldSpec :=
  [ { name := "m", ty := .f64 }
  , { name := "W", ty := .f64 }
  , { name := "S", ty := .f64 }
  , { name := "v_min", ty := .f64 }
  , { name := "v_max", ty := .f64 } ]

/-- Live Constellation `DgDerivedAtom` (`3 x u64 + u8 + u8[7]`, `32 B`, `align = 8`). -/
def structDgDerivedAtom : List FieldSpec :=
  [ { name := "atom", ty := .u64 }
  , { name := "pred", ty := .u64 }
  , { name := "rank", ty := .u64 }
  , { name := "taint", ty := .u8 }
  , { name := "_pad", ty := .array .u8 7 } ]

theorem witness_u8u64_natural_layout :
    (layoutStruct structU8U64).size = 16 ∧
    (layoutStruct structU8U64).align = 8 ∧
    ((layoutStruct structU8U64).fields.map PlacedField.offset) = [0, 8] := by
  decide

theorem witness_vistaFacetAccum_layout :
    (layoutStruct structVistaFacetAccum).size = 40 ∧
    (layoutStruct structVistaFacetAccum).align = 8 ∧
    ((layoutStruct structVistaFacetAccum).fields.map PlacedField.offset) = [0, 8, 16, 24, 32] := by
  decide

theorem witness_dgDerivedAtom_layout :
    (layoutStruct structDgDerivedAtom).size = 32 ∧
    (layoutStruct structDgDerivedAtom).align = 8 ∧
    ((layoutStruct structDgDerivedAtom).fields.map PlacedField.offset) = [0, 8, 16, 24, 25] := by
  decide

theorem witness_disjoint_slices_inhabited :
    ∃ s1 s2 : SliceInterval64, s1.noWrap ∧ s2.noWrap ∧ s1.disjoint s2 :=
  ⟨{ base := 0x1000, len := 16 }, { base := 0x1010, len := 16 },
    by unfold SliceInterval64.noWrap u64Limit; decide,
    by unfold SliceInterval64.noWrap u64Limit; decide,
    Or.inl (by decide)⟩

theorem witness_partial_borrow_inhabited :
    ∃ b1 b2 : PartialBorrow, b1.mode = .mut ∧ b2.mode = .mut ∧ (b1.viewMask &&& b2.viewMask = 0#64) :=
  ⟨{ mode := .mut, viewMask := 0x000F#64 }, { mode := .mut, viewMask := 0x00F0#64 }, rfl, rfl, rfl⟩

end SafeFFICert
