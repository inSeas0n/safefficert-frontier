import SafeFFICert.ABICoreIR
import SafeFFICert.WrapperSoundness
import SafeFFICert.R2C2Refinement
import SafeFFICert.PartialBorrows
import SafeFFICert.SailX86ABI

/-!
# SafeFFICert.GoldenAndChallenge — Executable Golden Vectors & FIPS 180-4 SHA-256

Provides the deterministic executable specification evaluated by Lean 4.37.0 for 3-way
semantic-fidelity parity (`Lean 4.37.0 ↔ Python/Z3 ↔ C++20/AVX-512 DLL`, `arXiv:2610.08144`),
plus kernel-checked golden consistency theorems and a zero-dependency FIPS 180-4 SHA-256
digest helper used by `EmitGoldenVectors.lean`.
-/

namespace SafeFFICert

/-! ## Canonical Golden Fixtures across `SF1`–`SF4` -/

/-- `DgReceipt` struct from Constellation `datalog-guard-frontier` (`96 B`, `align = 8`). -/
def structDgReceipt : List FieldSpec :=
  [ { name := "fact_id", ty := .u64 }
  , { name := "snap_epoch", ty := .u64 }
  , { name := "proof_rank", ty := .u64 }
  , { name := "complete", ty := .u8 }
  , { name := "taint", ty := .u8 }
  , { name := "state_sha256", ty := .array .i8 65 }
  , { name := "_pad", ty := .array .u8 5 } ]

/-- Mixed alignment stress struct `{u8, u16, u8, u32, u8, u64, bool}` (`32 B`, `align = 8`). -/
def structMixedAlign : List FieldSpec :=
  [ { name := "a", ty := .u8 }
  , { name := "b", ty := .u16 }
  , { name := "c", ty := .u8 }
  , { name := "d", ty := .u32 }
  , { name := "e", ty := .u8 }
  , { name := "f", ty := .u64 }
  , { name := "flag", ty := .bool } ]

/-- Helper: render a `Bool` as JSON `"true"`/`"false"`. -/
def jsonBool (b : Bool) : String :=
  if b then "true" else "false"

/-- Helper: render a list of `Nat` as a JSON array. -/
def jsonNatList (xs : List Nat) : String :=
  "[" ++ String.intercalate ", " (xs.map toString) ++ "]"

/-- Helper: encode a `StructLayout` entry as canonical JSON. -/
def jsonLayoutEntry (caseId : String) (packed : Bool) (spec : List FieldSpec) : String :=
  let lay := if packed then layoutStructPacked spec else layoutStruct spec
  let offs := lay.fields.map PlacedField.offset
  let sizes := lay.fields.map PlacedField.size
  let aligns := lay.fields.map PlacedField.align
  "    {" ++
    s!"\"id\": \"{caseId}\", \"packed\": {jsonBool packed}, " ++
    s!"\"size\": {lay.size}, \"align\": {lay.align}, " ++
    s!"\"offsets\": {jsonNatList offs}, \"sizes\": {jsonNatList sizes}, " ++
    s!"\"aligns\": {jsonNatList aligns}" ++
  "}"

/-- Helper: encode a slice no-wrap / disjointness entry as canonical JSON. -/
def jsonSliceEntry (caseId : String) (b1 n1 b2 n2 : Nat) : String :=
  let s1 : SliceInterval64 := { base := b1, len := n1 }
  let s2 : SliceInterval64 := { base := b2, len := n2 }
  let nw1 := s1.noWrapBool
  let nw2 := s2.noWrapBool
  let disj := s1.disjointBool s2
  let ok := nw1 && nw2 && disj
  "    {" ++
    s!"\"id\": \"{caseId}\", \"base1\": {b1}, \"len1\": {n1}, " ++
    s!"\"base2\": {b2}, \"len2\": {n2}, " ++
    s!"\"no_wrap1\": {jsonBool nw1}, \"no_wrap2\": {jsonBool nw2}, " ++
    s!"\"disjoint\": {jsonBool disj}, \"safe\": {jsonBool ok}" ++
  "}"

/-- Helper: encode a `Bool` niche entry as canonical JSON. -/
def jsonNicheEntry (caseId : String) (raw : Nat) : String :=
  let ok := ABIType.bool.nicheValid raw
  "    {" ++
    s!"\"id\": \"{caseId}\", \"raw\": {raw}, \"valid\": {jsonBool ok}" ++
  "}"

/-- Helper: encode an `R2C2` 32→64 refinement entry as canonical JSON. -/
def jsonR2C2Entry (caseId : String) (a b : BitVec 32) : String :=
  let sum32 := a + b
  let sextSum := (sext32To64 sum32).toNat
  let sumSext := (sext32To64 a + sext32To64 b).toNat
  let zextA := (zext32To64 a).toNat
  let sextA := (sext32To64 a).toNat
  let nswOk := decide (int32Min ≤ a.toInt + b.toInt ∧ a.toInt + b.toInt ≤ int32Max)
  let eqAdd := decide (sextSum = sumSext)
  let eqCast := decide (sextA = zextA)
  "    {" ++
    s!"\"id\": \"{caseId}\", \"a\": {a.toNat}, \"b\": {b.toNat}, " ++
    s!"\"sext_a\": {sextA}, \"zext_a\": {zextA}, " ++
    s!"\"sext_sum32\": {sextSum}, \"sum_sext64\": {sumSext}, " ++
    s!"\"nsw_guard\": {jsonBool nswOk}, \"add_refines\": {jsonBool eqAdd}, " ++
    s!"\"sext_eq_zext\": {jsonBool eqCast}" ++
  "}"

/-- Helper: encode a partial-borrow + callee view-containment entry as canonical JSON. -/
def jsonBorrowEntry (caseId : String) (m1 : BorrowMode) (v1 : BitVec 64)
    (m2 : BorrowMode) (v2 : BitVec 64) (access : BitVec 64) : String :=
  let b1 : PartialBorrow := { mode := m1, viewMask := v1 }
  let b2 : PartialBorrow := { mode := m2, viewMask := v2 }
  let compat := borrowsCompatibleBool b1 b2
  let subOk := viewSubsetBool access v1
  let allOk := compat && subOk
  let m1s := match m1 with | .shared => "shared" | .mut => "mut"
  let m2s := match m2 with | .shared => "shared" | .mut => "mut"
  "    {" ++
    s!"\"id\": \"{caseId}\", \"m1\": \"{m1s}\", \"v1\": {v1.toNat}, " ++
    s!"\"m2\": \"{m2s}\", \"v2\": {v2.toNat}, \"access\": {access.toNat}, " ++
    s!"\"compatible\": {jsonBool compat}, \"view_contained\": {jsonBool subOk}, " ++
    s!"\"safe\": {jsonBool allOk}" ++
  "}"

/-- Helper: encode a `sail-x86` block + Win64/SysV ABI check entry as canonical JSON. -/
def jsonX86Entry (caseId : String) (raxIn rcxIn rspIn : BitVec 64) (cfIn : Bool)
    (blk : List X86Instr) : String :=
  let initSt : X86RegState :=
    { regs := fun r =>
        if r = regRAX then raxIn
        else if r = regRCX then rcxIn
        else if r = regRSP then rspIn
        else 0#64
      cf := cfIn
      zf := false
      sf := false
      of := false }
  let outSt := evalX86Block initSt blk
  let cmask := blockClobberMask blk
  let winOk := abiClobberSafeBool .win64 cmask
  let sysvOk := abiClobberSafeBool .sysV cmask
  let rspOk := stackAligned16Bool (outSt.regs regRSP)
  "    {" ++
    s!"\"id\": \"{caseId}\", \"rax_in\": {raxIn.toNat}, \"rcx_in\": {rcxIn.toNat}, " ++
    s!"\"rsp_in\": {rspIn.toNat}, \"cf_in\": {jsonBool cfIn}, " ++
    s!"\"rax_out\": {(outSt.regs regRAX).toNat}, \"rdx_out\": {(outSt.regs regRDX).toNat}, " ++
    s!"\"cf_out\": {jsonBool outSt.cf}, \"zf_out\": {jsonBool outSt.zf}, " ++
    s!"\"sf_out\": {jsonBool outSt.sf}, \"of_out\": {jsonBool outSt.of}, " ++
    s!"\"clobber_mask\": {cmask.toNat}, \"win64_safe\": {jsonBool winOk}, " ++
    s!"\"sysv_safe\": {jsonBool sysvOk}, \"rsp_aligned16\": {jsonBool rspOk}" ++
  "}"

/-- Canonical golden vector JSON emitted directly by Lean 4.37.0. -/
def goldenVectorsJson : String :=
  let layouts :=
    [ jsonLayoutEntry "u8_u64_natural" false structU8U64
    , jsonLayoutEntry "u8_u64_packed_bug1a" true structU8U64
    , jsonLayoutEntry "vista_facet_accum_40b" false structVistaFacetAccum
    , jsonLayoutEntry "dg_derived_atom_32b" false structDgDerivedAtom
    , jsonLayoutEntry "dg_receipt_96b" false structDgReceipt
    , jsonLayoutEntry "mixed_align_32b" false structMixedAlign ]
  let niches :=
    [ jsonNicheEntry "bool_zero_ok" 0
    , jsonNicheEntry "bool_one_ok" 1
    , jsonNicheEntry "bool_two_bad" 2
    , jsonNicheEntry "bool_64_bug1b" 64
    , jsonNicheEntry "bool_255_bad" 255 ]
  let slices :=
    [ jsonSliceEntry "disjoint_adjacent_ok" 4096 16 4112 16
    , jsonSliceEntry "disjoint_reversed_ok" 8192 64 4096 128
    , jsonSliceEntry "overlap_bug1b" 4096 16 4104 16
    , jsonSliceEntry "wrap_atk05" 18446744073709551608 16 4096 16
    , jsonSliceEntry "zero_len_ok" 4096 0 4096 16 ]
  let r2c2 :=
    [ jsonR2C2Entry "safe_pos_add" 100#32 250#32
    , jsonR2C2Entry "safe_neg_add" (BitVec.ofInt 32 (-1000)) (BitVec.ofInt 32 450)
    , jsonR2C2Entry "safe_boundary_max" 2147483646#32 1#32
    , jsonR2C2Entry "bug2a_sign_flip_0x80000000" 0x80000000#32 0#32
    , jsonR2C2Entry "bug2b_int32_max_plus_1" 0x7FFFFFFF#32 1#32
    , jsonR2C2Entry "bug2b_spec_witness" 2147483647#32 1608515583#32 ]
  let borrows :=
    [ jsonBorrowEntry "disjoint_mut_mut_ok" .mut 0x000F#64 .mut 0x00F0#64 0x0005#64
    , jsonBorrowEntry "shared_overlap_ok" .shared 0x00FF#64 .shared 0x00FF#64 0x000F#64
    , jsonBorrowEntry "bug3a_mut_shared_overlap" .mut 0x0003#64 .shared 0x0006#64 0x0003#64
    , jsonBorrowEntry "bug3a_mut_mut_overlap" .mut 0x0003#64 .mut 0x0006#64 0x0003#64
    , jsonBorrowEntry "bug3b_view_escape" .mut 0x8000#64 .mut 0x7FFF#64 0xFFFF#64
    , jsonBorrowEntry "exact_view_contained_ok" .mut 0x8000#64 .mut 0x7FFF#64 0x8000#64 ]
  let x86 :=
    [ jsonX86Entry "branchless_umin_lt" 17#64 42#64 0x00007FFFFFFFE000#64 false blockBranchlessUMin
    , jsonX86Entry "branchless_umin_gt" 99#64 42#64 0x00007FFFFFFFE000#64 false blockBranchlessUMin
    , jsonX86Entry "branchless_umax_gt" 99#64 42#64 0x00007FFFFFFFE000#64 false blockBranchlessUMax
    , jsonX86Entry "bug4a_add_imm1_cf_clobber" 0#64 0#64 0x00007FFFFFFFE000#64 true [.addImm regRAX 1#64]
    , jsonX86Entry "bug4a_inc_cf_preserve" 0#64 0#64 0x00007FFFFFFFE000#64 true [.inc regRAX]
    , jsonX86Entry "bug4b_sysv_rsi_rdi_clobber" 0#64 0#64 0x00007FFFFFFFE000#64 false
        [.movImm regRSI 1#64, .movImm regRDI 2#64]
    , jsonX86Entry "stack_misaligned_8b" 0#64 0#64 0x00007FFFFFFFE008#64 false [.xorReg regRAX regRAX] ]
  "{\n" ++
  "  \"schema_version\": \"safefficert-golden-v1\",\n" ++
  "  \"lean_toolchain\": \"leanprover/lean4:v4.37.0\",\n" ++
  "  \"sf1_layouts\": [\n" ++ String.intercalate ",\n" layouts ++ "\n  ],\n" ++
  "  \"sf1_niches\": [\n" ++ String.intercalate ",\n" niches ++ "\n  ],\n" ++
  "  \"sf1_slices\": [\n" ++ String.intercalate ",\n" slices ++ "\n  ],\n" ++
  "  \"sf2_r2c2\": [\n" ++ String.intercalate ",\n" r2c2 ++ "\n  ],\n" ++
  "  \"sf3_borrows\": [\n" ++ String.intercalate ",\n" borrows ++ "\n  ],\n" ++
  "  \"sf4_x86\": [\n" ++ String.intercalate ",\n" x86 ++ "\n  ]\n" ++
  "}\n"

/-! ## Pure-`Init` FIPS 180-4 SHA-256 Digest Helper -/

private def sha256K : Array UInt32 := #[
  0x428a2f98, 0x71374491, 0xb5c0fbcf, 0xe9b5dba5, 0x3956c25b, 0x59f111f1, 0x923f82a4, 0xab1c5ed5,
  0xd807aa98, 0x12835b01, 0x243185be, 0x550c7dc3, 0x72be5d74, 0x80deb1fe, 0x9bdc06a7, 0xc19bf174,
  0xe49b69c1, 0xefbe4786, 0x0fc19dc6, 0x240ca1cc, 0x2de92c6f, 0x4a7484aa, 0x5cb0a9dc, 0x76f988da,
  0x983e5152, 0xa831c66d, 0xb00327c8, 0xbf597fc7, 0xc6e00bf3, 0xd5a79147, 0x06ca6351, 0x14292967,
  0x27b70a85, 0x2e1b2138, 0x4d2c6dfc, 0x53380d13, 0x650a7354, 0x766a0abb, 0x81c2c92e, 0x92722c85,
  0xa2bfe8a1, 0xa81a664b, 0xc24b8b70, 0xc76c51a3, 0xd192e819, 0xd6990624, 0xf40e3585, 0x106aa070,
  0x19a4c116, 0x1e376c08, 0x2748774c, 0x34b0bcb5, 0x391c0cb3, 0x4ed8aa4a, 0x5b9cca4f, 0x682e6ff3,
  0x748f82ee, 0x78a5636f, 0x84c87814, 0x8cc70208, 0x90befffa, 0xa4506ceb, 0xbef9a3f7, 0xc67178f2
]

private def rotr32 (x : UInt32) (n : UInt32) : UInt32 :=
  (x >>> n) ||| (x <<< (32 - n))

private def readBE32 (bs : ByteArray) (off : Nat) : UInt32 :=
  let b0 := (bs.get! off).toUInt32
  let b1 := (bs.get! (off + 1)).toUInt32
  let b2 := (bs.get! (off + 2)).toUInt32
  let b3 := (bs.get! (off + 3)).toUInt32
  (b0 <<< 24) ||| (b1 <<< 16) ||| (b2 <<< 8) ||| b3

private def padSha256 (msg : ByteArray) : ByteArray := Id.run do
  let bitLen : UInt64 := (msg.size.toUInt64) * 8
  let mut out := msg.push 0x80
  while (out.size % 64) != 56 do
    out := out.push 0x00
  for i in [0:8] do
    let shift : UInt64 := ((7 - i) * 8).toUInt64
    out := out.push ((bitLen >>> shift).toUInt8)
  return out

private def sha256Compress (h : Array UInt32) (block : ByteArray) (off : Nat) : Array UInt32 := Id.run do
  let mut w : Array UInt32 := Array.replicate 64 0
  for i in [0:16] do
    w := w.set! i (readBE32 block (off + i * 4))
  for i in [16:64] do
    let w15 := w[i - 15]!
    let w2 := w[i - 2]!
    let s0 := (rotr32 w15 7) ^^^ (rotr32 w15 18) ^^^ (w15 >>> 3)
    let s1 := (rotr32 w2 17) ^^^ (rotr32 w2 19) ^^^ (w2 >>> 10)
    w := w.set! i (w[i - 16]! + s0 + w[i - 7]! + s1)
  let mut a := h[0]!
  let mut b := h[1]!
  let mut c := h[2]!
  let mut d := h[3]!
  let mut e := h[4]!
  let mut f := h[5]!
  let mut g := h[6]!
  let mut hh := h[7]!
  for i in [0:64] do
    let s1 := (rotr32 e 6) ^^^ (rotr32 e 11) ^^^ (rotr32 e 25)
    let ch := (e &&& f) ^^^ ((~~~e) &&& g)
    let temp1 := hh + s1 + ch + sha256K[i]! + w[i]!
    let s0 := (rotr32 a 2) ^^^ (rotr32 a 13) ^^^ (rotr32 a 22)
    let maj := (a &&& b) ^^^ (a &&& c) ^^^ (b &&& c)
    let temp2 := s0 + maj
    hh := g
    g := f
    f := e
    e := d + temp1
    d := c
    c := b
    b := a
    a := temp1 + temp2
  return #[h[0]! + a, h[1]! + b, h[2]! + c, h[3]! + d,
           h[4]! + e, h[5]! + f, h[6]! + g, h[7]! + hh]

private def hexNibble (n : UInt32) : Char :=
  let d := n &&& 0xF
  if d < 10 then Char.ofNat (48 + d.toNat) else Char.ofNat (87 + d.toNat)

private def u32ToHex (x : UInt32) : String := Id.run do
  let mut s := ""
  for i in [0:8] do
    let shift : UInt32 := ((7 - i) * 4).toUInt32
    s := s.push (hexNibble (x >>> shift))
  return s

/-- Pure-`Init` FIPS 180-4 SHA-256 lowercase hex digest. -/
def sha256Hex (msg : ByteArray) : String := Id.run do
  let padded := padSha256 msg
  let mut h : Array UInt32 := #[
    0x6a09e667, 0xbb67ae85, 0x3c6ef372, 0xa54ff53a,
    0x510e527f, 0x9b05688c, 0x1f83d9ab, 0x5be0cd19
  ]
  let nBlocks := padded.size / 64
  for bi in [0:nBlocks] do
    h := sha256Compress h padded (bi * 64)
  let mut out := ""
  for i in [0:8] do
    out := out ++ u32ToHex h[i]!
  return out

/-! ## Golden Vector Kernel-Checked Consistency Theorems -/

theorem golden_dgReceipt_layout :
    (layoutStruct structDgReceipt).size = 96 ∧
    (layoutStruct structDgReceipt).align = 8 ∧
    ((layoutStruct structDgReceipt).fields.map PlacedField.offset) = [0, 8, 16, 24, 25, 26, 91] := by
  decide

theorem golden_mixedAlign_layout :
    (layoutStruct structMixedAlign).size = 32 ∧
    (layoutStruct structMixedAlign).align = 8 ∧
    ((layoutStruct structMixedAlign).fields.map PlacedField.offset) = [0, 2, 4, 8, 12, 16, 24] := by
  decide

theorem golden_branchless_umin_clobber_win64_safe :
    abiClobberSafe .win64 (blockClobberMask blockBranchlessUMin) ∧
    abiClobberSafe .sysV (blockClobberMask blockBranchlessUMin) := by
  unfold abiClobberSafe calleeSavedMask win64CalleeSavedMask sysVCalleeSavedMask
  decide

theorem golden_branchless_umax_clobber_win64_safe :
    abiClobberSafe .win64 (blockClobberMask blockBranchlessUMax) ∧
    abiClobberSafe .sysV (blockClobberMask blockBranchlessUMax) := by
  unfold abiClobberSafe calleeSavedMask win64CalleeSavedMask sysVCalleeSavedMask
  decide

theorem golden_branchless_select_clobber_win64_safe :
    abiClobberSafe .win64 (blockClobberMask blockBranchlessSelect) ∧
    abiClobberSafe .sysV (blockClobberMask blockBranchlessSelect) := by
  unfold abiClobberSafe calleeSavedMask win64CalleeSavedMask sysVCalleeSavedMask
  decide

theorem golden_r2c2_safe_pos_add :
    sext32To64 (100#32 + 250#32) = sext32To64 100#32 + sext32To64 250#32 := by
  decide

theorem golden_partial_borrow_contained_safe :
    borrowsCompatibleBool { mode := .mut, viewMask := 0x000F#64 }
      { mode := .mut, viewMask := 0x00F0#64 } = true ∧
    viewSubsetBool 0x0005#64 0x000F#64 = true := by
  decide

theorem golden_slice_adjacent_disjoint :
    ({ base := 4096, len := 16 } : SliceInterval64).disjointBool
      { base := 4112, len := 16 } = true := by
  decide

end SafeFFICert
