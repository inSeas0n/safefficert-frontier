import SafeFFICert

/-!
# The Theorems of SafeFFICert, Restated, and Their Axioms (`Challenge.lean`)

`lake build` builds this file. Structured after the Palomar / minimal-import `Challenge.lean`
convention (Pure `Init`-only Lean 4.37.0, `0` Mathlib):
- Definitional unfolding `example`s verify by `rfl` that every predicate and operator unfolds
  directly into primitive Lean `Init` types (`Nat`, `Int`, `Bool`, `BitVec`, `List`, `Fin`).
- Theorem `example`s restate 33 audited headline theorems across all four core laws (`SF1`–`SF4`)
  plus all eight concrete failure-mode refutations (`BUG1a`–`BUG4b`) and stack alignment.
- Every `#guard_msgs` block pins exact kernel axioms strictly `<= {propext, Classical.choice, Quot.sound}`
  with `0 Classical.choice` across the constructive `SF1`/layout/refinement/lifetime core,
  `0 sorryAx`, `0 Lean.ofReduceBool`, `0 Lean.trustCompiler`, and `0` custom axioms.
-/

open SafeFFICert

namespace SafeFFICert.Challenge

/-! ## Definitions (Definitional Unfolding Checks) -/

example (o a : Nat) :
    alignUp o a = (if a = 0 then o else ((o + a - 1) / a) * a) := rfl

example (s : SliceInterval64) : s.noWrap = (s.base + s.len < u64Limit) := rfl
example (s1 s2 : SliceInterval64) :
    s1.disjoint s2 = (s1.base + s1.len ≤ s2.base ∨ s2.base + s2.len ≤ s1.base) := rfl
example (s : SliceInterval64) (addr : Nat) :
    s.contains addr = (s.base ≤ addr ∧ addr < s.base + s.len) := rfl

example (x : BitVec 32) : sext32To64 x = x.signExtend 64 := rfl
example (x : BitVec 32) : zext32To64 x = x.zeroExtend 64 := rfl
example (a b : BitVec 32) :
    addNoSignedWrap a b = (int32Min ≤ a.toInt + b.toInt ∧ a.toInt + b.toInt ≤ int32Max) := rfl

example (b1 b2 : PartialBorrow) :
    borrowsCompatible b1 b2 =
      ((b1.mode = .mut ∨ b2.mode = .mut) → (b1.viewMask &&& b2.viewMask = 0#64)) := rfl
example (sub sup : BitVec 64) : viewSubset sub sup = ((sub &&& ~~~sup) = 0#64) := rfl

example (abi : TargetABI) (m : BitVec 16) :
    abiClobberSafe abi m = ((m &&& calleeSavedMask abi) = 0#16) := rfl
example (rsp : BitVec 64) : stackAligned16 rsp = ((rsp &&& 0xF#64) = 0#64) := rfl

/-! ## Theorem Family SF1: C-ABI Layout Bijection & Safe Wrapper Contracts (`Crustify`) -/

example (o a : Nat) (ha : 0 < a) : o ≤ alignUp o a := alignUp_ge o a ha
example (o a : Nat) (ha : 0 < a) : alignUp o a < o + a := alignUp_lt o a ha
example (o a : Nat) (ha : 0 < a) : a ∣ alignUp o a := alignUp_dvd o a ha
example (o1 o2 a : Nat) (ha : 0 < a) (hle : o1 ≤ o2) : alignUp o1 a ≤ alignUp o2 a :=
  alignUp_mono o1 o2 a ha hle
example (fs : List FieldSpec) : (layoutStruct fs).align ∣ (layoutStruct fs).size :=
  layoutStruct_align_dvd_size fs
example {cFields rFields : List FieldSpec} (h : FieldsABIMatch cFields rFields) :
    ((layoutStruct cFields).fields.map PlacedField.geometry =
      (layoutStruct rFields).fields.map PlacedField.geometry) ∧
    (layoutStruct cFields).size = (layoutStruct rFields).size ∧
    (layoutStruct cFields).align = (layoutStruct rFields).align :=
  sf1_layout_bijection h
example (raw : Nat) : ABIType.bool.nicheValid raw = true ↔ raw = 0 ∨ raw = 1 :=
  sf1_bool_niche_iff raw
example (b n : BitVec 64) : b.toNat + n.toNat < u64Limit ↔ BitVec.ule b (b + n) = true :=
  sf1_slice64_nowrap_iff_bv b n
example (s1 s2 : SliceInterval64) (hdisj : s1.disjoint s2) (addr : Nat) :
    ¬ (s1.contains addr ∧ s2.contains addr) :=
  sf1_slice64_disjoint_no_shared_addr s1 s2 hdisj addr
example {cFields rFields : List FieldSpec} (hLayout : FieldsABIMatch cFields rFields)
    (rawBool : Nat) (hNiche : ABIType.bool.nicheValid rawBool = true)
    (s1 s2 : SliceInterval64) (hNoWrap1 : s1.noWrapBool = true) (hNoWrap2 : s2.noWrapBool = true)
    (hDisj : s1.disjointBool s2 = true) :
    ((layoutStruct cFields).size = (layoutStruct rFields).size ∧
     (layoutStruct cFields).align = (layoutStruct rFields).align) ∧
    (rawBool = 0 ∨ rawBool = 1) ∧
    (s1.noWrap ∧ s2.noWrap ∧ ∀ addr, ¬ (s1.contains addr ∧ s2.contains addr)) :=
  sf1_wrapper_contract_sound hLayout rawBool hNiche s1 s2 hNoWrap1 hNoWrap2 hDisj
example :
    (layoutStruct structU8U64).size = 16 ∧
    (layoutStructPacked structU8U64).size = 9 ∧
    (layoutStruct structU8U64).size ≠ (layoutStructPacked structU8U64).size ∧
    ((layoutStruct structU8U64).fields.map PlacedField.offset) ≠
      ((layoutStructPacked structU8U64).fields.map PlacedField.offset) :=
  bug1a_packed_vs_natural_refutation
example : ABIType.bool.nicheValid 64 = false := bug1b_invalid_bool_niche_refutation
example :
    let s1 : SliceInterval64 := { base := 0x1000, len := 16 }
    let s2 : SliceInterval64 := { base := 0x1008, len := 16 }
    s1.contains 0x1008 ∧ s2.contains 0x1008 ∧ ¬ s1.disjoint s2 :=
  bug1b_overlapping_mut_slices_refutation
example :
    let s : SliceInterval64 := { base := 0xFFFFFFFFFFFFFFF8, len := 16 }
    ¬ s.noWrap ∧ BitVec.ule (0xFFFFFFFFFFFFFFF8#64) (0xFFFFFFFFFFFFFFF8#64 + 16#64) = false :=
  bug1b_u64_wraparound_refutation

/-! ## Theorem Family SF2: Pure-`BitVec` `R2C2` LLVM-IR Refinement -/

example (x : BitVec 32) : sext32To64 x = zext32To64 x ↔ x.msb = false :=
  sf2_sext_eq_zext_iff_msb_false x
example (a b : BitVec 32) (h : addNoSignedWrap a b) :
    sext32To64 (a + b) = sext32To64 a + sext32To64 b :=
  sf2_guarded_add_nsw_sound a b h
example (a b : BitVec 32) (h : addNoUnsignedWrap a b) :
    zext32To64 (a + b) = zext32To64 a + zext32To64 b :=
  sf2_guarded_uadd_nuw_sound a b h
example (a b : BitVec 32) (h : sdivNoUB a b) :
    b.toInt ≠ 0 ∧ int32Min ≤ a.toInt.tdiv b.toInt ∧ a.toInt.tdiv b.toInt ≤ int32Max :=
  sf2_guarded_sdiv_no_ub a b h
example {α β : Type} {b1 b2 b3 : α → β → Prop}
    (h12 : BehRefines b1 b2) (h23 : BehRefines b2 b3) : BehRefines b1 b3 :=
  sf2_behRefines_trans h12 h23
example : sext32To64 0x80000000#32 ≠ zext32To64 0x80000000#32 :=
  bug2a_signed_unsigned_cast_refutation
example :
    sext32To64 (0x7FFFFFFF#32 + 1#32) ≠ sext32To64 0x7FFFFFFF#32 + sext32To64 1#32 ∧
    sext32To64 (2147483647#32 + 1608515583#32) ≠
      sext32To64 2147483647#32 + sext32To64 1608515583#32 :=
  bug2b_unguarded_nsw_overflow_refutation

/-! ## Theorem Family SF3: View-Typed Partial Borrows & Callee Containment -/

example (b1 b2 : PartialBorrow) (hcompat : borrowsCompatible b1 b2)
    (hmut : b1.mode = .mut ∨ b2.mode = .mut) (f : Fin 64) :
    ¬ (fieldInView f b1.viewMask = true ∧ fieldInView f b2.viewMask = true) :=
  sf3_mut_disjoint_no_shared_field b1 b2 hcompat hmut f
example (m : BorrowMode) (access vDecl : BitVec 64) (bSib : PartialBorrow)
    (hsub : viewSubset access vDecl)
    (hcompat : borrowsCompatible { mode := m, viewMask := vDecl } bSib) :
    borrowsCompatible { mode := m, viewMask := access } bSib :=
  sf3_callee_view_containment_sound m access vDecl bSib hsub hcompat
example (l1 l2 l3 : LifetimeSpan) (h12 : lifetimeOutlives l1 l2) (h23 : lifetimeOutlives l2 l3) :
    lifetimeOutlives l1 l3 :=
  sf3_lifetime_outlives_trans l1 l2 l3 h12 h23
example :
    ¬ borrowsCompatible { mode := .mut, viewMask := 0x0003#64 }
        { mode := .shared, viewMask := 0x0006#64 } ∧
    ¬ borrowsCompatible { mode := .mut, viewMask := 0x0003#64 }
        { mode := .mut, viewMask := 0x0006#64 } :=
  bug3a_overlapping_mut_borrow_refutation
example :
    ¬ viewSubset 0xFFFF#64 0x8000#64 ∧
    (0x8000#64 &&& 0x7FFF#64 = 0#64) ∧
    (0xFFFF#64 &&& 0x7FFF#64 ≠ 0#64) :=
  bug3b_view_escape_sibling_collision_refutation

/-! ## Theorem Family SF4: `sail-x86` Straight-Line Equivalence & Win64/SysV ABI -/

example (st : X86RegState) :
    (evalX86Block st blockBranchlessUMin).regs regRDX =
      if BitVec.ult (st.regs regRAX) (st.regs regRCX) then st.regs regRAX else st.regs regRCX :=
  sf4_branchless_umin_equiv st
example (st : X86RegState) :
    (evalX86Block st blockBranchlessUMax).regs regRDX =
      if BitVec.ult (st.regs regRCX) (st.regs regRAX) then st.regs regRAX else st.regs regRCX :=
  sf4_branchless_umax_equiv st
example (m : BitVec 16) (hwin : abiClobberSafe .win64 m) : abiClobberSafe .sysV m :=
  sf4_win64_safe_implies_sysv_safe m hwin
example (abi : TargetABI) (st : X86RegState) (blk : List X86Instr)
    (hsafe : abiClobberSafe abi (blockClobberMask blk))
    (r : Fin 16) (hcs : (calleeSavedMask abi).getLsbD r.val = true) :
    (evalX86Block st blk).regs r = st.regs r :=
  sf4_abi_safe_preserves_callee_saved abi st blk hsafe r hcs
example (rsp k : BitVec 64) (hRsp : stackAligned16 rsp) (hK : stackAligned16 k) :
    stackAligned16 (rsp - k) ∧ stackAligned16 (rsp + k) :=
  sf4_stack_align16_sub_add rsp k hRsp hK
example :
    let st : X86RegState := { X86RegState.defaultAligned with cf := true }
    (evalX86Instr st (.addImm regRAX 1#64)).cf = false ∧
    (evalX86Instr st (.inc regRAX)).cf = true ∧
    (evalX86Instr st (.addImm regRAX 1#64)).cf ≠ (evalX86Instr st (.inc regRAX)).cf :=
  bug4a_add_vs_inc_cf_refutation
example :
    let blk : List X86Instr := [.movImm regRSI 1#64, .movImm regRDI 2#64]
    blockClobberMask blk = 0x00C0#16 ∧
    abiClobberSafe .sysV (blockClobberMask blk) ∧
    ¬ abiClobberSafe .win64 (blockClobberMask blk) :=
  bug4b_sysv_on_win64_rsi_rdi_clobber_refutation

/-! ## Strict Exact Axiom Pinning (33 Audited Headline Theorems) -/

/-- info: 'SafeFFICert.alignUp_ge' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms SafeFFICert.alignUp_ge

/-- info: 'SafeFFICert.alignUp_lt' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms SafeFFICert.alignUp_lt

/-- info: 'SafeFFICert.alignUp_dvd' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms SafeFFICert.alignUp_dvd

/-- info: 'SafeFFICert.alignUp_mono' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms SafeFFICert.alignUp_mono

/-- info: 'SafeFFICert.layoutStruct_align_dvd_size' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms SafeFFICert.layoutStruct_align_dvd_size

/-- info: 'SafeFFICert.sf1_layout_bijection' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms SafeFFICert.sf1_layout_bijection

/-- info: 'SafeFFICert.sf1_bool_niche_iff' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms SafeFFICert.sf1_bool_niche_iff

/-- info: 'SafeFFICert.sf1_slice64_nowrap_iff_bv' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms SafeFFICert.sf1_slice64_nowrap_iff_bv

/-- info: 'SafeFFICert.sf1_slice64_disjoint_no_shared_addr' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms SafeFFICert.sf1_slice64_disjoint_no_shared_addr

/-- info: 'SafeFFICert.sf1_wrapper_contract_sound' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms SafeFFICert.sf1_wrapper_contract_sound

/-- info: 'SafeFFICert.bug1a_packed_vs_natural_refutation' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms SafeFFICert.bug1a_packed_vs_natural_refutation

/-- info: 'SafeFFICert.bug1b_invalid_bool_niche_refutation' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms SafeFFICert.bug1b_invalid_bool_niche_refutation

/-- info: 'SafeFFICert.bug1b_overlapping_mut_slices_refutation' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms SafeFFICert.bug1b_overlapping_mut_slices_refutation

/-- info: 'SafeFFICert.bug1b_u64_wraparound_refutation' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms SafeFFICert.bug1b_u64_wraparound_refutation

/-- info: 'SafeFFICert.sf2_sext_eq_zext_iff_msb_false' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SafeFFICert.sf2_sext_eq_zext_iff_msb_false

/-- info: 'SafeFFICert.sf2_guarded_add_nsw_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SafeFFICert.sf2_guarded_add_nsw_sound

/-- info: 'SafeFFICert.sf2_guarded_uadd_nuw_sound' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms SafeFFICert.sf2_guarded_uadd_nuw_sound

/-- info: 'SafeFFICert.sf2_guarded_sdiv_no_ub' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SafeFFICert.sf2_guarded_sdiv_no_ub

/-- info: 'SafeFFICert.sf2_behRefines_trans' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms SafeFFICert.sf2_behRefines_trans

/-- info: 'SafeFFICert.bug2a_signed_unsigned_cast_refutation' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms SafeFFICert.bug2a_signed_unsigned_cast_refutation

/-- info: 'SafeFFICert.bug2b_unguarded_nsw_overflow_refutation' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms SafeFFICert.bug2b_unguarded_nsw_overflow_refutation

/-- info: 'SafeFFICert.sf3_mut_disjoint_no_shared_field' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SafeFFICert.sf3_mut_disjoint_no_shared_field

/-- info: 'SafeFFICert.sf3_callee_view_containment_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SafeFFICert.sf3_callee_view_containment_sound

/-- info: 'SafeFFICert.sf3_lifetime_outlives_trans' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms SafeFFICert.sf3_lifetime_outlives_trans

/-- info: 'SafeFFICert.bug3a_overlapping_mut_borrow_refutation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SafeFFICert.bug3a_overlapping_mut_borrow_refutation

/-- info: 'SafeFFICert.bug3b_view_escape_sibling_collision_refutation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SafeFFICert.bug3b_view_escape_sibling_collision_refutation

/-- info: 'SafeFFICert.sf4_branchless_umin_equiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SafeFFICert.sf4_branchless_umin_equiv

/-- info: 'SafeFFICert.sf4_branchless_umax_equiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SafeFFICert.sf4_branchless_umax_equiv

/-- info: 'SafeFFICert.sf4_win64_safe_implies_sysv_safe' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SafeFFICert.sf4_win64_safe_implies_sysv_safe

/-- info: 'SafeFFICert.sf4_abi_safe_preserves_callee_saved' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SafeFFICert.sf4_abi_safe_preserves_callee_saved

/-- info: 'SafeFFICert.sf4_stack_align16_sub_add' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SafeFFICert.sf4_stack_align16_sub_add

/-- info: 'SafeFFICert.bug4a_add_vs_inc_cf_refutation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SafeFFICert.bug4a_add_vs_inc_cf_refutation

/-- info: 'SafeFFICert.bug4b_sysv_on_win64_rsi_rdi_clobber_refutation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms SafeFFICert.bug4b_sysv_on_win64_rsi_rdi_clobber_refutation

end SafeFFICert.Challenge
