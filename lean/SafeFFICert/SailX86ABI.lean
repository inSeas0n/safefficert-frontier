import SafeFFICert.ABICoreIR

/-!
# SafeFFICert.SailX86ABI — Law `SF4` (`sail-x86` Straight-Line Semantics & Win64/SysV ABI)

Proves:
- Straight-line x86-64 ALU + `RFLAGS.{CF, ZF, SF, OF}` operational semantics.
- Block composition (`evalX86Block st (b1 ++ b2) = evalX86Block (evalX86Block st b1) b2`).
- Exact flag characterization for `cmp`/`sub` (`CF = ult`) and `xor r, r` zeroing (`CF=0, OF=0, ZF=1`).
- Branch-free unsigned `min`, unsigned `max`, and conditional `select` equivalence proofs.
- Win64 vs. System V AMD64 callee-saved register bitmasks (`SysV = 0xF038`, `Win64 = 0xF0F8`),
  strict superset relation (`abiClobberSafe .win64 → abiClobberSafe .sysV`), and exact
  preservation of every callee-saved register across verified blocks.
- 16-byte stack alignment (`RSP &&& 0xF = 0`) invariance under 16-byte frame adjustments.
- Kernel-checked counterexamples for `BUG4a` (`add rax, 1` vs. `inc rax` `CF` divergence),
  `BUG4b` (SysV-legal `{RSI, RDI}` clobber `0x00C0` violating Win64 ABI), and 8-byte stack
  misalignment.
-/

namespace SafeFFICert

/-- Standard x86-64 GPR indices (ModR/M encoding: `RSI = 6`, `RDI = 7`). -/
def regRAX : Fin 16 := ⟨0, by decide⟩
def regRCX : Fin 16 := ⟨1, by decide⟩
def regRDX : Fin 16 := ⟨2, by decide⟩
def regRBX : Fin 16 := ⟨3, by decide⟩
def regRSP : Fin 16 := ⟨4, by decide⟩
def regRBP : Fin 16 := ⟨5, by decide⟩
def regRSI : Fin 16 := ⟨6, by decide⟩
def regRDI : Fin 16 := ⟨7, by decide⟩
def regR8  : Fin 16 := ⟨8, by decide⟩
def regR9  : Fin 16 := ⟨9, by decide⟩
def regR10 : Fin 16 := ⟨10, by decide⟩
def regR11 : Fin 16 := ⟨11, by decide⟩
def regR12 : Fin 16 := ⟨12, by decide⟩
def regR13 : Fin 16 := ⟨13, by decide⟩
def regR14 : Fin 16 := ⟨14, by decide⟩
def regR15 : Fin 16 := ⟨15, by decide⟩

/-- System V AMD64 callee-saved GPR mask: `{RBX(3), RSP(4), RBP(5), R12..R15(12..15)} = 0xF038`. -/
def sysVCalleeSavedMask : BitVec 16 := 0xF038#16

/-- Windows x64 callee-saved GPR mask: SysV union `{RSI(6), RDI(7)} = 0xF0F8`. -/
def win64CalleeSavedMask : BitVec 16 := 0xF0F8#16

/-- Callee-saved GPR mask for a target calling convention. -/
def calleeSavedMask : TargetABI → BitVec 16
  | .sysV => sysVCalleeSavedMask
  | .win64 => win64CalleeSavedMask

/-- Calling-convention clobber safety: no written register overlaps `calleeSavedMask abi`. -/
def abiClobberSafe (abi : TargetABI) (clobberMask : BitVec 16) : Prop :=
  (clobberMask &&& calleeSavedMask abi) = 0#16

/-- Executable ABI clobber-safety checker. -/
def abiClobberSafeBool (abi : TargetABI) (clobberMask : BitVec 16) : Bool :=
  (clobberMask &&& calleeSavedMask abi) == 0#16

/-- 16-byte x86-64 ABI call-boundary stack alignment (`RSP % 16 = 0`). -/
def stackAligned16 (rsp : BitVec 64) : Prop :=
  (rsp &&& 0xF#64) = 0#64

/-- Executable 16-byte stack alignment checker. -/
def stackAligned16Bool (rsp : BitVec 64) : Bool :=
  (rsp &&& 0xF#64) == 0#64

/-- Straight-line x86-64 instructions modeled in `sail-x86` core (`SF4`). -/
inductive X86Instr where
  | mov (dst src : Fin 16)
  | movImm (dst : Fin 16) (imm : BitVec 64)
  | add (dst src : Fin 16)
  | addImm (dst : Fin 16) (imm : BitVec 64)
  | inc (dst : Fin 16)
  | sub (dst src : Fin 16)
  | subImm (dst : Fin 16) (imm : BitVec 64)
  | cmp (a b : Fin 16)
  | cmovb (dst src : Fin 16)
  | cmova (dst src : Fin 16)
  | cmovl (dst src : Fin 16)
  | cmovg (dst src : Fin 16)
  | xorReg (dst src : Fin 16)
  | andReg (dst src : Fin 16)
  | orReg (dst src : Fin 16)
  deriving Repr, DecidableEq

/-- Functional register-file update. -/
def setReg (regs : Fin 16 → BitVec 64) (dst : Fin 16) (v : BitVec 64) : Fin 16 → BitVec 64 :=
  fun r => if r = dst then v else regs r

/-- Single-bit mask `(1 << r)` in `BitVec 16`. -/
def regBit (r : Fin 16) : BitVec 16 :=
  1#16 <<< r.val

/-- Static clobber bitmask of a single x86-64 instruction (`cmp` writes only flags). -/
def instrWriteMask : X86Instr → BitVec 16
  | .mov dst _ | .movImm dst _ | .add dst _ | .addImm dst _ | .inc dst
  | .sub dst _ | .subImm dst _ | .cmovb dst _ | .cmova dst _ | .cmovl dst _
  | .cmovg dst _ | .xorReg dst _ | .andReg dst _ | .orReg dst _ => regBit dst
  | .cmp _ _ => 0#16

/-- Static clobber bitmask of a straight-line x86-64 basic block. -/
def blockClobberMask : List X86Instr → BitVec 16
  | [] => 0#16
  | ins :: rest => instrWriteMask ins ||| blockClobberMask rest

/-- Exact x86-64 instruction semantics with faithful `RFLAGS.{CF, ZF, SF, OF}`. -/
def evalX86Instr (st : X86RegState) : X86Instr → X86RegState
  | .mov dst src =>
      { st with regs := setReg st.regs dst (st.regs src) }
  | .movImm dst imm =>
      { st with regs := setReg st.regs dst imm }
  | .add dst src =>
      let a := st.regs dst
      let b := st.regs src
      let res := a + b
      { regs := setReg st.regs dst res
        cf := BitVec.ult res a
        zf := res == 0#64
        sf := res.msb
        of := (a.msb == b.msb) && (res.msb != a.msb) }
  | .addImm dst imm =>
      let a := st.regs dst
      let res := a + imm
      { regs := setReg st.regs dst res
        cf := BitVec.ult res a
        zf := res == 0#64
        sf := res.msb
        of := (a.msb == imm.msb) && (res.msb != a.msb) }
  | .inc dst =>
      let a := st.regs dst
      let res := a + 1#64
      { regs := setReg st.regs dst res
        cf := st.cf -- x86-64 INC explicitly preserves CF!
        zf := res == 0#64
        sf := res.msb
        of := (!a.msb) && res.msb }
  | .sub dst src =>
      let a := st.regs dst
      let b := st.regs src
      let res := a - b
      { regs := setReg st.regs dst res
        cf := BitVec.ult a b
        zf := res == 0#64
        sf := res.msb
        of := (a.msb != b.msb) && (res.msb != a.msb) }
  | .subImm dst imm =>
      let a := st.regs dst
      let res := a - imm
      { regs := setReg st.regs dst res
        cf := BitVec.ult a imm
        zf := res == 0#64
        sf := res.msb
        of := (a.msb != imm.msb) && (res.msb != a.msb) }
  | .cmp a b =>
      let va := st.regs a
      let vb := st.regs b
      let res := va - vb
      { st with
        cf := BitVec.ult va vb
        zf := res == 0#64
        sf := res.msb
        of := (va.msb != vb.msb) && (res.msb != va.msb) }
  | .cmovb dst src =>
      if st.cf then { st with regs := setReg st.regs dst (st.regs src) } else st
  | .cmova dst src =>
      if (!st.cf) && (!st.zf) then { st with regs := setReg st.regs dst (st.regs src) } else st
  | .cmovl dst src =>
      if st.sf != st.of then { st with regs := setReg st.regs dst (st.regs src) } else st
  | .cmovg dst src =>
      if (!st.zf) && (st.sf == st.of) then
        { st with regs := setReg st.regs dst (st.regs src) }
      else st
  | .xorReg dst src =>
      let res := st.regs dst ^^^ st.regs src
      { regs := setReg st.regs dst res
        cf := false
        zf := res == 0#64
        sf := res.msb
        of := false }
  | .andReg dst src =>
      let res := st.regs dst &&& st.regs src
      { regs := setReg st.regs dst res
        cf := false
        zf := res == 0#64
        sf := res.msb
        of := false }
  | .orReg dst src =>
      let res := st.regs dst ||| st.regs src
      { regs := setReg st.regs dst res
        cf := false
        zf := res == 0#64
        sf := res.msb
        of := false }

/-- Straight-line basic-block operational evaluator. -/
def evalX86Block (st : X86RegState) : List X86Instr → X86RegState
  | [] => st
  | ins :: rest => evalX86Block (evalX86Instr st ins) rest

/-! ## `SF4` Straight-Line Equivalence & ABI Preservation Theorems -/

theorem sf4_evalX86Block_append (st : X86RegState) (b1 b2 : List X86Instr) :
    evalX86Block st (b1 ++ b2) = evalX86Block (evalX86Block st b1) b2 := by
  induction b1 generalizing st with
  | nil => rfl
  | cons ins rest ih =>
      simp only [List.cons_append, evalX86Block]
      exact ih (evalX86Instr st ins)

theorem sf4_cmp_cf_eq_ult (st : X86RegState) (a b : Fin 16) :
    (evalX86Instr st (.cmp a b)).cf = BitVec.ult (st.regs a) (st.regs b) :=
  rfl

/-- `SF4` Branchless Unsigned Min Equivalence:
`mov rdx, rcx; cmp rax, rcx; cmovb rdx, rax` computes `if rax <u rcx then rax else rcx`. -/
def blockBranchlessUMin : List X86Instr :=
  [.mov regRDX regRCX, .cmp regRAX regRCX, .cmovb regRDX regRAX]

theorem sf4_branchless_umin_equiv (st : X86RegState) :
    (evalX86Block st blockBranchlessUMin).regs regRDX =
      if BitVec.ult (st.regs regRAX) (st.regs regRCX) then st.regs regRAX else st.regs regRCX := by
  simp only [blockBranchlessUMin, evalX86Block, evalX86Instr, setReg]
  have h1 : regRAX ≠ regRDX := by decide
  have h2 : regRCX ≠ regRDX := by decide
  simp only [h1, h2, ↓reduceIte]
  cases hult : BitVec.ult (st.regs regRAX) (st.regs regRCX) <;> simp [setReg]

/-- `SF4` Branchless Unsigned Max Equivalence:
`mov rdx, rcx; cmp rax, rcx; cmova rdx, rax` computes `if rcx <u rax then rax else rcx`. -/
def blockBranchlessUMax : List X86Instr :=
  [.mov regRDX regRCX, .cmp regRAX regRCX, .cmova regRDX regRAX]

private theorem ult_rev_eq_not_ult_and_ne (a b : BitVec 64) :
    ((!BitVec.ult a b) && (!(a - b == 0#64))) = BitVec.ult b a := by
  have hsub : (a - b == 0#64) = (a == b) := by
    cases h : (a == b)
    · have hne : a ≠ b := by
        intro heq; rw [heq, beq_self_eq_true] at h; cases h
      have hsubNe : a - b ≠ 0#64 := by
        intro hz
        apply hne
        have := congrArg (· + b) hz
        simp [BitVec.sub_add_cancel] at this
        exact this
      exact beq_false_of_ne hsubNe
    · have heq : a = b := eq_of_beq h
      rw [heq, BitVec.sub_self, beq_self_eq_true]
  rw [hsub]
  simp only [BitVec.ult]
  cases h1 : decide (a.toNat < b.toNat) <;> cases h2 : (a == b) <;> cases h3 : decide (b.toNat < a.toNat)
  · exfalso
    have hn1 : ¬ (a.toNat < b.toNat) := of_decide_eq_false h1
    have hn3 : ¬ (b.toNat < a.toNat) := of_decide_eq_false h3
    have heqNat : a.toNat = b.toNat := by omega
    have heq : a = b := BitVec.eq_of_toNat_eq heqNat
    rw [heq, beq_self_eq_true] at h2
    cases h2
  · rfl
  · rfl
  · exfalso
    have heq : a = b := eq_of_beq h2
    have hlt : b.toNat < a.toNat := of_decide_eq_true h3
    rw [heq] at hlt
    omega
  · rfl
  · exfalso
    have hlt1 : a.toNat < b.toNat := of_decide_eq_true h1
    have hlt2 : b.toNat < a.toNat := of_decide_eq_true h3
    omega
  · rfl
  · exfalso
    have hlt1 : a.toNat < b.toNat := of_decide_eq_true h1
    have hlt2 : b.toNat < a.toNat := of_decide_eq_true h3
    omega

theorem sf4_branchless_umax_equiv (st : X86RegState) :
    (evalX86Block st blockBranchlessUMax).regs regRDX =
      if BitVec.ult (st.regs regRCX) (st.regs regRAX) then st.regs regRAX else st.regs regRCX := by
  simp only [blockBranchlessUMax, evalX86Block, evalX86Instr, setReg]
  have h1 : regRAX ≠ regRDX := by decide
  have h2 : regRCX ≠ regRDX := by decide
  simp only [h1, h2, ↓reduceIte]
  rw [ult_rev_eq_not_ult_and_ne (st.regs regRAX) (st.regs regRCX)]
  cases hult : BitVec.ult (st.regs regRCX) (st.regs regRAX) <;> simp [setReg]

/-- `SF4` Branchless Conditional Select Equivalence. -/
def blockBranchlessSelect : List X86Instr :=
  [.mov regRDX regRCX, .cmp regRAX regR8, .cmovb regRDX regR9]

theorem sf4_branchless_select_equiv (st : X86RegState) :
    (evalX86Block st blockBranchlessSelect).regs regRDX =
      if BitVec.ult (st.regs regRAX) (st.regs regR8) then st.regs regR9 else st.regs regRCX := by
  simp only [blockBranchlessSelect, evalX86Block, evalX86Instr, setReg]
  have h1 : regRAX ≠ regRDX := by decide
  have h2 : regR8 ≠ regRDX := by decide
  have h3 : regR9 ≠ regRDX := by decide
  simp only [h1, h2, h3, ↓reduceIte]
  cases hult : BitVec.ult (st.regs regRAX) (st.regs regR8) <;> simp [setReg]

/-- `SF4` `xor r, r` exact zeroing idiom clears `CF` and `OF` and sets `ZF`. -/
theorem sf4_xor_self_zero_flags (st : X86RegState) (r : Fin 16) :
    let st' := evalX86Instr st (.xorReg r r)
    st'.regs r = 0#64 ∧ st'.cf = false ∧ st'.zf = true ∧ st'.sf = false ∧ st'.of = false := by
  simp [evalX86Instr, setReg, BitVec.xor_self]

/-! ## Win64 vs. SysV Callee-Saved ABI Preservation & 16-Byte Stack Alignment -/

theorem sf4_abiClobberSafeBool_iff (abi : TargetABI) (m : BitVec 16) :
    abiClobberSafeBool abi m = true ↔ abiClobberSafe abi m := by
  unfold abiClobberSafeBool abiClobberSafe
  simp

/-- `SF4` Win64 callee-saved safety strictly implies System V AMD64 callee-saved safety. -/
theorem sf4_win64_safe_implies_sysv_safe (m : BitVec 16)
    (hwin : abiClobberSafe .win64 m) :
    abiClobberSafe .sysV m := by
  unfold abiClobberSafe calleeSavedMask win64CalleeSavedMask sysVCalleeSavedMask at hwin ⊢
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have hbit := congrArg (fun x => x.getLsbD i) hwin
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_zero] at hbit ⊢
  cases hm : m.getLsbD i
  · simp
  · simp only [Bool.true_and] at hbit ⊢
    have hsub : ∀ j < 16, (0xF038#16).getLsbD j = true → (0xF0F8#16).getLsbD j = true := by
      decide
    cases hs : (0xF038#16).getLsbD i
    · rfl
    · have hw := hsub i hi hs
      rw [hm, hw] at hbit
      cases hbit

private theorem regBit_getLsbD_self (r : Fin 16) :
    (regBit r).getLsbD r.val = true := by
  unfold regBit
  simp [r.isLt]

private theorem evalX86Instr_preserves_unwritten (st : X86RegState) (ins : X86Instr) (r : Fin 16)
    (hzero : (instrWriteMask ins).getLsbD r.val = false) :
    (evalX86Instr st ins).regs r = st.regs r := by
  have hne : ∀ dst : Fin 16, (regBit dst).getLsbD r.val = false → r ≠ dst := by
    intro dst hfalse heq
    subst heq
    rw [regBit_getLsbD_self] at hfalse
    cases hfalse
  cases ins with
  | mov dst src =>
      simp only [evalX86Instr, setReg, hne dst hzero, ↓reduceIte]
  | movImm dst imm =>
      simp only [evalX86Instr, setReg, hne dst hzero, ↓reduceIte]
  | add dst src =>
      simp only [evalX86Instr, setReg, hne dst hzero, ↓reduceIte]
  | addImm dst imm =>
      simp only [evalX86Instr, setReg, hne dst hzero, ↓reduceIte]
  | inc dst =>
      simp only [evalX86Instr, setReg, hne dst hzero, ↓reduceIte]
  | sub dst src =>
      simp only [evalX86Instr, setReg, hne dst hzero, ↓reduceIte]
  | subImm dst imm =>
      simp only [evalX86Instr, setReg, hne dst hzero, ↓reduceIte]
  | cmp a b =>
      rfl
  | cmovb dst src =>
      simp only [evalX86Instr]
      split
      · simp only [setReg, hne dst hzero, ↓reduceIte]
      · rfl
  | cmova dst src =>
      simp only [evalX86Instr]
      split
      · simp only [setReg, hne dst hzero, ↓reduceIte]
      · rfl
  | cmovl dst src =>
      simp only [evalX86Instr]
      split
      · simp only [setReg, hne dst hzero, ↓reduceIte]
      · rfl
  | cmovg dst src =>
      simp only [evalX86Instr]
      split
      · simp only [setReg, hne dst hzero, ↓reduceIte]
      · rfl
  | xorReg dst src =>
      simp only [evalX86Instr, setReg, hne dst hzero, ↓reduceIte]
  | andReg dst src =>
      simp only [evalX86Instr, setReg, hne dst hzero, ↓reduceIte]
  | orReg dst src =>
      simp only [evalX86Instr, setReg, hne dst hzero, ↓reduceIte]

/-- Any register absent from `blockClobberMask blk` is bit-for-bit preserved by `evalX86Block`. -/
theorem sf4_block_preserves_unwritten_regs (st : X86RegState) (blk : List X86Instr) (r : Fin 16)
    (hzero : (blockClobberMask blk).getLsbD r.val = false) :
    (evalX86Block st blk).regs r = st.regs r := by
  induction blk generalizing st with
  | nil => rfl
  | cons ins rest ih =>
      simp only [blockClobberMask, BitVec.getLsbD_or, Bool.or_eq_false_iff] at hzero
      rcases hzero with ⟨hi, hrest⟩
      simp only [evalX86Block]
      rw [ih (evalX86Instr st ins) hrest]
      exact evalX86Instr_preserves_unwritten st ins r hi

/-- `SF4` Full Calling-Convention Preservation Theorem:
if `blockClobberMask blk` is ABI-safe, every callee-saved register is preserved across execution. -/
theorem sf4_abi_safe_preserves_callee_saved (abi : TargetABI) (st : X86RegState)
    (blk : List X86Instr) (hsafe : abiClobberSafe abi (blockClobberMask blk))
    (r : Fin 16) (hcs : (calleeSavedMask abi).getLsbD r.val = true) :
    (evalX86Block st blk).regs r = st.regs r := by
  apply sf4_block_preserves_unwritten_regs st blk r
  unfold abiClobberSafe at hsafe
  have hbit := congrArg (fun x => x.getLsbD r.val) hsafe
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_zero] at hbit
  rw [hcs, Bool.and_true] at hbit
  exact hbit

private theorem stackAligned16_iff_setWidth4 (x : BitVec 64) :
    stackAligned16 x ↔ x.setWidth 4 = 0#4 := by
  unfold stackAligned16
  have hfTrue : ∀ j < 4, (0xF#64).getLsbD j = true := by decide
  have hfFalse : ∀ j < 64, ¬ j < 4 → (0xF#64).getLsbD j = false := by decide
  constructor
  · intro h
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    have hbit := congrArg (fun v => v.getLsbD i) h
    have hf : (0xF#64).getLsbD i = true := hfTrue i hi
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_zero, hf, Bool.and_true] at hbit
    simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_zero, hi, decide_true, Bool.true_and]
    exact hbit
  · intro h
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_zero]
    by_cases h4 : i < 4
    · have hbit := congrArg (fun v => v.getLsbD i) h
      simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_zero, h4, decide_true,
        Bool.true_and] at hbit
      rw [hbit]
      rfl
    · have hf : (0xF#64).getLsbD i = false := hfFalse i hi h4
      rw [hf, Bool.and_false]

/-- `SF4` 16-Byte Stack Alignment Invariance under 16-byte frame allocation/deallocation. -/
theorem sf4_stack_align16_sub_add (rsp k : BitVec 64)
    (hRsp : stackAligned16 rsp) (hK : stackAligned16 k) :
    stackAligned16 (rsp - k) ∧ stackAligned16 (rsp + k) := by
  rw [stackAligned16_iff_setWidth4] at hRsp hK
  constructor
  · rw [stackAligned16_iff_setWidth4]
    have hsub : (rsp - k).setWidth 4 = rsp.setWidth 4 - k.setWidth 4 := by
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_setWidth, BitVec.toNat_sub]
      have hpow : (2 : Nat) ^ 64 = 16 * 1152921504606846976 := by decide
      rw [hpow]
      have h1 : rsp.toNat % 16 = 0 := by
        have := congrArg BitVec.toNat hRsp; simpa [BitVec.toNat_setWidth] using this
      have h2 : k.toNat % 16 = 0 := by
        have := congrArg BitVec.toNat hK; simpa [BitVec.toNat_setWidth] using this
      omega
    rw [hsub, hRsp, hK]
    rfl
  · rw [stackAligned16_iff_setWidth4]
    have hadd : (rsp + k).setWidth 4 = rsp.setWidth 4 + k.setWidth 4 := by
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_setWidth, BitVec.toNat_add]
      have hpow : (2 : Nat) ^ 64 = 16 * 1152921504606846976 := by decide
      rw [hpow]
      have h1 : rsp.toNat % 16 = 0 := by
        have := congrArg BitVec.toNat hRsp; simpa [BitVec.toNat_setWidth] using this
      have h2 : k.toNat % 16 = 0 := by
        have := congrArg BitVec.toNat hK; simpa [BitVec.toNat_setWidth] using this
      omega
    rw [hadd, hRsp, hK]
    rfl

/-! ## Kernel-Checked Counterexamples (`BUG4a`, `BUG4b`, & Misaligned Stack) -/

/-- `BUG4a` Counterexample: `add rax, 1` clears `CF` at `rax = 0, cf = true`, whereas `inc rax`
preserves `CF = true`, falsifying flag-oblivious LLM assembly rewrites. -/
theorem bug4a_add_vs_inc_cf_refutation :
    let st : X86RegState := { X86RegState.defaultAligned with cf := true }
    (evalX86Instr st (.addImm regRAX 1#64)).cf = false ∧
    (evalX86Instr st (.inc regRAX)).cf = true ∧
    (evalX86Instr st (.addImm regRAX 1#64)).cf ≠ (evalX86Instr st (.inc regRAX)).cf := by
  decide

/-- `BUG4b` Counterexample: clobbering `{RSI, RDI}` (`0x00C0`) is legal under System V AMD64
but violates Windows x64 callee-saved ABI. -/
theorem bug4b_sysv_on_win64_rsi_rdi_clobber_refutation :
    let blk : List X86Instr := [.movImm regRSI 1#64, .movImm regRDI 2#64]
    blockClobberMask blk = 0x00C0#16 ∧
    abiClobberSafe .sysV (blockClobberMask blk) ∧
    ¬ abiClobberSafe .win64 (blockClobberMask blk) := by
  refine ⟨by decide, ?_, ?_⟩
  · unfold abiClobberSafe calleeSavedMask sysVCalleeSavedMask
    decide
  · intro h
    unfold abiClobberSafe calleeSavedMask win64CalleeSavedMask at h
    exact absurd h (by decide)

/-- Stack Misalignment Counterexample: 8-byte-misaligned `RSP` fails 16-byte ABI alignment. -/
theorem stack_misaligned_8b_refutation :
    ¬ stackAligned16 0x00007FFFFFFFE008#64 := by
  intro h
  unfold stackAligned16 at h
  exact absurd h (by decide)

end SafeFFICert
