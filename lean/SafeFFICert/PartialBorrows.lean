import SafeFFICert.ABICoreIR

/-!
# SafeFFICert.PartialBorrows — Law `SF3` (View-Typed Partial Borrows & Callee Containment)

Proves:
- Exact equivalence between `borrowsCompatibleBool` and propositional bitmask compatibility:
  `(m_1 = Mut ∨ m_2 = Mut) → V_1 &&& V_2 = 0`.
- Symmetry, unconditional shared-borrow compatibility, and zero field-level aliasing when any
  mutable view is active.
- Reflexivity and transitivity of view-subset containment `A &&& ~~~V_decl = 0`.
- Callee view-containment preservation: `Access(body) ⊆ V_decl` guarantees zero runtime collision
  against every disjoint sibling borrow `V_sib`.
- Reflexivity and transitivity of lifetime containment spans (`'a: 'b`).
- Kernel-checked refutations of `BUG3a` (overlapping mutable partial borrows) and `BUG3b`
  (undeclared callee view escape colliding with an active sibling borrow).
-/

namespace SafeFFICert

/-- Propositional aliasing safety of two concurrent partial borrows over a 64-field struct. -/
def borrowsCompatible (b1 b2 : PartialBorrow) : Prop :=
  (b1.mode = .mut ∨ b2.mode = .mut) → (b1.viewMask &&& b2.viewMask = 0#64)

/-- Executable aliasing-safety checker for two concurrent partial borrows. -/
def borrowsCompatibleBool (b1 b2 : PartialBorrow) : Bool :=
  if b1.mode == .mut || b2.mode == .mut then
    (b1.viewMask &&& b2.viewMask) == 0#64
  else
    true

/-- Bitmask subset containment `sub ⊆ sup` (`sub &&& ~~~sup = 0`). -/
def viewSubset (sub sup : BitVec 64) : Prop :=
  (sub &&& ~~~sup) = 0#64

/-- Executable view-containment checker. -/
def viewSubsetBool (sub sup : BitVec 64) : Bool :=
  (sub &&& ~~~sup) == 0#64

/-- Membership of field `f ∈ {0..63}` inside a 64-bit view mask. -/
def fieldInView (f : Fin 64) (v : BitVec 64) : Bool :=
  v.getLsbD f.val

/-- Static lifetime span `[startTick, endTick]` for borrow lifetime containment. -/
structure LifetimeSpan where
  startTick : Nat
  endTick : Nat
  deriving Repr, DecidableEq

/-- Lifetime outlives relation `'outer: 'inner` (span containment). -/
def lifetimeOutlives (outer inner : LifetimeSpan) : Prop :=
  outer.startTick ≤ inner.startTick ∧ inner.endTick ≤ outer.endTick

/-! ## `SF3` Partial-Borrow & View-Containment Theorems -/

theorem sf3_borrowsCompatibleBool_iff (b1 b2 : PartialBorrow) :
    borrowsCompatibleBool b1 b2 = true ↔ borrowsCompatible b1 b2 := by
  unfold borrowsCompatibleBool borrowsCompatible
  cases h1 : b1.mode <;> cases h2 : b2.mode <;> simp

theorem sf3_viewSubsetBool_iff (sub sup : BitVec 64) :
    viewSubsetBool sub sup = true ↔ viewSubset sub sup := by
  unfold viewSubsetBool viewSubset
  simp

theorem sf3_borrowsCompatible_symm (b1 b2 : PartialBorrow)
    (h : borrowsCompatible b1 b2) :
    borrowsCompatible b2 b1 := by
  intro hm
  have h1 := h (Or.symm hm)
  rw [BitVec.and_comm]
  exact h1

theorem sf3_shared_borrows_always_compatible (v1 v2 : BitVec 64) :
    borrowsCompatible { mode := .shared, viewMask := v1 } { mode := .shared, viewMask := v2 } := by
  intro hm
  rcases hm with h | h <;> cases h

theorem sf3_mut_disjoint_no_shared_field (b1 b2 : PartialBorrow)
    (hcompat : borrowsCompatible b1 b2)
    (hmut : b1.mode = .mut ∨ b2.mode = .mut)
    (f : Fin 64) :
    ¬ (fieldInView f b1.viewMask = true ∧ fieldInView f b2.viewMask = true) := by
  rintro ⟨hf1, hf2⟩
  have hzero : b1.viewMask &&& b2.viewMask = 0#64 := hcompat hmut
  have hbit := congrArg (fun x => x.getLsbD f.val) hzero
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_zero] at hbit
  unfold fieldInView at hf1 hf2
  rw [hf1, hf2] at hbit
  cases hbit

theorem sf3_viewSubset_iff_bit (sub sup : BitVec 64) :
    viewSubset sub sup ↔ ∀ f : Fin 64, fieldInView f sub = true → fieldInView f sup = true := by
  unfold viewSubset fieldInView
  constructor
  · intro h f hsub
    have hbit := congrArg (fun x => x.getLsbD f.val) h
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_zero, f.isLt,
      decide_true, Bool.true_and] at hbit
    rw [hsub, Bool.true_and] at hbit
    cases hsup : sup.getLsbD f.val
    · rw [hsup] at hbit; cases hbit
    · rfl
  · intro hall
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_zero, hi,
      decide_true, Bool.true_and]
    cases hsub : sub.getLsbD i
    · simp
    · have hsup := hall ⟨i, hi⟩ hsub
      rw [hsup]
      rfl

theorem sf3_viewSubset_refl (v : BitVec 64) :
    viewSubset v v := by
  rw [sf3_viewSubset_iff_bit]
  intro _ h
  exact h

theorem sf3_viewSubset_trans (a b c : BitVec 64)
    (hab : viewSubset a b) (hbc : viewSubset b c) :
    viewSubset a c := by
  rw [sf3_viewSubset_iff_bit] at hab hbc ⊢
  intro f ha
  exact hbc f (hab f ha)

/-- `SF3` Callee View Containment Preserves Sibling Disjointness:
if `Access(body) ⊆ V_decl` and `V_decl ∩ V_sib = ∅`, then `Access(body) ∩ V_sib = ∅`. -/
theorem sf3_viewSubset_preserves_disjoint (access vDecl vSib : BitVec 64)
    (hsub : viewSubset access vDecl) (hdisj : vDecl &&& vSib = 0#64) :
    access &&& vSib = 0#64 := by
  rw [sf3_viewSubset_iff_bit] at hsub
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_zero]
  cases ha : access.getLsbD i
  · simp
  · have hd : vDecl.getLsbD i = true := hsub ⟨i, hi⟩ ha
    have hbit := congrArg (fun x => x.getLsbD i) hdisj
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_zero] at hbit
    rw [hd, Bool.true_and] at hbit
    rw [hbit]
    rfl

/-- `SF3` Full Callee View-Containment Soundness against any concurrent sibling borrow. -/
theorem sf3_callee_view_containment_sound (m : BorrowMode) (access vDecl : BitVec 64)
    (bSib : PartialBorrow)
    (hsub : viewSubset access vDecl)
    (hcompat : borrowsCompatible { mode := m, viewMask := vDecl } bSib) :
    borrowsCompatible { mode := m, viewMask := access } bSib := by
  intro hm
  exact sf3_viewSubset_preserves_disjoint access vDecl bSib.viewMask hsub (hcompat hm)

theorem sf3_lifetime_outlives_refl (l : LifetimeSpan) :
    lifetimeOutlives l l :=
  ⟨Nat.le_refl l.startTick, Nat.le_refl l.endTick⟩

theorem sf3_lifetime_outlives_trans (l1 l2 l3 : LifetimeSpan)
    (h12 : lifetimeOutlives l1 l2) (h23 : lifetimeOutlives l2 l3) :
    lifetimeOutlives l1 l3 :=
  ⟨Nat.le_trans h12.1 h23.1, Nat.le_trans h23.2 h12.2⟩

/-! ## Kernel-Checked Refutations (`BUG3a` & `BUG3b`) -/

/-- `BUG3a` Refutation: overlapping `&mut {f0, f1}` (`0b0011`) and `& {f1, f2}` (`0b0110`)
violate partial-borrow aliasing safety at field `f1`. -/
theorem bug3a_overlapping_mut_borrow_refutation :
    ¬ borrowsCompatible
        { mode := .mut, viewMask := 0x0003#64 }
        { mode := .shared, viewMask := 0x0006#64 } ∧
    ¬ borrowsCompatible
        { mode := .mut, viewMask := 0x0003#64 }
        { mode := .mut, viewMask := 0x0006#64 } := by
  constructor
  · intro h
    have hz : (0x0003#64 &&& 0x0006#64) = 0#64 := h (Or.inl rfl)
    exact absurd hz (by decide)
  · intro h
    have hz : (0x0003#64 &&& 0x0006#64) = 0#64 := h (Or.inl rfl)
    exact absurd hz (by decide)

/-- `BUG3b` Refutation: undeclared callee field access `0xFFFF` escapes `V_decl = 0x8000`
and collides with disjoint sibling borrow `V_sib = 0x7FFF`. -/
theorem bug3b_view_escape_sibling_collision_refutation :
    ¬ viewSubset 0xFFFF#64 0x8000#64 ∧
    (0x8000#64 &&& 0x7FFF#64 = 0#64) ∧
    (0xFFFF#64 &&& 0x7FFF#64 ≠ 0#64) := by
  refine ⟨?_, by decide, by decide⟩
  intro h
  unfold viewSubset at h
  exact absurd h (by decide)

end SafeFFICert
