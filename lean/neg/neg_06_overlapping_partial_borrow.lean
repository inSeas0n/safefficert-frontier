import SafeFFICert

-- NEG-06 (BUG3a): MUST FAIL kernel elaboration — `&mut {f0, f1}` overlaps `& {f1, f2}`.
theorem neg_06_overlapping_partial_borrow :
    SafeFFICert.borrowsCompatibleBool
      { mode := .mut, viewMask := 0x0003#64 }
      { mode := .shared, viewMask := 0x0006#64 } = true := by
  decide
