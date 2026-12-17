import SafeFFICert

-- NEG-04 (BUG2a): MUST FAIL kernel elaboration — `ZeroExt ≠ SignExt` at `0x80000000`.
theorem neg_04_unconditional_zext_eq_sext :
    SafeFFICert.zext32To64 0x80000000#32 = SafeFFICert.sext32To64 0x80000000#32 := by
  decide
