import SafeFFICert

-- NEG-05 (BUG2b): MUST FAIL kernel elaboration — unguarded `INT32_MAX + 1` breaks `SignExt` refinement.
theorem neg_05_unguarded_i32_overflow :
    SafeFFICert.sext32To64 (0x7FFFFFFF#32 + 1#32) =
      SafeFFICert.sext32To64 0x7FFFFFFF#32 + SafeFFICert.sext32To64 1#32 := by
  decide
