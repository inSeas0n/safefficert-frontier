import SafeFFICert

-- NEG-03 (BUG1b): MUST FAIL kernel elaboration — overlapping 16 B slices are NOT disjoint.
theorem neg_03_overlapping_slices_disjoint :
    ({ base := 0x1000, len := 16 } : SafeFFICert.SliceInterval64).disjointBool
      { base := 0x1008, len := 16 } = true := by
  decide
