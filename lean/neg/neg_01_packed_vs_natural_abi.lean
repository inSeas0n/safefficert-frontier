import SafeFFICert

-- NEG-01 (BUG1a): MUST FAIL kernel elaboration — packed `{u8, u64}` does NOT match natural C-ABI.
theorem neg_01_packed_matches_natural :
    (SafeFFICert.layoutStructPacked SafeFFICert.structU8U64).size =
      (SafeFFICert.layoutStruct SafeFFICert.structU8U64).size := by
  decide
