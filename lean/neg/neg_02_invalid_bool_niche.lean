import SafeFFICert

-- NEG-02 (BUG1b): MUST FAIL kernel elaboration — raw byte `64` violates Rust `Bool` niche `{0, 1}`.
theorem neg_02_invalid_bool_niche :
    SafeFFICert.ABIType.bool.nicheValid 64 = true := by
  decide
