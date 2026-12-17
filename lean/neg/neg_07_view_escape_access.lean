import SafeFFICert

-- NEG-07 (BUG3b): MUST FAIL kernel elaboration — undeclared `0xFFFF` escapes `V_decl = 0x8000`.
theorem neg_07_view_escape_access :
    SafeFFICert.viewSubsetBool 0xFFFF#64 0x8000#64 = true := by
  decide
