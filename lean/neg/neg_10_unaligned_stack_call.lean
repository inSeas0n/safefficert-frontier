import SafeFFICert

-- NEG-10: MUST FAIL kernel elaboration — 8-byte misaligned `RSP` violates 16-byte ABI alignment.
theorem neg_10_unaligned_stack_call :
    SafeFFICert.stackAligned16Bool 0x00007FFFFFFFE008#64 = true := by
  decide
