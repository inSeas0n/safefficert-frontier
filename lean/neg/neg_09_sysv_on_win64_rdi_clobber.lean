import SafeFFICert

-- NEG-09 (BUG4b): MUST FAIL kernel elaboration — SysV-legal `{RSI, RDI}` clobber violates Win64 ABI.
theorem neg_09_sysv_on_win64_rdi_clobber :
    SafeFFICert.abiClobberSafeBool .win64 0x00C0#16 = true := by
  decide
