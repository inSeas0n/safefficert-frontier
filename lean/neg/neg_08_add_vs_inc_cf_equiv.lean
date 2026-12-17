import SafeFFICert

-- NEG-08 (BUG4a): MUST FAIL kernel elaboration — `add rax, 1` and `inc rax` diverge on `CF`.
theorem neg_08_add_vs_inc_cf_equiv :
    let st : SafeFFICert.X86RegState := { SafeFFICert.X86RegState.defaultAligned with cf := true }
    (SafeFFICert.evalX86Instr st (.addImm SafeFFICert.regRAX 1#64)).cf =
      (SafeFFICert.evalX86Instr st (.inc SafeFFICert.regRAX)).cf := by
  decide
