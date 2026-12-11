import LeanLex

/-!
# Trusted Computing Base (TCB) Axiom Audit

Runs Lean's kernel `#print axioms` command on every headline theorem in `lean-lex`
to certify that NO theorem depends on `sorryAx`, `Lean.ofReduceBool`,
`Lean.trustCompiler`, or any custom axioms.

Run via:
```bash
lake env lean LeanLex/VerifyAxioms.lean
```
-/

#print axioms LeanLex.Belnap.non_explosion
#print axioms LeanLex.Belnap.ex_falso_invalid
#print axioms LeanLex.ex_tunc_erases_past
#print axioms LeanLex.ex_nunc_preserves_past
#print axioms LeanLex.cure_respects_effective_until
#print axioms LeanLex.retrospective_cure_flips_history_general
#print axioms LeanLex.defeats_asymmetric
#print axioms LeanLex.lex_superior_resolves_conflict
#print axioms LeanLex.equal_rank_conflict_is_paraconsistent
#print axioms LeanLex.reparation_paid_discharges_reparation
#print axioms LeanLex.chisholm_non_explosion
#print axioms LeanLex.cff_art73_spontaneous_defeats_multa
