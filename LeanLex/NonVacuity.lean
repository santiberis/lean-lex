import LeanLex.Belnap
import LeanLex.Bitemporal
import LeanLex.Defeasible
import LeanLex.CTD

/-!
# Explicit Non-Vacuity Witnesses (Zero `False → P` Guarantee)

A universal theorem `∀ x, H₁ x → H₂ x → ... → P x` can hold vacuously if its
hypothesis bundle `H₁ x ∧ H₂ x ∧ ...` is unsatisfiable (`False → P`). Similarly,
an evaluator could satisfy universal laws trivially if it were constant.

This module proves an explicit existential witness (`∃ ...`) for every major
universal theorem in `lean-lex`, mechanically demonstrating two properties:
1. **Joint satisfiability**: concrete values satisfy the exact hypothesis bundle
   (verified by applying the universal theorem directly to the witness).
2. **Non-triviality**: both `true` and `false` (or distinct consistent/conflict)
   outcomes are reachable under the model.
-/

namespace LeanLex.NonVacuity

/-- Non-vacuity witness for `ex_tunc_erases_past`:
    the hypothesis bundle is satisfiable, the norm is genuinely active (`true`)
    before the annulment date, and `ex_tunc_erases_past` proves it becomes `false`
    once `tAnnul ≤ knownAfter`. -/
theorem nonvacuity_ex_tunc_erases_past :
    ∃ (n : LegalNorm) (knownBefore knownAfter validAt tAnnul : Date) (cures : List Cure),
      n.annulledAt = some tAnnul ∧
      n.annulmentMode = .exTunc ∧
      tAnnul ≤ knownAfter ∧
      isActiveAt n knownBefore validAt cures = true ∧
      isActiveAt n knownAfter validAt cures = false := by
  let n : LegalNorm := {
    id := "nv_ex_tunc"
    citation := "Non-Vacuity Ex Tunc Witness"
    rank := .federalStatute
    publishedAt := 20230101
    effectiveFrom := 20230101
    annulledAt := some 20240610
    annulmentMode := .exTunc
    predicate := "nv_pred"
    polarity := true
  }
  have hErased : isActiveAt n 20240615 20240301 [] = false :=
    ex_tunc_erases_past n 20240615 20240301 20240610 [] rfl rfl (by decide)
  exact ⟨n, 20240501, 20240615, 20240301, 20240610, [], rfl, rfl, by decide, by decide, hErased⟩

/-- Non-vacuity witness for `ex_nunc_preserves_past`:
    all 6 hypotheses are jointly satisfied, and both branches of the conclusion
    are witnessed (`true` for `validPast < tAnnul` and `false` for `tAnnul ≤ validFuture`). -/
theorem nonvacuity_ex_nunc_preserves_past :
    ∃ (n : LegalNorm) (knownAt validPast validFuture tAnnul : Date) (cures : List Cure),
      n.publishedAt ≤ knownAt ∧
      n.effectiveFrom ≤ validPast ∧
      n.effectiveFrom ≤ validFuture ∧
      n.effectiveUntil = none ∧
      n.annulledAt = some tAnnul ∧
      n.annulmentMode = .exNunc ∧
      tAnnul ≤ knownAt ∧
      validPast < tAnnul ∧
      tAnnul ≤ validFuture ∧
      isActiveAt n knownAt validPast cures = true ∧
      isActiveAt n knownAt validFuture cures = false := by
  let n : LegalNorm := {
    id := "nv_ex_nunc"
    citation := "Non-Vacuity Ex Nunc Witness"
    rank := .federalStatute
    publishedAt := 20230101
    effectiveFrom := 20230101
    effectiveUntil := none
    annulledAt := some 20240610
    annulmentMode := .exNunc
    predicate := "nv_pred"
    polarity := true
  }
  have hPast :=
    (ex_nunc_preserves_past n 20240615 20240301 20240610 []
      (by decide) (by decide) rfl rfl rfl (by decide)).1 (by decide)
  have hFut :=
    (ex_nunc_preserves_past n 20240615 20240701 20240610 []
      (by decide) (by decide) rfl rfl rfl (by decide)).2 (by decide)
  exact ⟨n, 20240615, 20240301, 20240701, 20240610, [],
    by decide, by decide, by decide, rfl, rfl, rfl, by decide, by decide, by decide, hPast, hFut⟩

/-- Non-vacuity witness for `retrospective_cure_flips_history_general`:
    all 7 hypotheses are jointly satisfied and the cure flips `isActiveAt` from
    `false` (at `t1`) to `true` (at `t2`). -/
theorem nonvacuity_retrospective_cure_flips_history_general :
    ∃ (n : LegalNorm) (c : Cure) (t1 t2 validAt : Date),
      n.publishedAt ≤ t1 ∧
      t1 < c.curedAt ∧
      c.curedAt ≤ t2 ∧
      c.targetNormId = n.id ∧
      c.retroactiveFrom ≤ validAt ∧
      validAt < n.effectiveFrom ∧
      withinEffectiveUntil n validAt = true ∧
      n.annulledAt = none ∧
      isActiveAt n t1 validAt [c] = false ∧
      isActiveAt n t2 validAt [c] = true := by
  let n : LegalNorm := {
    id := "nv_retro_norm"
    citation := "Non-Vacuity Retrospective Cure Witness"
    rank := .federalStatute
    publishedAt := 20240101
    effectiveFrom := 20250101
    annulledAt := none
    predicate := "nv_retro_pred"
    polarity := true
  }
  let c : Cure := {
    curedAt := 20240915
    retroactiveFrom := 20240101
    targetNormId := "nv_retro_norm"
  }
  have hFlip :=
    retrospective_cure_flips_history_general n c 20240901 20240920 20240601
      (by decide) (by decide) (by decide) rfl (by decide) (by decide) rfl rfl
  exact ⟨n, c, 20240901, 20240920, 20240601,
    by decide, by decide, by decide, rfl, by decide, by decide, rfl, rfl, hFlip.1, hFlip.2⟩

/-- Non-vacuity witness for `lex_superior_resolves_conflict`:
    all 6 hypotheses are jointly satisfied for BOTH polarities, witnessing
    that `lex_superior_resolves_conflict` reaches both `Belnap.trueVal` and `Belnap.falseVal`. -/
theorem nonvacuity_lex_superior_resolves_conflict :
    ∃ (nHighT nLowF nHighF nLowT : LegalNorm) (cures : List Cure) (knownAt validAt : Date) (pred : String),
      (nHighT.predicate = pred ∧ nLowF.predicate = pred ∧
       nHighT.polarity ≠ nLowF.polarity ∧ strictRank nHighT.rank nLowF.rank = true ∧
       isActiveAt nHighT knownAt validAt cures = true ∧ isActiveAt nLowF knownAt validAt cures = true ∧
       evalPredicate [nHighT, nLowF] cures knownAt validAt pred = Belnap.trueVal) ∧
      (nHighF.predicate = pred ∧ nLowT.predicate = pred ∧
       nHighF.polarity ≠ nLowT.polarity ∧ strictRank nHighF.rank nLowT.rank = true ∧
       isActiveAt nHighF knownAt validAt cures = true ∧ isActiveAt nLowT knownAt validAt cures = true ∧
       evalPredicate [nHighF, nLowT] cures knownAt validAt pred = Belnap.falseVal) := by
  let nHighT : LegalNorm := {
    id := "nv_high_t", citation := "Constitutional Affirmative", rank := .constitutional,
    publishedAt := 20200101, effectiveFrom := 20200101, predicate := "nv_lex_pred", polarity := true
  }
  let nLowF : LegalNorm := {
    id := "nv_low_f", citation := "Admin Rule Negative", rank := .administrativeRule,
    publishedAt := 20240101, effectiveFrom := 20240101, predicate := "nv_lex_pred", polarity := false
  }
  let nHighF : LegalNorm := {
    id := "nv_high_f", citation := "Constitutional Negative", rank := .constitutional,
    publishedAt := 20200101, effectiveFrom := 20200101, predicate := "nv_lex_pred", polarity := false
  }
  let nLowT : LegalNorm := {
    id := "nv_low_t", citation := "Admin Rule Affirmative", rank := .administrativeRule,
    publishedAt := 20240101, effectiveFrom := 20240101, predicate := "nv_lex_pred", polarity := true
  }
  have hResT : evalPredicate [nHighT, nLowF] [] 20240615 20240615 "nv_lex_pred" = Belnap.trueVal :=
    lex_superior_resolves_conflict nHighT nLowF [] 20240615 20240615 "nv_lex_pred"
      rfl rfl (by decide) rfl (by decide) (by decide)
  have hResF : evalPredicate [nHighF, nLowT] [] 20240615 20240615 "nv_lex_pred" = Belnap.falseVal :=
    lex_superior_resolves_conflict nHighF nLowT [] 20240615 20240615 "nv_lex_pred"
      rfl rfl (by decide) rfl (by decide) (by decide)
  exact ⟨nHighT, nLowF, nHighF, nLowT, [], 20240615, 20240615, "nv_lex_pred",
    ⟨rfl, rfl, by decide, rfl, by decide, by decide, hResT⟩,
    ⟨rfl, rfl, by decide, rfl, by decide, by decide, hResF⟩⟩

/-- Non-vacuity witness for `equal_rank_conflict_is_paraconsistent`:
    all 9 hypotheses are jointly satisfied yielding `Belnap.both`, while each
    constituent norm alone yields `Belnap.trueVal` and `Belnap.falseVal` respectively. -/
theorem nonvacuity_equal_rank_conflict_is_paraconsistent :
    ∃ (n1 n2 : LegalNorm) (cures : List Cure) (knownAt validAt : Date) (pred : String),
      n1.predicate = pred ∧
      n2.predicate = pred ∧
      n1.polarity = true ∧
      n2.polarity = false ∧
      n1.rank = n2.rank ∧
      n1.specificity = n2.specificity ∧
      n1.publishedAt = n2.publishedAt ∧
      isActiveAt n1 knownAt validAt cures = true ∧
      isActiveAt n2 knownAt validAt cures = true ∧
      evalPredicate [n1, n2] cures knownAt validAt pred = Belnap.both ∧
      evalPredicate [n1] cures knownAt validAt pred = Belnap.trueVal ∧
      evalPredicate [n2] cures knownAt validAt pred = Belnap.falseVal := by
  let n1 : LegalNorm := {
    id := "nv_eq_1", citation := "Equal Statute A", rank := .federalStatute, specificity := 10,
    publishedAt := 20240101, effectiveFrom := 20240101, predicate := "nv_eq_pred", polarity := true
  }
  let n2 : LegalNorm := {
    id := "nv_eq_2", citation := "Equal Statute B", rank := .federalStatute, specificity := 10,
    publishedAt := 20240101, effectiveFrom := 20240101, predicate := "nv_eq_pred", polarity := false
  }
  have hBoth : evalPredicate [n1, n2] [] 20240615 20240615 "nv_eq_pred" = Belnap.both :=
    equal_rank_conflict_is_paraconsistent n1 n2 [] 20240615 20240615 "nv_eq_pred"
      rfl rfl rfl rfl rfl rfl rfl (by decide) (by decide)
  exact ⟨n1, n2, [], 20240615, 20240615, "nv_eq_pred",
    rfl, rfl, rfl, rfl, rfl, rfl, rfl, by decide, by decide, hBoth, by decide, by decide⟩

/-- Non-vacuity witness for `cff_art73_spontaneous_defeats_multa` and the general CTD
    theorems (`primary_compliance_avoids_reparation`, `spontaneous_exemption_defeats_sanction`,
    `post_audit_activates_full_chain`): witnesses all three reachable regimes on `cffTaxChain`,
    showing every obligation flag (`primaryOwed`, `reparationOwed`, `sanctionOwed`) takes
    both `true` and `false` values. -/
theorem nonvacuity_cff_art73_spontaneous_defeats_multa :
    ∃ (chain : ObligationChain) (stTimely stSpont stPost : ComplianceState),
      chain.spontaneousExemption = true ∧
      stTimely.compliedPrimary = true ∧
      stSpont.compliedPrimary = false ∧
      stSpont.repairedBeforeAudit = true ∧
      stSpont.spontaneousCompliance = true ∧
      stPost.compliedPrimary = false ∧
      stPost.repairedBeforeAudit = false ∧
      (evalCTD chain stTimely).primaryOwed = false ∧
      (evalCTD chain stTimely).reparationOwed = false ∧
      (evalCTD chain stTimely).sanctionOwed = false ∧
      (evalCTD chain stSpont).primaryOwed = false ∧
      (evalCTD chain stSpont).reparationOwed = false ∧
      (evalCTD chain stSpont).sanctionOwed = false ∧
      (evalCTD chain stPost).primaryOwed = true ∧
      (evalCTD chain stPost).reparationOwed = true ∧
      (evalCTD chain stPost).sanctionOwed = true := by
  have hTimely := primary_compliance_avoids_reparation cffTaxChain cffStateTimely rfl
  have hSpont := spontaneous_exemption_defeats_sanction cffTaxChain cffStateSpontaneousLate rfl rfl rfl rfl
  have hPost := post_audit_activates_full_chain cffTaxChain cffStatePostRequerimiento rfl rfl
  exact ⟨cffTaxChain, cffStateTimely, cffStateSpontaneousLate, cffStatePostRequerimiento,
    rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    hTimely.1, hTimely.2.1, hTimely.2.2, hSpont.1, hSpont.2.1, hSpont.2.2, hPost.1, hPost.2.1, hPost.2.2⟩

end LeanLex.NonVacuity
