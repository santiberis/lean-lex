import LeanLex.Belnap

/-!
# Contrary-to-Duty (CTD) Obligations, Reparation Chains & Chisholm's Paradox Immunity

In classical Standard Deontic Logic (SDL), Chisholm's Paradox shows that combining a
primary obligation `O(a)` with a contrary-to-duty reparation obligation `¬a → O(b)` and
the factual violation `¬a` produces either a deontic contradiction or an explosion of
unrelated obligations.

Following Guido Governatori's Defeasible Deontic Logic reparation operator
(`O₁ ⊗ O₂ ⊗ O₃`), this module models ordered reparation chains:
- `O₁` (`primary`): the primary legal duty
- `O₂` (`reparation`): the secondary restorative duty triggered upon violation of `O₁`
- `O₃` (`sanction`): the tertiary punitive sanction, which may be defeated by a statutory
  spontaneous-compliance exemption (`spontaneousExemption = true`)

Grounded Mexican fiscal case study:
- `O₁`: Timely tax payment (`"CFF Art. 6 — pago oportuno de contribuciones"`)
- `O₂`: Inflation adjustment & statutory surcharges (`"CFF Art. 17-A actualización + Art. 21 recargos"`)
- `O₃`: Administrative tax fine (`"CFF Art. 81/82 — multas fiscales"`)
- Defeater: `CFF Art. 73` (*cumplimiento espontáneo*) defeats `O₃` when the taxpayer
  repairs before a SAT *requerimiento*, while `O₂` remains owed.
-/

namespace LeanLex

/-- An ordered Contrary-to-Duty (CTD) reparation chain `O₁ ⊗ O₂ ⊗ O₃`. -/
structure ObligationChain where
  primary : String
  reparation : String
  sanction : String
  spontaneousExemption : Bool := true
  deriving DecidableEq, Repr, BEq

/-- Observable compliance and enforcement state for evaluating a CTD chain. -/
structure ComplianceState where
  compliedPrimary : Bool
  repairedBeforeAudit : Bool
  spontaneousCompliance : Bool
  deriving DecidableEq, Repr, BEq

/-- Resulting active obligations produced by evaluating a CTD reparation chain. -/
structure ActiveObligations where
  primaryOwed : Bool
  reparationOwed : Bool
  sanctionOwed : Bool
  deriving DecidableEq, Repr, BEq

/-- Evaluates a CTD reparation chain `O₁ ⊗ O₂ ⊗ O₃` under `st`:
    - If `compliedPrimary = true`, all obligations remain inactive.
    - If `compliedPrimary = false` and `repairedBeforeAudit = true`, full late payment
      discharges BOTH the unpaid primary principal (`primaryOwed = false`) and the
      secondary reparation duty (`reparationOwed = false`).
    - If `compliedPrimary = false` and `repairedBeforeAudit = false`, both `primaryOwed`
      and `reparationOwed` remain active (`true`).
    - `O₃` (`sanctionOwed`) activates unless defeated by statutory spontaneous compliance
      (`spontaneousExemption && repairedBeforeAudit && spontaneousCompliance`). -/
def evalCTD (chain : ObligationChain) (st : ComplianceState) : ActiveObligations :=
  if st.compliedPrimary then
    { primaryOwed := false, reparationOwed := false, sanctionOwed := false }
  else
    let sanctionDefeated :=
      chain.spontaneousExemption && st.repairedBeforeAudit && st.spontaneousCompliance
    { primaryOwed := !st.repairedBeforeAudit
      reparationOwed := !st.repairedBeforeAudit
      sanctionOwed := !sanctionDefeated }

/-- Embeds an evaluated CTD chain into a Belnap-Dunn valuation over obligation predicates.
    Every obligation in the chain maps to a consistent Belnap value (`trueVal` or `falseVal`),
    and every unrelated predicate remains `Belnap.neither`. -/
def ctdToBelnap (chain : ObligationChain) (st : ComplianceState) : Belnap.Valuation :=
  let res := evalCTD chain st
  fun q =>
    if q == chain.primary then Belnap.ofBool res.primaryOwed
    else if q == chain.reparation then Belnap.ofBool res.reparationOwed
    else if q == chain.sanction then Belnap.ofBool res.sanctionOwed
    else Belnap.neither

/-! ### General CTD & Chisholm's Paradox Immunity Theorems -/

/-- Satisfying the primary obligation prevents both reparation (`O₂`) and sanction (`O₃`)
    from activating, regardless of audit or spontaneity flags. -/
theorem primary_compliance_avoids_reparation :
    ∀ (chain : ObligationChain) (st : ComplianceState),
      st.compliedPrimary = true →
      (evalCTD chain st).primaryOwed = false ∧
      (evalCTD chain st).reparationOwed = false ∧
      (evalCTD chain st).sanctionOwed = false := by
  intro chain st hComp
  unfold evalCTD
  simp [hComp]

/-- Violating the primary obligation (`compliedPrimary = false`) without having paid the
    reparation (`repairedBeforeAudit = false`) activates the secondary reparation obligation (`O₂`). -/
theorem violation_triggers_reparation_chain :
    ∀ (chain : ObligationChain) (st : ComplianceState),
      st.compliedPrimary = false →
      st.repairedBeforeAudit = false →
      (evalCTD chain st).reparationOwed = true := by
  intro chain st hViol hNotRep
  unfold evalCTD
  simp [hViol, hNotRep]

/-- Paying the reparation (`repairedBeforeAudit = true`) discharges `reparationOwed` (`false`). -/
theorem reparation_paid_discharges_reparation :
    ∀ (chain : ObligationChain) (st : ComplianceState),
      st.repairedBeforeAudit = true →
      (evalCTD chain st).reparationOwed = false := by
  intro chain st hRep
  unfold evalCTD
  cases hComp : st.compliedPrimary <;> simp [hRep]

/-- Statutory spontaneous-compliance exemption: paying principal + reparation spontaneously
    before audit discharges `primaryOwed` (`O₁ = false`), discharges `reparationOwed`
    (`O₂ = false`), and defeats the tertiary sanction (`O₃ = false`). -/
theorem spontaneous_exemption_defeats_sanction :
    ∀ (chain : ObligationChain) (st : ComplianceState),
      chain.spontaneousExemption = true →
      st.compliedPrimary = false →
      st.repairedBeforeAudit = true →
      st.spontaneousCompliance = true →
      (evalCTD chain st).primaryOwed = false ∧
      (evalCTD chain st).reparationOwed = false ∧
      (evalCTD chain st).sanctionOwed = false := by
  intro chain st hEx hViol hRep hSpont
  unfold evalCTD
  simp [hEx, hViol, hRep, hSpont]

/-- Failing to repair before audit activates the full reparation chain (`O₁`, `O₂`, and `O₃`). -/
theorem post_audit_activates_full_chain :
    ∀ (chain : ObligationChain) (st : ComplianceState),
      st.compliedPrimary = false →
      st.repairedBeforeAudit = false →
      (evalCTD chain st).primaryOwed = true ∧
      (evalCTD chain st).reparationOwed = true ∧
      (evalCTD chain st).sanctionOwed = true := by
  intro chain st hViol hNotRep
  unfold evalCTD
  simp [hViol, hNotRep]

/-- Structural non-explosion of the 4-valued CTD encoding: an unrepaired primary violation
    activates reparation (`O₂ = true`) without producing `Belnap.both` on any chain obligation
    and leaving every unrelated predicate at `Belnap.neither`. -/
theorem chisholm_non_explosion :
    ∀ (chain : ObligationChain) (st : ComplianceState) (unrelated : String),
      st.compliedPrimary = false →
      st.repairedBeforeAudit = false →
      unrelated ≠ chain.primary →
      unrelated ≠ chain.reparation →
      unrelated ≠ chain.sanction →
      (evalCTD chain st).reparationOwed = true ∧
      Belnap.isConflict (ctdToBelnap chain st chain.primary) = false ∧
      Belnap.isConflict (ctdToBelnap chain st chain.reparation) = false ∧
      Belnap.isConflict (ctdToBelnap chain st chain.sanction) = false ∧
      ctdToBelnap chain st unrelated = Belnap.neither := by
  intro chain st unrelated hViol hNotRep hNe1 hNe2 hNe3
  have hRep : (evalCTD chain st).reparationOwed = true :=
    violation_triggers_reparation_chain chain st hViol hNotRep
  have hOfBool : ∀ b : Bool, Belnap.isConflict (Belnap.ofBool b) = false := by
    intro b; cases b <;> rfl
  have hNoConflict : ∀ q : String, Belnap.isConflict (ctdToBelnap chain st q) = false := by
    intro q
    unfold ctdToBelnap
    split
    · exact hOfBool _
    · split
      · exact hOfBool _
      · split
        · exact hOfBool _
        · rfl
  have hUnrel : ctdToBelnap chain st unrelated = Belnap.neither := by
    unfold ctdToBelnap
    have hb1 : (unrelated == chain.primary) = false := beq_eq_false_iff_ne.mpr hNe1
    have hb2 : (unrelated == chain.reparation) = false := beq_eq_false_iff_ne.mpr hNe2
    have hb3 : (unrelated == chain.sanction) = false := beq_eq_false_iff_ne.mpr hNe3
    simp [hb1, hb2, hb3]
  exact ⟨hRep, hNoConflict chain.primary, hNoConflict chain.reparation,
    hNoConflict chain.sanction, hUnrel⟩

/-! ### Grounded Mexican Tax Case Study: CFF Art. 17-A, Art. 21, Art. 73 & Art. 81/82 -/

/-- Mexican federal tax CTD chain (`CFF Art. 6 ⊗ Art. 17-A/21 ⊗ Art. 81/82`)
    with `CFF Art. 73` (*cumplimiento espontáneo*) sanction exemption enabled. -/
def cffTaxChain : ObligationChain := {
  primary := "cff_art6_timely_payment"
  reparation := "cff_art17a_21_actualizacion_recargos"
  sanction := "cff_art81_82_multa"
  spontaneousExemption := true
}

/-- Late tax payment repaired spontaneously BEFORE SAT *requerimiento* (`CFF Art. 73`). -/
def cffStateSpontaneousLate : ComplianceState := {
  compliedPrimary := false
  repairedBeforeAudit := true
  spontaneousCompliance := true
}

/-- Late tax payment AFTER SAT *requerimiento* (non-spontaneous). -/
def cffStatePostRequerimiento : ComplianceState := {
  compliedPrimary := false
  repairedBeforeAudit := false
  spontaneousCompliance := false
}

/-- Timely tax payment complying with `CFF Art. 6`. -/
def cffStateTimely : ComplianceState := {
  compliedPrimary := true
  repairedBeforeAudit := true
  spontaneousCompliance := true
}

/-- Mexican fiscal CTD theorem (`CFF Art. 73`):
    1. Late payment repaired spontaneously BEFORE SAT *requerimiento* (*cumplimiento espontáneo*)
       discharges both the principal tax (`O₁ = false`, paid in full) and *actualización + recargos*
       (`O₂ = false`, already paid), and formally defeats *multas* (`O₃ = false`, `CFF Art. 81/82`
       defeated by `Art. 73`).
    2. Unrepaired late payment AFTER SAT *requerimiento* activates all three obligations
       (`O₁ = true`, `O₂ = true`, `O₃ = true`). -/
theorem cff_art73_spontaneous_defeats_multa :
    ((evalCTD cffTaxChain cffStateSpontaneousLate).primaryOwed = false ∧
     (evalCTD cffTaxChain cffStateSpontaneousLate).reparationOwed = false ∧
     (evalCTD cffTaxChain cffStateSpontaneousLate).sanctionOwed = false) ∧
    ((evalCTD cffTaxChain cffStatePostRequerimiento).primaryOwed = true ∧
     (evalCTD cffTaxChain cffStatePostRequerimiento).reparationOwed = true ∧
     (evalCTD cffTaxChain cffStatePostRequerimiento).sanctionOwed = true) := by
  decide

/-- Timely payment under `CFF Art. 6` avoids both *actualización/recargos* (`O₂`) and *multas* (`O₃`). -/
theorem cff_timely_payment_clears_chain :
    evalCTD cffTaxChain cffStateTimely =
      { primaryOwed := false, reparationOwed := false, sanctionOwed := false } := by
  decide

end LeanLex
