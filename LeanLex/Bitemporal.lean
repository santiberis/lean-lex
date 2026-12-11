/-!
# Two-Clock Bitemporal Legal Validity & Retrospective Cures

Real legal systems operate on two distinct clocks:
1. **Knowledge / promulgation time (`knownAt`)**: what has been officially published
   (e.g., in Mexico's *Diario Oficial de la Federación* — DOF) or adjudicated by a court
   as of date `knownAt`.
2. **Valid / legal-effect time (`validAt`)**: the historical or prospective date of the
   act, transaction, or tax period being evaluated.

This module formalizes:
- Prevention of future leakage (`knownAt < publishedAt`),
- Constitutional/judicial invalidation modes (`exNunc` vs. `exTunc`),
- Retrospective statutory/transitional cures (`Cure`) that flip historical status once published.
-/

namespace LeanLex

/-- Calendar date encoded as `YYYYMMDD` (strictly ordered natural number). -/
abbrev Date := Nat

/-- Legal hierarchy rank for defeasible conflict resolution (*lex superior*). -/
inductive NormRank where
  | administrativeRule
  | regulation
  | federalStatute
  | treaty
  | constitutional
  deriving DecidableEq, Repr, BEq

/-- Temporal effect of judicial or legislative annulment. -/
inductive AnnulmentMode where
  | exNunc
  | exTunc
  deriving DecidableEq, Repr, BEq

/-- A retrospective statutory or transitional cure published at `curedAt`
    that validates/activates `targetNormId` retroactively from `retroactiveFrom`. -/
structure Cure where
  curedAt : Date
  retroactiveFrom : Date
  targetNormId : String
  deriving DecidableEq, Repr, BEq

/-- A bitemporal legal norm asserting `predicate := polarity`. -/
structure LegalNorm where
  id : String
  citation : String
  rank : NormRank
  publishedAt : Date
  effectiveFrom : Date
  effectiveUntil : Option Date := none
  annulledAt : Option Date := none
  annulmentMode : AnnulmentMode := .exNunc
  specificity : Nat := 0
  predicate : String
  polarity : Bool
  deriving DecidableEq, Repr, BEq

/-- Returns `true` iff a retrospective cure for `normId` is already published by `knownAt`
    and covers `validAt`. -/
def hasActiveCure (normId : String) (knownAt validAt : Date) (cures : List Cure) : Bool :=
  cures.any (fun c =>
    c.targetNormId == normId &&
    decide (c.curedAt ≤ knownAt) &&
    decide (c.retroactiveFrom ≤ validAt))

/-- Returns `true` iff `n` has been annulled as of `(knownAt, validAt)`.
    - An annulment is invisible before `tAnnul` on the knowledge clock (`knownAt < tAnnul`).
    - Once `tAnnul ≤ knownAt`:
      - `exTunc` erases the norm for all `validAt` (including past `validAt < tAnnul`).
      - `exNunc` invalidates the norm only for `validAt ≥ tAnnul`, preserving past `validAt < tAnnul`. -/
def isAnnulledAt (n : LegalNorm) (knownAt validAt : Date) : Bool :=
  match n.annulledAt with
  | none => false
  | some tAnnul =>
    if decide (tAnnul ≤ knownAt) then
      match n.annulmentMode with
      | .exTunc => true
      | .exNunc => decide (tAnnul ≤ validAt)
    else
      false

/-- Returns `true` iff `validAt` does not exceed `n.effectiveUntil` (if any). -/
def withinEffectiveUntil (n : LegalNorm) (validAt : Date) : Bool :=
  match n.effectiveUntil with
  | none => true
  | some tEnd => decide (validAt ≤ tEnd)

/-- Returns `true` iff `validAt` falls within `n`'s ordinary `[effectiveFrom, effectiveUntil]` window. -/
def inNormalWindow (n : LegalNorm) (validAt : Date) : Bool :=
  decide (n.effectiveFrom ≤ validAt) && withinEffectiveUntil n validAt

/-- Two-clock bitemporal validity predicate for a legal norm.
    Retrospective cures activate `n` prior to `effectiveFrom`, while still respecting
    `n.effectiveUntil` (a cured norm does not remain active past its expiration date). -/
def isActiveAt (n : LegalNorm) (knownAt validAt : Date) (cures : List Cure) : Bool :=
  if decide (n.publishedAt ≤ knownAt) then
    if isAnnulledAt n knownAt validAt then
      false
    else
      withinEffectiveUntil n validAt &&
        (decide (n.effectiveFrom ≤ validAt) || hasActiveCure n.id knownAt validAt cures)
  else
    false

/-! ### Formal Bitemporal Theorems -/

/-- No future leakage: an unpromulgated norm (`knownAt < n.publishedAt`) can never be active
    at knowledge time `knownAt`, regardless of `validAt` or `cures`. -/
theorem no_future_leakage :
    ∀ (n : LegalNorm) (knownAt validAt : Date) (cures : List Cure),
      knownAt < n.publishedAt →
      isActiveAt n knownAt validAt cures = false := by
  intro n knownAt validAt cures hlt
  unfold isActiveAt
  have hnotle : ¬ (n.publishedAt ≤ knownAt) := Nat.not_le_of_gt hlt
  simp [hnotle]

/-- `exTunc` annulment erases the past: once an `exTunc` annulment is known (`tAnnul ≤ knownAt`),
    the norm is inactive for every `validAt`, including historical dates `validAt < tAnnul`. -/
theorem ex_tunc_erases_past :
    ∀ (n : LegalNorm) (knownAt validAt tAnnul : Date) (cures : List Cure),
      n.annulledAt = some tAnnul →
      n.annulmentMode = .exTunc →
      tAnnul ≤ knownAt →
      isActiveAt n knownAt validAt cures = false := by
  intro n knownAt validAt tAnnul cures hAnn hMode hKnown
  unfold isActiveAt isAnnulledAt
  rw [hAnn, hMode]
  by_cases hPub : n.publishedAt ≤ knownAt <;> simp [hPub, hKnown]

/-- `exNunc` annulment preserves the past (`validAt < tAnnul`) while blocking prospective
    application (`tAnnul ≤ validAt`) once the annulment is known (`tAnnul ≤ knownAt`). -/
theorem ex_nunc_preserves_past :
    ∀ (n : LegalNorm) (knownAt validAt tAnnul : Date) (cures : List Cure),
      n.publishedAt ≤ knownAt →
      n.effectiveFrom ≤ validAt →
      n.effectiveUntil = none →
      n.annulledAt = some tAnnul →
      n.annulmentMode = .exNunc →
      tAnnul ≤ knownAt →
      (validAt < tAnnul → isActiveAt n knownAt validAt cures = true) ∧
      (tAnnul ≤ validAt → isActiveAt n knownAt validAt cures = false) := by
  intro n knownAt validAt tAnnul cures hPub hEff hUntil hAnn hMode hKnown
  constructor
  · intro hPast
    have hnot : ¬ (tAnnul ≤ validAt) := Nat.not_le_of_gt hPast
    unfold isActiveAt isAnnulledAt withinEffectiveUntil
    rw [hAnn, hMode, hUntil]
    simp [hPub, hKnown, hnot, hEff]
  · intro hFut
    unfold isActiveAt isAnnulledAt
    rw [hAnn, hMode]
    simp [hPub, hKnown, hFut]

/-- A retrospective cure respects `n.effectiveUntil`: once `validAt > tEnd`,
    the norm is inactive regardless of any published retrospective cures. -/
theorem cure_respects_effective_until :
    ∀ (n : LegalNorm) (knownAt validAt tEnd : Date) (cures : List Cure),
      n.effectiveUntil = some tEnd →
      tEnd < validAt →
      isActiveAt n knownAt validAt cures = false := by
  intro n knownAt validAt tEnd cures hUntil hPast
  unfold isActiveAt withinEffectiveUntil
  rw [hUntil]
  have hNotLe : ¬ (validAt ≤ tEnd) := Nat.not_le_of_gt hPast
  by_cases hPub : n.publishedAt ≤ knownAt
  · by_cases hAnn : isAnnulledAt n knownAt validAt = true <;> simp [hPub, hAnn, hNotLe]
  · simp [hPub]

/-- General retrospective cure law: for a fixed historical `validAt` prior to `n.effectiveFrom`
    and within `n.effectiveUntil`, a retrospective cure published between `t1` and `t2`
    flips `isActiveAt` from `false` to `true`. -/
theorem retrospective_cure_flips_history_general :
    ∀ (n : LegalNorm) (c : Cure) (t1 t2 validAt : Date),
      n.publishedAt ≤ t1 →
      t1 < c.curedAt →
      c.curedAt ≤ t2 →
      c.targetNormId = n.id →
      c.retroactiveFrom ≤ validAt →
      validAt < n.effectiveFrom →
      withinEffectiveUntil n validAt = true →
      n.annulledAt = none →
      isActiveAt n t1 validAt [c] = false ∧
      isActiveAt n t2 validAt [c] = true := by
  intro n c t1 t2 validAt hPub1 hBeforeCure hAfterCure hTarget hRetro hBeforeEff hWithin hNoAnn
  have hPub2 : n.publishedAt ≤ t2 := Nat.le_trans hPub1 (Nat.le_trans (Nat.le_of_lt hBeforeCure) hAfterCure)
  have hNotEff : ¬ (n.effectiveFrom ≤ validAt) := Nat.not_le_of_gt hBeforeEff
  have hNotCured1 : ¬ (c.curedAt ≤ t1) := Nat.not_le_of_gt hBeforeCure
  constructor
  · unfold isActiveAt isAnnulledAt hasActiveCure
    rw [hNoAnn]
    simp [hPub1, hWithin, hNotEff, hNotCured1]
  · unfold isActiveAt isAnnulledAt hasActiveCure
    rw [hNoAnn]
    simp [hPub2, hWithin, hAfterCure, hRetro, hTarget]

/-- Existential witness: there exists a norm, a retrospective cure, and a fixed `validAt`
    whose legal status at `knownAt = t1` differs from `knownAt = t2 > t1` solely due to
    the retrospective cure published between `t1` and `t2`. -/
theorem retrospective_cure_flips_history :
    ∃ (n : LegalNorm) (c : Cure) (t1 t2 validAt : Date),
      t1 < t2 ∧
      isActiveAt n t1 validAt [c] = false ∧
      isActiveAt n t2 validAt [c] = true := by
  let n : LegalNorm := {
    id := "norm_retro_witness"
    citation := "DOF Transitional Rule"
    rank := .federalStatute
    publishedAt := 20240101
    effectiveFrom := 20250101
    effectiveUntil := none
    annulledAt := none
    annulmentMode := .exNunc
    specificity := 0
    predicate := "transitional_valid"
    polarity := true
  }
  let c : Cure := {
    curedAt := 20240915
    retroactiveFrom := 20240101
    targetNormId := "norm_retro_witness"
  }
  refine ⟨n, c, 20240901, 20240920, 20240601, by decide, ?_, ?_⟩
  · decide
  · decide

end LeanLex
