import LeanLex.Belnap
import LeanLex.Bitemporal
import LeanLex.Defeasible
import LeanLex.CTD

/-!
# Inductive Corpus & Multi-State Invariant Theorems

Non-trivial structural-induction theorems over arbitrary `List LegalNorm` and `List Cure`
inputs, paired with universal state-space invariants over all `ObligationChain × ComplianceState`
configurations:

1. **CTD State-Space Invariants (`evalCTD`)**:
   - Exhaustive elimination of unreachable obligation vectors (`(false, true, _)`,
     `(true, false, _)`, `(_, true, false)`), while preserving the realistic post-requerimiento
     paid-principal/unpaid-fine state `(false, false, true)`.
   - Mutual exclusion between completed reparation (`repairedBeforeAudit = true`) and
     outstanding reparation (`reparationOwed = true`).
   - Exact characterization of sanction activation (`ctd_sanction_iff_unexcused_violation`)
     and the spontaneous-exemption specialization (`ctd_sanction_requires_unrepaired_when_spontaneous`).
2. **Inductive `foldBelnap` Monoid & Uniform-Polarity Laws**:
   - Monoid homomorphism `foldBelnap (xs ++ ys) = Belnap.merge (foldBelnap xs) (foldBelnap ys)`.
   - Uniform-polarity consistency over arbitrary `norms : List LegalNorm`
     (`foldBelnap_uniform_polarity_nonempty`, `foldBelnap_never_both_when_uniform_polarity`).
3. **Inductive Defeasible Dominance & Arbitrary-Corpus Isolation**:
   - `constitutional_dominates_arbitrary_lower_corpus`: an active constitutional norm
     dominates ANY arbitrary list of strictly lower-rank norms (opposing, agreeing,
     inactive, or on unrelated predicates).
   - `corpus_isolation_arbitrary_list`: appending or prepending ANY list of norms on
     predicates `≠ q` preserves `evalPredicate` on `q`.
   - `corpus_uniform_polarity_never_conflicts`: any corpus whose active norms on `pred`
     share a single polarity can never yield `Belnap.both`.
4. **Bitemporal Publication-Order Invariants**:
   - `bitemporal_cure_never_violates_publication_order`: even with arbitrary nonempty
     retrospective cure lists, `knownAt < n.publishedAt` forces `isActiveAt = false`.
   - `corpus_unpromulgated_is_gap`: any arbitrary corpus of unpromulgated norms evaluates
     to `Belnap.neither` regardless of `cures`.
-/

namespace LeanLex

/-! ### 1. Universal CTD State-Space Invariants -/

/-- Reparation completion and outstanding reparation are mutually exclusive across all
    `ObligationChain × ComplianceState` configurations. -/
theorem ctd_repaired_and_reparation_mutually_exclusive :
    ∀ (chain : ObligationChain) (st : ComplianceState),
      ¬ (st.repairedBeforeAudit = true ∧ (evalCTD chain st).reparationOwed = true) := by
  intro chain st ⟨hRep, hOwed⟩
  have hFalse : (evalCTD chain st).reparationOwed = false :=
    reparation_paid_discharges_reparation chain st hRep
  rw [hFalse] at hOwed
  cases hOwed

/-- Universal state-space impossibility invariant for `evalCTD`:
    1. No state has `primaryOwed = false` while `reparationOwed = true` (paying in full
       discharges both principal and reparation together).
    2. No state has `primaryOwed = true` while `reparationOwed = false` (an unpaid
       primary violation always keeps reparation active).
    3. No state has `reparationOwed = true` while `sanctionOwed = false` (an unpaid
       reparation can never defeat the tertiary sanction).
    Note: `(false, false, true)` IS reachable when late payment is made non-spontaneously
    (principal and actualización/recargos are discharged, while the administrative fine remains owed). -/
theorem ctd_unreachable_states_impossible :
    ∀ (chain : ObligationChain) (st : ComplianceState),
      ¬ ((evalCTD chain st).primaryOwed = false ∧ (evalCTD chain st).reparationOwed = true) ∧
      ¬ ((evalCTD chain st).primaryOwed = true ∧ (evalCTD chain st).reparationOwed = false) ∧
      ¬ ((evalCTD chain st).reparationOwed = true ∧ (evalCTD chain st).sanctionOwed = false) := by
  intro chain st
  unfold evalCTD
  cases hComp : st.compliedPrimary <;>
    cases hRep : st.repairedBeforeAudit <;>
    cases hSpont : st.spontaneousCompliance <;>
    cases hEx : chain.spontaneousExemption <;>
    simp

/-- Whenever reparation is owed (`reparationOwed = true`), the primary duty was violated,
    reparation has not been paid before audit, and both `primaryOwed` and `sanctionOwed`
    are active. -/
theorem ctd_reparation_implies_unrepaired_violation :
    ∀ (chain : ObligationChain) (st : ComplianceState),
      (evalCTD chain st).reparationOwed = true →
      st.compliedPrimary = false ∧
      st.repairedBeforeAudit = false ∧
      (evalCTD chain st).primaryOwed = true ∧
      (evalCTD chain st).sanctionOwed = true := by
  intro chain st hRepOwed
  unfold evalCTD at hRepOwed ⊢
  cases hComp : st.compliedPrimary <;>
    cases hRep : st.repairedBeforeAudit <;>
    simp_all

/-- Under an active statutory spontaneous-compliance exemption (`spontaneousExemption = true`,
    `spontaneousCompliance = true`), sanction activation strictly requires an unrepaired
    primary violation (`compliedPrimary = false ∧ repairedBeforeAudit = false`). -/
theorem ctd_sanction_requires_unrepaired_when_spontaneous :
    ∀ (chain : ObligationChain) (st : ComplianceState),
      chain.spontaneousExemption = true →
      st.spontaneousCompliance = true →
      (evalCTD chain st).sanctionOwed = true →
      st.compliedPrimary = false ∧ st.repairedBeforeAudit = false := by
  intro chain st hEx hSpont hSanc
  unfold evalCTD at hSanc
  cases hComp : st.compliedPrimary <;>
    cases hRep : st.repairedBeforeAudit <;>
    simp_all

/-- Exact universal characterization of sanction activation across all states:
    `sanctionOwed = true` iff the primary obligation was violated and the three-part
    statutory spontaneous-compliance exemption did not fire. -/
theorem ctd_sanction_iff_unexcused_violation :
    ∀ (chain : ObligationChain) (st : ComplianceState),
      (evalCTD chain st).sanctionOwed = true ↔
        (st.compliedPrimary = false ∧
          ¬ (chain.spontaneousExemption = true ∧
             st.repairedBeforeAudit = true ∧
             st.spontaneousCompliance = true)) := by
  intro chain st
  unfold evalCTD
  cases hComp : st.compliedPrimary <;>
    cases hRep : st.repairedBeforeAudit <;>
    cases hSpont : st.spontaneousCompliance <;>
    cases hEx : chain.spontaneousExemption <;>
    simp

/-! ### 2. Inductive `foldBelnap` Monoid & Uniform-Polarity Theorems -/

private theorem foldl_merge_shift :
    ∀ (xs : List LegalNorm) (acc : Belnap),
      xs.foldl (fun a n => Belnap.merge a (Belnap.ofBool n.polarity)) acc =
        Belnap.merge acc (foldBelnap xs) := by
  intro xs
  induction xs with
  | nil =>
    intro acc
    simp [foldBelnap, Belnap.merge_neither_right]
  | cons hd tl ih =>
    intro acc
    simp only [List.foldl_cons, foldBelnap]
    rw [ih (Belnap.merge acc (Belnap.ofBool hd.polarity))]
    rw [ih (Belnap.merge Belnap.neither (Belnap.ofBool hd.polarity))]
    rw [Belnap.merge_neither_left, Belnap.merge_assoc]

/-- Monoid homomorphism for `foldBelnap`: folding the concatenation of any two norm lists
    equals the Belnap information-merge of folding each list independently. -/
theorem foldBelnap_append :
    ∀ (xs ys : List LegalNorm),
      foldBelnap (xs ++ ys) = Belnap.merge (foldBelnap xs) (foldBelnap ys) := by
  intro xs ys
  unfold foldBelnap
  rw [List.foldl_append]
  exact foldl_merge_shift ys _

private theorem foldl_merge_ofBool_eq :
    ∀ (norms : List LegalNorm) (p : Bool),
      (∀ n ∈ norms, n.polarity = p) →
      norms.foldl (fun a n => Belnap.merge a (Belnap.ofBool n.polarity)) (Belnap.ofBool p) =
        Belnap.ofBool p := by
  intro norms p
  induction norms with
  | nil =>
    intro _
    rfl
  | cons hd tl ih =>
    intro hAll
    have hHd : hd.polarity = p := hAll hd (List.mem_cons_self ..)
    have hTl : ∀ n ∈ tl, n.polarity = p := fun n hn => hAll n (List.mem_cons_of_mem hd hn)
    simp only [List.foldl_cons, hHd, Belnap.merge_idem]
    exact ih hTl

/-- Genuine structural induction over arbitrary nonempty `norms : List LegalNorm`:
    if every norm in a nonempty list has polarity `p`, `foldBelnap norms = Belnap.ofBool p`. -/
theorem foldBelnap_uniform_polarity_nonempty :
    ∀ (norms : List LegalNorm) (p : Bool),
      norms ≠ [] →
      (∀ n ∈ norms, n.polarity = p) →
      foldBelnap norms = Belnap.ofBool p := by
  intro norms p hNe hAll
  cases norms with
  | nil => exact absurd rfl hNe
  | cons hd tl =>
    have hHd : hd.polarity = p := hAll hd (List.mem_cons_self ..)
    have hTl : ∀ n ∈ tl, n.polarity = p := fun n hn => hAll n (List.mem_cons_of_mem hd hn)
    unfold foldBelnap
    simp only [List.foldl_cons, hHd, Belnap.merge_neither_left]
    exact foldl_merge_ofBool_eq tl p hTl

/-- Genuine structural induction over arbitrary `norms : List LegalNorm`:
    uniform polarity across any list of norms can never produce `Belnap.both`. -/
theorem foldBelnap_never_both_when_uniform_polarity :
    ∀ (norms : List LegalNorm) (p : Bool),
      (∀ n ∈ norms, n.polarity = p) →
      foldBelnap norms ≠ Belnap.both := by
  intro norms p hAll
  cases norms with
  | nil =>
    unfold foldBelnap
    decide
  | cons hd tl =>
    have hEq : foldBelnap (hd :: tl) = Belnap.ofBool p :=
      foldBelnap_uniform_polarity_nonempty (hd :: tl) p (List.cons_ne_nil hd tl) hAll
    rw [hEq]
    cases p <;> decide

/-! ### 3. Inductive Defeasible Dominance & Arbitrary-Corpus Isolation -/

private theorem lower_never_defeats_constitutional :
    ∀ (nConst m : LegalNorm),
      nConst.rank = .constitutional →
      strictRank .constitutional m.rank = true →
      defeats m nConst = false := by
  intro nConst m hConst hStrict
  unfold defeats
  rw [hConst]
  have hRev : strictRank m.rank .constitutional = false :=
    strict_rank_asymmetric .constitutional m.rank hStrict
  have hNeq : (m.rank == .constitutional) = false := by
    cases r : m.rank <;> simp_all [strictRank, rankLevel] <;> decide
  simp [hRev, hNeq]

private theorem list_any_false_of_forall :
    ∀ (xs : List LegalNorm) (f : LegalNorm → Bool),
      (∀ x ∈ xs, f x = false) →
      xs.any f = false := by
  intro xs f
  induction xs with
  | nil =>
    intro _
    rfl
  | cons hd tl ih =>
    intro hAll
    have hHd : f hd = false := hAll hd (List.mem_cons_self ..)
    have hTl : ∀ x ∈ tl, f x = false := fun x hx => hAll x (List.mem_cons_of_mem hd hx)
    simp [hHd, ih hTl]

/-- Genuine structural induction over arbitrary `lower : List LegalNorm`:
    an active constitutional norm `nConst` on `pred` dominates ANY arbitrary list `lower`
    of strictly lower-rank norms (whether opposing, agreeing, inactive, or on unrelated
    predicates), evaluating `evalPredicate (nConst :: lower)` to `Belnap.ofBool nConst.polarity`. -/
theorem constitutional_dominates_arbitrary_lower_corpus :
    ∀ (nConst : LegalNorm) (lower : List LegalNorm) (cures : List Cure)
      (knownAt validAt : Date) (pred : String),
      nConst.rank = .constitutional →
      nConst.predicate = pred →
      isActiveAt nConst knownAt validAt cures = true →
      (∀ m ∈ lower, strictRank .constitutional m.rank = true) →
      evalPredicate (nConst :: lower) cures knownAt validAt pred =
        Belnap.ofBool nConst.polarity := by
  intro nConst lower cures knownAt validAt pred hRank hPred hAct hLower
  unfold evalPredicate
  have hActiveCons :
      activeNormsFor (nConst :: lower) cures knownAt validAt pred =
        nConst :: activeNormsFor lower cures knownAt validAt pred := by
    unfold activeNormsFor
    simp [hPred, hAct]
  rw [hActiveCons]
  let actLower := activeNormsFor lower cures knownAt validAt pred
  change foldBelnap (undefeatedNorms (nConst :: actLower)) = Belnap.ofBool nConst.polarity
  have hActLowerMem : ∀ m ∈ actLower,
      m ∈ lower ∧ m.predicate = pred ∧ isActiveAt m knownAt validAt cures = true := by
    intro m hm
    have hF := List.mem_filter.mp hm
    refine ⟨hF.1, ?_, ?_⟩
    · simp only [Bool.and_eq_true, beq_iff_eq] at hF
      exact hF.2.1
    · simp only [Bool.and_eq_true] at hF
      exact hF.2.2
  have hNoDefConst : (nConst :: actLower).any (fun m => defeats m nConst) = false := by
    apply list_any_false_of_forall
    intro m hm
    rcases List.mem_cons.mp hm with rfl | hmLower
    · exact defeats_irreflexive m
    · exact lower_never_defeats_constitutional nConst m hRank
        (hLower m (hActLowerMem m hmLower).1)
  have hUndefCons :
      undefeatedNorms (nConst :: actLower) =
        nConst :: actLower.filter (fun n => !((nConst :: actLower).any (fun m => defeats m n))) := by
    unfold undefeatedNorms
    simp only [List.filter_cons, hNoDefConst, Bool.not_false, ite_true]
  rw [hUndefCons]
  apply foldBelnap_uniform_polarity_nonempty _ nConst.polarity (List.cons_ne_nil nConst _)
  intro k hk
  rcases List.mem_cons.mp hk with rfl | hkFilt
  · rfl
  · have hkMem := List.mem_filter.mp hkFilt
    have hkInfo := hActLowerMem k hkMem.1
    by_cases hPol : k.polarity = nConst.polarity
    · exact hPol
    · exfalso
      have hDefConstK : defeats nConst k = true := by
        unfold defeats opposes
        have hP : (nConst.predicate == k.predicate) = true := by
          rw [hPred, hkInfo.2.1]; simp
        have hBne : (nConst.polarity != k.polarity) = true := by
          cases pn : nConst.polarity <;> cases pk : k.polarity <;> simp_all
        have hSR : strictRank nConst.rank k.rank = true := by
          rw [hRank]
          exact hLower k hkInfo.1
        simp [hP, hBne, hSR]
      have hNotAny : (nConst :: actLower).any (fun m => defeats m k) = false := by
        have hBang := hkMem.2
        cases hA : (nConst :: actLower).any (fun m => defeats m k)
        · rfl
        · rw [hA] at hBang; cases hBang
      simp [hDefConstK] at hNotAny

private theorem activeNormsFor_eq_nil_of_pred_ne :
    ∀ (extra : List LegalNorm) (cures : List Cure) (knownAt validAt : Date) (q : String),
      (∀ n ∈ extra, n.predicate ≠ q) →
      activeNormsFor extra cures knownAt validAt q = [] := by
  intro extra cures knownAt validAt q
  induction extra with
  | nil =>
    intro _
    rfl
  | cons hd tl ih =>
    intro hAll
    have hHdNe : hd.predicate ≠ q := hAll hd (List.mem_cons_self ..)
    have hBeq : (hd.predicate == q) = false := beq_eq_false_iff_ne.mpr hHdNe
    have hTl : ∀ n ∈ tl, n.predicate ≠ q := fun n hn => hAll n (List.mem_cons_of_mem hd hn)
    unfold activeNormsFor
    simp only [List.filter_cons, hBeq, Bool.false_and]
    exact ih hTl

private theorem activeNormsFor_append :
    ∀ (xs ys : List LegalNorm) (cures : List Cure) (knownAt validAt : Date) (q : String),
      activeNormsFor (xs ++ ys) cures knownAt validAt q =
        activeNormsFor xs cures knownAt validAt q ++ activeNormsFor ys cures knownAt validAt q := by
  intro xs ys cures knownAt validAt q
  unfold activeNormsFor
  exact List.filter_append xs ys

/-- Genuine structural induction over arbitrary `corpus extra : List LegalNorm`:
    appending or prepending ANY list of norms on predicates distinct from `q`
    never alters `evalPredicate` on `q`. -/
theorem corpus_isolation_arbitrary_list :
    ∀ (corpus extra : List LegalNorm) (cures : List Cure) (knownAt validAt : Date) (q : String),
      (∀ n ∈ extra, n.predicate ≠ q) →
      evalPredicate (corpus ++ extra) cures knownAt validAt q =
        evalPredicate corpus cures knownAt validAt q ∧
      evalPredicate (extra ++ corpus) cures knownAt validAt q =
        evalPredicate corpus cures knownAt validAt q := by
  intro corpus extra cures knownAt validAt q hNe
  have hExtraNil : activeNormsFor extra cures knownAt validAt q = [] :=
    activeNormsFor_eq_nil_of_pred_ne extra cures knownAt validAt q hNe
  constructor
  · unfold evalPredicate
    rw [activeNormsFor_append, hExtraNil, List.append_nil]
  · unfold evalPredicate
    rw [activeNormsFor_append, hExtraNil, List.nil_append]

/-- Any arbitrary corpus whose active norms on `pred` share a uniform polarity `p`
    can never evaluate to `Belnap.both`. -/
theorem corpus_uniform_polarity_never_conflicts :
    ∀ (corpus : List LegalNorm) (cures : List Cure) (knownAt validAt : Date)
      (pred : String) (p : Bool),
      (∀ n ∈ corpus, n.predicate = pred → isActiveAt n knownAt validAt cures = true → n.polarity = p) →
      evalPredicate corpus cures knownAt validAt pred ≠ Belnap.both := by
  intro corpus cures knownAt validAt pred p hUnif
  unfold evalPredicate
  apply foldBelnap_never_both_when_uniform_polarity _ p
  intro n hn
  have hAct : n ∈ activeNormsFor corpus cures knownAt validAt pred :=
    (List.mem_filter.mp hn).1
  have hF := List.mem_filter.mp hAct
  simp only [Bool.and_eq_true, beq_iff_eq] at hF
  exact hUnif n hF.1 hF.2.1 hF.2.2

/-! ### 4. Bitemporal Publication-Order & Unpromulgated Corpus Invariants -/

/-- Even in the presence of arbitrary nonempty retrospective cure lists `cures`,
    a norm cannot become active before its own publication date (`knownAt < n.publishedAt`). -/
theorem bitemporal_cure_never_violates_publication_order :
    ∀ (n : LegalNorm) (cures : List Cure) (knownAt validAt : Date),
      knownAt < n.publishedAt →
      isActiveAt n knownAt validAt cures = false := by
  intro n cures knownAt validAt hLt
  exact no_future_leakage n knownAt validAt cures hLt

private theorem activeNormsFor_eq_nil_of_unpromulgated :
    ∀ (corpus : List LegalNorm) (cures : List Cure) (knownAt validAt : Date) (pred : String),
      (∀ n ∈ corpus, knownAt < n.publishedAt) →
      activeNormsFor corpus cures knownAt validAt pred = [] := by
  intro corpus cures knownAt validAt pred
  induction corpus with
  | nil =>
    intro _
    rfl
  | cons hd tl ih =>
    intro hAll
    have hHd : isActiveAt hd knownAt validAt cures = false :=
      bitemporal_cure_never_violates_publication_order hd cures knownAt validAt
        (hAll hd (List.mem_cons_self ..))
    have hTl : ∀ n ∈ tl, knownAt < n.publishedAt :=
      fun n hn => hAll n (List.mem_cons_of_mem hd hn)
    unfold activeNormsFor
    simp only [List.filter_cons, hHd, Bool.and_false]
    exact ih hTl

/-- Genuine structural induction over arbitrary `corpus : List LegalNorm` and `cures : List Cure`:
    if every norm in `corpus` is unpromulgated at `knownAt` (`knownAt < n.publishedAt`),
    then `evalPredicate` evaluates to `Belnap.neither` regardless of retrospective cures. -/
theorem corpus_unpromulgated_is_gap :
    ∀ (corpus : List LegalNorm) (cures : List Cure) (knownAt validAt : Date) (pred : String),
      (∀ n ∈ corpus, knownAt < n.publishedAt) →
      evalPredicate corpus cures knownAt validAt pred = Belnap.neither := by
  intro corpus cures knownAt validAt pred hUnprom
  apply no_active_norms_is_gap
  exact activeNormsFor_eq_nil_of_unpromulgated corpus cures knownAt validAt pred hUnprom

end LeanLex
