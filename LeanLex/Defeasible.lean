import LeanLex.Belnap
import LeanLex.Bitemporal

/-!
# Defeasible Norm Hierarchy & Belnap Corpus Evaluator

Implements the classical civilian hierarchy of conflict-resolution canons:
1. **Lex Superior**: `constitutional > treaty > federalStatute > regulation > administrativeRule`
2. **Lex Specialis**: higher `specificity` defeats lower `specificity` at equal rank
3. **Lex Posterior**: later `publishedAt` defeats earlier `publishedAt` at equal rank and specificity

When two active opposing norms cannot be ordered by these three canons, neither defeats
the other and `evalPredicate` yields `Belnap.both` (explicit paraconsistent antinomy)
without corrupting any unrelated predicate in the corpus.
-/

namespace LeanLex

/-- Numeric precedence level for `NormRank` (*lex superior*). -/
def rankLevel : NormRank → Nat
  | .administrativeRule => 1
  | .regulation         => 2
  | .federalStatute     => 3
  | .treaty             => 4
  | .constitutional     => 5

/-- Strict hierarchy comparison: `r1` strictly outranks `r2`. -/
def strictRank (r1 r2 : NormRank) : Bool :=
  decide (rankLevel r2 < rankLevel r1)

/-- Two norms oppose each other iff they govern the same predicate with opposite polarity. -/
def opposes (n1 n2 : LegalNorm) : Bool :=
  (n1.predicate == n2.predicate) && (n1.polarity != n2.polarity)

/-- Defeasible defeat relation: `n1` defeats `n2` iff they oppose each other and `n1` strictly
    prevails under lexicographic `(lex superior, lex specialis, lex posterior)`. -/
def defeats (n1 n2 : LegalNorm) : Bool :=
  opposes n1 n2 &&
  (strictRank n1.rank n2.rank ||
    (n1.rank == n2.rank &&
      (decide (n2.specificity < n1.specificity) ||
        (n1.specificity == n2.specificity && decide (n2.publishedAt < n1.publishedAt)))))

/-- Filters `corpus` to norms governing `pred` that are bitemporally active at `(knownAt, validAt)`. -/
def activeNormsFor (corpus : List LegalNorm) (cures : List Cure)
    (knownAt validAt : Date) (pred : String) : List LegalNorm :=
  corpus.filter (fun n => n.predicate == pred && isActiveAt n knownAt validAt cures)

/-- Removes any active norm defeated by another active norm in the same list. -/
def undefeatedNorms (active : List LegalNorm) : List LegalNorm :=
  active.filter (fun n => !(active.any (fun m => defeats m n)))

/-- Folds a list of norms into a single Belnap truth value via information merge. -/
def foldBelnap (norms : List LegalNorm) : Belnap :=
  norms.foldl (fun acc n => Belnap.merge acc (Belnap.ofBool n.polarity)) Belnap.neither

/-- Raw Belnap corpus evaluator WITHOUT defeasible conflict resolution.
    Exposes underlying statutory/administrative conflicts as `Belnap.both`. -/
def evalPredicateRaw (corpus : List LegalNorm) (cures : List Cure)
    (knownAt validAt : Date) (pred : String) : Belnap :=
  foldBelnap (activeNormsFor corpus cures knownAt validAt pred)

/-- Defeasible Belnap corpus evaluator:
    1. Filters bitemporally active norms for `pred` at `(knownAt, validAt)` with `cures`.
    2. Eliminates norms defeated under `lex superior > lex specialis > lex posterior`.
    3. Merges remaining polarities in Belnap's bilattice (`neither` = gap, `trueVal` / `falseVal` = consistent, `both` = unresolved antinomy). -/
def evalPredicate (corpus : List LegalNorm) (cures : List Cure)
    (knownAt validAt : Date) (pred : String) : Belnap :=
  foldBelnap (undefeatedNorms (activeNormsFor corpus cures knownAt validAt pred))

/-! ### Formal Defeasibility & Paraconsistency Theorems -/

/-- No norm can defeat itself. -/
theorem defeats_irreflexive : ∀ n : LegalNorm, defeats n n = false := by
  intro n
  unfold defeats opposes
  cases h : n.polarity <;> simp

/-- Strict rank ordering is irreflexive. -/
theorem strict_rank_irreflexive : ∀ r : NormRank, strictRank r r = false := by
  intro r
  cases r <;> rfl

/-- Strict rank ordering is asymmetric. -/
theorem strict_rank_asymmetric :
    ∀ r1 r2 : NormRank, strictRank r1 r2 = true → strictRank r2 r1 = false := by
  intro r1 r2 h
  cases r1 <;> cases r2 <;> simp_all [strictRank, rankLevel]

/-- Strict rank ordering is transitive. -/
theorem strict_rank_transitive :
    ∀ r1 r2 r3 : NormRank,
      strictRank r1 r2 = true → strictRank r2 r3 = true → strictRank r1 r3 = true := by
  intro r1 r2 r3 h12 h23
  cases r1 <;> cases r2 <;> cases r3 <;> simp_all [strictRank, rankLevel]

/-- The full `defeats` relation is asymmetric. -/
theorem defeats_asymmetric :
    ∀ n1 n2 : LegalNorm, defeats n1 n2 = true → defeats n2 n1 = false := by
  intro n1 n2 h
  unfold defeats at h ⊢
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  rcases h with ⟨_, hOrd⟩
  rcases hOrd with hRank | ⟨hRankEq, hSpecOrPub⟩
  · have hRev : strictRank n2.rank n1.rank = false := strict_rank_asymmetric n1.rank n2.rank hRank
    have hNeq : (n2.rank == n1.rank) = false := by
      cases r1 : n1.rank <;> cases r2 : n2.rank <;> simp_all [strictRank, rankLevel] <;> decide
    simp [hRev, hNeq]
  · have hRankEq' : n1.rank = n2.rank := by
      cases r1 : n1.rank <;> cases r2 : n2.rank <;> simp_all
      all_goals exact absurd hRankEq (by decide)
    have hNoRank : strictRank n2.rank n1.rank = false := by
      rw [hRankEq']
      exact strict_rank_irreflexive n2.rank
    rcases hSpecOrPub with hSpec | ⟨hSpecEq, hPub⟩
    · have hNotSpec : ¬ (n1.specificity < n2.specificity) := Nat.not_lt_of_gt hSpec
      have hSpecNeq : (n2.specificity == n1.specificity) = false :=
        beq_eq_false_iff_ne.mpr (Nat.ne_of_lt hSpec)
      simp [hNoRank, hNotSpec, hSpecNeq]
    · have hNotSpec : ¬ (n1.specificity < n2.specificity) := by omega
      have hNotPub : ¬ (n1.publishedAt < n2.publishedAt) := Nat.not_lt_of_gt hPub
      simp [hNoRank, hNotSpec, hNotPub]

/-- An empty corpus evaluates to a normative gap (`Belnap.neither`). -/
theorem empty_corpus_is_gap :
    ∀ (cures : List Cure) (knownAt validAt : Date) (pred : String),
      evalPredicate [] cures knownAt validAt pred = Belnap.neither := by
  intro cures knownAt validAt pred
  rfl

/-- Any corpus with no active norms for `pred` evaluates to `Belnap.neither`. -/
theorem no_active_norms_is_gap :
    ∀ (corpus : List LegalNorm) (cures : List Cure) (knownAt validAt : Date) (pred : String),
      activeNormsFor corpus cures knownAt validAt pred = [] →
      evalPredicate corpus cures knownAt validAt pred = Belnap.neither := by
  intro corpus cures knownAt validAt pred hEmpty
  unfold evalPredicate
  rw [hEmpty]
  rfl

/-- *Lex superior* resolves conflict: when an active higher-rank norm opposes an active
    lower-rank norm on the same predicate, the higher-rank norm defeats the lower-rank norm
    and `evalPredicate` yields the higher-rank norm's consistent Belnap value. -/
theorem lex_superior_resolves_conflict :
    ∀ (nHigh nLow : LegalNorm) (cures : List Cure) (knownAt validAt : Date) (pred : String),
      nHigh.predicate = pred →
      nLow.predicate = pred →
      nHigh.polarity ≠ nLow.polarity →
      strictRank nHigh.rank nLow.rank = true →
      isActiveAt nHigh knownAt validAt cures = true →
      isActiveAt nLow knownAt validAt cures = true →
      evalPredicate [nHigh, nLow] cures knownAt validAt pred = Belnap.ofBool nHigh.polarity := by
  intro nHigh nLow cures knownAt validAt pred hPredH hPredL hPolNe hRank hActH hActL
  have hDefHL : defeats nHigh nLow = true := by
    unfold defeats opposes
    have hP : (nHigh.predicate == nLow.predicate) = true := by
      rw [hPredH, hPredL]; simp
    have hBne : (nHigh.polarity != nLow.polarity) = true := by
      cases ph : nHigh.polarity <;> cases pl : nLow.polarity <;> simp_all
    simp [hP, hBne, hRank]
  have hDefLH : defeats nLow nHigh = false := defeats_asymmetric nHigh nLow hDefHL
  have hDefHH : defeats nHigh nHigh = false := defeats_irreflexive nHigh
  unfold evalPredicate undefeatedNorms activeNormsFor foldBelnap
  simp [hPredH, hPredL, hActH, hActL, hDefHH, hDefLH, hDefHL, Belnap.merge_neither_left]

/-- Equal-rank, equal-specificity, equal-date opposing norms do not defeat each other and
    evaluate to `Belnap.both` (explicit paraconsistent antinomy). -/
theorem equal_rank_conflict_is_paraconsistent :
    ∀ (n1 n2 : LegalNorm) (cures : List Cure) (knownAt validAt : Date) (pred : String),
      n1.predicate = pred →
      n2.predicate = pred →
      n1.polarity = true →
      n2.polarity = false →
      n1.rank = n2.rank →
      n1.specificity = n2.specificity →
      n1.publishedAt = n2.publishedAt →
      isActiveAt n1 knownAt validAt cures = true →
      isActiveAt n2 knownAt validAt cures = true →
      evalPredicate [n1, n2] cures knownAt validAt pred = Belnap.both := by
  intro n1 n2 cures knownAt validAt pred hPred1 hPred2 hPol1 hPol2 hRank hSpec hPub hAct1 hAct2
  have hDef12 : defeats n1 n2 = false := by
    unfold defeats
    simp [hRank, hSpec, hPub, strict_rank_irreflexive]
  have hDef21 : defeats n2 n1 = false := by
    unfold defeats
    simp [hRank, hSpec, hPub, strict_rank_irreflexive]
  have hDef11 : defeats n1 n1 = false := defeats_irreflexive n1
  have hDef22 : defeats n2 n2 = false := defeats_irreflexive n2
  unfold evalPredicate undefeatedNorms activeNormsFor foldBelnap
  simp [hPred1, hPred2, hAct1, hAct2, hDef11, hDef12, hDef21, hDef22, hPol1, hPol2,
    Belnap.ofBool, Belnap.merge]

/-- Corpus-level non-explosion: adding any two conflicting norms on predicate `p` to an
    arbitrary legal corpus `rest` never alters `evalPredicate` on any distinct predicate `q ≠ p`. -/
theorem corpus_non_explosion :
    ∀ (n1 n2 : LegalNorm) (rest : List LegalNorm) (cures : List Cure)
      (knownAt validAt : Date) (p q : String),
      n1.predicate = p →
      n2.predicate = p →
      q ≠ p →
      evalPredicate (n1 :: n2 :: rest) cures knownAt validAt q =
      evalPredicate rest cures knownAt validAt q := by
  intro n1 n2 rest cures knownAt validAt p q hP1 hP2 hNeq
  have hBeq : (p == q) = false := beq_eq_false_iff_ne.mpr (Ne.symm hNeq)
  unfold evalPredicate activeNormsFor
  simp [hP1, hP2, hBeq]

end LeanLex
