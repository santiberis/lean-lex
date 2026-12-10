/-!
# Belnap-Dunn 4-Valued Paraconsistent Logic (FDE / LP)

Classical Lean `Prop` satisfies *ex falso quodlibet* (`A ∧ ¬A → B`): a single
statutory contradiction collapses the entire legal corpus into triviality.

This module implements Belnap-Dunn's four-valued bilattice (`FOUR`):
- `neither`  (⊥ / gap / statutory *laguna*)
- `trueVal`  (T / affirmative norm only)
- `falseVal` (F / negative norm only)
- `both`     (⊤ / paraconsistent contradiction / legal antinomy)

Truth-order operations (`bnot`, `band`, `bor`) govern logical connectives;
information-order join (`merge`) combines independent legal sources without
exploding unrelated predicates.
-/

namespace LeanLex

/-- Belnap-Dunn 4-valued truth values (First-Degree Entailment / Logic of Paradox). -/
inductive Belnap where
  | neither
  | trueVal
  | falseVal
  | both
  deriving DecidableEq, Repr, BEq

namespace Belnap

/-- Paraconsistent negation on the truth lattice (swaps `trueVal`/`falseVal`, fixes `neither`/`both`). -/
def bnot : Belnap → Belnap
  | .neither  => .neither
  | .trueVal  => .falseVal
  | .falseVal => .trueVal
  | .both     => .both

/-- Truth-lattice meet (conjunction): `falseVal` is bottom, `trueVal` is top; `neither ∧ both = falseVal`. -/
def band : Belnap → Belnap → Belnap
  | .falseVal, _         => .falseVal
  | _,         .falseVal => .falseVal
  | .trueVal,  y         => y
  | x,         .trueVal  => x
  | .neither,  .neither  => .neither
  | .both,     .both     => .both
  | .neither,  .both     => .falseVal
  | .both,     .neither  => .falseVal

/-- Truth-lattice join (disjunction): `trueVal` is top, `falseVal` is bottom; `neither ∨ both = trueVal`. -/
def bor : Belnap → Belnap → Belnap
  | .trueVal,  _         => .trueVal
  | _,         .trueVal  => .trueVal
  | .falseVal, y         => y
  | x,         .falseVal => x
  | .neither,  .neither  => .neither
  | .both,     .both     => .both
  | .neither,  .both     => .trueVal
  | .both,     .neither  => .trueVal

/-- Information-lattice join (evidence merge): `neither` is bottom, `both` is top. -/
def merge : Belnap → Belnap → Belnap
  | .neither,  y         => y
  | x,         .neither  => x
  | .both,     _         => .both
  | _,         .both     => .both
  | .trueVal,  .trueVal  => .trueVal
  | .falseVal, .falseVal => .falseVal
  | .trueVal,  .falseVal => .both
  | .falseVal, .trueVal  => .both

/-- Designated truth values in LP / FDE: `{trueVal, both}`. -/
def isDesignated : Belnap → Bool
  | .trueVal => true
  | .both    => true
  | .falseVal => false
  | .neither  => false

/-- True iff the value represents a paraconsistent conflict (antinomy). -/
def isConflict : Belnap → Bool
  | .both => true
  | _     => false

/-- True iff the value represents a normative gap (statutory *laguna*). -/
def isGap : Belnap → Bool
  | .neither => true
  | _        => false

/-- Embeds a classical Boolean into Belnap's consistent fragment `{trueVal, falseVal}`. -/
def ofBool : Bool → Belnap
  | true  => .trueVal
  | false => .falseVal

/-- Valuation environment mapping predicate identifiers to Belnap truth values. -/
abbrev Valuation := String → Belnap

/-- Merges a new Belnap observation for predicate `p` into a valuation environment. -/
def mergeAt (v : Valuation) (p : String) (val : Belnap) : Valuation :=
  fun q => if q == p then merge (v q) val else v q

/-! ### Formal Theorems -/

/-- Paraconsistent non-explosion: a contradiction (`both`, where `A` and `¬A` are both designated)
    does NOT force an arbitrary undesignated proposition `B` to become designated. -/
theorem non_explosion :
    ∀ (B : Belnap), isDesignated B = false →
      ∃ (A : Belnap),
        isDesignated A = true ∧
        isDesignated (bnot A) = true ∧
        isDesignated B = false := by
  intro B hB
  exact ⟨.both, rfl, rfl, hB⟩

/-- *Ex falso quodlibet* fails in Belnap-Dunn logic: there is no universal rule deriving
    `isDesignated B = true` from `isDesignated A = true ∧ isDesignated (bnot A) = true`. -/
theorem ex_falso_invalid :
    ¬ (∀ A B : Belnap,
        isDesignated A = true →
        isDesignated (bnot A) = true →
        isDesignated B = true) := by
  intro h
  have hFalse : isDesignated Belnap.falseVal = true := h .both .falseVal rfl rfl
  cases hFalse

/-- Double negation is involutive across all four Belnap values. -/
theorem bnot_involutive : ∀ x : Belnap, bnot (bnot x) = x := by
  intro x
  cases x <;> rfl

/-- First De Morgan law for Belnap truth-lattice conjunction. -/
theorem de_morgan_and : ∀ x y : Belnap, bnot (band x y) = bor (bnot x) (bnot y) := by
  intro x y
  cases x <;> cases y <;> rfl

/-- Second De Morgan law for Belnap truth-lattice disjunction. -/
theorem de_morgan_or : ∀ x y : Belnap, bnot (bor x y) = band (bnot x) (bnot y) := by
  intro x y
  cases x <;> cases y <;> rfl

/-- Information merge is commutative. -/
theorem merge_comm : ∀ x y : Belnap, merge x y = merge y x := by
  intro x y
  cases x <;> cases y <;> rfl

/-- Information merge is associative. -/
theorem merge_assoc : ∀ x y z : Belnap, merge (merge x y) z = merge x (merge y z) := by
  intro x y z
  cases x <;> cases y <;> cases z <;> rfl

/-- Information merge is idempotent. -/
theorem merge_idem : ∀ x : Belnap, merge x x = x := by
  intro x
  cases x <;> rfl

/-- `neither` is the left identity of `merge`. -/
theorem merge_neither_left : ∀ x : Belnap, merge .neither x = x := by
  intro x
  cases x <;> rfl

/-- `neither` is the right identity of `merge`. -/
theorem merge_neither_right : ∀ x : Belnap, merge x .neither = x := by
  intro x
  cases x <;> rfl

/-- Classical soundness: when inputs are restricted to `{trueVal, falseVal}` via `ofBool`,
    Belnap negation, conjunction, disjunction, and designation coincide with classical `Bool`. -/
theorem classical_soundness_when_consistent :
    ∀ (a b : Bool),
      bnot (ofBool a) = ofBool (!a) ∧
      band (ofBool a) (ofBool b) = ofBool (a && b) ∧
      bor (ofBool a) (ofBool b) = ofBool (a || b) ∧
      isDesignated (ofBool a) = a := by
  intro a b
  cases a <;> cases b <;> exact ⟨rfl, rfl, rfl, rfl⟩

/-- Conflict isolation: merging any value (including `both`) into predicate `p`
    does not alter the truth value of any distinct predicate `q ≠ p`. -/
theorem conflict_isolation :
    ∀ (v : Valuation) (p q : String) (val : Belnap),
      q ≠ p → mergeAt v p val q = v q := by
  intro v p q val hne
  unfold mergeAt
  have hbeq : (q == p) = false := beq_eq_false_iff_ne.mpr hne
  simp [hbeq]

end Belnap

end LeanLex
