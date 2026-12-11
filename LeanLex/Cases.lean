import LeanLex.Belnap
import LeanLex.Bitemporal
import LeanLex.Defeasible
import LeanLex.DSL

/-!
# Grounded Mexican Legal Case Studies (Written in the `lean-lex` DSL)

Three real-world Mexican legal scenarios demonstrating paraconsistent non-explosion,
defeasible norm hierarchy (*lex superior*), two-clock bitemporality (*ex tunc* vs. *ex nunc*
and retrospective DOF transitional cures), and formal statutory gaps (*lagunas*):

1. **SAT RMF Regla 3.13.7 vs. LISR Art. 113-E & CPEUM Art. 31 fr. IV**
   Administrative fiscal rule conflicting with federal tax statute and constitutional
   proportionality/legality; raw corpus is `Belnap.both`, *lex superior* resolves to `falseVal`,
   and unrelated CFDI rules remain untouched.
2. **SCJN Ex Tunc vs. Ex Nunc Invalidation & DOF Retrospective Transitional Cure**
   Exact two-clock transitions on concrete `YYYYMMDD` dates.
3. **MX CPF Art. 289 (`x = 15 días` Boundary Gap)**
   Formal *laguna* (`Belnap.neither`) at exactly 15 healing days, `trueVal` at 14 days,
   and `falseVal` at 16 days.
-/

namespace LeanLex.Cases

/-! ## Case 1: SAT RMF Regla 3.13.7 vs. LISR Art. 113-E & CPEUM Art. 31 fr. IV -/

def normCPEUM31IV : LegalNorm :=
  legal_norm "cpeum_31_iv"
    cite "CPEUM Art. 31, fracción IV"
    rank NormRank.constitutional
    spec 1
    published 19170205
    effective 19170501
    asserts "resico_retroactive_expulsion_valid" := false

def normLISR113E : LegalNorm :=
  legal_norm "lisr_113_e"
    cite "LISR Art. 113-E"
    rank NormRank.federalStatute
    spec 10
    published 20211112
    effective 20220101
    asserts "resico_retroactive_expulsion_valid" := false

def normRMF3137 : LegalNorm :=
  legal_norm "rmf_2026_3_13_7"
    cite "RMF 2026 Regla 3.13.7"
    rank NormRank.administrativeRule
    spec 50
    published 20251228
    effective 20260101
    asserts "resico_retroactive_expulsion_valid" := true

def normCFF29A : LegalNorm :=
  legal_norm "cff_29_a"
    cite "CFF Art. 29-A"
    rank NormRank.federalStatute
    spec 10
    published 20211112
    effective 20220101
    asserts "cfdi_uuid_required" := true

def case1Corpus : List LegalNorm :=
  [normCPEUM31IV, normLISR113E, normRMF3137, normCFF29A]

/-- Without defeasible hierarchy resolution, the live 2026 corpus contains a genuine
    paraconsistent conflict (`Belnap.both`) between RMF 2026 Regla 3.13.7 and CPEUM/LISR. -/
theorem case1_raw_corpus_is_paraconsistent_conflict :
    evalPredicateRaw case1Corpus [] 20260615 20260615 "resico_retroactive_expulsion_valid" =
      Belnap.both := by
  decide

/-- Under *lex superior*, CPEUM Art. 31 fr. IV and LISR Art. 113-E defeat RMF 2026 Regla 3.13.7,
    resolving the conflict cleanly to `Belnap.falseVal`. -/
theorem case1_lex_superior_defeats_rmf :
    evalPredicate case1Corpus [] 20260615 20260615 "resico_retroactive_expulsion_valid" =
      Belnap.falseVal := by
  decide

/-- Non-explosion in action: the RESICO conflict leaves unrelated CFDI rules completely intact,
    both in the raw paraconsistent corpus and after defeasible resolution. -/
theorem case1_unrelated_cfdi_rule_uncorrupted :
    evalPredicateRaw case1Corpus [] 20260615 20260615 "cfdi_uuid_required" = Belnap.trueVal ∧
    evalPredicate case1Corpus [] 20260615 20260615 "cfdi_uuid_required" = Belnap.trueVal := by
  decide

/-! ## Case 2: SCJN Ex Tunc (Materia Penal, CPEUM Art. 105) vs. Ex Nunc & DOF Retrospective Cure -/

/-- Under `CPEUM Art. 105` (last paragraph), SCJN invalidation in an *Acción de Inconstitucionalidad*
    only has retroactive (`ex tunc`) effects in criminal matters (*materia penal*). -/
def normSCJNExTunc : LegalNorm :=
  legal_norm "scjn_ai_ex_tunc_penal"
    cite "SCJN Acción de Inconstitucionalidad (materia penal, CPEUM Art. 105 último párr.) — invalidez ex tunc"
    rank NormRank.federalStatute
    spec 5
    published 20230101
    effective 20230101
    annulled 20240610
    mode AnnulmentMode.exTunc
    asserts "disputed_penal_sanction_enforceable" := true

def normSCJNExNunc : LegalNorm :=
  legal_norm "scjn_ai_ex_nunc"
    cite "SCJN Acción de Inconstitucionalidad — invalidez ex nunc"
    rank NormRank.federalStatute
    spec 5
    published 20230101
    effective 20230101
    annulled 20240610
    mode AnnulmentMode.exNunc
    asserts "disputed_fee_enforceable" := true

def normDOFTransitional : LegalNorm :=
  legal_norm "dof_trans_benefit"
    cite "DOF Decreto — Artículo Transitorio"
    rank NormRank.federalStatute
    spec 5
    published 20240101
    effective 20250101
    asserts "transitional_benefit_valid" := true

def cureDOF20240915 : Cure :=
  retro_cure "dof_trans_benefit" cured 20240915 retroactive_from 20240101

def case2Corpus : List LegalNorm :=
  [normSCJNExTunc, normSCJNExNunc, normDOFTransitional]

/-- Before the SCJN ruling (`knownAt = 20240501`), the penal sanction norm is active for `validAt = 20240301`. -/
theorem case2_ex_tunc_before_ruling_active :
    evalPredicate case2Corpus [cureDOF20240915] 20240501 20240301 "disputed_penal_sanction_enforceable" =
      Belnap.trueVal := by
  decide

/-- After the SCJN `ex tunc` ruling in *materia penal* (`CPEUM Art. 105` last paragraph, `knownAt = 20240615`),
    the past date `validAt = 20240301` is retroactively erased (`Belnap.neither`). -/
theorem case2_ex_tunc_after_ruling_erases_past :
    evalPredicate case2Corpus [cureDOF20240915] 20240615 20240301 "disputed_penal_sanction_enforceable" =
      Belnap.neither := by
  decide

/-- After the SCJN `ex nunc` ruling (`knownAt = 20240615`), the past date `validAt = 20240301`
    remains valid (`Belnap.trueVal`), whereas the prospective date `validAt = 20240701` is invalidated (`Belnap.neither`). -/
theorem case2_ex_nunc_splits_past_and_future :
    evalPredicate case2Corpus [cureDOF20240915] 20240615 20240301 "disputed_fee_enforceable" = Belnap.trueVal ∧
    evalPredicate case2Corpus [cureDOF20240915] 20240615 20240701 "disputed_fee_enforceable" = Belnap.neither := by
  decide

/-- For fixed `validAt = 20240601`, publishing the DOF retrospective transitional cure on `20240915`
    flips legal status from `Belnap.neither` (at `knownAt = 20240901`) to `Belnap.trueVal` (at `knownAt = 20240920`). -/
theorem case2_dof_cure_flips_history :
    evalPredicate case2Corpus [cureDOF20240915] 20240901 20240601 "transitional_benefit_valid" = Belnap.neither ∧
    evalPredicate case2Corpus [cureDOF20240915] 20240920 20240601 "transitional_benefit_valid" = Belnap.trueVal := by
  decide

/-! ## Case 3: MX CPF Art. 289 (`x = 15 días` Boundary Gap) -/

def normCPF289Minor : LegalNorm :=
  legal_norm "cpf_289_p1"
    cite "CPF Art. 289, párrafo primero (tarden en sanar menos de quince días)"
    rank NormRank.federalStatute
    spec 10
    published 19310814
    effective 19310917
    asserts "cpf289_minor_tier" := true

def normCPF289Aggravated : LegalNorm :=
  legal_norm "cpf_289_p2"
    cite "CPF Art. 289, párrafo segundo (tarden en sanar más de quince días)"
    rank NormRank.federalStatute
    spec 10
    published 19310814
    effective 19310917
    asserts "cpf289_minor_tier" := false

/-- Statutory corpus instantiation for CPF Art. 289 given `healingDays`:
    - `< 15` triggers paragraph 1 (`minor_tier := true`)
    - `> 15` triggers paragraph 2 (`minor_tier := false`)
    - `= 15` triggers neither paragraph (formal statutory *laguna*). -/
def cpf289Corpus (healingDays : Nat) : List LegalNorm :=
  (if healingDays < 15 then [normCPF289Minor] else []) ++
  (if healingDays > 15 then [normCPF289Aggravated] else [])

/-- At `x = 14` days, CPF Art. 289 yields `Belnap.trueVal` (minor tier). -/
theorem case3_cpf289_day14_minor :
    evalPredicate (cpf289Corpus 14) [] 20250101 20250101 "cpf289_minor_tier" = Belnap.trueVal := by
  decide

/-- At `x = 15` days, CPF Art. 289 exhibits a formal legal *laguna* (`Belnap.neither`). -/
theorem case3_cpf289_day15_boundary_gap :
    evalPredicate (cpf289Corpus 15) [] 20250101 20250101 "cpf289_minor_tier" = Belnap.neither := by
  decide

/-- At `x = 16` days, CPF Art. 289 yields `Belnap.falseVal` (aggravated tier). -/
theorem case3_cpf289_day16_aggravated :
    evalPredicate (cpf289Corpus 16) [] 20250101 20250101 "cpf289_minor_tier" = Belnap.falseVal := by
  decide

/-- Universal classification theorem across all `d : Nat` healing durations. -/
theorem case3_cpf289_universal_trichotomy :
    ∀ d : Nat,
      (d < 15 → evalPredicate (cpf289Corpus d) [] 20250101 20250101 "cpf289_minor_tier" = Belnap.trueVal) ∧
      (d = 15 → evalPredicate (cpf289Corpus d) [] 20250101 20250101 "cpf289_minor_tier" = Belnap.neither) ∧
      (15 < d → evalPredicate (cpf289Corpus d) [] 20250101 20250101 "cpf289_minor_tier" = Belnap.falseVal) := by
  intro d
  refine ⟨?_, ?_, ?_⟩
  · intro hlt
    have hngt : ¬ (d > 15) := by omega
    simp [cpf289Corpus, hlt, hngt]
    decide
  · intro heq
    subst heq
    decide
  · intro hgt
    have hnlt : ¬ (d < 15) := by omega
    have hgt' : d > 15 := hgt
    simp [cpf289Corpus, hnlt, hgt']
    decide

end LeanLex.Cases
