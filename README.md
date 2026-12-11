# lean-lex

**A Lightweight, Zero-Mathlib Propositional Kernel for Paraconsistent, Bitemporal, Defeasible & Contrary-to-Duty Legal Rules in Lean 4 (Zero `sorry`, Zero `native_decide`).**

`lean-lex` is a compact, self-contained Lean 4 propositional kernel (no Mathlib, no external dependencies) illustrating six structural design patterns for encoding statutory rules:

1. **Paraconsistent conflict isolation (`Belnap`).** In classical Lean `Prop`, a single contradiction (`A ∧ ¬A`) derives arbitrary false conclusions (*ex falso quodlibet*). `lean-lex` embeds **Belnap-Dunn 4-valued logic (FDE / LP)** over predicate valuations so conflicting norms evaluate to `Belnap.both` and remain isolated without corrupting unrelated predicates.
2. **Two-clock bitemporality (`knownAt` × `validAt`).** A norm's active status depends jointly on **knowledge / promulgation time (`knownAt`)** and **valid / legal-effect time (`validAt`)**, supporting `ex tunc` vs. `ex nunc` invalidation and retrospective transitional cures bounded by `effectiveUntil` (`cure_respects_effective_until`).
3. **Ordered Contrary-to-Duty (CTD) reparation chains (`O₁ ⊗ O₂ ⊗ O₃`).** Inspired by Guido Governatori's Defeasible Deontic Logic reparation operator, `evalCTD` models ordered reparation chains where violating a primary duty activates reparation until discharged (`reparation_paid_discharges_reparation`), grounded in Mexico's `CFF Art. 17-A`, `Art. 21`, `Art. 73` (*cumplimiento espontáneo*), and `Art. 81/82`. *Note:* `lean-lex` does **not** claim to solve Chisholm's paradox philosophically in modal deontic logic; `chisholm_non_explosion` proves structural non-explosion of the 4-valued propositional encoding (`ctdToBelnap` never produces `Belnap.both` and leaves unrelated predicates at `Belnap.neither`).
4. **Explicit non-vacuity witnesses (`False → P` check).** `LeanLex/NonVacuity.lean` proves concrete existential witnesses for each major universal theorem's hypothesis bundle, certifying joint satisfiability and non-triviality.
5. **Inductive corpus & multi-state invariants (`Invariants`).** `LeanLex/Invariants.lean` proves 13 structural-induction and universal state-space invariant theorems over arbitrary `List LegalNorm`, arbitrary `List Cure`, and all `ObligationChain × ComplianceState` configurations (`foldBelnap_append`, `foldBelnap_never_both_when_uniform_polarity`, `constitutional_dominates_arbitrary_lower_corpus`, `corpus_isolation_arbitrary_list`, `corpus_unpromulgated_is_gap`, and exact CTD reachability/impossibility laws).
6. **Embedded Lean 4 macro DSL.** `LeanLex/DSL.lean` provides `syntax` + `macro_rules` elaborating directly into kernel-checked `LegalNorm` and `Cure` values.

- **66 kernel-checked theorems** across 8 library modules (+ `#print axioms` TCB audit script)
- **Toolchain**: `leanprover/lean4:v4.36.0` (zero Mathlib, zero external dependencies)
- **Zero red flags**: 0 `sorry`, 0 `admit`, 0 `axiom`, 0 `native_decide`, 0 `unsafe`, 0 `@[csimp]`, 0 `@[implemented_by]`
- **Interactive Explorer**: open [`docs/index.html`](docs/index.html) (single-file, zero dependencies)

---

## Prior Art & Positioning

`lean-lex` is **not** the first Lean 4 formalization of Belnap–Dunn FDE, deontic logic, or defeasible legal rules. Relevant prior work includes:

- **[`cyborg-garden/fde-lean`](https://github.com/cyborg-garden/fde-lean)** — Full Lean 4 formalization of Belnap–Dunn FDE with an invertible G3 sequent calculus, soundness, completeness, and decidability.
- **[`bjoernkjoshanssen/deontic`](https://github.com/bjoernkjoshanssen/deontic)** — Lean 4 + Mathlib formalizations of deontic logic, deontic explosion, and Chisholm-style contrary-to-duty paradoxes.
- **`LegalLean`** — Lean 4 dependent-type legal engine benchmarked against Governatori's Defeasible Deontic Logic (DDL).
- **Catala (Inria)** and **L4 (SMU CCLAW)** — Mature, production-oriented legal programming DSLs with rich domain tooling and multi-backend compilation.

`lean-lex`'s narrower goal is a **lightweight, zero-Mathlib propositional kernel** combining a 4-valued valuation layer, two-clock bitemporality, lexicographic defeat, and Boolean CTD state evaluation in ~1,000 lines of pure Lean 4.

| Dimension | Classical Lean `Prop` | Catala (Inria) | L4 (SMU CCLAW) | `lean-lex` v1.2 (Lean 4) |
| --- | --- | --- | --- | --- |
| **Contradictory norms (`A ∧ ¬A`)** | Explodes (*ex falso quodlibet*) | Runtime exception on unprioritized default conflicts | Deontic / defeasible rules; no Lean kernel proof | **Paraconsistent (`Belnap.both`)**, isolated in 4-valued valuations |
| **Normative gaps (*lagunas*)** | Must be manually encoded as `Option` | Default fallback values | Explicit / partial coverage | **First-class `Belnap.neither`** |
| **Bitemporality (`knownAt` × `validAt`)** | Not built-in | Single-clock scope/date versioning | Temporal extensions | **Two-clock `isActiveAt`** with `exTunc`, `exNunc`, and `effectiveUntil`-bounded `Cure` |
| **Defeasible hierarchy** | Manual | Default logic (`exception`) | Defeasible rules | **Lexicographic `lex superior > lex specialis > lex posterior`** |
| **Contrary-to-Duty (`O₁ ⊗ O₂ ⊗ O₃`)** | Chisholm's Paradox in SDL | Manual exception branching | Deontic obligations | **Boolean CTD chain (`evalCTD`) with reparation discharge & `CFF Art. 73` model** |
| **Non-vacuity & invariants** | Rarely audited | N/A | N/A | **13 inductive/state-space invariants + 6 `∃` non-vacuity witnesses + `#print axioms` audit** |
| **Kernel-verified theorems** | Yes (classical only) | Partial (F* / Coq backends for selected properties) | External model checking / SMT | **66 theorems checked directly by Lean 4.36.0 kernel (zero Mathlib)** |
| **Legal DSL** | None (raw Lean) | Literate programming DSL | Controlled natural language DSL | **Native Lean 4 `syntax` + `macro_rules` DSL** |

---

## Architecture

| Module | Purpose | Theorems | Highlights |
| --- | --- | ---: | --- |
| [`LeanLex/Belnap.lean`](LeanLex/Belnap.lean) | Belnap-Dunn 4-valued paraconsistent bilattice (`neither`, `trueVal`, `falseVal`, `both`) | 12 | `non_explosion`, `ex_falso_invalid`, `bnot_involutive`, `de_morgan_and`, `de_morgan_or`, `merge_comm`, `merge_assoc`, `merge_idem`, `merge_neither_left`, `merge_neither_right`, `classical_soundness_when_consistent`, `conflict_isolation` |
| [`LeanLex/Bitemporal.lean`](LeanLex/Bitemporal.lean) | Two-clock validity (`knownAt` × `validAt`), `exTunc` / `exNunc` annulment, `effectiveUntil`-bounded retrospective `Cure` | 6 | `no_future_leakage`, `ex_tunc_erases_past`, `ex_nunc_preserves_past`, `cure_respects_effective_until`, `retrospective_cure_flips_history_general`, `retrospective_cure_flips_history` |
| [`LeanLex/Defeasible.lean`](LeanLex/Defeasible.lean) | `NormRank` hierarchy, `defeats` (*lex superior*, *lex specialis*, *lex posterior*), Belnap corpus evaluator | 10 | `defeats_irreflexive`, `strict_rank_irreflexive`, `strict_rank_asymmetric`, `strict_rank_transitive`, `defeats_asymmetric`, `empty_corpus_is_gap`, `no_active_norms_is_gap`, `lex_superior_resolves_conflict`, `equal_rank_conflict_is_paraconsistent`, `corpus_non_explosion` |
| [`LeanLex/DSL.lean`](LeanLex/DSL.lean) | Embedded Lean 4 legal macro DSL (`legal_norm`, `retro_cure`) | — | Elaborates directly to `LegalNorm` and `Cure` |
| [`LeanLex/Cases.lean`](LeanLex/Cases.lean) | 3 grounded Mexican legal case studies written in the DSL | 11 | SAT RMF vs. LISR/CPEUM, SCJN `ex tunc`/`ex nunc` + DOF cure, CPF Art. 289 (`x = 15 días` gap) |
| [`LeanLex/CTD.lean`](LeanLex/CTD.lean) | Contrary-to-Duty reparation chains (`O₁ ⊗ O₂ ⊗ O₃`), reparation discharge & `CFF Art. 73` case study | 8 | `primary_compliance_avoids_reparation`, `violation_triggers_reparation_chain`, `reparation_paid_discharges_reparation`, `spontaneous_exemption_defeats_sanction`, `post_audit_activates_full_chain`, `chisholm_non_explosion`, `cff_art73_spontaneous_defeats_multa`, `cff_timely_payment_clears_chain` |
| [`LeanLex/NonVacuity.lean`](LeanLex/NonVacuity.lean) | Explicit existential (`∃`) non-vacuity & non-triviality witnesses for every major universal theorem | 6 | `nonvacuity_ex_tunc_erases_past`, `nonvacuity_ex_nunc_preserves_past`, `nonvacuity_retrospective_cure_flips_history_general`, `nonvacuity_lex_superior_resolves_conflict`, `nonvacuity_equal_rank_conflict_is_paraconsistent`, `nonvacuity_cff_art73_spontaneous_defeats_multa` |
| [`LeanLex/Invariants.lean`](LeanLex/Invariants.lean) | Structural-induction corpus theorems (`List LegalNorm`, `List Cure`) & universal CTD state-space invariants | 13 | `ctd_repaired_and_reparation_mutually_exclusive`, `ctd_unreachable_states_impossible`, `ctd_reparation_implies_unrepaired_violation`, `ctd_sanction_requires_unrepaired_when_spontaneous`, `ctd_sanction_iff_unexcused_violation`, `foldBelnap_append`, `foldBelnap_uniform_polarity_nonempty`, `foldBelnap_never_both_when_uniform_polarity`, `constitutional_dominates_arbitrary_lower_corpus`, `corpus_isolation_arbitrary_list`, `corpus_uniform_polarity_never_conflicts`, `bitemporal_cure_never_violates_publication_order`, `corpus_unpromulgated_is_gap` |
| [`LeanLex/VerifyAxioms.lean`](LeanLex/VerifyAxioms.lean) | Machine-checked `#print axioms` TCB audit script | — | Audits all 25 headline & invariant theorems directly in the Lean 4.36.0 kernel |

---

## Embedded Legal DSL Example

```lean
import LeanLex.DSL

def normRMF3137 : LegalNorm :=
  legal_norm "rmf_2026_3_13_7"
    cite "RMF 2026 Regla 3.13.7"
    rank NormRank.administrativeRule
    spec 50
    published 20251228
    effective 20260101
    asserts "resico_retroactive_expulsion_valid" := true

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

def cureDOF20240915 : Cure :=
  retro_cure "dof_trans_benefit" cured 20240915 retroactive_from 20240101
```

---

## Four Grounded Mexican Legal Case Studies

1. **SAT RMF 2026 Regla 3.13.7 vs. LISR Art. 113-E & CPEUM Art. 31 fr. IV** (`LeanLex/Cases.lean`)
   - Raw corpus (`evalPredicateRaw`) evaluates `"resico_retroactive_expulsion_valid"` to **`Belnap.both`** (explicit paraconsistent conflict).
   - Defeasible evaluation (`evalPredicate`) applies *lex superior* so `"CPEUM Art. 31, fracción IV"` and `"LISR Art. 113-E"` defeat `"RMF 2026 Regla 3.13.7"`, resolving cleanly to **`Belnap.falseVal`**.
   - Unrelated tax obligations (`"CFF Art. 29-A"` / `"cfdi_uuid_required"`) remain **`Belnap.trueVal`** under both raw and defeasible evaluation (non-explosion).

2. **SCJN *Ex Tunc* (*Materia Penal*, CPEUM Art. 105 último párr.) vs. *Ex Nunc* Invalidation & DOF Retrospective Transitional Cure** (`LeanLex/Cases.lean`)
   - Before the `2024-06-10` ruling (`knownAt = 20240501`, `validAt = 20240301`), both norms are active (`Belnap.trueVal`).
   - After the ruling (`knownAt = 20240615`), `exTunc` (applicable in *materia penal* under `CPEUM Art. 105`, last paragraph) retroactively erases `validAt = 20240301` (`Belnap.neither`), while `exNunc` preserves `validAt = 20240301` (`Belnap.trueVal`) and invalidates `validAt = 20240701` (`Belnap.neither`).
   - A DOF transitional cure published on `2024-09-15` flips historical date `validAt = 20240601` from `Belnap.neither` (at `knownAt = 20240901`) to `Belnap.trueVal` (at `knownAt = 20240920`).

3. **MX CPF Art. 289 (`x = 15 días` Boundary Gap)** (`LeanLex/Cases.lean`)
   - Paragraph 1 covers injuries healing in `< 15` days (`"tarden en sanar menos de quince días"` → `Belnap.trueVal`).
   - Paragraph 2 covers injuries healing in `> 15` days (`"tarden en sanar más de quince días"` → `Belnap.falseVal`).
   - At `x = 15` days, neither statutory branch applies: `evalPredicate` yields **`Belnap.neither`** (formal statutory *laguna*), proven universally across all `d : Nat` in `case3_cpf289_universal_trichotomy`.

4. **CFF Art. 17-A, Art. 21, Art. 73 & Art. 81/82 — Contrary-to-Duty Reparation Chain** (`LeanLex/CTD.lean`)
   - Models the reparation chain `O₁ (CFF Art. 6 timely payment) ⊗ O₂ (CFF Art. 17-A actualización + Art. 21 recargos) ⊗ O₃ (CFF Art. 81/82 multas)`.
   - `reparation_paid_discharges_reparation` proves that paying in full (`repairedBeforeAudit = true`) discharges `reparationOwed = false` (and `evalCTD` simultaneously discharges `primaryOwed = false`).
   - `cff_art73_spontaneous_defeats_multa` proves that late payment repaired spontaneously **before** SAT *requerimiento* (*cumplimiento espontáneo*, `CFF Art. 73`) discharges both principal (`O₁ = false`) and *actualización + recargos* (`O₂ = false`) and formally **defeats** *multas* (`O₃ = false`), whereas an unrepaired late payment **after** SAT *requerimiento* activates all three (`O₁ = true`, `O₂ = true`, `O₃ = true`).
   - `chisholm_non_explosion` proves structural non-explosion of the 4-valued encoding: an unrepaired violation triggers `O₂ = true` without producing `Belnap.both` and leaves unrelated predicates at `Belnap.neither`.

---

## Kernel TCB Audit (`#print axioms`)

Running `lake env lean LeanLex/VerifyAxioms.lean` produces the following verbatim Lean 4.36.0 kernel output — **zero `sorryAx`, zero `Lean.ofReduceBool`, zero `Lean.trustCompiler`, zero custom axioms**:

```text
'LeanLex.Belnap.non_explosion' does not depend on any axioms
'LeanLex.Belnap.ex_falso_invalid' does not depend on any axioms
'LeanLex.ex_tunc_erases_past' depends on axioms: [propext, Classical.choice, Quot.sound]
'LeanLex.ex_nunc_preserves_past' depends on axioms: [propext, Classical.choice, Quot.sound]
'LeanLex.cure_respects_effective_until' depends on axioms: [propext, Classical.choice, Quot.sound]
'LeanLex.retrospective_cure_flips_history_general' depends on axioms: [propext, Classical.choice, Quot.sound]
'LeanLex.defeats_asymmetric' depends on axioms: [propext, Classical.choice, Quot.sound]
'LeanLex.lex_superior_resolves_conflict' depends on axioms: [propext, Classical.choice, Quot.sound]
'LeanLex.equal_rank_conflict_is_paraconsistent' depends on axioms: [propext, Classical.choice, Quot.sound]
'LeanLex.reparation_paid_discharges_reparation' depends on axioms: [propext]
'LeanLex.chisholm_non_explosion' depends on axioms: [propext, Classical.choice, Quot.sound]
'LeanLex.cff_art73_spontaneous_defeats_multa' does not depend on any axioms
'LeanLex.ctd_repaired_and_reparation_mutually_exclusive' depends on axioms: [propext]
'LeanLex.ctd_unreachable_states_impossible' depends on axioms: [propext]
'LeanLex.ctd_reparation_implies_unrepaired_violation' depends on axioms: [propext]
'LeanLex.ctd_sanction_requires_unrepaired_when_spontaneous' depends on axioms: [propext]
'LeanLex.ctd_sanction_iff_unexcused_violation' depends on axioms: [propext]
'LeanLex.foldBelnap_append' depends on axioms: [propext, Quot.sound]
'LeanLex.foldBelnap_uniform_polarity_nonempty' depends on axioms: [propext]
'LeanLex.foldBelnap_never_both_when_uniform_polarity' depends on axioms: [propext]
'LeanLex.constitutional_dominates_arbitrary_lower_corpus' depends on axioms: [propext, Classical.choice, Quot.sound]
'LeanLex.corpus_isolation_arbitrary_list' depends on axioms: [propext, Classical.choice, Quot.sound]
'LeanLex.corpus_uniform_polarity_never_conflicts' depends on axioms: [propext, Classical.choice, Quot.sound]
'LeanLex.bitemporal_cure_never_violates_publication_order' depends on axioms: [propext, Classical.choice, Quot.sound]
'LeanLex.corpus_unpromulgated_is_gap' depends on axioms: [propext, Classical.choice, Quot.sound]
```

---

## Verify Locally

```bash
lake clean && lake build
lake env lean LeanLex/VerifyAxioms.lean
```

Verify zero red flags across all `.lean` files:

```bash
grep -rnE '\b(sorry|admit|axiom|native_decide|unsafe|csimp|implemented_by)\b' LeanLex.lean LeanLex/
```

---

## Scope & Non-Claims

- **Formal kernel, not legal advice.** `lean-lex` is a formal verification engine and logical model for normative conflict, bitemporality, contrary-to-duty reparation chains, and statutory gaps. It does not constitute legal counsel or replace judicial interpretation.
- **Propositional / predicate-keyed abstraction (not a modal deontic logic).** Norms assert Boolean polarities over named predicates (`String → Belnap`), and `evalCTD` is a finite Boolean state evaluator. `chisholm_non_explosion` proves structural non-explosion of this 4-valued encoding—not a philosophical resolution of Chisholm's paradox in modal Standard Deontic Logic. Open-textured legal standards (*razonabilidad*, *proporcionalidad*, *buena fe*) require human or doctrinal mapping into structured predicates before formal evaluation.
- **No claim of full Mexican statutory coverage.** The four case studies are focused, faithful doctrinal models illustrating paraconsistency, bitemporality, boundary gaps, and CTD reparation chains—not a complete encoding of the Mexican federal corpus.
- **Lexicographic defeat model.** `defeats` implements strict `(lex superior, lex specialis, lex posterior)`. Courts occasionally weigh principles non-lexicographically (e.g., *principio pro persona* under CPEUM Art. 1); extending `defeats` with custom priority orders is straightforward because `Belnap` isolates any unresolved tie as `both`.

## License

MIT License. Copyright (c) 2026 santiberis. See [`LICENSE`](LICENSE).
