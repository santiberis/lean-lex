import LeanLex.Bitemporal

/-!
# Embedded Legal DSL (`syntax` + `macro_rules`)

Provides a human-readable Lean 4 domain-specific language for declaring bitemporal,
defeasible legal norms and retrospective statutory cures. Every DSL form elaborates
directly into kernel-checked `LegalNorm` and `Cure` structures with zero runtime overhead.

Supported forms:
- Concise active norm:
  `legal_norm "id" rank .federalStatute published 20211112 effective 20220101 asserts "pred" := false`
- Concise annulled norm:
  `legal_norm "id" rank .federalStatute published 20230101 effective 20230101 annulled 20240610 mode .exTunc asserts "pred" := true`
- Full-citation active norm:
  `legal_norm "id" cite "LISR Art. 113-E" rank .federalStatute spec 10 published 20211112 effective 20220101 asserts "pred" := false`
- Full-citation annulled norm:
  `legal_norm "id" cite "SCJN AI" rank .federalStatute spec 5 published 20230101 effective 20230101 annulled 20240610 mode .exTunc asserts "pred" := true`
- Retrospective cure:
  `retro_cure "target_id" cured 20240915 retroactive_from 20240101`
-/

namespace LeanLex

syntax "legal_norm" str "rank" term "published" term "effective" term "asserts" str ":=" term : term
syntax "legal_norm" str "rank" term "published" term "effective" term "annulled" term "mode" term "asserts" str ":=" term : term
syntax "legal_norm" str "cite" str "rank" term "spec" term "published" term "effective" term "asserts" str ":=" term : term
syntax "legal_norm" str "cite" str "rank" term "spec" term "published" term "effective" term "annulled" term "mode" term "asserts" str ":=" term : term
syntax "retro_cure" str "cured" term "retroactive_from" term : term

macro_rules
  | `(legal_norm $id:str rank $r:term published $pub:term effective $eff:term asserts $pred:str := $pol:term) =>
    `(LegalNorm.mk $id $id $r $pub $eff none none AnnulmentMode.exNunc 0 $pred $pol)

  | `(legal_norm $id:str rank $r:term published $pub:term effective $eff:term annulled $ann:term mode $m:term asserts $pred:str := $pol:term) =>
    `(LegalNorm.mk $id $id $r $pub $eff none (some $ann) $m 0 $pred $pol)

  | `(legal_norm $id:str cite $cit:str rank $r:term spec $sp:term published $pub:term effective $eff:term asserts $pred:str := $pol:term) =>
    `(LegalNorm.mk $id $cit $r $pub $eff none none AnnulmentMode.exNunc $sp $pred $pol)

  | `(legal_norm $id:str cite $cit:str rank $r:term spec $sp:term published $pub:term effective $eff:term annulled $ann:term mode $m:term asserts $pred:str := $pol:term) =>
    `(LegalNorm.mk $id $cit $r $pub $eff none (some $ann) $m $sp $pred $pol)

  | `(retro_cure $target:str cured $c:term retroactive_from $rf:term) =>
    `(Cure.mk $c $rf $target)

end LeanLex
