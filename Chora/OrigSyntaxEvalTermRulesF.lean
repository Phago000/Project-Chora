/-
Copyright (c) 2026 Project Chora. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Project Chora
-/
module

public import Chora.OrigSyntaxEvalTermConsBodyF

/-!
# Evaluation of the original term and term-list constructor rules

`origSyntaxRuleF_eval_gen` is the abstract rule-level evaluation theorem: the
body is treated only through its `OrigBodyEval` interface, so the kernel never
unfolds a child formula inside the composite test.  The seven public concrete
rule evaluations are one-line instantiations.
-/
set_option linter.style.longLine false
set_option linter.unusedSimpArgs false
set_option linter.style.multiGoal false
set_option linter.style.numericProjections false
set_option linter.longDeclaration false
@[expose] public section

theorem origSyntaxRuleF_eval_gen (M : UniverseModel.{u})
    (trPred : HigherObj M.Carrier → HigherObj M.Carrier → Prop) {d : ℕ}
    (B : ChoraTerm → ChoraTerm → ChoraTerm → ChoraTerm → ChoraFormula)
    (P : ℕ → ℕ → ℕ → HigherObj M.Carrier → Prop)
    (hB : OrigBodyEval M trPred B P)
    (G : ChoraTerm) (hG : WellScopedChoraTerm d G = true)
    (h : WellScopedChora d 0 (origSyntaxRuleF B G) = true)
    (x : HigherObj M.Carrier) (env : Fin d → HigherObj M.Carrier)
    (cEnv : Fin 0 → MetaClass M.Carrier) :
    ChoraEvalWith M trPred (origSyntaxRuleF B G) h x env cEnv ↔
      ∀ kv cv av : ℕ, P kv cv av (ChoraEvalTerm M G hG x env) →
        higherMem M (baseObj M (M.natEmbed (code3 kv cv av)))
          (ChoraEvalTerm M G hG x env) := by
  have h1 : WellScopedChora (d + 1) 0
      (origSyntaxRuleCKF B (var 0) (liftTerm 1 G)) = true := wf_forallF_body h
  have h2 : WellScopedChora (d + 2) 0
      (forallF (impF (B (liftTerm 2 (var 0)) (var 1) (var 0)
          (liftTerm 2 (liftTerm 1 G)))
        (origSyntaxMemF (liftTerm 2 (var 0)) (var 1) (var 0)
          (liftTerm 2 (liftTerm 1 G))))) = true := wf_forallF_body h1
  have h3 : WellScopedChora (d + 3) 0
      (impF (B (liftTerm 2 (var 0)) (var 1) (var 0) (liftTerm 2 (liftTerm 1 G)))
        (origSyntaxMemF (liftTerm 2 (var 0)) (var 1) (var 0)
          (liftTerm 2 (liftTerm 1 G)))) = true := wf_forallF_body h2
  have hbody := wf_impF_left h3
  have hmem := wf_impF_right h3
  have hvar0d1 : WellScopedChoraTerm (d + 1) (var 0) = true :=
    wellScoped_var (d := d + 1) (by omega)
  have hvar1d3 : WellScopedChoraTerm (d + 3) (var 1) = true :=
    wellScoped_var (d := d + 3) (k := 1) (by omega)
  have hvar0d3 : WellScopedChoraTerm (d + 3) (var 0) = true :=
    wellScoped_var (d := d + 3) (by omega)
  have hkTerm : WellScopedChoraTerm (d + 3) (liftTerm 2 (var 0)) = true :=
    wellScoped_liftTerm 2 hvar0d1
  have hl1G : WellScopedChoraTerm (d + 1) (liftTerm 1 G) = true :=
    wellScoped_liftTerm 1 hG
  have hgTerm : WellScopedChoraTerm (d + 3) (liftTerm 2 (liftTerm 1 G)) = true :=
    wellScoped_liftTerm 2 hl1G
  have hkE : ∀ (yK yC yA : HigherObj M.Carrier) (kv : ℕ),
      yK = baseObj M (M.natEmbed kv) →
      ChoraEvalTerm M (liftTerm 2 (var 0)) hkTerm x
        (choraPushEnv yA (choraPushEnv yC (choraPushEnv yK env))) =
        baseObj M (M.natEmbed kv) := by
    intro yK yC yA kv hkv
    rw [eval_lift2 M (var 0) hkTerm yA yC x (choraPushEnv yK env) hvar0d1,
      choraEvalTerm_var_zero M yK x env hvar0d1]
    exact hkv
  have hcE : ∀ (yK yC yA : HigherObj M.Carrier) (cv : ℕ),
      yC = baseObj M (M.natEmbed cv) →
      ChoraEvalTerm M (var 1) hvar1d3 x
        (choraPushEnv yA (choraPushEnv yC (choraPushEnv yK env))) =
        baseObj M (M.natEmbed cv) := by
    intro yK yC yA cv hcv
    rw [choraEvalTerm_var_succ_auto M yA x (choraPushEnv yC (choraPushEnv yK env)) hvar1d3]
    exact hcv
  have haE : ∀ (yK yC yA : HigherObj M.Carrier) (av : ℕ),
      yA = baseObj M (M.natEmbed av) →
      ChoraEvalTerm M (var 0) hvar0d3 x
        (choraPushEnv yA (choraPushEnv yC (choraPushEnv yK env))) =
        baseObj M (M.natEmbed av) := by
    intro yK yC yA av hav
    exact hav
  have hgE : ∀ (yK yC yA : HigherObj M.Carrier),
      ChoraEvalTerm M (liftTerm 2 (liftTerm 1 G)) hgTerm x
        (choraPushEnv yA (choraPushEnv yC (choraPushEnv yK env))) =
        ChoraEvalTerm M G hG x env := by
    intro yK yC yA
    rw [eval_lift2 M (liftTerm 1 G) hgTerm yA yC x (choraPushEnv yK env) hl1G,
      eval_lift1 M G hl1G yK x env hG]
  unfold origSyntaxRuleF
  rw [forallF_eval_canon M trPred _ h h1 x env cEnv]
  constructor
  · intro H kv cv av hP
    let yK : HigherObj M.Carrier := baseObj M (M.natEmbed kv)
    let yC : HigherObj M.Carrier := baseObj M (M.natEmbed cv)
    let yA : HigherObj M.Carrier := baseObj M (M.natEmbed av)
    have H1 := H yK
    unfold origSyntaxRuleCKF at H1
    rw [forallF_eval_canon M trPred _ h1 h2 x (choraPushEnv yK env) cEnv] at H1
    have H2 := H1 yC
    rw [forallF_eval_canon M trPred _ h2 h3 x
      (choraPushEnv yC (choraPushEnv yK env)) cEnv] at H2
    have H3 := H2 yA
    rw [impF_eval_canon M trPred _ _ h3 hbody hmem x
      (choraPushEnv yA (choraPushEnv yC (choraPushEnv yK env))) cEnv] at H3
    have bodyE : ChoraEvalWith M trPred
        (B (liftTerm 2 (var 0)) (var 1) (var 0) (liftTerm 2 (liftTerm 1 G)))
        hbody x (choraPushEnv yA (choraPushEnv yC (choraPushEnv yK env))) cEnv :=
      (hB (liftTerm 2 (var 0)) (var 1) (var 0) (liftTerm 2 (liftTerm 1 G))
        hkTerm hvar1d3 hvar0d3 hgTerm hbody x _ cEnv (ChoraEvalTerm M G hG x env)
        (by rw [hgE])).2
        ⟨kv, cv, av, hkE yK yC yA kv rfl, hcE yK yC yA cv rfl,
          haE yK yC yA av rfl, hP⟩
    have memE := H3 bodyE
    have memR := (origSyntaxMemF_eval_nat M trPred (liftTerm 2 (var 0)) (var 1) (var 0)
      (liftTerm 2 (liftTerm 1 G)) hkTerm hvar1d3 hvar0d3 hgTerm hmem x _ cEnv kv cv av
      (hkE yK yC yA kv rfl) (hcE yK yC yA cv rfl) (haE yK yC yA av rfl)).1 memE
    rwa [hgE] at memR
  · intro S yK
    unfold origSyntaxRuleCKF
    rw [forallF_eval_canon M trPred _ h1 h2 x (choraPushEnv yK env) cEnv]
    intro yC
    rw [forallF_eval_canon M trPred _ h2 h3 x
      (choraPushEnv yC (choraPushEnv yK env)) cEnv]
    intro yA
    rw [impF_eval_canon M trPred _ _ h3 hbody hmem x
      (choraPushEnv yA (choraPushEnv yC (choraPushEnv yK env))) cEnv]
    intro bodyE
    rcases (hB (liftTerm 2 (var 0)) (var 1) (var 0) (liftTerm 2 (liftTerm 1 G))
      hkTerm hvar1d3 hvar0d3 hgTerm hbody x _ cEnv (ChoraEvalTerm M G hG x env)
      (by rw [hgE])).1 bodyE with ⟨kv, cv, av, hkEv, hcEv, haEv, hP⟩
    have hmemE : higherMem M (baseObj M (M.natEmbed (code3 kv cv av)))
        (ChoraEvalTerm M (liftTerm 2 (liftTerm 1 G)) hgTerm x
          (choraPushEnv yA (choraPushEnv yC (choraPushEnv yK env)))) := by
      rw [hgE]; exact S kv cv av hP
    exact (origSyntaxMemF_eval_nat M trPred (liftTerm 2 (var 0)) (var 1) (var 0)
      (liftTerm 2 (liftTerm 1 G)) hkTerm hvar1d3 hvar0d3 hgTerm hmem x _ cEnv kv cv av
      hkEv hcEv haEv).2 hmemE

/-! ## Public evaluations of the term rules -/

theorem origSyntaxVarRuleF_eval_nat (M : UniverseModel.{u})
    (trPred : HigherObj M.Carrier → HigherObj M.Carrier → Prop) {d : ℕ}
    (G : ChoraTerm) (hG : WellScopedChoraTerm d G = true)
    (h : WellScopedChora d 0 (origSyntaxVarRuleF.{u} G) = true)
    (x : HigherObj M.Carrier) (env : Fin d → HigherObj M.Carrier)
    (cEnv : Fin 0 → MetaClass M.Carrier) :
    ChoraEvalWith M trPred (origSyntaxVarRuleF.{u} G) h x env cEnv ↔
      ∀ kv cv av : ℕ, (kv = 0 ∧ av = 0 ∧
        ∃ iv sv : ℕ, OrigSymVarPred iv sv ∧ cv = origEncode [sv]) →
        higherMem M (baseObj M (M.natEmbed (code3 kv cv av)))
          (ChoraEvalTerm M G hG x env) := by
  unfold origSyntaxVarRuleF
  exact origSyntaxRuleF_eval_gen M trPred (origSyntaxNameBodyF.{u} origSymVarR)
    (fun kv cv av _ => kv = 0 ∧ av = 0 ∧
      ∃ iv sv : ℕ, OrigSymVarPred iv sv ∧ cv = origEncode [sv])
    (origSyntaxNameBodyF_eval_gen origSymVarR M trPred) G hG h x env cEnv

theorem origSyntaxConstRuleF_eval_nat (M : UniverseModel.{u})
    (trPred : HigherObj M.Carrier → HigherObj M.Carrier → Prop) {d : ℕ}
    (G : ChoraTerm) (hG : WellScopedChoraTerm d G = true)
    (h : WellScopedChora d 0 (origSyntaxConstRuleF.{u} G) = true)
    (x : HigherObj M.Carrier) (env : Fin d → HigherObj M.Carrier)
    (cEnv : Fin 0 → MetaClass M.Carrier) :
    ChoraEvalWith M trPred (origSyntaxConstRuleF.{u} G) h x env cEnv ↔
      ∀ kv cv av : ℕ, (kv = 0 ∧ av = 0 ∧
        ∃ iv sv : ℕ, OrigSymConstPred iv sv ∧ cv = origEncode [sv]) →
        higherMem M (baseObj M (M.natEmbed (code3 kv cv av)))
          (ChoraEvalTerm M G hG x env) := by
  unfold origSyntaxConstRuleF
  exact origSyntaxRuleF_eval_gen M trPred (origSyntaxNameBodyF.{u} origSymConstR)
    (fun kv cv av _ => kv = 0 ∧ av = 0 ∧
      ∃ iv sv : ℕ, OrigSymConstPred iv sv ∧ cv = origEncode [sv])
    (origSyntaxNameBodyF_eval_gen origSymConstR M trPred) G hG h x env cEnv

theorem origSyntaxUnivRuleF_eval_nat (M : UniverseModel.{u})
    (trPred : HigherObj M.Carrier → HigherObj M.Carrier → Prop) {d : ℕ}
    (G : ChoraTerm) (hG : WellScopedChoraTerm d G = true)
    (h : WellScopedChora d 0 (origSyntaxUnivRuleF.{u} G) = true)
    (x : HigherObj M.Carrier) (env : Fin d → HigherObj M.Carrier)
    (cEnv : Fin 0 → MetaClass M.Carrier) :
    ChoraEvalWith M trPred (origSyntaxUnivRuleF.{u} G) h x env cEnv ↔
      ∀ kv cv av : ℕ, (kv = 0 ∧ av = 0 ∧
        ∃ su sl sr : ℕ, ∃ C : List ℕ,
          OrigSymUnivPred su ∧ OrigSymLpPred sl ∧ OrigSymRpPred sr ∧
          higherMem M (baseObj M (M.natEmbed (code3 0 (origEncode C) 0)))
            (ChoraEvalTerm M G hG x env) ∧
          cv = origEncode ([su] ++ [sl] ++ C ++ [sr])) →
        higherMem M (baseObj M (M.natEmbed (code3 kv cv av)))
          (ChoraEvalTerm M G hG x env) := by
  unfold origSyntaxUnivRuleF
  exact origSyntaxRuleF_eval_gen M trPred
    (origSyntaxWrapBodyF.{u} origSymUnivR 0 origSyntaxTermChildF)
    (fun kv cv av gv => kv = 0 ∧ av = 0 ∧
      ∃ su sl sr : ℕ, ∃ C : List ℕ,
        OrigSymUnivPred su ∧ OrigSymLpPred sl ∧ OrigSymRpPred sr ∧
        higherMem M (baseObj M (M.natEmbed (code3 0 (origEncode C) 0))) gv ∧
        cv = origEncode ([su] ++ [sl] ++ C ++ [sr]))
    (origSyntaxWrapBodyF_eval_gen M trPred origSymUnivR 0 origSyntaxTermChildF 0
      (origSyntaxTermChildF_childEval M trPred)) G hG h x env cEnv

theorem origSyntaxThetaRuleF_eval_nat (M : UniverseModel.{u})
    (trPred : HigherObj M.Carrier → HigherObj M.Carrier → Prop) {d : ℕ}
    (G : ChoraTerm) (hG : WellScopedChoraTerm d G = true)
    (h : WellScopedChora d 0 (origSyntaxThetaRuleF.{u} G) = true)
    (x : HigherObj M.Carrier) (env : Fin d → HigherObj M.Carrier)
    (cEnv : Fin 0 → MetaClass M.Carrier) :
    ChoraEvalWith M trPred (origSyntaxThetaRuleF.{u} G) h x env cEnv ↔
      ∀ kv cv av : ℕ, (kv = 0 ∧ av = 0 ∧
        ∃ su sl sr : ℕ, ∃ C : List ℕ,
          OrigSymThetaPred su ∧ OrigSymLpPred sl ∧ OrigSymRpPred sr ∧
          higherMem M (baseObj M (M.natEmbed (code3 0 (origEncode C) 0)))
            (ChoraEvalTerm M G hG x env) ∧
          cv = origEncode ([su] ++ [sl] ++ C ++ [sr])) →
        higherMem M (baseObj M (M.natEmbed (code3 kv cv av)))
          (ChoraEvalTerm M G hG x env) := by
  unfold origSyntaxThetaRuleF
  exact origSyntaxRuleF_eval_gen M trPred
    (origSyntaxWrapBodyF.{u} origSymThetaR 0 origSyntaxTermChildF)
    (fun kv cv av gv => kv = 0 ∧ av = 0 ∧
      ∃ su sl sr : ℕ, ∃ C : List ℕ,
        OrigSymThetaPred su ∧ OrigSymLpPred sl ∧ OrigSymRpPred sr ∧
        higherMem M (baseObj M (M.natEmbed (code3 0 (origEncode C) 0))) gv ∧
        cv = origEncode ([su] ++ [sl] ++ C ++ [sr]))
    (origSyntaxWrapBodyF_eval_gen M trPred origSymThetaR 0 origSyntaxTermChildF 0
      (origSyntaxTermChildF_childEval M trPred)) G hG h x env cEnv

theorem origSyntaxFuncRuleF_eval_nat (M : UniverseModel.{u})
    (trPred : HigherObj M.Carrier → HigherObj M.Carrier → Prop) {d : ℕ}
    (G : ChoraTerm) (hG : WellScopedChoraTerm d G = true)
    (h : WellScopedChora d 0 (origSyntaxFuncRuleF.{u} G) = true)
    (x : HigherObj M.Carrier) (env : Fin d → HigherObj M.Carrier)
    (cEnv : Fin 0 → MetaClass M.Carrier) :
    ChoraEvalWith M trPred (origSyntaxFuncRuleF.{u} G) h x env cEnv ↔
      ∀ kv cv av : ℕ, (kv = 0 ∧ av = 0 ∧
        ∃ iv lv sv : ℕ, ∃ argsC : List ℕ,
          OrigSymFuncPred iv lv sv ∧
          higherMem M (baseObj M (M.natEmbed (code3 1 (origEncode argsC) lv)))
            (ChoraEvalTerm M G hG x env) ∧
          cv = origEncode ([sv] ++ argsC)) →
        higherMem M (baseObj M (M.natEmbed (code3 kv cv av)))
          (ChoraEvalTerm M G hG x env) := by
  unfold origSyntaxFuncRuleF
  exact origSyntaxRuleF_eval_gen M trPred
    (origSyntaxIdx3BodyF.{u} origSymFuncR 0)
    (fun kv cv av gv => kv = 0 ∧ av = 0 ∧
      ∃ iv lv sv : ℕ, ∃ argsC : List ℕ,
        OrigSymFuncPred iv lv sv ∧
        higherMem M (baseObj M (M.natEmbed (code3 1 (origEncode argsC) lv))) gv ∧
        cv = origEncode ([sv] ++ argsC))
    (origSyntaxIdx3BodyF_eval_gen origSymFuncR M trPred 0) G hG h x env cEnv

theorem origSyntaxNilRuleF_eval_nat (M : UniverseModel.{u})
    (trPred : HigherObj M.Carrier → HigherObj M.Carrier → Prop) {d : ℕ}
    (G : ChoraTerm) (hG : WellScopedChoraTerm d G = true)
    (h : WellScopedChora d 0 (origSyntaxNilRuleF G) = true)
    (x : HigherObj M.Carrier) (env : Fin d → HigherObj M.Carrier)
    (cEnv : Fin 0 → MetaClass M.Carrier) :
    ChoraEvalWith M trPred (origSyntaxNilRuleF G) h x env cEnv ↔
      higherMem M (baseObj M (M.natEmbed (code3 1 0 0)))
        (ChoraEvalTerm M G hG x env) := by
  unfold origSyntaxNilRuleF
  rw [origSyntaxRuleF_eval_gen M trPred
    origSyntaxNilBodyF
    (fun kv cv av _ => kv = 1 ∧ av = 0 ∧ cv = 0)
    (by
      intro e kind code arity g hk hc ha hg hws x env cEnv gv hgv
      exact origSyntaxNilBodyF_eval_gen M trPred kind code arity g hk hc ha hws
        x env cEnv gv) G hG h x env cEnv]
  constructor
  · intro H
    exact H 1 0 0 ⟨rfl, rfl, rfl⟩
  · intro H kv cv av hP
    rcases hP with ⟨rfl, rfl, rfl⟩
    exact H

theorem origSyntaxConsRuleF_eval_nat (M : UniverseModel.{u})
    (trPred : HigherObj M.Carrier → HigherObj M.Carrier → Prop) {d : ℕ}
    (G : ChoraTerm) (hG : WellScopedChoraTerm d G = true)
    (h : WellScopedChora d 0 (origSyntaxConsRuleF.{u} G) = true)
    (x : HigherObj M.Carrier) (env : Fin d → HigherObj M.Carrier)
    (cEnv : Fin 0 → MetaClass M.Carrier) :
    ChoraEvalWith M trPred (origSyntaxConsRuleF.{u} G) h x env cEnv ↔
      ∀ kv cv av : ℕ, (kv = 1 ∧
        ∃ sl sr tv tsv ℓ : ℕ, ∃ T tsC : List ℕ,
          OrigSymLpPred sl ∧ OrigSymRpPred sr ∧
          higherMem M (baseObj M (M.natEmbed (code3 0 tv 0)))
            (ChoraEvalTerm M G hG x env) ∧
          higherMem M (baseObj M (M.natEmbed (code3 1 tsv ℓ)))
            (ChoraEvalTerm M G hG x env) ∧
          av = ℓ + 1 ∧ cv = origEncode ([sl] ++ T ++ [sr] ++ tsC) ∧
          tv = origEncode T ∧ tsv = origEncode tsC) →
        higherMem M (baseObj M (M.natEmbed (code3 kv cv av)))
          (ChoraEvalTerm M G hG x env) := by
  unfold origSyntaxConsRuleF
  exact origSyntaxRuleF_eval_gen M trPred origSyntaxConsBodyF.{u}
    (fun kv cv av gv => kv = 1 ∧
      ∃ sl sr tv tsv ℓ : ℕ, ∃ T tsC : List ℕ,
        OrigSymLpPred sl ∧ OrigSymRpPred sr ∧
        higherMem M (baseObj M (M.natEmbed (code3 0 tv 0))) gv ∧
        higherMem M (baseObj M (M.natEmbed (code3 1 tsv ℓ))) gv ∧
        av = ℓ + 1 ∧ cv = origEncode ([sl] ++ T ++ [sr] ++ tsC) ∧
        tv = origEncode T ∧ tsv = origEncode tsC)
    (origSyntaxConsBodyF_eval_gen M trPred) G hG h x env cEnv
