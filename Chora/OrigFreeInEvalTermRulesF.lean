/-
Copyright (c) 2026 Project Chora. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Project Chora
-/
module

public import Chora.OrigFreeInEvalTermSemF

/-!
# Evaluation of the term and term-list free-in rules

The generic rule evaluation treats the body only through its `OrigBodyEval`
interface; the concrete rule evaluations are one-line instantiations.  Only
`var`, `univ`, `theta`, `func` (term group) and `cons` (list group) are covered
in this module.
-/
set_option linter.style.longLine false
set_option linter.unusedSimpArgs false
set_option linter.style.multiGoal false
set_option linter.style.numericProjections false
set_option linter.longDeclaration false
@[expose] public section

theorem origFreeInRuleF_eval_gen (M : UniverseModel.{u})
    (trPred : HigherObj M.Carrier → HigherObj M.Carrier → Prop) {d : ℕ}
    (B : ChoraTerm → ChoraTerm → ChoraTerm → ChoraTerm → ChoraFormula)
    (P : ℕ → ℕ → ℕ → HigherObj M.Carrier → Prop)
    (hB : OrigBodyEval M trPred B P)
    (G : ChoraTerm) (hG : WellScopedChoraTerm d G = true)
    (h : WellScopedChora d 0 (origFreeInRuleF B G) = true)
    (x : HigherObj M.Carrier) (env : Fin d → HigherObj M.Carrier)
    (cEnv : Fin 0 → MetaClass M.Carrier) :
    ChoraEvalWith M trPred (origFreeInRuleF B G) h x env cEnv ↔
      ∀ kv cv kk : ℕ, P kv cv kk (ChoraEvalTerm M G hG x env) →
        higherMem M (baseObj M (M.natEmbed (code3 kv cv kk)))
          (ChoraEvalTerm M G hG x env) := by
  have h1 : WellScopedChora (d + 1) 0
      (origFreeInRuleCKF B (var 0) (liftTerm 1 G)) = true := wf_forallF_body h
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
  unfold origFreeInRuleF
  rw [forallF_eval_canon M trPred _ h h1 x env cEnv]
  constructor
  · intro H kv cv kk hP
    let yK : HigherObj M.Carrier := baseObj M (M.natEmbed kv)
    let yC : HigherObj M.Carrier := baseObj M (M.natEmbed cv)
    let yA : HigherObj M.Carrier := baseObj M (M.natEmbed kk)
    have H1 := H yK
    unfold origFreeInRuleCKF at H1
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
        ⟨kv, cv, kk, hkE yK yC yA kv rfl, hcE yK yC yA cv rfl,
          haE yK yC yA kk rfl, hP⟩
    have memE := H3 bodyE
    have memR := (origSyntaxMemF_eval_nat M trPred (liftTerm 2 (var 0)) (var 1) (var 0)
      (liftTerm 2 (liftTerm 1 G)) hkTerm hvar1d3 hvar0d3 hgTerm hmem x _ cEnv kv cv kk
      (hkE yK yC yA kv rfl) (hcE yK yC yA cv rfl) (haE yK yC yA kk rfl)).1 memE
    rwa [hgE] at memR
  · intro S yK
    unfold origFreeInRuleCKF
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
      (by rw [hgE])).1 bodyE with ⟨kv, cv, kk, hkEv, hcEv, haEv, hP⟩
    have hmemE : higherMem M (baseObj M (M.natEmbed (code3 kv cv kk)))
        (ChoraEvalTerm M (liftTerm 2 (liftTerm 1 G)) hgTerm x
          (choraPushEnv yA (choraPushEnv yC (choraPushEnv yK env)))) := by
      rw [hgE]; exact S kv cv kk hP
    exact (origSyntaxMemF_eval_nat M trPred (liftTerm 2 (var 0)) (var 1) (var 0)
      (liftTerm 2 (liftTerm 1 G)) hkTerm hvar1d3 hvar0d3 hgTerm hmem x _ cEnv kv cv kk
      hkEv hcEv haEv).2 hmemE

/-! ## Public evaluations of the term and list free-in rules -/

theorem origFreeInVarRuleF_eval_nat (M : UniverseModel.{u})
    (trPred : HigherObj M.Carrier → HigherObj M.Carrier → Prop) {d : ℕ}
    (G : ChoraTerm) (hG : WellScopedChoraTerm d G = true)
    (h : WellScopedChora d 0 (origFreeInVarRuleF.{u} G) = true)
    (x : HigherObj M.Carrier) (env : Fin d → HigherObj M.Carrier)
    (cEnv : Fin 0 → MetaClass M.Carrier) :
    ChoraEvalWith M trPred (origFreeInVarRuleF.{u} G) h x env cEnv ↔
      ∀ kv cv kk : ℕ, OrigFreeInVarSem.{u} M kv cv kk (ChoraEvalTerm M G hG x env) →
        higherMem M (baseObj M (M.natEmbed (code3 kv cv kk)))
          (ChoraEvalTerm M G hG x env) := by
  unfold origFreeInVarRuleF
  exact origFreeInRuleF_eval_gen M trPred origFreeInVarBodyF.{u} (OrigFreeInVarSem.{u} M)
    (origFreeInVarBodyF_origBodyEval M trPred) G hG h x env cEnv

theorem origFreeInUnivRuleF_eval_nat (M : UniverseModel.{u})
    (trPred : HigherObj M.Carrier → HigherObj M.Carrier → Prop) {d : ℕ}
    (G : ChoraTerm) (hG : WellScopedChoraTerm d G = true)
    (h : WellScopedChora d 0 (origFreeInUnivRuleF.{u} G) = true)
    (x : HigherObj M.Carrier) (env : Fin d → HigherObj M.Carrier)
    (cEnv : Fin 0 → MetaClass M.Carrier) :
    ChoraEvalWith M trPred (origFreeInUnivRuleF.{u} G) h x env cEnv ↔
      ∀ kv cv kk : ℕ, OrigFreeInUnarySem.{u} M OrigSymUnivPred 0 0 kv cv kk
          (ChoraEvalTerm M G hG x env) →
        higherMem M (baseObj M (M.natEmbed (code3 kv cv kk)))
          (ChoraEvalTerm M G hG x env) := by
  unfold origFreeInUnivRuleF
  exact origFreeInRuleF_eval_gen M trPred
    (origFreeInUnaryBodyF.{u} origSymUnivR 0 (fun t kk gg => origFreeInMemNatF 0 t kk gg))
    (OrigFreeInUnarySem.{u} M OrigSymUnivPred 0 0)
    (origFreeInUnaryBodyF_origBodyEval M trPred origSymUnivR 0
      (fun t kk gg => origFreeInMemNatF 0 t kk gg)
      (fun tv kv gv => higherMem M (baseObj M (M.natEmbed (code3 0 tv kv))) gv)
      (origFreeInMemNatF_childEval M trPred 0)) G hG h x env cEnv

theorem origFreeInThetaRuleF_eval_nat (M : UniverseModel.{u})
    (trPred : HigherObj M.Carrier → HigherObj M.Carrier → Prop) {d : ℕ}
    (G : ChoraTerm) (hG : WellScopedChoraTerm d G = true)
    (h : WellScopedChora d 0 (origFreeInThetaRuleF.{u} G) = true)
    (x : HigherObj M.Carrier) (env : Fin d → HigherObj M.Carrier)
    (cEnv : Fin 0 → MetaClass M.Carrier) :
    ChoraEvalWith M trPred (origFreeInThetaRuleF.{u} G) h x env cEnv ↔
      ∀ kv cv kk : ℕ, OrigFreeInUnarySem.{u} M OrigSymThetaPred 0 0 kv cv kk
          (ChoraEvalTerm M G hG x env) →
        higherMem M (baseObj M (M.natEmbed (code3 kv cv kk)))
          (ChoraEvalTerm M G hG x env) := by
  unfold origFreeInThetaRuleF
  exact origFreeInRuleF_eval_gen M trPred
    (origFreeInUnaryBodyF.{u} origSymThetaR 0 (fun t kk gg => origFreeInMemNatF 0 t kk gg))
    (OrigFreeInUnarySem.{u} M OrigSymThetaPred 0 0)
    (origFreeInUnaryBodyF_origBodyEval M trPred origSymThetaR 0
      (fun t kk gg => origFreeInMemNatF 0 t kk gg)
      (fun tv kv gv => higherMem M (baseObj M (M.natEmbed (code3 0 tv kv))) gv)
      (origFreeInMemNatF_childEval M trPred 0)) G hG h x env cEnv

theorem origFreeInFuncRuleF_eval_nat (M : UniverseModel.{u})
    (trPred : HigherObj M.Carrier → HigherObj M.Carrier → Prop) {d : ℕ}
    (G : ChoraTerm) (hG : WellScopedChoraTerm d G = true)
    (h : WellScopedChora d 0 (origFreeInFuncRuleF.{u} G) = true)
    (x : HigherObj M.Carrier) (env : Fin d → HigherObj M.Carrier)
    (cEnv : Fin 0 → MetaClass M.Carrier) :
    ChoraEvalWith M trPred (origFreeInFuncRuleF.{u} G) h x env cEnv ↔
      ∀ kv cv kk : ℕ, OrigFreeInIdx3Sem.{u} M OrigSymFuncPred 0 1 kv cv kk
          (ChoraEvalTerm M G hG x env) →
        higherMem M (baseObj M (M.natEmbed (code3 kv cv kk)))
          (ChoraEvalTerm M G hG x env) := by
  unfold origFreeInFuncRuleF
  exact origFreeInRuleF_eval_gen M trPred
    (origFreeInIdx3BodyF.{u} origSymFuncR 0 1)
    (OrigFreeInIdx3Sem.{u} M OrigSymFuncPred 0 1)
    (origFreeInIdx3BodyF_origBodyEval origSymFuncR M trPred 0 1)
    G hG h x env cEnv

theorem origFreeInConsRuleF_eval_nat (M : UniverseModel.{u})
    (trPred : HigherObj M.Carrier → HigherObj M.Carrier → Prop) {d : ℕ}
    (G : ChoraTerm) (hG : WellScopedChoraTerm d G = true)
    (h : WellScopedChora d 0 (origFreeInConsRuleF.{u} G) = true)
    (x : HigherObj M.Carrier) (env : Fin d → HigherObj M.Carrier)
    (cEnv : Fin 0 → MetaClass M.Carrier) :
    ChoraEvalWith M trPred (origFreeInConsRuleF.{u} G) h x env cEnv ↔
      ∀ kv cv kk : ℕ, OrigFreeInConsSem.{u} M kv cv kk (ChoraEvalTerm M G hG x env) →
        higherMem M (baseObj M (M.natEmbed (code3 kv cv kk)))
          (ChoraEvalTerm M G hG x env) := by
  unfold origFreeInConsRuleF
  exact origFreeInRuleF_eval_gen M trPred origFreeInConsBodyF.{u} (OrigFreeInConsSem.{u} M)
    (origFreeInConsBodyF_origBodyEval M trPred) G hG h x env cEnv

theorem origFreeInTermRulesF_eval_nat (M : UniverseModel.{u})
    (trPred : HigherObj M.Carrier → HigherObj M.Carrier → Prop) {d : ℕ}
    (G : ChoraTerm) (hG : WellScopedChoraTerm d G = true)
    (h : WellScopedChora d 0 (origFreeInTermRulesF.{u} G) = true)
    (x : HigherObj M.Carrier) (env : Fin d → HigherObj M.Carrier)
    (cEnv : Fin 0 → MetaClass M.Carrier) :
    ChoraEvalWith M trPred (origFreeInTermRulesF.{u} G) h x env cEnv ↔
      (∀ kv cv kk : ℕ, OrigFreeInVarSem.{u} M kv cv kk
          (ChoraEvalTerm M G hG x env) →
        higherMem M (baseObj M (M.natEmbed (code3 kv cv kk)))
          (ChoraEvalTerm M G hG x env)) ∧
      (∀ kv cv kk : ℕ, OrigFreeInUnarySem.{u} M OrigSymUnivPred 0 0 kv cv kk
          (ChoraEvalTerm M G hG x env) →
        higherMem M (baseObj M (M.natEmbed (code3 kv cv kk)))
          (ChoraEvalTerm M G hG x env)) ∧
      (∀ kv cv kk : ℕ, OrigFreeInUnarySem.{u} M OrigSymThetaPred 0 0 kv cv kk
          (ChoraEvalTerm M G hG x env) →
        higherMem M (baseObj M (M.natEmbed (code3 kv cv kk)))
          (ChoraEvalTerm M G hG x env)) ∧
      (∀ kv cv kk : ℕ, OrigFreeInIdx3Sem.{u} M OrigSymFuncPred 0 1 kv cv kk
          (ChoraEvalTerm M G hG x env) →
        higherMem M (baseObj M (M.natEmbed (code3 kv cv kk)))
          (ChoraEvalTerm M G hG x env)) := by
  unfold origFreeInTermRulesF at h ⊢
  have hvar := wf_andF_left h
  have hrest := wf_andF_right h
  have hu := wf_andF_left hrest
  have hrest2 := wf_andF_right hrest
  have hth := wf_andF_left hrest2
  have hfunc := wf_andF_right hrest2
  rw [andF_eval_canon M trPred _ _ h hvar hrest x env cEnv]
  rw [andF_eval_canon M trPred _ _ hrest hu hrest2 x env cEnv]
  rw [andF_eval_canon M trPred _ _ hrest2 hth hfunc x env cEnv]
  rw [origFreeInVarRuleF_eval_nat M trPred G hG hvar x env cEnv]
  rw [origFreeInUnivRuleF_eval_nat M trPred G hG hu x env cEnv]
  rw [origFreeInThetaRuleF_eval_nat M trPred G hG hth x env cEnv]
  rw [origFreeInFuncRuleF_eval_nat M trPred G hG hfunc x env cEnv]

theorem origFreeInListRulesF_eval_nat (M : UniverseModel.{u})
    (trPred : HigherObj M.Carrier → HigherObj M.Carrier → Prop) {d : ℕ}
    (G : ChoraTerm) (hG : WellScopedChoraTerm d G = true)
    (h : WellScopedChora d 0 (origFreeInListRulesF.{u} G) = true)
    (x : HigherObj M.Carrier) (env : Fin d → HigherObj M.Carrier)
    (cEnv : Fin 0 → MetaClass M.Carrier) :
    ChoraEvalWith M trPred (origFreeInListRulesF.{u} G) h x env cEnv ↔
      ∀ kv cv kk : ℕ, OrigFreeInConsSem.{u} M kv cv kk
          (ChoraEvalTerm M G hG x env) →
        higherMem M (baseObj M (M.natEmbed (code3 kv cv kk)))
          (ChoraEvalTerm M G hG x env) := by
  unfold origFreeInListRulesF at h ⊢
  exact origFreeInConsRuleF_eval_nat M trPred G hG h x env cEnv

theorem origFreeInTermRulesF_eval (M : UniverseModel.{u})
    (trPred : HigherObj M.Carrier → HigherObj M.Carrier → Prop) {d : ℕ}
    (G : ChoraTerm) (hG : WellScopedChoraTerm d G = true)
    (h : WellScopedChora d 0 (origFreeInTermRulesF.{u} G) = true)
    (x : HigherObj M.Carrier) (env : Fin d → HigherObj M.Carrier)
    (cEnv : Fin 0 → MetaClass M.Carrier) :
    ChoraEvalWith M trPred (origFreeInTermRulesF.{u} G) h x env cEnv ↔
      (∀ kv cv kk : ℕ, OrigFreeInVarSem.{u} M kv cv kk
          (ChoraEvalTerm M G hG x env) →
        higherMem M (baseObj M (M.natEmbed (code3 kv cv kk)))
          (ChoraEvalTerm M G hG x env)) ∧
      (∀ kv cv kk : ℕ, OrigFreeInUnarySem.{u} M OrigSymUnivPred 0 0 kv cv kk
          (ChoraEvalTerm M G hG x env) →
        higherMem M (baseObj M (M.natEmbed (code3 kv cv kk)))
          (ChoraEvalTerm M G hG x env)) ∧
      (∀ kv cv kk : ℕ, OrigFreeInUnarySem.{u} M OrigSymThetaPred 0 0 kv cv kk
          (ChoraEvalTerm M G hG x env) →
        higherMem M (baseObj M (M.natEmbed (code3 kv cv kk)))
          (ChoraEvalTerm M G hG x env)) ∧
      (∀ kv cv kk : ℕ, OrigFreeInIdx3Sem.{u} M OrigSymFuncPred 0 1 kv cv kk
          (ChoraEvalTerm M G hG x env) →
        higherMem M (baseObj M (M.natEmbed (code3 kv cv kk)))
          (ChoraEvalTerm M G hG x env)) := by
  exact origFreeInTermRulesF_eval_nat M trPred G hG h x env cEnv

theorem origFreeInListRulesF_eval (M : UniverseModel.{u})
    (trPred : HigherObj M.Carrier → HigherObj M.Carrier → Prop) {d : ℕ}
    (G : ChoraTerm) (hG : WellScopedChoraTerm d G = true)
    (h : WellScopedChora d 0 (origFreeInListRulesF.{u} G) = true)
    (x : HigherObj M.Carrier) (env : Fin d → HigherObj M.Carrier)
    (cEnv : Fin 0 → MetaClass M.Carrier) :
    ChoraEvalWith M trPred (origFreeInListRulesF.{u} G) h x env cEnv ↔
      ∀ kv cv kk : ℕ, OrigFreeInConsSem.{u} M kv cv kk
          (ChoraEvalTerm M G hG x env) →
        higherMem M (baseObj M (M.natEmbed (code3 kv cv kk)))
          (ChoraEvalTerm M G hG x env) := by
  exact origFreeInListRulesF_eval_nat M trPred G hG h x env cEnv
