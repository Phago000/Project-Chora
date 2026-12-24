/-
Copyright (c) 2026 Project Chora. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Project Chora
-/
module

public import Chora.OrigFreeInEvalTermRulesF
public import Chora.OrigFreeInEvalFormBinBodyF
public import Chora.OrigFreeInEvalFormExBodyF

/-!
# Evaluation of the formula free-in rules

The five formula rules `mem`, `rel`, `neg`, `imp`, `ex` are evaluated by
instantiating the generic `origFreeInRuleF_eval_gen` interface with the
already-proved body evaluations.  The red-team sibling guards are kept in the
semantic predicates: `mem` guards the other term, `imp` guards the other
formula, `rel` guards the argument list syntax with matching arity and free-in
of `argsCode`, `ex` keeps the inequality `k ≠ i` and child free-in of kind 2,
and `neg` keeps unary child free-in of kind 2.
-/
set_option linter.style.longLine false
set_option linter.unusedSimpArgs false
set_option linter.style.multiGoal false
set_option linter.style.numericProjections false
set_option linter.longDeclaration false
@[expose] public section

theorem origFreeInMemRuleF_eval_nat (M : UniverseModel.{u})
    (trPred : HigherObj M.Carrier → HigherObj M.Carrier → Prop) {d : ℕ}
    (G : ChoraTerm) (hG : WellScopedChoraTerm d G = true)
    (h : WellScopedChora d 0 (origFreeInMemRuleF.{u} G) = true)
    (x : HigherObj M.Carrier) (env : Fin d → HigherObj M.Carrier)
    (cEnv : Fin 0 → MetaClass M.Carrier) :
    ChoraEvalWith M trPred (origFreeInMemRuleF.{u} G) h x env cEnv ↔
      ∀ kv cv kk : ℕ, OrigFreeInMemSem.{u} M kv cv kk (ChoraEvalTerm M G hG x env) →
        higherMem M (baseObj M (M.natEmbed (code3 kv cv kk)))
          (ChoraEvalTerm M G hG x env) := by
  unfold origFreeInMemRuleF
  exact origFreeInRuleF_eval_gen M trPred
    (origFreeInBinBodyF.{u} origSymMemR 2
      (fun t kk gg => origFreeInMemNatF 0 t kk gg)
      (fun t => origSyntaxGuardZeroF.{u} 0 t))
    (OrigFreeInMemSem.{u} M)
    (origFreeInBinBodyF_origBodyEval origSymMemR M trPred 2 0
      (fun t => origSyntaxGuardZeroF.{u} 0 t) OrigFreeInTermGuard
      (origSyntaxGuardZeroF_zeroGuardEval M trPred)
      (by intro e t ht; exact origSyntaxGuardZeroF_wellScoped ht))
    G hG h x env cEnv

theorem origFreeInRelRuleF_eval_nat (M : UniverseModel.{u})
    (trPred : HigherObj M.Carrier → HigherObj M.Carrier → Prop) {d : ℕ}
    (G : ChoraTerm) (hG : WellScopedChoraTerm d G = true)
    (h : WellScopedChora d 0 (origFreeInRelRuleF.{u} G) = true)
    (x : HigherObj M.Carrier) (env : Fin d → HigherObj M.Carrier)
    (cEnv : Fin 0 → MetaClass M.Carrier) :
    ChoraEvalWith M trPred (origFreeInRelRuleF.{u} G) h x env cEnv ↔
      ∀ kv cv kk : ℕ, OrigFreeInRelSem.{u} M kv cv kk (ChoraEvalTerm M G hG x env) →
        higherMem M (baseObj M (M.natEmbed (code3 kv cv kk)))
          (ChoraEvalTerm M G hG x env) := by
  unfold origFreeInRelRuleF
  exact origFreeInRuleF_eval_gen M trPred
    (origFreeInIdx3BodyF.{u} origSymRelR 2 1)
    (OrigFreeInRelSem.{u} M)
    (origFreeInIdx3BodyF_origBodyEval origSymRelR M trPred 2 1)
    G hG h x env cEnv

theorem origFreeInNegRuleF_eval_nat (M : UniverseModel.{u})
    (trPred : HigherObj M.Carrier → HigherObj M.Carrier → Prop) {d : ℕ}
    (G : ChoraTerm) (hG : WellScopedChoraTerm d G = true)
    (h : WellScopedChora d 0 (origFreeInNegRuleF.{u} G) = true)
    (x : HigherObj M.Carrier) (env : Fin d → HigherObj M.Carrier)
    (cEnv : Fin 0 → MetaClass M.Carrier) :
    ChoraEvalWith M trPred (origFreeInNegRuleF.{u} G) h x env cEnv ↔
      ∀ kv cv kk : ℕ, OrigFreeInNegSem.{u} M kv cv kk (ChoraEvalTerm M G hG x env) →
        higherMem M (baseObj M (M.natEmbed (code3 kv cv kk)))
          (ChoraEvalTerm M G hG x env) := by
  unfold origFreeInNegRuleF
  exact origFreeInRuleF_eval_gen M trPred
    (origFreeInUnaryBodyF.{u} origSymNegR 2
      (fun t kk gg => origFreeInMemNatF 2 t kk gg))
    (OrigFreeInNegSem.{u} M)
    (origFreeInUnaryBodyF_origBodyEval M trPred origSymNegR 2
      (fun t kk gg => origFreeInMemNatF 2 t kk gg)
      (fun tv kv gv => higherMem M (baseObj M (M.natEmbed (code3 2 tv kv))) gv)
      (origFreeInMemNatF_childEval M trPred 2))
    G hG h x env cEnv

theorem origFreeInImpRuleF_eval_nat (M : UniverseModel.{u})
    (trPred : HigherObj M.Carrier → HigherObj M.Carrier → Prop) {d : ℕ}
    (G : ChoraTerm) (hG : WellScopedChoraTerm d G = true)
    (h : WellScopedChora d 0 (origFreeInImpRuleF.{u} G) = true)
    (x : HigherObj M.Carrier) (env : Fin d → HigherObj M.Carrier)
    (cEnv : Fin 0 → MetaClass M.Carrier) :
    ChoraEvalWith M trPred (origFreeInImpRuleF.{u} G) h x env cEnv ↔
      ∀ kv cv kk : ℕ, OrigFreeInImpSem.{u} M kv cv kk (ChoraEvalTerm M G hG x env) →
        higherMem M (baseObj M (M.natEmbed (code3 kv cv kk)))
          (ChoraEvalTerm M G hG x env) := by
  unfold origFreeInImpRuleF
  exact origFreeInRuleF_eval_gen M trPred
    (origFreeInBinBodyF.{u} origSymImpR 2
      (fun t kk gg => origFreeInMemNatF 2 t kk gg)
      (fun t => origSyntaxGuardZeroF.{u} 2 t))
    (OrigFreeInImpSem.{u} M)
    (origFreeInBinBodyF_origBodyEval origSymImpR M trPred 2 2
      (fun t => origSyntaxGuardZeroF.{u} 2 t) OrigFreeInFormGuard
      (origSyntaxGuardZeroF_twoGuardEval M trPred)
      (by intro e t ht; exact origSyntaxGuardZeroF_wellScoped ht))
    G hG h x env cEnv

theorem origFreeInExRuleF_eval_nat (M : UniverseModel.{u})
    (trPred : HigherObj M.Carrier → HigherObj M.Carrier → Prop) {d : ℕ}
    (G : ChoraTerm) (hG : WellScopedChoraTerm d G = true)
    (h : WellScopedChora d 0 (origFreeInExRuleF.{u} G) = true)
    (x : HigherObj M.Carrier) (env : Fin d → HigherObj M.Carrier)
    (cEnv : Fin 0 → MetaClass M.Carrier) :
    ChoraEvalWith M trPred (origFreeInExRuleF.{u} G) h x env cEnv ↔
      ∀ kv cv kk : ℕ, OrigFreeInExSem.{u} M kv cv kk (ChoraEvalTerm M G hG x env) →
        higherMem M (baseObj M (M.natEmbed (code3 kv cv kk)))
          (ChoraEvalTerm M G hG x env) := by
  unfold origFreeInExRuleF
  exact origFreeInRuleF_eval_gen M trPred origFreeInExBodyF.{u} (OrigFreeInExSem.{u} M)
    (origFreeInExBodyF_origBodyEval M trPred) G hG h x env cEnv

theorem origFreeInFormRulesF_eval_nat (M : UniverseModel.{u})
    (trPred : HigherObj M.Carrier → HigherObj M.Carrier → Prop) {d : ℕ}
    (G : ChoraTerm) (hG : WellScopedChoraTerm d G = true)
    (h : WellScopedChora d 0 (origFreeInFormRulesF.{u} G) = true)
    (x : HigherObj M.Carrier) (env : Fin d → HigherObj M.Carrier)
    (cEnv : Fin 0 → MetaClass M.Carrier) :
    ChoraEvalWith M trPred (origFreeInFormRulesF.{u} G) h x env cEnv ↔
      (∀ kv cv kk : ℕ, OrigFreeInMemSem.{u} M kv cv kk
          (ChoraEvalTerm M G hG x env) →
        higherMem M (baseObj M (M.natEmbed (code3 kv cv kk)))
          (ChoraEvalTerm M G hG x env)) ∧
      (∀ kv cv kk : ℕ, OrigFreeInRelSem.{u} M kv cv kk
          (ChoraEvalTerm M G hG x env) →
        higherMem M (baseObj M (M.natEmbed (code3 kv cv kk)))
          (ChoraEvalTerm M G hG x env)) ∧
      (∀ kv cv kk : ℕ, OrigFreeInNegSem.{u} M kv cv kk
          (ChoraEvalTerm M G hG x env) →
        higherMem M (baseObj M (M.natEmbed (code3 kv cv kk)))
          (ChoraEvalTerm M G hG x env)) ∧
      (∀ kv cv kk : ℕ, OrigFreeInImpSem.{u} M kv cv kk
          (ChoraEvalTerm M G hG x env) →
        higherMem M (baseObj M (M.natEmbed (code3 kv cv kk)))
          (ChoraEvalTerm M G hG x env)) ∧
      (∀ kv cv kk : ℕ, OrigFreeInExSem.{u} M kv cv kk
          (ChoraEvalTerm M G hG x env) →
        higherMem M (baseObj M (M.natEmbed (code3 kv cv kk)))
          (ChoraEvalTerm M G hG x env)) := by
  unfold origFreeInFormRulesF at h ⊢
  have hMem := wf_andF_left h
  have hrest := wf_andF_right h
  have hRel := wf_andF_left hrest
  have hrest2 := wf_andF_right hrest
  have hNeg := wf_andF_left hrest2
  have hrest3 := wf_andF_right hrest2
  have hImp := wf_andF_left hrest3
  have hEx := wf_andF_right hrest3
  rw [andF_eval_canon M trPred _ _ h hMem hrest x env cEnv]
  rw [andF_eval_canon M trPred _ _ hrest hRel hrest2 x env cEnv]
  rw [andF_eval_canon M trPred _ _ hrest2 hNeg hrest3 x env cEnv]
  rw [andF_eval_canon M trPred _ _ hrest3 hImp hEx x env cEnv]
  rw [origFreeInMemRuleF_eval_nat M trPred G hG hMem x env cEnv]
  rw [origFreeInRelRuleF_eval_nat M trPred G hG hRel x env cEnv]
  rw [origFreeInNegRuleF_eval_nat M trPred G hG hNeg x env cEnv]
  rw [origFreeInImpRuleF_eval_nat M trPred G hG hImp x env cEnv]
  rw [origFreeInExRuleF_eval_nat M trPred G hG hEx x env cEnv]

theorem origFreeInFormRulesF_eval (M : UniverseModel.{u})
    (trPred : HigherObj M.Carrier → HigherObj M.Carrier → Prop) {d : ℕ}
    (G : ChoraTerm) (hG : WellScopedChoraTerm d G = true)
    (h : WellScopedChora d 0 (origFreeInFormRulesF.{u} G) = true)
    (x : HigherObj M.Carrier) (env : Fin d → HigherObj M.Carrier)
    (cEnv : Fin 0 → MetaClass M.Carrier) :
    ChoraEvalWith M trPred (origFreeInFormRulesF.{u} G) h x env cEnv ↔
      (∀ kv cv kk : ℕ, OrigFreeInMemSem.{u} M kv cv kk
          (ChoraEvalTerm M G hG x env) →
        higherMem M (baseObj M (M.natEmbed (code3 kv cv kk)))
          (ChoraEvalTerm M G hG x env)) ∧
      (∀ kv cv kk : ℕ, OrigFreeInRelSem.{u} M kv cv kk
          (ChoraEvalTerm M G hG x env) →
        higherMem M (baseObj M (M.natEmbed (code3 kv cv kk)))
          (ChoraEvalTerm M G hG x env)) ∧
      (∀ kv cv kk : ℕ, OrigFreeInNegSem.{u} M kv cv kk
          (ChoraEvalTerm M G hG x env) →
        higherMem M (baseObj M (M.natEmbed (code3 kv cv kk)))
          (ChoraEvalTerm M G hG x env)) ∧
      (∀ kv cv kk : ℕ, OrigFreeInImpSem.{u} M kv cv kk
          (ChoraEvalTerm M G hG x env) →
        higherMem M (baseObj M (M.natEmbed (code3 kv cv kk)))
          (ChoraEvalTerm M G hG x env)) ∧
      (∀ kv cv kk : ℕ, OrigFreeInExSem.{u} M kv cv kk
          (ChoraEvalTerm M G hG x env) →
        higherMem M (baseObj M (M.natEmbed (code3 kv cv kk)))
          (ChoraEvalTerm M G hG x env)) := by
  exact origFreeInFormRulesF_eval_nat M trPred G hG h x env cEnv
