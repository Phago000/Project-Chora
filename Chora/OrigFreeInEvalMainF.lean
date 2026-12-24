/-
Copyright (c) 2026 Project Chora. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Project Chora
-/
module

public import Chora.OrigFreeInEvalMainMemsF

/-!
# Evaluation of the free-in closure
-/
set_option linter.style.longLine false
set_option linter.unusedSimpArgs false
set_option linter.style.multiGoal false
set_option linter.style.numericProjections false
set_option linter.longDeclaration false
@[expose] public section

theorem origFreeInF_eval_nat (M : UniverseModel.{u})
    (trPred : HigherObj M.Carrier → HigherObj M.Carrier → Prop) {d : ℕ}
    (kind code k : ChoraTerm) (hk : WellScopedChoraTerm d kind = true)
    (hc : WellScopedChoraTerm d code = true) (hkey : WellScopedChoraTerm d k = true)
    (h : WellScopedChora d 0 (origFreeInF.{u} kind code k) = true)
    (x : HigherObj M.Carrier) (env : Fin d → HigherObj M.Carrier)
    (cEnv : Fin 0 → MetaClass M.Carrier) (kv cv kk : ℕ)
    (hke : ChoraEvalTerm M kind hk x env = baseObj M (M.natEmbed kv))
    (hce : ChoraEvalTerm M code hc x env = baseObj M (M.natEmbed cv))
    (hkkE : ChoraEvalTerm M k hkey x env = baseObj M (M.natEmbed kk)) :
    ChoraEvalWith M trPred (origFreeInF.{u} kind code k) h x env cEnv ↔
      (kv = 0 ∧ ∃ t : OrigTerm, cv = origSyntaxTermCode t ∧ kk ∈ freeVarsTerm t) ∨
      (kv = 1 ∧ ∃ ts : OrigTermList, cv = origSyntaxListCode ts ∧ kk ∈ freeVarsTermList ts) ∨
      (kv = 2 ∧ ∃ P : OrigFormula, cv = origMetaCode P ∧ kk ∈ freeVars P) := by
  unfold origFreeInF at h ⊢
  have hkind := wf_andF_left h
  have hrest := wf_andF_right h
  have hcode := wf_andF_left hrest
  have hrest2 := wf_andF_right hrest
  have hkeyws := wf_andF_left hrest2
  have hforall := wf_andF_right hrest2
  have hImp := wf_forallF_body hforall
  have hClosedWs := wf_impF_left hImp
  have hMemWs := wf_impF_right hImp
  rw [andF_eval_canon M trPred _ _ h hkind hrest x env cEnv]
  rw [andF_eval_canon M trPred _ _ hrest hcode hrest2 x env cEnv]
  rw [andF_eval_canon M trPred _ _ hrest2 hkeyws hforall x env cEnv]
  constructor
  · rintro ⟨_, _, _, hforallE⟩
    have hImpE := (forallF_eval_canon M trPred _ hforall hImp x env cEnv).1 hforallE
    have hImpApp := hImpE (origFreeInGoodG M)
    have hImpF := (impF_eval_canon M trPred _ _ hImp hClosedWs hMemWs x
      (choraPushEnv (origFreeInGoodG M) env) cEnv).1 hImpApp
    have hClosedAt := (choraEvalWith_proof_irrel M trPred
      (origFreeInClosedF.{u} (var 0)) hClosedWs
      (origFreeInClosedF_wellScoped (d := d + 1)
        (wellScoped_var (d := d + 1) (by omega)))
      x (choraPushEnv (origFreeInGoodG M) env) cEnv).2
      (origFreeInGoodG_closed M trPred x env cEnv)
    have hMemE := hImpF hClosedAt
    have hvar0 : WellScopedChoraTerm (d + 1) (var 0) = true :=
      wellScoped_var (d := d + 1) (by omega)
    have hlk := wellScoped_liftTerm 1 hk
    have hlc := wellScoped_liftTerm 1 hc
    have hlkey := wellScoped_liftTerm 1 hkey
    have hkEv : ChoraEvalTerm M (liftTerm 1 kind) hlk x
        (choraPushEnv (origFreeInGoodG M) env) = baseObj M (M.natEmbed kv) := by
      rw [eval_lift1 M kind hlk _ x env hk, hke]
    have hcEv : ChoraEvalTerm M (liftTerm 1 code) hlc x
        (choraPushEnv (origFreeInGoodG M) env) = baseObj M (M.natEmbed cv) := by
      rw [eval_lift1 M code hlc _ x env hc, hce]
    have hkkeyEv : ChoraEvalTerm M (liftTerm 1 k) hlkey x
        (choraPushEnv (origFreeInGoodG M) env) = baseObj M (M.natEmbed kk) := by
      rw [eval_lift1 M k hlkey _ x env hkey, hkkE]
    have hmem := (origSyntaxMemF_eval_nat M trPred (liftTerm 1 kind) (liftTerm 1 code)
      (liftTerm 1 k) (var 0) hlk hlc hlkey hvar0 hMemWs x
      (choraPushEnv (origFreeInGoodG M) env) cEnv kv cv kk hkEv hcEv hkkeyEv).1 hMemE
    rw [choraEvalTerm_var_zero M (origFreeInGoodG M) x env hvar0] at hmem
    exact (origFreeInGoodG_mem_iff M kv cv kk).1 hmem
  · intro hV
    refine ⟨?_, ?_, ?_, ?_⟩
    · exact (stdNatF_eval M trPred kind hkind hk x env cEnv).2 ⟨kv, hke⟩
    · exact (stdNatF_eval M trPred code hcode hc x env cEnv).2 ⟨cv, hce⟩
    · exact (stdNatF_eval M trPred k hkeyws hkey x env cEnv).2 ⟨kk, hkkE⟩
    · rw [forallF_eval_canon M trPred _ hforall hImp x env cEnv]
      intro G
      rw [impF_eval_canon M trPred _ _ hImp hClosedWs hMemWs x
        (choraPushEnv G env) cEnv]
      intro hClosedE
      have hGterm : WellScopedChoraTerm (d + 1) (var 0) = true :=
        wellScoped_var (d := d + 1) (by omega)
      have rules := origFreeInClosedF_ruleEvals M trPred (var 0) hGterm hClosedWs x
        (choraPushEnv G env) cEnv hClosedE
      have hmem := origFreeInValid_closed_mem M trPred (var 0) hGterm hClosedWs x
        (choraPushEnv G env) cEnv hClosedE hV
      have hlk := wellScoped_liftTerm 1 hk
      have hlc := wellScoped_liftTerm 1 hc
      have hlkey := wellScoped_liftTerm 1 hkey
      have hkEv : ChoraEvalTerm M (liftTerm 1 kind) hlk x (choraPushEnv G env) =
          baseObj M (M.natEmbed kv) := by
        rw [eval_lift1 M kind hlk G x env hk, hke]
      have hcEv : ChoraEvalTerm M (liftTerm 1 code) hlc x (choraPushEnv G env) =
          baseObj M (M.natEmbed cv) := by
        rw [eval_lift1 M code hlc G x env hc, hce]
      have hkkeyEv : ChoraEvalTerm M (liftTerm 1 k) hlkey x (choraPushEnv G env) =
          baseObj M (M.natEmbed kk) := by
        rw [eval_lift1 M k hlkey G x env hkey, hkkE]
      exact (origSyntaxMemF_eval_nat M trPred (liftTerm 1 kind) (liftTerm 1 code)
        (liftTerm 1 k) (var 0) hlk hlc hlkey hGterm hMemWs x
        (choraPushEnv G env) cEnv kv cv kk hkEv hcEv hkkeyEv).2 hmem

theorem origFreeInF_eval (M : UniverseModel.{u})
    (trPred : HigherObj M.Carrier → HigherObj M.Carrier → Prop) {d : ℕ}
    (kind code k : ChoraTerm) (hk : WellScopedChoraTerm d kind = true)
    (hc : WellScopedChoraTerm d code = true) (hkey : WellScopedChoraTerm d k = true)
    (h : WellScopedChora d 0 (origFreeInF.{u} kind code k) = true)
    (x : HigherObj M.Carrier) (env : Fin d → HigherObj M.Carrier)
    (cEnv : Fin 0 → MetaClass M.Carrier) (kv cv kk : ℕ)
    (hke : ChoraEvalTerm M kind hk x env = baseObj M (M.natEmbed kv))
    (hce : ChoraEvalTerm M code hc x env = baseObj M (M.natEmbed cv))
    (hkkE : ChoraEvalTerm M k hkey x env = baseObj M (M.natEmbed kk)) :
    ChoraEvalWith M trPred (origFreeInF.{u} kind code k) h x env cEnv ↔
      (kv = 0 ∧ ∃ t : OrigTerm, cv = origSyntaxTermCode t ∧ kk ∈ freeVarsTerm t) ∨
      (kv = 1 ∧ ∃ ts : OrigTermList, cv = origSyntaxListCode ts ∧ kk ∈ freeVarsTermList ts) ∨
      (kv = 2 ∧ ∃ P : OrigFormula, cv = origMetaCode P ∧ kk ∈ freeVars P) :=
  origFreeInF_eval_nat M trPred kind code k hk hc hkey h x env cEnv kv cv kk hke hce hkkE
