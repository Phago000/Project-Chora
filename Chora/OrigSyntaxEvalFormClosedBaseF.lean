/-
Copyright (c) 2026 Project Chora. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Project Chora
-/
module

public import Chora.OrigSyntaxEvalFormRulesF
public import Chora.OrigSyntaxEvalFormCodesF

/-!
# Rule evaluations extracted from a closed syntax graph
-/
set_option linter.style.longLine false
set_option linter.unusedSimpArgs false
set_option linter.style.multiGoal false
set_option linter.style.numericProjections false
set_option linter.longDeclaration false
@[expose] public section

/-- All constructor-rule evaluations of a closed graph. -/
structure OrigSyntaxRuleEvals (M : UniverseModel.{u})
    (trPred : HigherObj M.Carrier → HigherObj M.Carrier → Prop)
    (allowTheta : Bool) {d : ℕ} (G : ChoraTerm)
    (hG : WellScopedChoraTerm d G = true)
    (x : HigherObj M.Carrier) (env : Fin d → HigherObj M.Carrier)
    (cEnv : Fin 0 → MetaClass M.Carrier) : Prop where
  var : ChoraEvalWith M trPred (origSyntaxVarRuleF.{u} G)
    (origSyntaxVarRuleF_wellScoped hG) x env cEnv
  const : ChoraEvalWith M trPred (origSyntaxConstRuleF.{u} G)
    (origSyntaxConstRuleF_wellScoped hG) x env cEnv
  univ : ChoraEvalWith M trPred (origSyntaxUnivRuleF.{u} G)
    (origSyntaxUnivRuleF_wellScoped hG) x env cEnv
  theta : allowTheta = true → ChoraEvalWith M trPred (origSyntaxThetaRuleF.{u} G)
    (origSyntaxThetaRuleF_wellScoped hG) x env cEnv
  func : ChoraEvalWith M trPred (origSyntaxFuncRuleF.{u} G)
    (origSyntaxFuncRuleF_wellScoped hG) x env cEnv
  nil : ChoraEvalWith M trPred (origSyntaxNilRuleF G)
    (origSyntaxNilRuleF_wellScoped hG) x env cEnv
  cons : ChoraEvalWith M trPred (origSyntaxConsRuleF.{u} G)
    (origSyntaxConsRuleF_wellScoped hG) x env cEnv
  bot : ChoraEvalWith M trPred (origSyntaxBotRuleF.{u} G)
    (origSyntaxBotRuleF_wellScoped hG) x env cEnv
  mem : ChoraEvalWith M trPred (origSyntaxMemRuleF.{u} G)
    (origSyntaxMemRuleF_wellScoped hG) x env cEnv
  rel : ChoraEvalWith M trPred (origSyntaxRelRuleF.{u} G)
    (origSyntaxRelRuleF_wellScoped hG) x env cEnv
  neg : ChoraEvalWith M trPred (origSyntaxNegRuleF.{u} G)
    (origSyntaxNegRuleF_wellScoped hG) x env cEnv
  imp : ChoraEvalWith M trPred (origSyntaxImpRuleF.{u} G)
    (origSyntaxImpRuleF_wellScoped hG) x env cEnv
  ex : ChoraEvalWith M trPred (origSyntaxExRuleF.{u} G)
    (origSyntaxExRuleF_wellScoped hG) x env cEnv

theorem origSyntaxClosedF_ruleEvals (M : UniverseModel.{u})
    (trPred : HigherObj M.Carrier → HigherObj M.Carrier → Prop)
    (allowTheta : Bool) {d : ℕ} (G : ChoraTerm)
    (hG : WellScopedChoraTerm d G = true)
    (hws : WellScopedChora d 0 (origSyntaxClosedF.{u} allowTheta G) = true)
    (x : HigherObj M.Carrier) (env : Fin d → HigherObj M.Carrier)
    (cEnv : Fin 0 → MetaClass M.Carrier)
    (hE : ChoraEvalWith M trPred (origSyntaxClosedF.{u} allowTheta G) hws x env cEnv) :
    OrigSyntaxRuleEvals M trPred allowTheta G hG x env cEnv := by
  have hTermWs := wf_andF_left hws
  have hRestWs := wf_andF_right hws
  have hListWs := wf_andF_left hRestWs
  have hFormWs := wf_andF_right hRestWs
  have hE1 := (andF_eval_canon M trPred _ _ hws hTermWs hRestWs x env cEnv).1 hE
  rcases hE1 with ⟨hTermE, hE2⟩
  have hE2' := (andF_eval_canon M trPred _ _ hRestWs hListWs hFormWs x env cEnv).1 hE2
  rcases hE2' with ⟨hListE, hFormE⟩
  -- term rules
  have hTW := origSyntaxTermRulesF_wellScoped (allowTheta := allowTheta) hG
  have hvWs := wf_andF_left hTW
  have hr0 := wf_andF_right hTW
  have hcWs := wf_andF_left hr0
  have hr1 := wf_andF_right hr0
  have huWs := wf_andF_left hr1
  have hr2 := wf_andF_right hr1
  have hfWs := wf_andF_left hr2
  have hthWs := wf_andF_right hr2
  unfold origSyntaxTermRulesF at hTermE
  rw [andF_eval_canon M trPred _ _ hTW hvWs hr0 x env cEnv] at hTermE
  rcases hTermE with ⟨hVarE, hTermE2⟩
  rw [andF_eval_canon M trPred _ _ hr0 hcWs hr1 x env cEnv] at hTermE2
  rcases hTermE2 with ⟨hConstE, hTermE3⟩
  rw [andF_eval_canon M trPred _ _ hr1 huWs hr2 x env cEnv] at hTermE3
  rcases hTermE3 with ⟨hUnivE, hTermE4⟩
  rw [andF_eval_canon M trPred _ _ hr2 hfWs hthWs x env cEnv] at hTermE4
  rcases hTermE4 with ⟨hFuncE, hThetaE⟩
  -- list rules
  have hLW := origSyntaxListRulesF_wellScoped hG
  have hnWs := wf_andF_left hLW
  have hcoWs := wf_andF_right hLW
  unfold origSyntaxListRulesF at hListE
  rw [andF_eval_canon M trPred _ _ hLW hnWs hcoWs x env cEnv] at hListE
  rcases hListE with ⟨hNilE, hConsE⟩
  -- form rules
  have hFW := origSyntaxFormRulesF_wellScoped hG
  have hbWs := wf_andF_left hFW
  have hfr0 := wf_andF_right hFW
  have hmWs := wf_andF_left hfr0
  have hfr1 := wf_andF_right hfr0
  have hreWs := wf_andF_left hfr1
  have hfr2 := wf_andF_right hfr1
  have hneWs := wf_andF_left hfr2
  have hfr3 := wf_andF_right hfr2
  have himpWs := wf_andF_left hfr3
  have hexWs := wf_andF_right hfr3
  unfold origSyntaxFormRulesF at hFormE
  rw [andF_eval_canon M trPred _ _ hFW hbWs hfr0 x env cEnv] at hFormE
  rcases hFormE with ⟨hBotE, hFormE2⟩
  rw [andF_eval_canon M trPred _ _ hfr0 hmWs hfr1 x env cEnv] at hFormE2
  rcases hFormE2 with ⟨hMemE, hFormE3⟩
  rw [andF_eval_canon M trPred _ _ hfr1 hreWs hfr2 x env cEnv] at hFormE3
  rcases hFormE3 with ⟨hRelE, hFormE4⟩
  rw [andF_eval_canon M trPred _ _ hfr2 hneWs hfr3 x env cEnv] at hFormE4
  rcases hFormE4 with ⟨hNegE, hFormE5⟩
  rw [andF_eval_canon M trPred _ _ hfr3 himpWs hexWs x env cEnv] at hFormE5
  rcases hFormE5 with ⟨hImpE, hExE⟩
  refine ⟨hVarE, hConstE, hUnivE, ?_, hFuncE, hNilE, hConsE,
    hBotE, hMemE, hRelE, hNegE, hImpE, hExE⟩
  intro htrue
  subst htrue
  exact (choraEvalWith_proof_irrel M trPred (origSyntaxThetaRuleF.{u} G)
    hthWs (origSyntaxThetaRuleF_wellScoped hG) x env cEnv).1 hThetaE
