/-
Copyright (c) 2026 Project Chora. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Project Chora
-/
module

public import Chora.OrigSyntaxEvalFormValidFormF

/-!
# Closure of the canonical syntax class
-/
set_option linter.style.longLine false
set_option linter.unusedSimpArgs false
set_option linter.style.multiGoal false
set_option linter.style.numericProjections false
set_option linter.longDeclaration false
@[expose] public section

theorem origSyntaxTrueF_eval (M : UniverseModel.{u})
    (trPred : HigherObj M.Carrier → HigherObj M.Carrier → Prop) {d : ℕ}
    (h : WellScopedChora d 0 origSyntaxTrueF = true)
    (x : HigherObj M.Carrier) (env : Fin d → HigherObj M.Carrier)
    (cEnv : Fin 0 → MetaClass M.Carrier) :
    ChoraEvalWith M trPred origSyntaxTrueF h x env cEnv := by
  unfold origSyntaxTrueF
  change ChoraEvalTerm M ChoraTerm.x _ x env = ChoraEvalTerm M ChoraTerm.x _ x env
  exact choraEvalTerm_proof_irrel M d ChoraTerm.x _ _ x env

theorem origSyntaxGoodG_ruleEvals (M : UniverseModel.{u})
    (trPred : HigherObj M.Carrier → HigherObj M.Carrier → Prop)
    (allowTheta : Bool) {d : ℕ} (x : HigherObj M.Carrier)
    (env : Fin d → HigherObj M.Carrier) (cEnv : Fin 0 → MetaClass M.Carrier) :
    OrigSyntaxRuleEvals M trPred allowTheta (var 0)
      (wellScoped_var (d := d + 1) (by omega)) x
      (choraPushEnv (origSyntaxGoodG M allowTheta) env) cEnv := by
  let G0 : HigherObj M.Carrier := origSyntaxGoodG M allowTheta
  have hG0 : WellScopedChoraTerm (d + 1) (var 0) = true :=
    wellScoped_var (d := d + 1) (by omega)
  have memGood : ∀ (kv cv av : ℕ), OrigSyntaxValid allowTheta kv cv av →
      higherMem M (baseObj M (M.natEmbed (code3 kv cv av)))
        (ChoraEvalTerm M (var 0) hG0 x (choraPushEnv G0 env)) := by
    intro kv cv av hV
    rw [choraEvalTerm_var_zero M G0 x env hG0]
    exact (origSyntaxGoodG_mem_iff M allowTheta kv cv av).2 hV
  have hVnil : OrigSyntaxValid allowTheta 1 0 0 := by
    refine Or.inr (Or.inl ⟨rfl, .nil, ?_, ?_, rfl⟩)
    · intro _; rfl
    · simp [origSyntaxListCode, toTokensTermList, origEncode, origEncodeProd]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact (origSyntaxVarRuleF_eval_nat M trPred (var 0) hG0
      (origSyntaxVarRuleF_wellScoped hG0) x _ cEnv).2
      (by intro kv cv av hP; exact memGood kv cv av (origSyntaxValid_var M trPred allowTheta hP))
  · exact (origSyntaxConstRuleF_eval_nat M trPred (var 0) hG0
      (origSyntaxConstRuleF_wellScoped hG0) x _ cEnv).2
      (by intro kv cv av hP; exact memGood kv cv av (origSyntaxValid_const M trPred allowTheta hP))
  · exact (origSyntaxUnivRuleF_eval_nat M trPred (var 0) hG0
      (origSyntaxUnivRuleF_wellScoped hG0) x _ cEnv).2
      (by intro kv cv av hP; exact memGood kv cv av (origSyntaxValid_univ M trPred allowTheta hP))
  · intro htrue
    exact (origSyntaxThetaRuleF_eval_nat M trPred (var 0) hG0
      (origSyntaxThetaRuleF_wellScoped hG0) x _ cEnv).2
      (by intro kv cv av hP; exact memGood kv cv av (origSyntaxValid_theta M trPred htrue hP))
  · exact (origSyntaxFuncRuleF_eval_nat M trPred (var 0) hG0
      (origSyntaxFuncRuleF_wellScoped hG0) x _ cEnv).2
      (by intro kv cv av hP; exact memGood kv cv av (origSyntaxValid_func M trPred allowTheta hP))
  · exact (origSyntaxNilRuleF_eval_nat M trPred (var 0) hG0
      (origSyntaxNilRuleF_wellScoped hG0) x _ cEnv).2 (memGood 1 0 0 hVnil)
  · exact (origSyntaxConsRuleF_eval_nat M trPred (var 0) hG0
      (origSyntaxConsRuleF_wellScoped hG0) x _ cEnv).2
      (by intro kv cv av hP; exact memGood kv cv av (origSyntaxValid_cons M trPred allowTheta hP))
  · exact (origSyntaxBotRuleF_eval_nat M trPred (var 0) hG0
      (origSyntaxBotRuleF_wellScoped hG0) x _ cEnv).2
      (by intro kv cv av hP; exact memGood kv cv av (origSyntaxValid_bot M trPred allowTheta hP))
  · exact (origSyntaxMemRuleF_eval_nat M trPred (var 0) hG0
      (origSyntaxMemRuleF_wellScoped hG0) x _ cEnv).2
      (by intro kv cv av hP; exact memGood kv cv av (origSyntaxValid_mem M trPred allowTheta hP))
  · exact (origSyntaxRelRuleF_eval_nat M trPred (var 0) hG0
      (origSyntaxRelRuleF_wellScoped hG0) x _ cEnv).2
      (by intro kv cv av hP; exact memGood kv cv av (origSyntaxValid_rel M trPred allowTheta hP))
  · exact (origSyntaxNegRuleF_eval_nat M trPred (var 0) hG0
      (origSyntaxNegRuleF_wellScoped hG0) x _ cEnv).2
      (by intro kv cv av hP; exact memGood kv cv av (origSyntaxValid_neg M trPred allowTheta hP))
  · exact (origSyntaxImpRuleF_eval_nat M trPred (var 0) hG0
      (origSyntaxImpRuleF_wellScoped hG0) x _ cEnv).2
      (by intro kv cv av hP; exact memGood kv cv av (origSyntaxValid_imp M trPred allowTheta hP))
  · exact (origSyntaxExRuleF_eval_nat M trPred (var 0) hG0
      (origSyntaxExRuleF_wellScoped hG0) x _ cEnv).2
      (by intro kv cv av hP; exact memGood kv cv av (origSyntaxValid_ex M trPred allowTheta hP))

theorem origSyntaxClosedF_of_ruleEvals_true (M : UniverseModel.{u})
    (trPred : HigherObj M.Carrier → HigherObj M.Carrier → Prop)
    {d : ℕ} (G : ChoraTerm) (hG : WellScopedChoraTerm d G = true)
    {allowTheta : Bool} (htrue : allowTheta = true)
    (hws : WellScopedChora d 0 (origSyntaxClosedF.{u} allowTheta G) = true)
    (x : HigherObj M.Carrier) (env : Fin d → HigherObj M.Carrier)
    (cEnv : Fin 0 → MetaClass M.Carrier)
    (rules : OrigSyntaxRuleEvals M trPred allowTheta G hG x env cEnv) :
    ChoraEvalWith M trPred (origSyntaxClosedF.{u} allowTheta G) hws x env cEnv := by
  subst htrue
  unfold origSyntaxClosedF at hws ⊢
  have hTermWs := wf_andF_left hws
  have hRestWs := wf_andF_right hws
  have hListWs := wf_andF_left hRestWs
  have hFormWs := wf_andF_right hRestWs
  have hTermE : ChoraEvalWith M trPred (origSyntaxTermRulesF.{u} true G) hTermWs x env cEnv := by
    unfold origSyntaxTermRulesF
    have hv := wf_andF_left hTermWs
    have hr0 := wf_andF_right hTermWs
    have hc := wf_andF_left hr0
    have hr1 := wf_andF_right hr0
    have hu := wf_andF_left hr1
    have hr2 := wf_andF_right hr1
    have hf := wf_andF_left hr2
    have hth := wf_andF_right hr2
    rw [andF_eval_canon M trPred _ _ hTermWs hv hr0 x env cEnv]
    refine ⟨rules.var, ?_⟩
    rw [andF_eval_canon M trPred _ _ hr0 hc hr1 x env cEnv]
    refine ⟨rules.const, ?_⟩
    rw [andF_eval_canon M trPred _ _ hr1 hu hr2 x env cEnv]
    refine ⟨rules.univ, ?_⟩
    rw [andF_eval_canon M trPred _ _ hr2 hf hth x env cEnv]
    refine ⟨rules.func, ?_⟩
    exact (choraEvalWith_proof_irrel M trPred (origSyntaxThetaRuleF.{u} G) hth
      (origSyntaxThetaRuleF_wellScoped hG) x env cEnv).1 (rules.theta rfl)
  have hListE : ChoraEvalWith M trPred (origSyntaxListRulesF G) hListWs x env cEnv := by
    unfold origSyntaxListRulesF
    have hn := wf_andF_left hListWs
    have hc := wf_andF_right hListWs
    rw [andF_eval_canon M trPred _ _ hListWs hn hc x env cEnv]
    exact ⟨rules.nil, rules.cons⟩
  have hFormE : ChoraEvalWith M trPred (origSyntaxFormRulesF.{u} G) hFormWs x env cEnv := by
    unfold origSyntaxFormRulesF
    have hb := wf_andF_left hFormWs
    have fr0 := wf_andF_right hFormWs
    have hm := wf_andF_left fr0
    have fr1 := wf_andF_right fr0
    have hre := wf_andF_left fr1
    have fr2 := wf_andF_right fr1
    have hne := wf_andF_left fr2
    have fr3 := wf_andF_right fr2
    have himp := wf_andF_left fr3
    have hex := wf_andF_right fr3
    rw [andF_eval_canon M trPred _ _ hFormWs hb fr0 x env cEnv]
    refine ⟨rules.bot, ?_⟩
    rw [andF_eval_canon M trPred _ _ fr0 hm fr1 x env cEnv]
    refine ⟨rules.mem, ?_⟩
    rw [andF_eval_canon M trPred _ _ fr1 hre fr2 x env cEnv]
    refine ⟨rules.rel, ?_⟩
    rw [andF_eval_canon M trPred _ _ fr2 hne fr3 x env cEnv]
    refine ⟨rules.neg, ?_⟩
    rw [andF_eval_canon M trPred _ _ fr3 himp hex x env cEnv]
    exact ⟨rules.imp, rules.ex⟩
  rw [andF_eval_canon M trPred _ _ hws hTermWs hRestWs x env cEnv]
  refine ⟨hTermE, ?_⟩
  rw [andF_eval_canon M trPred _ _ hRestWs hListWs hFormWs x env cEnv]
  exact ⟨hListE, hFormE⟩

theorem origSyntaxClosedF_of_ruleEvals_false (M : UniverseModel.{u})
    (trPred : HigherObj M.Carrier → HigherObj M.Carrier → Prop)
    {d : ℕ} (G : ChoraTerm) (hG : WellScopedChoraTerm d G = true)
    {allowTheta : Bool} (hfalse : allowTheta = false)
    (hws : WellScopedChora d 0 (origSyntaxClosedF.{u} allowTheta G) = true)
    (x : HigherObj M.Carrier) (env : Fin d → HigherObj M.Carrier)
    (cEnv : Fin 0 → MetaClass M.Carrier)
    (rules : OrigSyntaxRuleEvals M trPred allowTheta G hG x env cEnv) :
    ChoraEvalWith M trPred (origSyntaxClosedF.{u} allowTheta G) hws x env cEnv := by
  subst hfalse
  unfold origSyntaxClosedF at hws ⊢
  have hTermWs := wf_andF_left hws
  have hRestWs := wf_andF_right hws
  have hListWs := wf_andF_left hRestWs
  have hFormWs := wf_andF_right hRestWs
  have hTermE : ChoraEvalWith M trPred (origSyntaxTermRulesF.{u} false G) hTermWs x env cEnv := by
    unfold origSyntaxTermRulesF
    have hv := wf_andF_left hTermWs
    have hr0 := wf_andF_right hTermWs
    have hc := wf_andF_left hr0
    have hr1 := wf_andF_right hr0
    have hu := wf_andF_left hr1
    have hr2 := wf_andF_right hr1
    have hf := wf_andF_left hr2
    have hth := wf_andF_right hr2
    rw [andF_eval_canon M trPred _ _ hTermWs hv hr0 x env cEnv]
    refine ⟨rules.var, ?_⟩
    rw [andF_eval_canon M trPred _ _ hr0 hc hr1 x env cEnv]
    refine ⟨rules.const, ?_⟩
    rw [andF_eval_canon M trPred _ _ hr1 hu hr2 x env cEnv]
    refine ⟨rules.univ, ?_⟩
    rw [andF_eval_canon M trPred _ _ hr2 hf hth x env cEnv]
    refine ⟨rules.func, ?_⟩
    exact origSyntaxTrueF_eval M trPred hth x env cEnv
  have hListE : ChoraEvalWith M trPred (origSyntaxListRulesF G) hListWs x env cEnv := by
    unfold origSyntaxListRulesF
    have hn := wf_andF_left hListWs
    have hc := wf_andF_right hListWs
    rw [andF_eval_canon M trPred _ _ hListWs hn hc x env cEnv]
    exact ⟨rules.nil, rules.cons⟩
  have hFormE : ChoraEvalWith M trPred (origSyntaxFormRulesF.{u} G) hFormWs x env cEnv := by
    unfold origSyntaxFormRulesF
    have hb := wf_andF_left hFormWs
    have fr0 := wf_andF_right hFormWs
    have hm := wf_andF_left fr0
    have fr1 := wf_andF_right fr0
    have hre := wf_andF_left fr1
    have fr2 := wf_andF_right fr1
    have hne := wf_andF_left fr2
    have fr3 := wf_andF_right fr2
    have himp := wf_andF_left fr3
    have hex := wf_andF_right fr3
    rw [andF_eval_canon M trPred _ _ hFormWs hb fr0 x env cEnv]
    refine ⟨rules.bot, ?_⟩
    rw [andF_eval_canon M trPred _ _ fr0 hm fr1 x env cEnv]
    refine ⟨rules.mem, ?_⟩
    rw [andF_eval_canon M trPred _ _ fr1 hre fr2 x env cEnv]
    refine ⟨rules.rel, ?_⟩
    rw [andF_eval_canon M trPred _ _ fr2 hne fr3 x env cEnv]
    refine ⟨rules.neg, ?_⟩
    rw [andF_eval_canon M trPred _ _ fr3 himp hex x env cEnv]
    exact ⟨rules.imp, rules.ex⟩
  rw [andF_eval_canon M trPred _ _ hws hTermWs hRestWs x env cEnv]
  refine ⟨hTermE, ?_⟩
  rw [andF_eval_canon M trPred _ _ hRestWs hListWs hFormWs x env cEnv]
  exact ⟨hListE, hFormE⟩

theorem origSyntaxGoodG_closed (M : UniverseModel.{u})
    (trPred : HigherObj M.Carrier → HigherObj M.Carrier → Prop)
    (allowTheta : Bool) {d : ℕ} (x : HigherObj M.Carrier)
    (env : Fin d → HigherObj M.Carrier) (cEnv : Fin 0 → MetaClass M.Carrier) :
    ChoraEvalWith M trPred (origSyntaxClosedF.{u} allowTheta (var 0))
      (origSyntaxClosedF_wellScoped (d := d + 1)
        (wellScoped_var (d := d + 1) (by omega)))
      x (choraPushEnv (origSyntaxGoodG M allowTheta) env) cEnv := by
  let G0 : HigherObj M.Carrier := origSyntaxGoodG M allowTheta
  have hG0 : WellScopedChoraTerm (d + 1) (var 0) = true :=
    wellScoped_var (d := d + 1) (by omega)
  have rules := origSyntaxGoodG_ruleEvals M trPred allowTheta x env cEnv
  by_cases h : allowTheta = true
  · exact origSyntaxClosedF_of_ruleEvals_true M trPred (var 0) hG0 h
      (origSyntaxClosedF_wellScoped (d := d + 1) hG0) x
      (choraPushEnv G0 env) cEnv rules
  · have hf : allowTheta = false := by cases allowTheta <;> simp_all
    exact origSyntaxClosedF_of_ruleEvals_false M trPred (var 0) hG0 hf
      (origSyntaxClosedF_wellScoped (d := d + 1) hG0) x
      (choraPushEnv G0 env) cEnv rules
