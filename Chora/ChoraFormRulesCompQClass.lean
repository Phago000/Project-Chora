/-
Copyright (c) 2026 Project Chora. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Project Chora
-/
module

public import Chora.ChoraFormRulesCompBase
public import Chora.ChoraFormRulesCompTagConseqFwd
public import Chora.ChoraFormRulesCompTagConseqRev

/-! # Evaluation of the class-existential closure rule -/

set_option linter.style.longLine false
set_option linter.unusedSimpArgs false
set_option linter.style.multiGoal false
set_option linter.longDeclaration false
@[expose] public section

universe u

theorem choraFormRuleQClassF_eval (M : UniverseModel.{u})
    (trPred : HigherObj M.Carrier → HigherObj M.Carrier → Prop) {dep : ℕ}
    (S : ChoraTerm)
    (hS : WellScopedChoraTerm dep S = true)
    (h : WellScopedChora dep 0 (choraFormRuleQClassF S) = true)
    (x : HigherObj M.Carrier) (env : Fin dep → HigherObj M.Carrier)
    (cEnv : Fin 0 → MetaClass M.Carrier) :
    ChoraEvalWith M trPred (choraFormRuleQClassF S) h x env cEnv ↔
      ChoraFormClosedQClass M (ChoraEvalTerm M S hS x env) := by
  have hExp : WellScopedChora dep 0 (choraFormRuleQClassF S) = true := h
  unfold choraFormRuleQClassF at hExp
  rw [choraEvalWith_proof_irrel M trPred (choraFormRuleQClassF S) h hExp x env cEnv]
  unfold choraFormRuleQClassF
  have hB1 := wf_forallF_body hExp
  have hB2 := wf_forallF_body hB1
  have hB3 := wf_forallF_body hB2
  have hB4 := wf_forallF_body hB3
  have hAntProof : WellScopedChora (dep + 4) 0
      (andF (stdNatF (var 1))
        (existsF (andF (succF (var 2) (var 0))
          (choraCode4MemF (var 4) (var 3) (var 0) (var 1)
            (liftTerm 5 S))))) = true := wf_impF_left hB4
  have hConsProof : WellScopedChora (dep + 4) 0
      (existsF (existsF
        (andF (taggedCodeF 9 (var 5) (var 1))
          (andF (succF (var 2) (var 0))
            (choraCode4MemF (var 1) (var 4) (var 3) (var 0)
              (liftTerm 6 S)))))) = true := wf_impF_right hB4
  have hS5 : WellScopedChoraTerm (dep + 5) (liftTerm 5 S) = true :=
    wellScoped_liftTerm 5 hS
  have hS6 : WellScopedChoraTerm (dep + 6) (liftTerm 6 S) = true :=
    wellScoped_liftTerm 6 hS
  have hStdP := wf_andF_left hAntProof
  have hExP := wf_andF_right hAntProof
  have hExBody := wf_existsF_body hExP
  have hSuccP := wf_andF_left hExBody
  have hCodeP := wf_andF_right hExBody
  have hv1_4 : WellScopedChoraTerm (dep + 4) (var 1) = true :=
    wellScoped_var (d := dep + 4) (k := 1) (by omega)
  have hv2_5 : WellScopedChoraTerm (dep + 5) (var 2) = true :=
    wellScoped_var (d := dep + 5) (k := 2) (by omega)
  have hv3_5 : WellScopedChoraTerm (dep + 5) (var 3) = true :=
    wellScoped_var (d := dep + 5) (k := 3) (by omega)
  have hv4_5 : WellScopedChoraTerm (dep + 5) (var 4) = true :=
    wellScoped_var (d := dep + 5) (k := 4) (by omega)
  have hv1_5 : WellScopedChoraTerm (dep + 5) (var 1) = true :=
    wellScoped_var (d := dep + 5) (k := 1) (by omega)
  have hv0_5 : WellScopedChoraTerm (dep + 5) (var 0) = true :=
    wellScoped_var (d := dep + 5) (by omega)
  rw [forallF_eval_canon2 M trPred _ hExp hB1 x env cEnv]
  simp only [forallF_eval_canon2 M trPred _ hB1 hB2]
  simp only [forallF_eval_canon2 M trPred _ hB2 hB3]
  simp only [forallF_eval_canon2 M trPred _ hB3 hB4]
  simp only [impF_eval M trPred]
  constructor
  · intro H c d cd l hmem
    let env4 : Fin (dep + 4) → HigherObj M.Carrier :=
      choraPushEnv (baseObj M (M.natEmbed l))
        (choraPushEnv (baseObj M (M.natEmbed cd))
          (choraPushEnv (baseObj M (M.natEmbed d))
            (choraPushEnv (baseObj M (M.natEmbed c)) env)))
    have hVar3 : ChoraEvalTerm M (var 3)
        (wellScoped_var (d := dep + 4) (k := 3) (by omega)) x env4 =
          baseObj M (M.natEmbed c) := by
      simp only [env4, choraEvalTerm_var_zero, choraEvalTerm_var_succ_auto]
    have hVar2 : ChoraEvalTerm M (var 2)
        (wellScoped_var (d := dep + 4) (k := 2) (by omega)) x env4 =
          baseObj M (M.natEmbed d) := by
      simp only [env4, choraEvalTerm_var_zero, choraEvalTerm_var_succ_auto]
    have hVar1 : ChoraEvalTerm M (var 1) hv1_4 x env4 =
          baseObj M (M.natEmbed cd) := by
      simp only [env4, choraEvalTerm_var_zero, choraEvalTerm_var_succ_auto]
    have hVar0 : ChoraEvalTerm M (var 0)
        (wellScoped_var (d := dep + 4) (by omega)) x env4 =
          baseObj M (M.natEmbed l) := by
      simp only [env4, choraEvalTerm_var_zero, choraEvalTerm_var_succ_auto]
    let env5 : Fin (dep + 5) → HigherObj M.Carrier :=
      choraPushEnv (baseObj M (M.natEmbed (cd + 1))) env4
    have hV2_5 : ChoraEvalTerm M (var 2) hv2_5 x env5 =
        baseObj M (M.natEmbed cd) := by
      have hstep := choraEvalTerm_var_succ_auto M (d := dep + 4) (k := 1)
        (baseObj M (M.natEmbed (cd + 1))) x env4 hv2_5
      have hp := choraEvalTerm_proof_irrel M (dep + 4) (var 1)
        (wellScoped_var_of_succ hv2_5) hv1_4 x env4
      exact hstep.trans (hp.trans hVar1)
    have hV0_5 : ChoraEvalTerm M (var 0) hv0_5 x env5 =
        baseObj M (M.natEmbed (cd + 1)) := by
      simp only [env5, choraEvalTerm_var_zero]
    have hV4_5 : ChoraEvalTerm M (var 4) hv4_5 x env5 =
        baseObj M (M.natEmbed c) := by
      have hstep := choraEvalTerm_var_succ_auto M (d := dep + 4) (k := 3)
        (baseObj M (M.natEmbed (cd + 1))) x env4 hv4_5
      have hp := choraEvalTerm_proof_irrel M (dep + 4) (var 3)
        (wellScoped_var_of_succ hv4_5)
        (wellScoped_var (d := dep + 4) (k := 3) (by omega)) x env4
      exact hstep.trans (hp.trans hVar3)
    have hV3_5 : ChoraEvalTerm M (var 3) hv3_5 x env5 =
        baseObj M (M.natEmbed d) := by
      have hstep := choraEvalTerm_var_succ_auto M (d := dep + 4) (k := 2)
        (baseObj M (M.natEmbed (cd + 1))) x env4 hv3_5
      have hp := choraEvalTerm_proof_irrel M (dep + 4) (var 2)
        (wellScoped_var_of_succ hv3_5)
        (wellScoped_var (d := dep + 4) (k := 2) (by omega)) x env4
      exact hstep.trans (hp.trans hVar2)
    have hV1_5 : ChoraEvalTerm M (var 1) hv1_5 x env5 =
        baseObj M (M.natEmbed l) := by
      have hstep := choraEvalTerm_var_succ_auto M (d := dep + 4) (k := 0)
        (baseObj M (M.natEmbed (cd + 1))) x env4 hv1_5
      have hp := choraEvalTerm_proof_irrel M (dep + 4) (var 0)
        (wellScoped_var_of_succ hv1_5)
        (wellScoped_var (d := dep + 4) (by omega)) x env4
      exact hstep.trans (hp.trans hVar0)
    have hStdE : ChoraEvalWith M trPred (stdNatF (var 1))
        hStdP x env4 cEnv :=
      (stdNatF_eval M trPred (var 1) hStdP hv1_4 x env4 cEnv).2 ⟨cd, hVar1⟩
    have hExE : ChoraEvalWith M trPred
        (existsF (andF (succF (var 2) (var 0))
          (choraCode4MemF (var 4) (var 3) (var 0) (var 1)
            (liftTerm 5 S)))) hExP x env4 cEnv := by
      apply (existsF_eval_canon M trPred _ hExP hExBody x env4 cEnv).2
      refine ⟨baseObj M (M.natEmbed (cd + 1)), ?_⟩
      rw [andF_eval_canonical M trPred (succF (var 2) (var 0))
        _ hSuccP hCodeP x env5 cEnv]
      constructor
      · apply (succF_eval_nat_left M trPred (var 2) (var 0)
          hSuccP hv2_5 hv0_5 x env5 cEnv cd hV2_5).2
        exact hV0_5
      · apply (choraCode4MemF_eval M trPred (var 4) (var 3) (var 0) (var 1)
          (liftTerm 5 S) hv4_5 hv3_5 hv0_5 hv1_5 hS5 hCodeP x env5 cEnv).2
        refine ⟨c, d, cd + 1, l, code4 c d (cd + 1) l,
          hV4_5, hV3_5, hV0_5, hV1_5, rfl, ?_⟩
        simp only [env5, env4, choraEvalTerm_liftTerm_succ,
          choraEvalTerm_liftTerm_zero_auto,
          choraEvalTerm_proof_irrel M dep S _ hS]
        exact hmem
    have hAnt : ChoraEvalWith M trPred
        (andF (stdNatF (var 1))
          (existsF (andF (succF (var 2) (var 0))
            (choraCode4MemF (var 4) (var 3) (var 0) (var 1)
              (liftTerm 5 S))))) hAntProof x env4 cEnv :=
      (andF_eval_canonical M trPred (stdNatF (var 1)) _ hStdP hExP
        x env4 cEnv).2 ⟨hStdE, hExE⟩
    have hConsEval := H (baseObj M (M.natEmbed c)) (baseObj M (M.natEmbed d))
      (baseObj M (M.natEmbed cd)) (baseObj M (M.natEmbed l)) hAnt
    rcases (choraFormTagConseq_eval_forward M trPred (dep := dep)
      (S6 := liftTerm 6 S) (tag := 9) hS6 hConsProof x env cEnv c d cd l)
      hConsEval with ⟨c', l', hc'eq, hl'eq, hmem'⟩
    simp only [choraEvalTerm_liftTerm_succ, choraEvalTerm_liftTerm_zero_auto,
      choraEvalTerm_proof_irrel M dep S _ hS] at hmem'
    rw [hc'eq, hl'eq] at hmem'
    exact hmem'
  · intro Hclosed cVal dVal cdVal lVal hAntEval
    let env4 : Fin (dep + 4) → HigherObj M.Carrier :=
      choraPushEnv lVal
        (choraPushEnv cdVal
          (choraPushEnv dVal
            (choraPushEnv cVal env)))
    have hAntEval' : ChoraEvalWith M trPred
        (andF (stdNatF (var 1))
          (existsF (andF (succF (var 2) (var 0))
            (choraCode4MemF (var 4) (var 3) (var 0) (var 1)
              (liftTerm 5 S))))) hAntProof x env4 cEnv := hAntEval
    have hVar3 : ChoraEvalTerm M (var 3)
        (wellScoped_var (d := dep + 4) (k := 3) (by omega)) x env4 = cVal := by
      simp only [env4, choraEvalTerm_var_zero, choraEvalTerm_var_succ_auto]
    have hVar2 : ChoraEvalTerm M (var 2)
        (wellScoped_var (d := dep + 4) (k := 2) (by omega)) x env4 = dVal := by
      simp only [env4, choraEvalTerm_var_zero, choraEvalTerm_var_succ_auto]
    have hVar1 : ChoraEvalTerm M (var 1) hv1_4 x env4 = cdVal := by
      simp only [env4, choraEvalTerm_var_zero, choraEvalTerm_var_succ_auto]
    have hVar0 : ChoraEvalTerm M (var 0)
        (wellScoped_var (d := dep + 4) (by omega)) x env4 = lVal := by
      simp only [env4, choraEvalTerm_var_zero, choraEvalTerm_var_succ_auto]
    rcases (andF_eval_canonical M trPred (stdNatF (var 1)) _ hStdP hExP
      x env4 cEnv).1 hAntEval' with ⟨hStdEval, hExEval⟩
    rcases (stdNatF_eval M trPred (var 1) hStdP hv1_4 x env4 cEnv).1 hStdEval with
      ⟨cn, hcnE⟩
    have hCdVal : cdVal = baseObj M (M.natEmbed cn) :=
      hVar1.symm.trans hcnE
    rw [existsF_eval_canon M trPred _ hExP hExBody x env4 cEnv] at hExEval
    rcases hExEval with ⟨cd'Val, hBodyEval⟩
    let env5 : Fin (dep + 5) → HigherObj M.Carrier := choraPushEnv cd'Val env4
    rw [andF_eval_canonical M trPred (succF (var 2) (var 0))
      _ hSuccP hCodeP x env5 cEnv] at hBodyEval
    rcases hBodyEval with ⟨hSuccEval, hCodeEval⟩
    have hV2_5 : ChoraEvalTerm M (var 2) hv2_5 x env5 = cdVal := by
      have hstep := choraEvalTerm_var_succ_auto M (d := dep + 4) (k := 1)
        cd'Val x env4 hv2_5
      have hp := choraEvalTerm_proof_irrel M (dep + 4) (var 1)
        (wellScoped_var_of_succ hv2_5) hv1_4 x env4
      exact hstep.trans (hp.trans hVar1)
    have hV0_5 : ChoraEvalTerm M (var 0) hv0_5 x env5 = cd'Val := by
      simp only [env5, choraEvalTerm_var_zero]
    have hV2_5' : ChoraEvalTerm M (var 2) hv2_5 x env5 =
        baseObj M (M.natEmbed cn) := hV2_5.trans hCdVal
    have hSuccRes := (succF_eval_nat_left M trPred (var 2) (var 0)
      hSuccP hv2_5 hv0_5 x env5 cEnv cn hV2_5').1 hSuccEval
    have hCd'Val : cd'Val = baseObj M (M.natEmbed (cn + 1)) :=
      hV0_5.symm.trans hSuccRes
    have hV4_5 : ChoraEvalTerm M (var 4) hv4_5 x env5 = cVal := by
      have hstep := choraEvalTerm_var_succ_auto M (d := dep + 4) (k := 3)
        cd'Val x env4 hv4_5
      have hp := choraEvalTerm_proof_irrel M (dep + 4) (var 3)
        (wellScoped_var_of_succ hv4_5)
        (wellScoped_var (d := dep + 4) (k := 3) (by omega)) x env4
      exact hstep.trans (hp.trans hVar3)
    have hV3_5 : ChoraEvalTerm M (var 3) hv3_5 x env5 = dVal := by
      have hstep := choraEvalTerm_var_succ_auto M (d := dep + 4) (k := 2)
        cd'Val x env4 hv3_5
      have hp := choraEvalTerm_proof_irrel M (dep + 4) (var 2)
        (wellScoped_var_of_succ hv3_5)
        (wellScoped_var (d := dep + 4) (k := 2) (by omega)) x env4
      exact hstep.trans (hp.trans hVar2)
    have hV1_5 : ChoraEvalTerm M (var 1) hv1_5 x env5 = lVal := by
      have hstep := choraEvalTerm_var_succ_auto M (d := dep + 4) (k := 0)
        cd'Val x env4 hv1_5
      have hp := choraEvalTerm_proof_irrel M (dep + 4) (var 0)
        (wellScoped_var_of_succ hv1_5)
        (wellScoped_var (d := dep + 4) (by omega)) x env4
      exact hstep.trans (hp.trans hVar0)
    rcases (choraCode4MemF_eval M trPred (var 4) (var 3) (var 0) (var 1)
      (liftTerm 5 S) hv4_5 hv3_5 hv0_5 hv1_5 hS5 hCodeP x env5 cEnv).1
        hCodeEval with
      ⟨cv, dv, cdv, lv, pv, hcE, hdE, hcdE, hlE, hcodeEq, hmemS⟩
    have hcVal : cVal = baseObj M (M.natEmbed cv) :=
      hV4_5.symm.trans hcE
    have hdVal : dVal = baseObj M (M.natEmbed dv) :=
      hV3_5.symm.trans hdE
    have hcdv : cdv = cn + 1 := by
      have heq := (hcdE.symm.trans hV0_5).trans hCd'Val
      exact M.natEmbed_inj (baseObj_injective M heq)
    have hlVal : lVal = baseObj M (M.natEmbed lv) :=
      hV1_5.symm.trans hlE
    simp only [env5, env4, choraEvalTerm_liftTerm_succ,
      choraEvalTerm_liftTerm_zero_auto,
      choraEvalTerm_proof_irrel M dep S _ hS] at hmemS
    rw [← hcodeEq, hcdv] at hmemS
    have hclosedMem := Hclosed cv dv cn lv hmemS
    have hConsBase := choraFormTagConseq_eval_reverse M trPred (dep := dep)
      (S6 := liftTerm 6 S) (tag := 9) hS6 hConsProof x env cEnv cv dv cn lv
    have hConsBaseEval : ChoraEvalWith M trPred
        (existsF (existsF
          (andF (taggedCodeF 9 (var 5) (var 1))
            (andF (succF (var 2) (var 0))
              (choraCode4MemF (var 1) (var 4) (var 3) (var 0)
                (liftTerm 6 S))))))
        hConsProof x
        (choraPushEnv (baseObj M (M.natEmbed lv))
          (choraPushEnv (baseObj M (M.natEmbed cn))
            (choraPushEnv (baseObj M (M.natEmbed dv))
              (choraPushEnv (baseObj M (M.natEmbed cv)) env)))) cEnv := by
      apply hConsBase
      refine ⟨1 + Nat.pair 9 cv, lv + 1, rfl, rfl, ?_⟩
      simp only [choraEvalTerm_liftTerm_succ, choraEvalTerm_liftTerm_zero_auto,
        choraEvalTerm_proof_irrel M dep S _ hS]
      exact hclosedMem
    simpa only [env4, hcVal, hdVal, hCdVal, hlVal] using hConsBaseEval
