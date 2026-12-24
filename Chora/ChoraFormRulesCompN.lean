/-
Copyright (c) 2026 Project Chora. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Project Chora
-/
module

public import Chora.ChoraFormRulesCompBase
public import Chora.ChoraFormRulesCompNConseqFwd
public import Chora.ChoraFormRulesCompNConseqRev

/-! # Evaluation of the negation closure rule -/

set_option linter.style.longLine false
set_option linter.unusedSimpArgs false
set_option linter.style.multiGoal false
@[expose] public section

universe u

theorem choraFormRuleNF_eval (M : UniverseModel.{u})
    (trPred : HigherObj M.Carrier → HigherObj M.Carrier → Prop) {dep : ℕ}
    (S : ChoraTerm)
    (hS : WellScopedChoraTerm dep S = true)
    (h : WellScopedChora dep 0 (choraFormRuleNF S) = true)
    (x : HigherObj M.Carrier) (env : Fin dep → HigherObj M.Carrier)
    (cEnv : Fin 0 → MetaClass M.Carrier) :
    ChoraEvalWith M trPred (choraFormRuleNF S) h x env cEnv ↔
      ChoraFormClosedN M (ChoraEvalTerm M S hS x env) := by
  have hExp : WellScopedChora dep 0 (choraFormRuleNF S) = true := h
  unfold choraFormRuleNF at hExp
  rw [choraEvalWith_proof_irrel M trPred (choraFormRuleNF S) h hExp x env cEnv]
  unfold choraFormRuleNF
  have hB1 := wf_forallF_body hExp
  have hB2 := wf_forallF_body hB1
  have hB3 := wf_forallF_body hB2
  have hB4 := wf_forallF_body hB3
  have hAntProof : WellScopedChora (dep + 4) 0
      (choraCode4MemF (var 3) (var 2) (var 1) (var 0) (liftTerm 4 S)) = true :=
    wf_impF_left hB4
  have hConsProof : WellScopedChora (dep + 4) 0
      (existsF (existsF
        (andF (taggedCodeF 6 (var 5) (var 1))
          (andF (succF (var 2) (var 0))
            (choraCode4MemF (var 1) (var 4) (var 3) (var 0)
              (liftTerm 6 S)))))) = true :=
    wf_impF_right hB4
  have hS4 : WellScopedChoraTerm (dep + 4) (liftTerm 4 S) = true :=
    wellScoped_liftTerm 4 hS
  have hS6 : WellScopedChoraTerm (dep + 6) (liftTerm 6 S) = true :=
    wellScoped_liftTerm 6 hS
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
    have hVar1 : ChoraEvalTerm M (var 1)
        (wellScoped_var (d := dep + 4) (k := 1) (by omega)) x env4 =
          baseObj M (M.natEmbed cd) := by
      simp only [env4, choraEvalTerm_var_zero, choraEvalTerm_var_succ_auto]
    have hVar0 : ChoraEvalTerm M (var 0)
        (wellScoped_var (d := dep + 4) (by omega)) x env4 =
          baseObj M (M.natEmbed l) := by
      simp only [env4, choraEvalTerm_var_zero, choraEvalTerm_var_succ_auto]
    have hAnt : ChoraEvalWith M trPred
        (choraCode4MemF (var 3) (var 2) (var 1) (var 0) (liftTerm 4 S))
        hAntProof x env4 cEnv := by
      apply (choraCode4MemF_eval M trPred (var 3) (var 2) (var 1) (var 0)
        (liftTerm 4 S) (wellScoped_var (d := dep + 4) (k := 3) (by omega))
        (wellScoped_var (d := dep + 4) (k := 2) (by omega))
        (wellScoped_var (d := dep + 4) (k := 1) (by omega))
        (wellScoped_var (d := dep + 4) (by omega)) hS4 hAntProof
        x env4 cEnv).2
      refine ⟨c, d, cd, l, code4 c d cd l,
        hVar3, hVar2, hVar1, hVar0, rfl, ?_⟩
      simp only [env4, choraEvalTerm_liftTerm_succ, choraEvalTerm_liftTerm_zero_auto,
        choraEvalTerm_proof_irrel M dep S _ hS]
      exact hmem
    have hConsEval := H (baseObj M (M.natEmbed c)) (baseObj M (M.natEmbed d))
      (baseObj M (M.natEmbed cd)) (baseObj M (M.natEmbed l)) hAnt
    rcases (choraFormNConseq_eval_forward M trPred (dep := dep)
      hS6 hConsProof x env cEnv c d cd l) hConsEval with
      ⟨c', l', hc'eq, hl'eq, hmem'⟩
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
        (choraCode4MemF (var 3) (var 2) (var 1) (var 0) (liftTerm 4 S))
        hAntProof x env4 cEnv := hAntEval
    rcases (choraCode4MemF_eval M trPred (var 3) (var 2) (var 1) (var 0)
      (liftTerm 4 S) (wellScoped_var (d := dep + 4) (k := 3) (by omega))
      (wellScoped_var (d := dep + 4) (k := 2) (by omega))
      (wellScoped_var (d := dep + 4) (k := 1) (by omega))
      (wellScoped_var (d := dep + 4) (by omega)) hS4 hAntProof
      x env4 cEnv).1 hAntEval' with
      ⟨cv, dv, cdv, lv, pv, hcE, hdE, hcdE, hlE, hcodeEq, hmemS⟩
    have hV3 : ChoraEvalTerm M (var 3)
        (wellScoped_var (d := dep + 4) (k := 3) (by omega)) x env4 = cVal := by
      simp only [env4, choraEvalTerm_var_zero, choraEvalTerm_var_succ_auto]
    have hV2 : ChoraEvalTerm M (var 2)
        (wellScoped_var (d := dep + 4) (k := 2) (by omega)) x env4 = dVal := by
      simp only [env4, choraEvalTerm_var_zero, choraEvalTerm_var_succ_auto]
    have hV1 : ChoraEvalTerm M (var 1)
        (wellScoped_var (d := dep + 4) (k := 1) (by omega)) x env4 = cdVal := by
      simp only [env4, choraEvalTerm_var_zero, choraEvalTerm_var_succ_auto]
    have hV0 : ChoraEvalTerm M (var 0)
        (wellScoped_var (d := dep + 4) (by omega)) x env4 = lVal := by
      simp only [env4, choraEvalTerm_var_zero, choraEvalTerm_var_succ_auto]
    have hcvVal : cVal = baseObj M (M.natEmbed cv) :=
      hV3.symm.trans hcE
    have hdvVal : dVal = baseObj M (M.natEmbed dv) :=
      hV2.symm.trans hdE
    have hcdvVal : cdVal = baseObj M (M.natEmbed cdv) :=
      hV1.symm.trans hcdE
    have hlvVal : lVal = baseObj M (M.natEmbed lv) :=
      hV0.symm.trans hlE
    simp only [env4, choraEvalTerm_liftTerm_succ, choraEvalTerm_liftTerm_zero_auto,
      choraEvalTerm_proof_irrel M dep S _ hS] at hmemS
    rw [← hcodeEq] at hmemS
    have hclosedMem := Hclosed cv dv cdv lv hmemS
    have hConsBase := choraFormNConseq_eval_reverse M trPred (dep := dep)
      hS6 hConsProof x env cEnv cv dv cdv lv
    have hConsBaseEval : ChoraEvalWith M trPred
        (existsF (existsF
          (andF (taggedCodeF 6 (var 5) (var 1))
            (andF (succF (var 2) (var 0))
              (choraCode4MemF (var 1) (var 4) (var 3) (var 0)
                (liftTerm 6 S))))))
        hConsProof x
        (choraPushEnv (baseObj M (M.natEmbed lv))
          (choraPushEnv (baseObj M (M.natEmbed cdv))
            (choraPushEnv (baseObj M (M.natEmbed dv))
              (choraPushEnv (baseObj M (M.natEmbed cv)) env)))) cEnv := by
      apply hConsBase
      refine ⟨1 + Nat.pair 6 cv, lv + 1, rfl, rfl, ?_⟩
      simp only [choraEvalTerm_liftTerm_succ, choraEvalTerm_liftTerm_zero_auto,
        choraEvalTerm_proof_irrel M dep S _ hS]
      exact hclosedMem
    simpa only [env4, hcvVal, hdvVal, hcdvVal, hlvVal] using hConsBaseEval
