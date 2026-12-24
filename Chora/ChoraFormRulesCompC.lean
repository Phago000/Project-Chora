/-
Copyright (c) 2026 Project Chora. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Project Chora
-/
module

public import Chora.ChoraFormRulesCompBase
public import Chora.ChoraFormRulesCompCConseqFwd
public import Chora.ChoraFormRulesCompCConseqRev

/-! # Evaluation of the conjunction closure rule -/

set_option linter.style.longLine false
set_option linter.unusedSimpArgs false
set_option linter.style.multiGoal false
set_option linter.longDeclaration false
@[expose] public section

universe u

theorem choraFormRuleCF_eval (M : UniverseModel.{u})
    (trPred : HigherObj M.Carrier → HigherObj M.Carrier → Prop) {dep : ℕ}
    (S : ChoraTerm)
    (hS : WellScopedChoraTerm dep S = true)
    (h : WellScopedChora dep 0 (choraFormRuleCF S) = true)
    (x : HigherObj M.Carrier) (env : Fin dep → HigherObj M.Carrier)
    (cEnv : Fin 0 → MetaClass M.Carrier) :
    ChoraEvalWith M trPred (choraFormRuleCF S) h x env cEnv ↔
      ChoraFormClosedC M (ChoraEvalTerm M S hS x env) := by
  have hExp : WellScopedChora dep 0 (choraFormRuleCF S) = true := h
  unfold choraFormRuleCF at hExp
  rw [choraEvalWith_proof_irrel M trPred (choraFormRuleCF S) h hExp x env cEnv]
  unfold choraFormRuleCF
  have hB1 := wf_forallF_body hExp
  have hB2 := wf_forallF_body hB1
  have hB3 := wf_forallF_body hB2
  have hB4 := wf_forallF_body hB3
  have hB5 := wf_forallF_body hB4
  have hB6 := wf_forallF_body hB5
  have hAntProof : WellScopedChora (dep + 6) 0
      (andF (choraCode4MemF (var 5) (var 3) (var 2) (var 1) (liftTerm 6 S))
        (choraCode4MemF (var 4) (var 3) (var 2) (var 0) (liftTerm 6 S))) = true :=
    wf_impF_left hB6
  have hConsProof : WellScopedChora (dep + 6) 0
      (existsF (existsF
        (andF (choraTagPairF 7 (var 7) (var 6) (var 1))
          (andF (addSuccF (var 3) (var 2) (var 0))
            (choraCode4MemF (var 1) (var 5) (var 4) (var 0)
              (liftTerm 8 S)))))) = true := wf_impF_right hB6
  have hS6 : WellScopedChoraTerm (dep + 6) (liftTerm 6 S) = true :=
    wellScoped_liftTerm 6 hS
  have hS8 : WellScopedChoraTerm (dep + 8) (liftTerm 8 S) = true :=
    wellScoped_liftTerm 8 hS
  have hA1P := wf_andF_left hAntProof
  have hA2P := wf_andF_right hAntProof
  rw [forallF_eval_canon2 M trPred _ hExp hB1 x env cEnv]
  simp only [forallF_eval_canon2 M trPred _ hB1 hB2]
  simp only [forallF_eval_canon2 M trPred _ hB2 hB3]
  simp only [forallF_eval_canon2 M trPred _ hB3 hB4]
  simp only [forallF_eval_canon2 M trPred _ hB4 hB5]
  simp only [forallF_eval_canon2 M trPred _ hB5 hB6]
  simp only [impF_eval M trPred]
  constructor
  · intro H c1 c2 d cd l1 l2 hmem1 hmem2
    let env6 : Fin (dep + 6) → HigherObj M.Carrier :=
      choraPushEnv (baseObj M (M.natEmbed l2))
        (choraPushEnv (baseObj M (M.natEmbed l1))
          (choraPushEnv (baseObj M (M.natEmbed cd))
            (choraPushEnv (baseObj M (M.natEmbed d))
              (choraPushEnv (baseObj M (M.natEmbed c2))
                (choraPushEnv (baseObj M (M.natEmbed c1)) env)))))
    have hVar5 : ChoraEvalTerm M (var 5)
        (wellScoped_var (d := dep + 6) (k := 5) (by omega)) x env6 =
          baseObj M (M.natEmbed c1) := by
      simp only [env6, choraEvalTerm_var_zero, choraEvalTerm_var_succ_auto]
    have hVar4 : ChoraEvalTerm M (var 4)
        (wellScoped_var (d := dep + 6) (k := 4) (by omega)) x env6 =
          baseObj M (M.natEmbed c2) := by
      simp only [env6, choraEvalTerm_var_zero, choraEvalTerm_var_succ_auto]
    have hVar3 : ChoraEvalTerm M (var 3)
        (wellScoped_var (d := dep + 6) (k := 3) (by omega)) x env6 =
          baseObj M (M.natEmbed d) := by
      simp only [env6, choraEvalTerm_var_zero, choraEvalTerm_var_succ_auto]
    have hVar2 : ChoraEvalTerm M (var 2)
        (wellScoped_var (d := dep + 6) (k := 2) (by omega)) x env6 =
          baseObj M (M.natEmbed cd) := by
      simp only [env6, choraEvalTerm_var_zero, choraEvalTerm_var_succ_auto]
    have hVar1 : ChoraEvalTerm M (var 1)
        (wellScoped_var (d := dep + 6) (k := 1) (by omega)) x env6 =
          baseObj M (M.natEmbed l1) := by
      simp only [env6, choraEvalTerm_var_zero, choraEvalTerm_var_succ_auto]
    have hVar0 : ChoraEvalTerm M (var 0)
        (wellScoped_var (d := dep + 6) (by omega)) x env6 =
          baseObj M (M.natEmbed l2) := by
      simp only [env6, choraEvalTerm_var_zero, choraEvalTerm_var_succ_auto]
    have hA1 : ChoraEvalWith M trPred
        (choraCode4MemF (var 5) (var 3) (var 2) (var 1) (liftTerm 6 S))
        hA1P x env6 cEnv := by
      apply (choraCode4MemF_eval M trPred (var 5) (var 3) (var 2) (var 1)
        (liftTerm 6 S)
        (wellScoped_var (d := dep + 6) (k := 5) (by omega))
        (wellScoped_var (d := dep + 6) (k := 3) (by omega))
        (wellScoped_var (d := dep + 6) (k := 2) (by omega))
        (wellScoped_var (d := dep + 6) (k := 1) (by omega)) hS6 hA1P
        x env6 cEnv).2
      refine ⟨c1, d, cd, l1, code4 c1 d cd l1,
        hVar5, hVar3, hVar2, hVar1, rfl, ?_⟩
      simpa only [env6, choraEvalTerm_liftTerm_succ,
        choraEvalTerm_liftTerm_zero_auto,
        choraEvalTerm_proof_irrel M dep S _ hS] using hmem1
    have hA2 : ChoraEvalWith M trPred
        (choraCode4MemF (var 4) (var 3) (var 2) (var 0) (liftTerm 6 S))
        hA2P x env6 cEnv := by
      apply (choraCode4MemF_eval M trPred (var 4) (var 3) (var 2) (var 0)
        (liftTerm 6 S)
        (wellScoped_var (d := dep + 6) (k := 4) (by omega))
        (wellScoped_var (d := dep + 6) (k := 3) (by omega))
        (wellScoped_var (d := dep + 6) (k := 2) (by omega))
        (wellScoped_var (d := dep + 6) (by omega)) hS6 hA2P
        x env6 cEnv).2
      refine ⟨c2, d, cd, l2, code4 c2 d cd l2,
        hVar4, hVar3, hVar2, hVar0, rfl, ?_⟩
      simpa only [env6, choraEvalTerm_liftTerm_succ,
        choraEvalTerm_liftTerm_zero_auto,
        choraEvalTerm_proof_irrel M dep S _ hS] using hmem2
    have hAnt := (andF_eval_canonical M trPred
      (choraCode4MemF (var 5) (var 3) (var 2) (var 1) (liftTerm 6 S))
      _ (h := hAntProof) hA1P hA2P x env6 cEnv).2 ⟨hA1, hA2⟩
    have hConsEval := H (baseObj M (M.natEmbed c1)) (baseObj M (M.natEmbed c2))
      (baseObj M (M.natEmbed d)) (baseObj M (M.natEmbed cd))
      (baseObj M (M.natEmbed l1)) (baseObj M (M.natEmbed l2)) hAnt
    rcases (choraFormCConseq_eval_forward M trPred (dep := dep)
      hS8 hConsProof x env cEnv c1 c2 d cd l1 l2) hConsEval with
      ⟨cv, lv, hcvEq, hlvEq, hmem⟩
    simp only [choraEvalTerm_liftTerm_succ, choraEvalTerm_liftTerm_zero_auto,
      choraEvalTerm_proof_irrel M dep S _ hS] at hmem
    rw [hcvEq, hlvEq] at hmem
    exact hmem
  · intro Hclosed c1Val c2Val dVal cdVal l1Val l2Val hAntEval
    let env6 : Fin (dep + 6) → HigherObj M.Carrier :=
      choraPushEnv l2Val
        (choraPushEnv l1Val
          (choraPushEnv cdVal
            (choraPushEnv dVal
              (choraPushEnv c2Val
                (choraPushEnv c1Val env)))))
    have hAntEval' : ChoraEvalWith M trPred
        (andF (choraCode4MemF (var 5) (var 3) (var 2) (var 1) (liftTerm 6 S))
          (choraCode4MemF (var 4) (var 3) (var 2) (var 0) (liftTerm 6 S)))
        hAntProof x env6 cEnv := hAntEval
    have hVar5 : ChoraEvalTerm M (var 5)
        (wellScoped_var (d := dep + 6) (k := 5) (by omega)) x env6 = c1Val := by
      simp only [env6, choraEvalTerm_var_zero, choraEvalTerm_var_succ_auto]
    have hVar4 : ChoraEvalTerm M (var 4)
        (wellScoped_var (d := dep + 6) (k := 4) (by omega)) x env6 = c2Val := by
      simp only [env6, choraEvalTerm_var_zero, choraEvalTerm_var_succ_auto]
    have hVar3 : ChoraEvalTerm M (var 3)
        (wellScoped_var (d := dep + 6) (k := 3) (by omega)) x env6 = dVal := by
      simp only [env6, choraEvalTerm_var_zero, choraEvalTerm_var_succ_auto]
    have hVar2 : ChoraEvalTerm M (var 2)
        (wellScoped_var (d := dep + 6) (k := 2) (by omega)) x env6 = cdVal := by
      simp only [env6, choraEvalTerm_var_zero, choraEvalTerm_var_succ_auto]
    have hVar1 : ChoraEvalTerm M (var 1)
        (wellScoped_var (d := dep + 6) (k := 1) (by omega)) x env6 = l1Val := by
      simp only [env6, choraEvalTerm_var_zero, choraEvalTerm_var_succ_auto]
    have hVar0 : ChoraEvalTerm M (var 0)
        (wellScoped_var (d := dep + 6) (by omega)) x env6 = l2Val := by
      simp only [env6, choraEvalTerm_var_zero, choraEvalTerm_var_succ_auto]
    rcases (andF_eval_canonical M trPred
      (choraCode4MemF (var 5) (var 3) (var 2) (var 1) (liftTerm 6 S))
      _ hA1P hA2P x env6 cEnv).1 hAntEval' with ⟨hA1E, hA2E⟩
    rcases (choraCode4MemF_eval M trPred (var 5) (var 3) (var 2) (var 1)
      (liftTerm 6 S)
      (wellScoped_var (d := dep + 6) (k := 5) (by omega))
      (wellScoped_var (d := dep + 6) (k := 3) (by omega))
      (wellScoped_var (d := dep + 6) (k := 2) (by omega))
      (wellScoped_var (d := dep + 6) (k := 1) (by omega)) hS6 hA1P
      x env6 cEnv).1 hA1E with
      ⟨cv1, dv1, cdv1, lv1, pv1, hc1E, hd1E, hcd1E, hl1E, hcode1, hmem1⟩
    rcases (choraCode4MemF_eval M trPred (var 4) (var 3) (var 2) (var 0)
      (liftTerm 6 S)
      (wellScoped_var (d := dep + 6) (k := 4) (by omega))
      (wellScoped_var (d := dep + 6) (k := 3) (by omega))
      (wellScoped_var (d := dep + 6) (k := 2) (by omega))
      (wellScoped_var (d := dep + 6) (by omega)) hS6 hA2P
      x env6 cEnv).1 hA2E with
      ⟨cv2, dv2, cdv2, lv2, pv2, hc2E, hd2E, hcd2E, hl2E, hcode2, hmem2⟩
    have hc1 : c1Val = baseObj M (M.natEmbed cv1) := hVar5.symm.trans hc1E
    have hc2 : c2Val = baseObj M (M.natEmbed cv2) := hVar4.symm.trans hc2E
    have hd1 : dVal = baseObj M (M.natEmbed dv1) := hVar3.symm.trans hd1E
    have hd2 : dVal = baseObj M (M.natEmbed dv2) := hVar3.symm.trans hd2E
    have hdv : dv2 = dv1 := by
      have heq := baseObj_injective M (hd1.symm.trans hd2)
      exact (M.natEmbed_inj heq).symm
    have hcd1 : cdVal = baseObj M (M.natEmbed cdv1) := hVar2.symm.trans hcd1E
    have hcd2 : cdVal = baseObj M (M.natEmbed cdv2) := hVar2.symm.trans hcd2E
    have hcdv : cdv2 = cdv1 := by
      have heq := baseObj_injective M (hcd1.symm.trans hcd2)
      exact (M.natEmbed_inj heq).symm
    have hl1 : l1Val = baseObj M (M.natEmbed lv1) := hVar1.symm.trans hl1E
    have hl2 : l2Val = baseObj M (M.natEmbed lv2) := hVar0.symm.trans hl2E
    simp only [env6, choraEvalTerm_liftTerm_succ,
      choraEvalTerm_liftTerm_zero_auto,
      choraEvalTerm_proof_irrel M dep S _ hS] at hmem1 hmem2
    rw [← hcode1] at hmem1
    rw [← hcode2, hdv, hcdv] at hmem2
    have hclosedMem := Hclosed cv1 cv2 dv1 cdv1 lv1 lv2 hmem1 hmem2
    have hConsBase := choraFormCConseq_eval_reverse M trPred (dep := dep)
      hS8 hConsProof x env cEnv cv1 cv2 dv1 cdv1 lv1 lv2
    have hConsBaseEval : ChoraEvalWith M trPred
        (existsF (existsF
          (andF (choraTagPairF 7 (var 7) (var 6) (var 1))
            (andF (addSuccF (var 3) (var 2) (var 0))
              (choraCode4MemF (var 1) (var 5) (var 4) (var 0)
                (liftTerm 8 S))))))
        hConsProof x
        (choraPushEnv (baseObj M (M.natEmbed lv2))
          (choraPushEnv (baseObj M (M.natEmbed lv1))
            (choraPushEnv (baseObj M (M.natEmbed cdv1))
              (choraPushEnv (baseObj M (M.natEmbed dv1))
                (choraPushEnv (baseObj M (M.natEmbed cv2))
                  (choraPushEnv (baseObj M (M.natEmbed cv1)) env)))))) cEnv := by
      apply hConsBase
      refine ⟨1 + Nat.pair 7 (Nat.pair cv1 cv2), lv1 + lv2 + 1, rfl, rfl, ?_⟩
      simp only [choraEvalTerm_liftTerm_succ, choraEvalTerm_liftTerm_zero_auto,
        choraEvalTerm_proof_irrel M dep S _ hS]
      exact hclosedMem
    simpa only [env6, hc1, hc2, hd1, hcd1, hl1, hl2] using hConsBaseEval
