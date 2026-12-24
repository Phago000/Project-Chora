/-
Copyright (c) 2026 Project Chora. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Project Chora
-/
module

public import Chora.ChoraFormRulesAtomBase
public import Chora.ChoraFormRulesAtomConseqFwd
public import Chora.ChoraFormRulesAtomConseqRev

/-! # Atomic closure rule evaluation -/

set_option linter.style.longLine false
set_option linter.unusedSimpArgs false
set_option linter.style.multiGoal false
@[expose] public section

universe u

theorem choraFormRuleBinTermF_eval (M : UniverseModel.{u})
    (trPred : HigherObj M.Carrier → HigherObj M.Carrier → Prop) {dep : ℕ}
    (S : ChoraTerm)
    (hS : WellScopedChoraTerm dep S = true)
    (h : WellScopedChora dep 0 (choraFormRuleBinTermF S) = true)
    (x : HigherObj M.Carrier) (env : Fin dep → HigherObj M.Carrier)
    (cEnv : Fin 0 → MetaClass M.Carrier) :
    ChoraEvalWith M trPred (choraFormRuleBinTermF S) h x env cEnv ↔
      ChoraFormClosedBinTerm M (ChoraEvalTerm M S hS x env) := by
  have hExp : WellScopedChora dep 0 (choraFormRuleBinTermF S) = true := h
  unfold choraFormRuleBinTermF at hExp
  rw [choraEvalWith_proof_irrel M trPred (choraFormRuleBinTermF S) h hExp
    x env cEnv]
  unfold choraFormRuleBinTermF
  have hB1 := wf_forallF_body hExp
  have hB2 := wf_forallF_body hB1
  have hB3 := wf_forallF_body hB2
  have hB4 := wf_forallF_body hB3
  have hB5 := wf_forallF_body hB4
  have hB6 := wf_forallF_body hB5
  have hB7 := wf_forallF_body hB6
  have hAntProof : WellScopedChora (dep + 7) 0 choraFormBinAnteF = true :=
    wf_impF_left hB7
  have hConsProof : WellScopedChora (dep + 7) 0
      (choraFormBinConseqF (liftTerm 9 S)) = true :=
    wf_impF_right hB7
  have hS9 : WellScopedChoraTerm (dep + 7 + 2) (liftTerm 9 S) = true := by
    simpa only [show dep + 7 + 2 = dep + 9 by omega] using
      (wellScoped_liftTerm 9 hS)
  rw [forallF_eval_canon2 M trPred _ hExp hB1 x env cEnv]
  simp only [forallF_eval_canon2 M trPred _ hB1 hB2]
  simp only [forallF_eval_canon2 M trPred _ hB2 hB3]
  simp only [forallF_eval_canon2 M trPred _ hB3 hB4]
  simp only [forallF_eval_canon2 M trPred _ hB4 hB5]
  simp only [forallF_eval_canon2 M trPred _ hB5 hB6]
  simp only [forallF_eval_canon2 M trPred _ hB6 hB7]
  simp only [impF_eval M trPred]
  constructor
  · intro H tag t1 t2 d cd l1 l2 htag5 htag4 ht1 ht2 hl1 hl2
    let env7 : Fin (dep + 7) → HigherObj M.Carrier :=
      choraPushEnv (baseObj M (M.natEmbed l2))
        (choraPushEnv (baseObj M (M.natEmbed l1))
          (choraPushEnv (baseObj M (M.natEmbed cd))
            (choraPushEnv (baseObj M (M.natEmbed d))
              (choraPushEnv (baseObj M (M.natEmbed t2))
                (choraPushEnv (baseObj M (M.natEmbed t1))
                  (choraPushEnv (baseObj M (M.natEmbed tag)) env))))))
    have hVar6 : ChoraEvalTerm M (var 6)
        (wellScoped_var (d := dep + 7) (k := 6) (by omega)) x env7 =
          baseObj M (M.natEmbed tag) := by
      simp only [env7, choraEvalTerm_var_zero, choraEvalTerm_var_succ_auto]
    have hVar5 : ChoraEvalTerm M (var 5)
        (wellScoped_var (d := dep + 7) (k := 5) (by omega)) x env7 =
          baseObj M (M.natEmbed t1) := by
      simp only [env7, choraEvalTerm_var_zero, choraEvalTerm_var_succ_auto]
    have hVar4 : ChoraEvalTerm M (var 4)
        (wellScoped_var (d := dep + 7) (k := 4) (by omega)) x env7 =
          baseObj M (M.natEmbed t2) := by
      simp only [env7, choraEvalTerm_var_zero, choraEvalTerm_var_succ_auto]
    have hVar3 : ChoraEvalTerm M (var 3)
        (wellScoped_var (d := dep + 7) (k := 3) (by omega)) x env7 =
          baseObj M (M.natEmbed d) := by
      simp only [env7, choraEvalTerm_var_zero, choraEvalTerm_var_succ_auto]
    have hVar2 : ChoraEvalTerm M (var 2)
        (wellScoped_var (d := dep + 7) (k := 2) (by omega)) x env7 =
          baseObj M (M.natEmbed cd) := by
      simp only [env7, choraEvalTerm_var_zero, choraEvalTerm_var_succ_auto]
    have hVar1 : ChoraEvalTerm M (var 1)
        (wellScoped_var (d := dep + 7) (k := 1) (by omega)) x env7 =
          baseObj M (M.natEmbed l1) := by
      simp only [env7, choraEvalTerm_var_zero, choraEvalTerm_var_succ_auto]
    have hVar0 : ChoraEvalTerm M (var 0)
        (wellScoped_var (d := dep + 7) (by omega)) x env7 =
          baseObj M (M.natEmbed l2) := by
      simp only [env7, choraEvalTerm_var_zero, choraEvalTerm_var_succ_auto]
    have hAnt : ChoraEvalWith M trPred choraFormBinAnteF hAntProof x env7 cEnv := by
      apply (choraFormBinAnte_eval M trPred (d := dep + 7) (by omega)
        hAntProof x env7 cEnv).2
      exact ⟨tag, t1, t2, d, cd, l1, l2,
        hVar6, hVar5, hVar4, hVar3, hVar2, hVar1, hVar0,
        htag5, htag4, ht1, hl1, ht2, hl2⟩
    have hConsEval := H (baseObj M (M.natEmbed tag)) (baseObj M (M.natEmbed t1))
      (baseObj M (M.natEmbed t2)) (baseObj M (M.natEmbed d))
      (baseObj M (M.natEmbed cd)) (baseObj M (M.natEmbed l1))
      (baseObj M (M.natEmbed l2)) hAnt
    rcases (choraFormBinConseqF_eval_forward M trPred (d := dep + 7) (by omega)
      hS9 hConsProof x env7 cEnv tag t1 t2 d cd l1 l2
      hVar6 hVar5 hVar4 hVar3 hVar2 hVar1 hVar0) hConsEval with
      ⟨cv, lv, hcvEq, hlvEq, hmem⟩
    simp only [env7, choraEvalTerm_liftTerm_succ, choraEvalTerm_liftTerm_zero_auto,
      choraEvalTerm_proof_irrel M dep S _ hS] at hmem
    rw [hcvEq, hlvEq] at hmem
    exact hmem
  · intro Hclosed tagVal t1Val t2Val dVal cdVal l1Val l2Val hAntEval
    let env7 : Fin (dep + 7) → HigherObj M.Carrier :=
      choraPushEnv l2Val
        (choraPushEnv l1Val
          (choraPushEnv cdVal
            (choraPushEnv dVal
              (choraPushEnv t2Val
                (choraPushEnv t1Val
                  (choraPushEnv tagVal env))))))
    have hAntEval' : ChoraEvalWith M trPred choraFormBinAnteF
        hAntProof x env7 cEnv := hAntEval
    rcases (choraFormBinAnte_eval M trPred (d := dep + 7) (by omega)
      hAntProof x env7 cEnv).1 hAntEval' with
      ⟨tagv, t1v, t2v, dv, cdv, l1v, l2v,
        htagE, ht1E, ht2E, hdvE, hcdvE, hl1E, hl2E,
        htag5, htag4, ht1le, hl1eq, ht2le, hl2eq⟩
    have hmem := Hclosed tagv t1v t2v dv cdv l1v l2v
      htag5 htag4 ht1le ht2le hl1eq hl2eq
    have hcons : ChoraEvalWith M trPred
        (choraFormBinConseqF (liftTerm 9 S)) hConsProof x env7 cEnv := by
      apply (choraFormBinConseqF_eval_reverse M trPred (d := dep + 7) (by omega)
        hS9 hConsProof x env7 cEnv tagv t1v t2v dv cdv l1v l2v
        htagE ht1E ht2E hdvE hcdvE hl1E hl2E)
      refine ⟨1 + Nat.pair tagv (Nat.pair t1v t2v), l1v + l2v + 1, rfl, rfl, ?_⟩
      simp only [env7, choraEvalTerm_liftTerm_succ, choraEvalTerm_liftTerm_zero_auto,
        choraEvalTerm_proof_irrel M dep S _ hS]
      exact hmem
    exact hcons
