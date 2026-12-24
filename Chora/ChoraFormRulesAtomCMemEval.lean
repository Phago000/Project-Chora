/-
Copyright (c) 2026 Project Chora. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Project Chora
-/
module

public import Chora.ChoraFormRulesAtomBase
public import Chora.ChoraFormRulesAtomCMemConseqFwd
public import Chora.ChoraFormRulesAtomCMemConseqRev

/-! # Atomic closure rule evaluation -/

set_option linter.style.longLine false
set_option linter.unusedSimpArgs false
set_option linter.style.multiGoal false
@[expose] public section

universe u

theorem choraFormRuleCMemF_eval (M : UniverseModel.{u})
    (trPred : HigherObj M.Carrier → HigherObj M.Carrier → Prop) {dep : ℕ}
    (S : ChoraTerm)
    (hS : WellScopedChoraTerm dep S = true)
    (h : WellScopedChora dep 0 (choraFormRuleCMemF S) = true)
    (x : HigherObj M.Carrier) (env : Fin dep → HigherObj M.Carrier)
    (cEnv : Fin 0 → MetaClass M.Carrier) :
    ChoraEvalWith M trPred (choraFormRuleCMemF S) h x env cEnv ↔
      ChoraFormClosedCMem M (ChoraEvalTerm M S hS x env) := by
  have hExp : WellScopedChora dep 0 (choraFormRuleCMemF S) = true := h
  unfold choraFormRuleCMemF at hExp
  rw [choraEvalWith_proof_irrel M trPred (choraFormRuleCMemF S) h hExp
    x env cEnv]
  unfold choraFormRuleCMemF
  have hB1 := wf_forallF_body hExp
  have hB2 := wf_forallF_body hB1
  have hB3 := wf_forallF_body hB2
  have hB4 := wf_forallF_body hB3
  have hB5 := wf_forallF_body hB4
  have hAntProof : WellScopedChora (dep + 5) 0 choraFormCMemAnteF = true :=
    wf_impF_left hB5
  have hConsProof : WellScopedChora (dep + 5) 0
      (choraFormCMemConseqF (liftTerm 8 S)) = true :=
    wf_impF_right hB5
  have hS8 : WellScopedChoraTerm (dep + 5 + 3) (liftTerm 8 S) = true := by
    simpa only [show dep + 5 + 3 = dep + 8 by omega] using
      (wellScoped_liftTerm 8 hS)
  rw [forallF_eval_canon2 M trPred _ hExp hB1 x env cEnv]
  simp only [forallF_eval_canon2 M trPred _ hB1 hB2]
  simp only [forallF_eval_canon2 M trPred _ hB2 hB3]
  simp only [forallF_eval_canon2 M trPred _ hB3 hB4]
  simp only [forallF_eval_canon2 M trPred _ hB4 hB5]
  simp only [impF_eval M trPred]
  constructor
  · intro H i t d cd lt hi ht hltEq
    let env5 : Fin (dep + 5) → HigherObj M.Carrier :=
      choraPushEnv (baseObj M (M.natEmbed lt))
        (choraPushEnv (baseObj M (M.natEmbed cd))
          (choraPushEnv (baseObj M (M.natEmbed d))
            (choraPushEnv (baseObj M (M.natEmbed t))
              (choraPushEnv (baseObj M (M.natEmbed i)) env))))
    have hVar4 : ChoraEvalTerm M (var 4)
        (wellScoped_var (d := dep + 5) (k := 4) (by omega)) x env5 =
          baseObj M (M.natEmbed i) := by
      simp only [env5, choraEvalTerm_var_zero, choraEvalTerm_var_succ_auto]
    have hVar3 : ChoraEvalTerm M (var 3)
        (wellScoped_var (d := dep + 5) (k := 3) (by omega)) x env5 =
          baseObj M (M.natEmbed t) := by
      simp only [env5, choraEvalTerm_var_zero, choraEvalTerm_var_succ_auto]
    have hVar2 : ChoraEvalTerm M (var 2)
        (wellScoped_var (d := dep + 5) (k := 2) (by omega)) x env5 =
          baseObj M (M.natEmbed d) := by
      simp only [env5, choraEvalTerm_var_zero, choraEvalTerm_var_succ_auto]
    have hVar1 : ChoraEvalTerm M (var 1)
        (wellScoped_var (d := dep + 5) (k := 1) (by omega)) x env5 =
          baseObj M (M.natEmbed cd) := by
      simp only [env5, choraEvalTerm_var_zero, choraEvalTerm_var_succ_auto]
    have hVar0 : ChoraEvalTerm M (var 0)
        (wellScoped_var (d := dep + 5) (by omega)) x env5 =
          baseObj M (M.natEmbed lt) := by
      simp only [env5, choraEvalTerm_var_zero, choraEvalTerm_var_succ_auto]
    have hAnt : ChoraEvalWith M trPred choraFormCMemAnteF hAntProof x env5 cEnv := by
      apply (choraFormCMemAnte_eval M trPred (d := dep + 5) (by omega)
        hAntProof x env5 cEnv).2
      exact ⟨i, t, d, cd, lt, hVar4, hVar3, hVar2, hVar1, hVar0,
        hi, ht, hltEq⟩
    have hConsEval := H (baseObj M (M.natEmbed i)) (baseObj M (M.natEmbed t))
      (baseObj M (M.natEmbed d)) (baseObj M (M.natEmbed cd))
      (baseObj M (M.natEmbed lt)) hAnt
    rcases (choraFormCMemConseqF_eval_forward M trPred (d := dep + 5) (by omega)
      hS8 hConsProof x env5 cEnv i t d cd lt
      hVar4 hVar3 hVar2 hVar1 hVar0) hConsEval with
      ⟨liv, cv, lv, hlivEq, hcvEq, hlvEq, hmem⟩
    simp only [env5, choraEvalTerm_liftTerm_succ, choraEvalTerm_liftTerm_zero_auto,
      choraEvalTerm_proof_irrel M dep S _ hS] at hmem
    rw [hcvEq, hlvEq, hlivEq] at hmem
    exact hmem
  · intro Hclosed iVal tVal dVal cdVal ltVal hAntEval
    let env5 : Fin (dep + 5) → HigherObj M.Carrier :=
      choraPushEnv ltVal
        (choraPushEnv cdVal
          (choraPushEnv dVal
            (choraPushEnv tVal
              (choraPushEnv iVal env))))
    have hAntEval' : ChoraEvalWith M trPred choraFormCMemAnteF
        hAntProof x env5 cEnv := hAntEval
    rcases (choraFormCMemAnte_eval M trPred (d := dep + 5) (by omega)
      hAntProof x env5 cEnv).1 hAntEval' with
      ⟨iv, tv, dv, cdv, ltv, hivE, htvE, hdvE, hcdvE, hltvE,
        hivlt, htle, hlteq⟩
    have hmem := Hclosed iv tv dv cdv ltv hivlt htle hlteq
    have hcons : ChoraEvalWith M trPred
        (choraFormCMemConseqF (liftTerm 8 S)) hConsProof x env5 cEnv := by
      apply (choraFormCMemConseqF_eval_reverse M trPred (d := dep + 5) (by omega)
        hS8 hConsProof x env5 cEnv iv tv dv cdv ltv
        hivE htvE hdvE hcdvE hltvE)
      refine ⟨iv + 1, 1 + Nat.pair 4 (Nat.pair iv tv),
        (iv + 1) + ltv + 1, rfl, rfl, rfl, ?_⟩
      simp only [env5, choraEvalTerm_liftTerm_succ, choraEvalTerm_liftTerm_zero_auto,
        choraEvalTerm_proof_irrel M dep S _ hS]
      exact hmem
    exact hcons
