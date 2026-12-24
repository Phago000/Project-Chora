/-
Copyright (c) 2026 Project Chora. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Project Chora
-/
module

public import Chora.ChoraFormRulesCompBase

/-! # Reverse evaluation of the conjunction consequent -/

set_option linter.style.longLine false
set_option linter.unusedSimpArgs false
set_option linter.style.multiGoal false
@[expose] public section

universe u

theorem choraFormCConseq_eval_reverse (M : UniverseModel.{u})
    (trPred : HigherObj M.Carrier → HigherObj M.Carrier → Prop) {dep : ℕ}
    {S8 : ChoraTerm}
    (hS8 : WellScopedChoraTerm (dep + 8) S8 = true)
    (h : WellScopedChora (dep + 6) 0
      (existsF (existsF
        (andF (choraTagPairF 7 (var 7) (var 6) (var 1))
          (andF (addSuccF (var 3) (var 2) (var 0))
            (choraCode4MemF (var 1) (var 5) (var 4) (var 0) S8))))) = true)
    (x : HigherObj M.Carrier) (env : Fin dep → HigherObj M.Carrier)
    (cEnv : Fin 0 → MetaClass M.Carrier)
    (c1 c2 d cd l1 l2 : ℕ) :
    (∃ cv lv : ℕ,
        cv = 1 + Nat.pair 7 (Nat.pair c1 c2) ∧
        lv = l1 + l2 + 1 ∧
        higherMem M (baseObj M (M.natEmbed (code4 cv d cd lv)))
          (ChoraEvalTerm M S8 hS8 x
            (choraPushEnv (baseObj M (M.natEmbed lv))
              (choraPushEnv (baseObj M (M.natEmbed cv))
                (choraPushEnv (baseObj M (M.natEmbed l2))
                  (choraPushEnv (baseObj M (M.natEmbed l1))
                    (choraPushEnv (baseObj M (M.natEmbed cd))
                      (choraPushEnv (baseObj M (M.natEmbed d))
                        (choraPushEnv (baseObj M (M.natEmbed c2))
                          (choraPushEnv (baseObj M (M.natEmbed c1)) env)))))))))) →
      ChoraEvalWith M trPred
        (existsF (existsF
          (andF (choraTagPairF 7 (var 7) (var 6) (var 1))
            (andF (addSuccF (var 3) (var 2) (var 0))
              (choraCode4MemF (var 1) (var 5) (var 4) (var 0) S8))))) h x
        (choraPushEnv (baseObj M (M.natEmbed l2))
          (choraPushEnv (baseObj M (M.natEmbed l1))
            (choraPushEnv (baseObj M (M.natEmbed cd))
              (choraPushEnv (baseObj M (M.natEmbed d))
                (choraPushEnv (baseObj M (M.natEmbed c2))
                  (choraPushEnv (baseObj M (M.natEmbed c1)) env)))))) cEnv := by
  have hExp : WellScopedChora (dep + 6) 0
      (existsF (existsF
        (andF (choraTagPairF 7 (var 7) (var 6) (var 1))
          (andF (addSuccF (var 3) (var 2) (var 0))
            (choraCode4MemF (var 1) (var 5) (var 4) (var 0) S8))))) = true := h
  rw [choraEvalWith_proof_irrel M trPred
    (existsF (existsF
      (andF (choraTagPairF 7 (var 7) (var 6) (var 1))
        (andF (addSuccF (var 3) (var 2) (var 0))
          (choraCode4MemF (var 1) (var 5) (var 4) (var 0) S8))))) h hExp x
    (choraPushEnv (baseObj M (M.natEmbed l2))
      (choraPushEnv (baseObj M (M.natEmbed l1))
        (choraPushEnv (baseObj M (M.natEmbed cd))
          (choraPushEnv (baseObj M (M.natEmbed d))
            (choraPushEnv (baseObj M (M.natEmbed c2))
              (choraPushEnv (baseObj M (M.natEmbed c1)) env)))))) cEnv]
  have hE1 := wf_existsF_body hExp
  have hBody := wf_existsF_body hE1
  have hTag := wf_andF_left hBody
  have hRest := wf_andF_right hBody
  have hAdd := wf_andF_left hRest
  have hCode := wf_andF_right hRest
  have hv7' : WellScopedChoraTerm (dep + 8) (var 7) = true :=
    wellScoped_var (d := dep + 8) (k := 7) (by omega)
  have hv6' : WellScopedChoraTerm (dep + 8) (var 6) = true :=
    wellScoped_var (d := dep + 8) (k := 6) (by omega)
  have hv5' : WellScopedChoraTerm (dep + 8) (var 5) = true :=
    wellScoped_var (d := dep + 8) (k := 5) (by omega)
  have hv4' : WellScopedChoraTerm (dep + 8) (var 4) = true :=
    wellScoped_var (d := dep + 8) (k := 4) (by omega)
  have hv3' : WellScopedChoraTerm (dep + 8) (var 3) = true :=
    wellScoped_var (d := dep + 8) (k := 3) (by omega)
  have hv2' : WellScopedChoraTerm (dep + 8) (var 2) = true :=
    wellScoped_var (d := dep + 8) (k := 2) (by omega)
  have hv1' : WellScopedChoraTerm (dep + 8) (var 1) = true :=
    wellScoped_var (d := dep + 8) (k := 1) (by omega)
  have hv0' : WellScopedChoraTerm (dep + 8) (var 0) = true :=
    wellScoped_var (d := dep + 8) (by omega)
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
  rintro ⟨cv, lv, hcvEq, hlvEq, hmem⟩
  refine (existsF_eval_canon M trPred _ hExp hE1 x env6 cEnv).2 ?_
  refine ⟨baseObj M (M.natEmbed cv), ?_⟩
  rw [existsF_eval_canon M trPred _ hE1 hBody
    x (choraPushEnv (baseObj M (M.natEmbed cv)) env6) cEnv]
  refine ⟨baseObj M (M.natEmbed lv), ?_⟩
  have hrev7 := choraEvalTerm_var_two_pushes M
    (baseObj M (M.natEmbed cv)) (baseObj M (M.natEmbed lv)) x env6
    5 (by omega) c1 hVar5
  have hrev6 := choraEvalTerm_var_two_pushes M
    (baseObj M (M.natEmbed cv)) (baseObj M (M.natEmbed lv)) x env6
    4 (by omega) c2 hVar4
  have hrev5 := choraEvalTerm_var_two_pushes M
    (baseObj M (M.natEmbed cv)) (baseObj M (M.natEmbed lv)) x env6
    3 (by omega) d hVar3
  have hrev4 := choraEvalTerm_var_two_pushes M
    (baseObj M (M.natEmbed cv)) (baseObj M (M.natEmbed lv)) x env6
    2 (by omega) cd hVar2
  have hrev3 := choraEvalTerm_var_two_pushes M
    (baseObj M (M.natEmbed cv)) (baseObj M (M.natEmbed lv)) x env6
    1 (by omega) l1 hVar1
  have hrev2 := choraEvalTerm_var_two_pushes M
    (baseObj M (M.natEmbed cv)) (baseObj M (M.natEmbed lv)) x env6
    0 (by omega) l2 hVar0
  have hrev1 : ChoraEvalTerm M (var 1) hv1' x
      (choraPushEnv (baseObj M (M.natEmbed lv))
        (choraPushEnv (baseObj M (M.natEmbed cv)) env6)) =
        baseObj M (M.natEmbed cv) := by
    simp only [choraEvalTerm_var_succ_auto, choraEvalTerm_var_zero]
  have hrev0 : ChoraEvalTerm M (var 0) hv0' x
      (choraPushEnv (baseObj M (M.natEmbed lv))
        (choraPushEnv (baseObj M (M.natEmbed cv)) env6)) =
        baseObj M (M.natEmbed lv) := by
    simp only [choraEvalTerm_var_zero]
  rw [andF_eval_canonical M trPred (choraTagPairF 7 (var 7) (var 6) (var 1))
    _ hTag hRest x
    (choraPushEnv (baseObj M (M.natEmbed lv))
      (choraPushEnv (baseObj M (M.natEmbed cv)) env6)) cEnv]
  constructor
  · apply (choraTagPairF_eval M trPred 7 (var 7) (var 6) (var 1)
      hv7' hv6' hv1' hTag x
      (choraPushEnv (baseObj M (M.natEmbed lv))
        (choraPushEnv (baseObj M (M.natEmbed cv)) env6)) cEnv).2
    exact ⟨c1, c2, cv, hrev7, hrev6, hrev1, hcvEq⟩
  · rw [andF_eval_canonical M trPred (addSuccF (var 3) (var 2) (var 0))
      _ hAdd hCode x
      (choraPushEnv (baseObj M (M.natEmbed lv))
        (choraPushEnv (baseObj M (M.natEmbed cv)) env6)) cEnv]
    constructor
    · apply (addSuccF_eval M trPred (var 3) (var 2) (var 0)
        hv3' hv2' hv0' hAdd x
        (choraPushEnv (baseObj M (M.natEmbed lv))
          (choraPushEnv (baseObj M (M.natEmbed cv)) env6)) cEnv).2
      exact ⟨l1, l2, lv, hrev3, hrev2, hrev0, hlvEq⟩
    · apply (choraCode4MemF_eval M trPred (var 1) (var 5) (var 4) (var 0) S8
        hv1' hv5' hv4' hv0' hS8 hCode x
        (choraPushEnv (baseObj M (M.natEmbed lv))
          (choraPushEnv (baseObj M (M.natEmbed cv)) env6)) cEnv).2
      refine ⟨cv, d, cd, lv, code4 cv d cd lv, hrev1, hrev5, hrev4, hrev0, rfl, ?_⟩
      exact hmem
