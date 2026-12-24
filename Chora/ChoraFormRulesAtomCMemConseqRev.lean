/-
Copyright (c) 2026 Project Chora. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Project Chora
-/
module

public import Chora.ChoraFormRulesAtomBase

/-! # Reverse evaluation of the class-membership consequent -/

set_option linter.style.longLine false
set_option linter.unusedSimpArgs false
set_option linter.style.multiGoal false
@[expose] public section

universe u

theorem choraFormCMemConseqF_eval_reverse (M : UniverseModel.{u})
    (trPred : HigherObj M.Carrier → HigherObj M.Carrier → Prop) {d : ℕ}
    {S8 : ChoraTerm}
    (hd : 5 ≤ d) (hS8 : WellScopedChoraTerm (d + 3) S8 = true)
    (h : WellScopedChora d 0 (choraFormCMemConseqF S8) = true)
    (x : HigherObj M.Carrier) (env : Fin d → HigherObj M.Carrier)
    (cEnv : Fin 0 → MetaClass M.Carrier)
    (iv tv dv cdv ltv : ℕ)
    (hiv : ChoraEvalTerm M (var 4)
      (wellScoped_var (d := d) (k := 4) (by omega)) x env =
        baseObj M (M.natEmbed iv))
    (htv : ChoraEvalTerm M (var 3)
      (wellScoped_var (d := d) (k := 3) (by omega)) x env =
        baseObj M (M.natEmbed tv))
    (hdv : ChoraEvalTerm M (var 2)
      (wellScoped_var (d := d) (k := 2) (by omega)) x env =
        baseObj M (M.natEmbed dv))
    (hcdv : ChoraEvalTerm M (var 1)
      (wellScoped_var (d := d) (k := 1) (by omega)) x env =
        baseObj M (M.natEmbed cdv))
    (hltv : ChoraEvalTerm M (var 0)
      (wellScoped_var (d := d) (by omega)) x env =
        baseObj M (M.natEmbed ltv)) :
    (∃ liv cv lv : ℕ,
        liv = iv + 1 ∧
        cv = 1 + Nat.pair 4 (Nat.pair iv tv) ∧
        lv = liv + ltv + 1 ∧
        higherMem M (baseObj M (M.natEmbed (code4 cv dv cdv lv)))
          (ChoraEvalTerm M S8 hS8 x
            (choraPushEnv (baseObj M (M.natEmbed lv))
              (choraPushEnv (baseObj M (M.natEmbed cv))
                (choraPushEnv (baseObj M (M.natEmbed liv)) env))))) →
      ChoraEvalWith M trPred (choraFormCMemConseqF S8) h x env cEnv := by
  have hExp : WellScopedChora d 0 (choraFormCMemConseqF S8) = true := h
  unfold choraFormCMemConseqF at hExp
  rw [choraEvalWith_proof_irrel M trPred (choraFormCMemConseqF S8) h hExp
    x env cEnv]
  unfold choraFormCMemConseqF
  have hE1 := wf_existsF_body hExp
  have hE2 := wf_existsF_body hE1
  have hBody := wf_existsF_body hE2
  have hSucc := wf_andF_left hBody
  have hR1 := wf_andF_right hBody
  have hTag := wf_andF_left hR1
  have hR2 := wf_andF_right hR1
  have hAdd := wf_andF_left hR2
  have hCode := wf_andF_right hR2
  have hv7' : WellScopedChoraTerm (d + 3) (var 7) = true :=
    wellScoped_var (d := d + 3) (k := 7) (by omega)
  have hv6' : WellScopedChoraTerm (d + 3) (var 6) = true :=
    wellScoped_var (d := d + 3) (k := 6) (by omega)
  have hv5' : WellScopedChoraTerm (d + 3) (var 5) = true :=
    wellScoped_var (d := d + 3) (k := 5) (by omega)
  have hv4' : WellScopedChoraTerm (d + 3) (var 4) = true :=
    wellScoped_var (d := d + 3) (k := 4) (by omega)
  have hv3' : WellScopedChoraTerm (d + 3) (var 3) = true :=
    wellScoped_var (d := d + 3) (k := 3) (by omega)
  have hv2' : WellScopedChoraTerm (d + 3) (var 2) = true :=
    wellScoped_var (d := d + 3) (k := 2) (by omega)
  have hv1' : WellScopedChoraTerm (d + 3) (var 1) = true :=
    wellScoped_var (d := d + 3) (k := 1) (by omega)
  have hv0' : WellScopedChoraTerm (d + 3) (var 0) = true :=
    wellScoped_var (d := d + 3) (by omega)
  rintro ⟨liv, cv, lv, hlivEq, hcvEq, hlvEq, hmem⟩
  refine (existsF_eval_canon M trPred _ hExp hE1 x env cEnv).2 ?_
  refine ⟨baseObj M (M.natEmbed liv), ?_⟩
  rw [existsF_eval_canon M trPred _ hE1 hE2
    x (choraPushEnv (baseObj M (M.natEmbed liv)) env) cEnv]
  refine ⟨baseObj M (M.natEmbed cv), ?_⟩
  rw [existsF_eval_canon M trPred _ hE2 hBody
    x (choraPushEnv (baseObj M (M.natEmbed cv))
      (choraPushEnv (baseObj M (M.natEmbed liv)) env)) cEnv]
  refine ⟨baseObj M (M.natEmbed lv), ?_⟩
  have hrev7 := choraEvalTerm_var_three_pushes M
    (baseObj M (M.natEmbed liv)) (baseObj M (M.natEmbed cv))
    (baseObj M (M.natEmbed lv)) x env 4 (by omega) iv hiv
  have hrev6 := choraEvalTerm_var_three_pushes M
    (baseObj M (M.natEmbed liv)) (baseObj M (M.natEmbed cv))
    (baseObj M (M.natEmbed lv)) x env 3 (by omega) tv htv
  have hrev5 := choraEvalTerm_var_three_pushes M
    (baseObj M (M.natEmbed liv)) (baseObj M (M.natEmbed cv))
    (baseObj M (M.natEmbed lv)) x env 2 (by omega) dv hdv
  have hrev4 := choraEvalTerm_var_three_pushes M
    (baseObj M (M.natEmbed liv)) (baseObj M (M.natEmbed cv))
    (baseObj M (M.natEmbed lv)) x env 1 (by omega) cdv hcdv
  have hrev3 := choraEvalTerm_var_three_pushes M
    (baseObj M (M.natEmbed liv)) (baseObj M (M.natEmbed cv))
    (baseObj M (M.natEmbed lv)) x env 0 (by omega) ltv hltv
  have hrev2 : ChoraEvalTerm M (var 2) hv2' x
      (choraPushEnv (baseObj M (M.natEmbed lv))
        (choraPushEnv (baseObj M (M.natEmbed cv))
          (choraPushEnv (baseObj M (M.natEmbed liv)) env))) =
        baseObj M (M.natEmbed liv) := by
    simp only [choraEvalTerm_var_succ_auto, choraEvalTerm_var_zero]
  have hrev1 : ChoraEvalTerm M (var 1) hv1' x
      (choraPushEnv (baseObj M (M.natEmbed lv))
        (choraPushEnv (baseObj M (M.natEmbed cv))
          (choraPushEnv (baseObj M (M.natEmbed liv)) env))) =
        baseObj M (M.natEmbed cv) := by
    simp only [choraEvalTerm_var_succ_auto, choraEvalTerm_var_zero]
  have hrev0 : ChoraEvalTerm M (var 0) hv0' x
      (choraPushEnv (baseObj M (M.natEmbed lv))
        (choraPushEnv (baseObj M (M.natEmbed cv))
          (choraPushEnv (baseObj M (M.natEmbed liv)) env))) =
        baseObj M (M.natEmbed lv) := by
    simp only [choraEvalTerm_var_zero]
  rw [andF_eval_canonical M trPred (succF (var 7) (var 2))
    _ hSucc hR1 x
    (choraPushEnv (baseObj M (M.natEmbed lv))
      (choraPushEnv (baseObj M (M.natEmbed cv))
        (choraPushEnv (baseObj M (M.natEmbed liv)) env))) cEnv]
  constructor
  · apply (succF_eval_nat_left M trPred (var 7) (var 2)
      hSucc hv7' hv2' x
      (choraPushEnv (baseObj M (M.natEmbed lv))
        (choraPushEnv (baseObj M (M.natEmbed cv))
          (choraPushEnv (baseObj M (M.natEmbed liv)) env))) cEnv iv hrev7).2
    simpa [hlivEq] using hrev2
  · rw [andF_eval_canonical M trPred (choraTagPairF 4 (var 7) (var 6) (var 1))
      _ hTag hR2 x
      (choraPushEnv (baseObj M (M.natEmbed lv))
        (choraPushEnv (baseObj M (M.natEmbed cv))
          (choraPushEnv (baseObj M (M.natEmbed liv)) env))) cEnv]
    constructor
    · apply (choraTagPairF_eval M trPred 4 (var 7) (var 6) (var 1)
        hv7' hv6' hv1' hTag x
        (choraPushEnv (baseObj M (M.natEmbed lv))
          (choraPushEnv (baseObj M (M.natEmbed cv))
            (choraPushEnv (baseObj M (M.natEmbed liv)) env))) cEnv).2
      exact ⟨iv, tv, cv, hrev7, hrev6, hrev1, hcvEq⟩
    · rw [andF_eval_canonical M trPred (addSuccF (var 2) (var 3) (var 0))
        _ hAdd hCode x
        (choraPushEnv (baseObj M (M.natEmbed lv))
          (choraPushEnv (baseObj M (M.natEmbed cv))
            (choraPushEnv (baseObj M (M.natEmbed liv)) env))) cEnv]
      constructor
      · apply (addSuccF_eval M trPred (var 2) (var 3) (var 0)
          hv2' hv3' hv0' hAdd x
          (choraPushEnv (baseObj M (M.natEmbed lv))
            (choraPushEnv (baseObj M (M.natEmbed cv))
              (choraPushEnv (baseObj M (M.natEmbed liv)) env))) cEnv).2
        exact ⟨liv, ltv, lv, hrev2, hrev3, hrev0, hlvEq⟩
      · apply (choraCode4MemF_eval M trPred (var 1) (var 5) (var 4) (var 0) S8
          hv1' hv5' hv4' hv0' hS8 hCode x
          (choraPushEnv (baseObj M (M.natEmbed lv))
            (choraPushEnv (baseObj M (M.natEmbed cv))
              (choraPushEnv (baseObj M (M.natEmbed liv)) env))) cEnv).2
        refine ⟨cv, dv, cdv, lv, code4 cv dv cdv lv, ?_, ?_, ?_, ?_, rfl, ?_⟩
        · exact hrev1
        · exact hrev5
        · exact hrev4
        · exact hrev0
        · exact hmem
