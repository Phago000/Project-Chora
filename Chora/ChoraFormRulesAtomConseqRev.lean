/-
Copyright (c) 2026 Project Chora. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Project Chora
-/
module

public import Chora.ChoraFormRulesAtomBase

/-! # Reverse evaluation of the binary-term consequent -/

set_option linter.style.longLine false
set_option linter.unusedSimpArgs false
set_option linter.style.multiGoal false
@[expose] public section

universe u

theorem choraFormBinConseqF_eval_reverse (M : UniverseModel.{u})
    (trPred : HigherObj M.Carrier → HigherObj M.Carrier → Prop) {d : ℕ}
    {S9 : ChoraTerm}
    (hd : 7 ≤ d) (hS9 : WellScopedChoraTerm (d + 2) S9 = true)
    (h : WellScopedChora d 0 (choraFormBinConseqF S9) = true)
    (x : HigherObj M.Carrier) (env : Fin d → HigherObj M.Carrier)
    (cEnv : Fin 0 → MetaClass M.Carrier)
    (tagv t1v t2v dv cdv l1v l2v : ℕ)
    (htag : ChoraEvalTerm M (var 6)
      (wellScoped_var (d := d) (k := 6) (by omega)) x env =
        baseObj M (M.natEmbed tagv))
    (ht1 : ChoraEvalTerm M (var 5)
      (wellScoped_var (d := d) (k := 5) (by omega)) x env =
        baseObj M (M.natEmbed t1v))
    (ht2 : ChoraEvalTerm M (var 4)
      (wellScoped_var (d := d) (k := 4) (by omega)) x env =
        baseObj M (M.natEmbed t2v))
    (hdv : ChoraEvalTerm M (var 3)
      (wellScoped_var (d := d) (k := 3) (by omega)) x env =
        baseObj M (M.natEmbed dv))
    (hcdv : ChoraEvalTerm M (var 2)
      (wellScoped_var (d := d) (k := 2) (by omega)) x env =
        baseObj M (M.natEmbed cdv))
    (hl1 : ChoraEvalTerm M (var 1)
      (wellScoped_var (d := d) (k := 1) (by omega)) x env =
        baseObj M (M.natEmbed l1v))
    (hl2 : ChoraEvalTerm M (var 0)
      (wellScoped_var (d := d) (by omega)) x env =
        baseObj M (M.natEmbed l2v)) :
      (∃ cv lv : ℕ,
        cv = 1 + Nat.pair tagv (Nat.pair t1v t2v) ∧
        lv = l1v + l2v + 1 ∧
        higherMem M (baseObj M (M.natEmbed (code4 cv dv cdv lv)))
          (ChoraEvalTerm M S9 hS9 x
            (choraPushEnv (baseObj M (M.natEmbed lv))
              (choraPushEnv (baseObj M (M.natEmbed cv)) env)))) →
    ChoraEvalWith M trPred (choraFormBinConseqF S9) h x env cEnv := by
  have hExp : WellScopedChora d 0 (choraFormBinConseqF S9) = true := h
  unfold choraFormBinConseqF at hExp
  rw [choraEvalWith_proof_irrel M trPred (choraFormBinConseqF S9) h hExp
    x env cEnv]
  unfold choraFormBinConseqF
  have hE1 := wf_existsF_body hExp
  have hBody := wf_existsF_body hE1
  have hPair := wf_andF_left hBody
  have hRest := wf_andF_right hBody
  have hAdd := wf_andF_left hRest
  have hCode := wf_andF_right hRest
  have hv8' : WellScopedChoraTerm (d + 2) (var 8) = true :=
    wellScoped_var (d := d + 2) (k := 8) (by omega)
  have hv7' : WellScopedChoraTerm (d + 2) (var 7) = true :=
    wellScoped_var (d := d + 2) (k := 7) (by omega)
  have hv6' : WellScopedChoraTerm (d + 2) (var 6) = true :=
    wellScoped_var (d := d + 2) (k := 6) (by omega)
  have hv5' : WellScopedChoraTerm (d + 2) (var 5) = true :=
    wellScoped_var (d := d + 2) (k := 5) (by omega)
  have hv4' : WellScopedChoraTerm (d + 2) (var 4) = true :=
    wellScoped_var (d := d + 2) (k := 4) (by omega)
  have hv3' : WellScopedChoraTerm (d + 2) (var 3) = true :=
    wellScoped_var (d := d + 2) (k := 3) (by omega)
  have hv2' : WellScopedChoraTerm (d + 2) (var 2) = true :=
    wellScoped_var (d := d + 2) (k := 2) (by omega)
  have hv1' : WellScopedChoraTerm (d + 2) (var 1) = true :=
    wellScoped_var (d := d + 2) (k := 1) (by omega)
  have hv0' : WellScopedChoraTerm (d + 2) (var 0) = true :=
    wellScoped_var (d := d + 2) (by omega)
  rintro ⟨cv, lv, hcvEq, hlvEq, hmem⟩
  refine (existsF_eval_canon M trPred _ hExp hE1 x env cEnv).2 ?_
  refine ⟨baseObj M (M.natEmbed cv), ?_⟩
  rw [existsF_eval_canon M trPred _ hE1 hBody
    x (choraPushEnv (baseObj M (M.natEmbed cv)) env) cEnv]
  refine ⟨baseObj M (M.natEmbed lv), ?_⟩
  have hrev8 := choraEvalTerm_var_two_pushes M
    (baseObj M (M.natEmbed cv)) (baseObj M (M.natEmbed lv)) x env
    6 (by omega) tagv htag
  have hrev7 := choraEvalTerm_var_two_pushes M
    (baseObj M (M.natEmbed cv)) (baseObj M (M.natEmbed lv)) x env
    5 (by omega) t1v ht1
  have hrev6 := choraEvalTerm_var_two_pushes M
    (baseObj M (M.natEmbed cv)) (baseObj M (M.natEmbed lv)) x env
    4 (by omega) t2v ht2
  have hrev5 := choraEvalTerm_var_two_pushes M
    (baseObj M (M.natEmbed cv)) (baseObj M (M.natEmbed lv)) x env
    3 (by omega) dv hdv
  have hrev4 := choraEvalTerm_var_two_pushes M
    (baseObj M (M.natEmbed cv)) (baseObj M (M.natEmbed lv)) x env
    2 (by omega) cdv hcdv
  have hrev3 := choraEvalTerm_var_two_pushes M
    (baseObj M (M.natEmbed cv)) (baseObj M (M.natEmbed lv)) x env
    1 (by omega) l1v hl1
  have hrev2 := choraEvalTerm_var_two_pushes M
    (baseObj M (M.natEmbed cv)) (baseObj M (M.natEmbed lv)) x env
    0 (by omega) l2v hl2
  have hrev1 : ChoraEvalTerm M (var 1) hv1' x
      (choraPushEnv (baseObj M (M.natEmbed lv))
        (choraPushEnv (baseObj M (M.natEmbed cv)) env)) =
        baseObj M (M.natEmbed cv) := by
    simp only [choraEvalTerm_var_succ_auto, choraEvalTerm_var_zero]
  have hrev0 : ChoraEvalTerm M (var 0) hv0' x
      (choraPushEnv (baseObj M (M.natEmbed lv))
        (choraPushEnv (baseObj M (M.natEmbed cv)) env)) =
        baseObj M (M.natEmbed lv) := by
    simp only [choraEvalTerm_var_zero]
  rw [andF_eval_canonical M trPred
    (pairTaggedVarF (var 8) (var 7) (var 6) (var 1))
    _ hPair hRest x
    (choraPushEnv (baseObj M (M.natEmbed lv))
      (choraPushEnv (baseObj M (M.natEmbed cv)) env)) cEnv]
  constructor
  · apply (pairTaggedVarF_eval M trPred (var 8) (var 7) (var 6) (var 1)
      hv8' hv7' hv6' hv1' hPair x
      (choraPushEnv (baseObj M (M.natEmbed lv))
        (choraPushEnv (baseObj M (M.natEmbed cv)) env)) cEnv).2
    exact ⟨tagv, t1v, t2v, cv, hrev8, hrev7, hrev6, hrev1, hcvEq⟩
  · rw [andF_eval_canonical M trPred (addSuccF (var 3) (var 2) (var 0))
      _ hAdd hCode x
      (choraPushEnv (baseObj M (M.natEmbed lv))
        (choraPushEnv (baseObj M (M.natEmbed cv)) env)) cEnv]
    constructor
    · apply (addSuccF_eval M trPred (var 3) (var 2) (var 0)
        hv3' hv2' hv0' hAdd x
        (choraPushEnv (baseObj M (M.natEmbed lv))
          (choraPushEnv (baseObj M (M.natEmbed cv)) env)) cEnv).2
      exact ⟨l1v, l2v, lv, hrev3, hrev2, hrev0, hlvEq⟩
    · apply (choraCode4MemF_eval M trPred (var 1) (var 5) (var 4) (var 0) S9
        hv1' hv5' hv4' hv0' hS9 hCode x
        (choraPushEnv (baseObj M (M.natEmbed lv))
          (choraPushEnv (baseObj M (M.natEmbed cv)) env)) cEnv).2
      refine ⟨cv, dv, cdv, lv, code4 cv dv cdv lv, ?_, ?_, ?_, ?_, rfl, ?_⟩
      · exact hrev1
      · exact hrev5
      · exact hrev4
      · exact hrev0
      · exact hmem
