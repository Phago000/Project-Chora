/-
Copyright (c) 2026 Project Chora. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Project Chora
-/
module

public import Chora.ChoraFormRulesCompBase

/-! # Forward evaluation of a tagged consequent -/

set_option linter.style.longLine false
set_option linter.unusedSimpArgs false
set_option linter.style.multiGoal false
@[expose] public section

universe u

theorem choraFormTagConseq_eval_forward (M : UniverseModel.{u})
    (trPred : HigherObj M.Carrier → HigherObj M.Carrier → Prop) {dep : ℕ}
    {S6 : ChoraTerm}
    (tag : ℕ)
    (hS6 : WellScopedChoraTerm (dep + 6) S6 = true)
    (h : WellScopedChora (dep + 4) 0
      (existsF (existsF
        (andF (taggedCodeF tag (var 5) (var 1))
          (andF (succF (var 2) (var 0))
            (choraCode4MemF (var 1) (var 4) (var 3) (var 0) S6))))) = true)
    (x : HigherObj M.Carrier) (env : Fin dep → HigherObj M.Carrier)
    (cEnv : Fin 0 → MetaClass M.Carrier)
    (c d cd l : ℕ) :
    ChoraEvalWith M trPred
      (existsF (existsF
        (andF (taggedCodeF tag (var 5) (var 1))
          (andF (succF (var 2) (var 0))
            (choraCode4MemF (var 1) (var 4) (var 3) (var 0) S6))))) h x
      (choraPushEnv (baseObj M (M.natEmbed l))
        (choraPushEnv (baseObj M (M.natEmbed cd))
          (choraPushEnv (baseObj M (M.natEmbed d))
            (choraPushEnv (baseObj M (M.natEmbed c)) env)))) cEnv →
      ∃ c' l' : ℕ,
        c' = 1 + Nat.pair tag c ∧ l' = l + 1 ∧
        higherMem M (baseObj M (M.natEmbed (code4 c' d cd l')))
          (ChoraEvalTerm M S6 hS6 x
            (choraPushEnv (baseObj M (M.natEmbed l'))
              (choraPushEnv (baseObj M (M.natEmbed c'))
                (choraPushEnv (baseObj M (M.natEmbed l))
                  (choraPushEnv (baseObj M (M.natEmbed cd))
                    (choraPushEnv (baseObj M (M.natEmbed d))
                      (choraPushEnv (baseObj M (M.natEmbed c)) env))))))) := by
  have hExp : WellScopedChora (dep + 4) 0
      (existsF (existsF
        (andF (taggedCodeF tag (var 5) (var 1))
          (andF (succF (var 2) (var 0))
            (choraCode4MemF (var 1) (var 4) (var 3) (var 0) S6))))) = true := h
  rw [choraEvalWith_proof_irrel M trPred
    (existsF (existsF
      (andF (taggedCodeF tag (var 5) (var 1))
        (andF (succF (var 2) (var 0))
          (choraCode4MemF (var 1) (var 4) (var 3) (var 0) S6)))))
    h hExp x
    (choraPushEnv (baseObj M (M.natEmbed l))
      (choraPushEnv (baseObj M (M.natEmbed cd))
        (choraPushEnv (baseObj M (M.natEmbed d))
          (choraPushEnv (baseObj M (M.natEmbed c)) env)))) cEnv]
  have hE1 := wf_existsF_body hExp
  have hBody := wf_existsF_body hE1
  have hTag := wf_andF_left hBody
  have hRest := wf_andF_right hBody
  have hSucc := wf_andF_left hRest
  have hCode := wf_andF_right hRest
  have hv5' : WellScopedChoraTerm (dep + 6) (var 5) = true :=
    wellScoped_var (d := dep + 6) (k := 5) (by omega)
  have hv4' : WellScopedChoraTerm (dep + 6) (var 4) = true :=
    wellScoped_var (d := dep + 6) (k := 4) (by omega)
  have hv3' : WellScopedChoraTerm (dep + 6) (var 3) = true :=
    wellScoped_var (d := dep + 6) (k := 3) (by omega)
  have hv2' : WellScopedChoraTerm (dep + 6) (var 2) = true :=
    wellScoped_var (d := dep + 6) (k := 2) (by omega)
  have hv1' : WellScopedChoraTerm (dep + 6) (var 1) = true :=
    wellScoped_var (d := dep + 6) (k := 1) (by omega)
  have hv0' : WellScopedChoraTerm (dep + 6) (var 0) = true :=
    wellScoped_var (d := dep + 6) (by omega)
  let env4 : Fin (dep + 4) → HigherObj M.Carrier :=
    choraPushEnv (baseObj M (M.natEmbed l))
      (choraPushEnv (baseObj M (M.natEmbed cd))
        (choraPushEnv (baseObj M (M.natEmbed d))
          (choraPushEnv (baseObj M (M.natEmbed c)) env)))
  intro he
  rw [existsF_eval_canon M trPred _ hExp hE1 x env4 cEnv] at he
  rcases he with ⟨c'Val, hc'⟩
  rw [existsF_eval_canon M trPred _ hE1 hBody
    x (choraPushEnv c'Val env4) cEnv] at hc'
  rcases hc' with ⟨l'Val, hbody⟩
  rw [andF_eval_canonical M trPred (taggedCodeF tag (var 5) (var 1))
    _ hTag hRest x
    (choraPushEnv l'Val (choraPushEnv c'Val env4)) cEnv] at hbody
  rcases hbody with ⟨hTagE, hRestE⟩
  rw [andF_eval_canonical M trPred (succF (var 2) (var 0))
    _ hSucc hCode x
    (choraPushEnv l'Val (choraPushEnv c'Val env4)) cEnv] at hRestE
  rcases hRestE with ⟨hSuccE, hCodeE⟩
  have hV5 : ChoraEvalTerm M (var 5) hv5' x
      (choraPushEnv l'Val (choraPushEnv c'Val env4)) =
        baseObj M (M.natEmbed c) := by
    simp only [env4, choraEvalTerm_var_zero, choraEvalTerm_var_succ_auto]
  have hV4 : ChoraEvalTerm M (var 4) hv4' x
      (choraPushEnv l'Val (choraPushEnv c'Val env4)) =
        baseObj M (M.natEmbed d) := by
    simp only [env4, choraEvalTerm_var_zero, choraEvalTerm_var_succ_auto]
  have hV3 : ChoraEvalTerm M (var 3) hv3' x
      (choraPushEnv l'Val (choraPushEnv c'Val env4)) =
        baseObj M (M.natEmbed cd) := by
    simp only [env4, choraEvalTerm_var_zero, choraEvalTerm_var_succ_auto]
  have hV2 : ChoraEvalTerm M (var 2) hv2' x
      (choraPushEnv l'Val (choraPushEnv c'Val env4)) =
        baseObj M (M.natEmbed l) := by
    simp only [env4, choraEvalTerm_var_zero, choraEvalTerm_var_succ_auto]
  have hV1 : ChoraEvalTerm M (var 1) hv1' x
      (choraPushEnv l'Val (choraPushEnv c'Val env4)) = c'Val := by
    simp only [choraEvalTerm_var_succ_auto, choraEvalTerm_var_zero]
  have hV0 : ChoraEvalTerm M (var 0) hv0' x
      (choraPushEnv l'Val (choraPushEnv c'Val env4)) = l'Val := by
    simp only [choraEvalTerm_var_zero]
  rcases (taggedCodeF_eval M trPred tag (var 5) (var 1)
    hv5' hv1' hTag x
    (choraPushEnv l'Val (choraPushEnv c'Val env4)) cEnv).1 hTagE with
    ⟨pval, rval, hp, hr, hpair⟩
  have hpEq : pval = c :=
    M.natEmbed_inj (baseObj_injective M (hp.symm.trans hV5))
  have hc'Val : c'Val = baseObj M (M.natEmbed rval) :=
    (hr.symm.trans hV1).symm
  have hc'ValEq : rval = 1 + Nat.pair tag c := by
    rw [hpair, hpEq]
  have hSuccRes := (succF_eval_nat_left M trPred (var 2) (var 0)
    hSucc hv2' hv0' x
    (choraPushEnv l'Val (choraPushEnv c'Val env4)) cEnv l hV2).1 hSuccE
  have hl'Val : l'Val = baseObj M (M.natEmbed (l + 1)) :=
    hV0.symm.trans hSuccRes
  rcases (choraCode4MemF_eval M trPred (var 1) (var 4) (var 3) (var 0) S6
    hv1' hv4' hv3' hv0' hS6 hCode x
    (choraPushEnv l'Val (choraPushEnv c'Val env4)) cEnv).1 hCodeE with
    ⟨cv, dv, cdv, lv, pv, hcv, hdv, hcdv, hlv, hcode, hmem⟩
  have hcvEq : cv = rval := by
    have heq := (hcv.symm.trans hV1).trans hc'Val
    exact M.natEmbed_inj (baseObj_injective M heq)
  have hdvEq : dv = d :=
    M.natEmbed_inj (baseObj_injective M (hdv.symm.trans hV4))
  have hcdvEq : cdv = cd :=
    M.natEmbed_inj (baseObj_injective M (hcdv.symm.trans hV3))
  have hlvEq : lv = l + 1 := by
    have heq := (hlv.symm.trans hV0).trans hl'Val
    exact M.natEmbed_inj (baseObj_injective M heq)
  have hcodeTarget : pv = code4 rval d cd (l + 1) := by
    rw [← hcode, hcvEq, hdvEq, hcdvEq, hlvEq]
  rw [hcodeTarget, hc'Val, hl'Val] at hmem
  exact ⟨rval, l + 1, hc'ValEq, rfl, hmem⟩
