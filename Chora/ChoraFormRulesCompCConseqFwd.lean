/-
Copyright (c) 2026 Project Chora. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Project Chora
-/
module

public import Chora.ChoraFormRulesCompBase

/-! # Forward evaluation of the conjunction consequent -/

set_option linter.style.longLine false
set_option linter.unusedSimpArgs false
set_option linter.style.multiGoal false
@[expose] public section

universe u

theorem choraFormCConseq_eval_forward (M : UniverseModel.{u})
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
                (choraPushEnv (baseObj M (M.natEmbed c1)) env)))))) cEnv →
      ∃ cv lv : ℕ,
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
                          (choraPushEnv (baseObj M (M.natEmbed c1)) env))))))))) := by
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
  intro he
  rw [existsF_eval_canon M trPred _ hExp hE1 x env6 cEnv] at he
  rcases he with ⟨cVal, hc⟩
  rw [existsF_eval_canon M trPred _ hE1 hBody
    x (choraPushEnv cVal env6) cEnv] at hc
  rcases hc with ⟨lVal, hbody⟩
  rw [andF_eval_canonical M trPred (choraTagPairF 7 (var 7) (var 6) (var 1))
    _ hTag hRest x (choraPushEnv lVal (choraPushEnv cVal env6)) cEnv] at hbody
  rcases hbody with ⟨hTagE, hRestE⟩
  rw [andF_eval_canonical M trPred (addSuccF (var 3) (var 2) (var 0))
    _ hAdd hCode x (choraPushEnv lVal (choraPushEnv cVal env6)) cEnv] at hRestE
  rcases hRestE with ⟨hAddE, hCodeE⟩
  have hred7 := choraEvalTerm_var_two_pushes M cVal lVal x env6 5 (by omega) c1 hVar5
  have hred6 := choraEvalTerm_var_two_pushes M cVal lVal x env6 4 (by omega) c2 hVar4
  have hred5 := choraEvalTerm_var_two_pushes M cVal lVal x env6 3 (by omega) d hVar3
  have hred4 := choraEvalTerm_var_two_pushes M cVal lVal x env6 2 (by omega) cd hVar2
  have hred3 := choraEvalTerm_var_two_pushes M cVal lVal x env6 1 (by omega) l1 hVar1
  have hred2 := choraEvalTerm_var_two_pushes M cVal lVal x env6 0 (by omega) l2 hVar0
  have hred1 : ChoraEvalTerm M (var 1) hv1' x
      (choraPushEnv lVal (choraPushEnv cVal env6)) = cVal := by
    simp only [choraEvalTerm_var_succ_auto, choraEvalTerm_var_zero]
  have hred0 : ChoraEvalTerm M (var 0) hv0' x
      (choraPushEnv lVal (choraPushEnv cVal env6)) = lVal := by
    simp only [choraEvalTerm_var_zero]
  rcases (choraTagPairF_eval M trPred 7 (var 7) (var 6) (var 1)
    hv7' hv6' hv1' hTag x (choraPushEnv lVal (choraPushEnv cVal env6)) cEnv).1
      hTagE with
    ⟨c1v, c2v, rv, h7, h6, h1, hpair⟩
  have hc1v : c1v = c1 :=
    M.natEmbed_inj (baseObj_injective M (h7.symm.trans hred7))
  have hc2v : c2v = c2 :=
    M.natEmbed_inj (baseObj_injective M (h6.symm.trans hred6))
  have hcVal : cVal = baseObj M (M.natEmbed rv) :=
    (h1.symm.trans hred1).symm
  have hpair' : rv = 1 + Nat.pair 7 (Nat.pair c1 c2) := by
    rw [hpair, hc1v, hc2v]
  rcases (addSuccF_eval M trPred (var 3) (var 2) (var 0)
    hv3' hv2' hv0' hAdd x (choraPushEnv lVal (choraPushEnv cVal env6)) cEnv).1
      hAddE with
    ⟨a1, a2, out, ha1, ha2, ha0, hsum⟩
  have ha1' : a1 = l1 :=
    M.natEmbed_inj (baseObj_injective M (ha1.symm.trans hred3))
  have ha2' : a2 = l2 :=
    M.natEmbed_inj (baseObj_injective M (ha2.symm.trans hred2))
  have hlVal : lVal = baseObj M (M.natEmbed out) :=
    (ha0.symm.trans hred0).symm
  have hsum' : out = l1 + l2 + 1 := by
    rw [hsum, ha1', ha2']
  rcases (choraCode4MemF_eval M trPred (var 1) (var 5) (var 4) (var 0) S8
    hv1' hv5' hv4' hv0' hS8 hCode x
      (choraPushEnv lVal (choraPushEnv cVal env6)) cEnv).1 hCodeE with
    ⟨c4v, d4v, cd4v, l4v, pv, hc4, hd4, hcd4, hl4, hcodeEq, hmem⟩
  have hc4v : c4v = rv := by
    have heq := (hc4.symm.trans hred1).trans hcVal
    exact M.natEmbed_inj (baseObj_injective M heq)
  have hd4v : d4v = d :=
    M.natEmbed_inj (baseObj_injective M (hd4.symm.trans hred5))
  have hcd4v : cd4v = cd :=
    M.natEmbed_inj (baseObj_injective M (hcd4.symm.trans hred4))
  have hl4v : l4v = out := by
    have heq := (hl4.symm.trans hred0).trans hlVal
    exact M.natEmbed_inj (baseObj_injective M heq)
  have hcodeTarget : pv = code4 rv d cd out := by
    rw [← hcodeEq, hc4v, hd4v, hcd4v, hl4v]
  rw [hcodeTarget, hcVal, hlVal] at hmem
  exact ⟨rv, out, hpair', hsum', hmem⟩
