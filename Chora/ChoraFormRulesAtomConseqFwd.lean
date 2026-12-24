/-
Copyright (c) 2026 Project Chora. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Project Chora
-/
module

public import Chora.ChoraFormRulesAtomBase

/-! # Forward evaluation of the binary-term consequent -/

set_option linter.style.longLine false
set_option linter.unusedSimpArgs false
set_option linter.style.multiGoal false
@[expose] public section

universe u

theorem choraFormBinConseqF_eval_forward (M : UniverseModel.{u})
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
    ChoraEvalWith M trPred (choraFormBinConseqF S9) h x env cEnv →
      ∃ cv lv : ℕ,
        cv = 1 + Nat.pair tagv (Nat.pair t1v t2v) ∧
        lv = l1v + l2v + 1 ∧
        higherMem M (baseObj M (M.natEmbed (code4 cv dv cdv lv)))
          (ChoraEvalTerm M S9 hS9 x
            (choraPushEnv (baseObj M (M.natEmbed lv))
              (choraPushEnv (baseObj M (M.natEmbed cv)) env))) := by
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
  intro he
  rw [existsF_eval_canon M trPred _ hExp hE1 x env cEnv] at he
  rcases he with ⟨cVal, hc⟩
  rw [existsF_eval_canon M trPred _ hE1 hBody
    x (choraPushEnv cVal env) cEnv] at hc
  rcases hc with ⟨lVal, hbody⟩
  rw [andF_eval_canonical M trPred
    (pairTaggedVarF (var 8) (var 7) (var 6) (var 1))
    _ hPair hRest x (choraPushEnv lVal (choraPushEnv cVal env)) cEnv] at hbody
  rcases hbody with ⟨hPairEval, hRestEval⟩
  rw [andF_eval_canonical M trPred (addSuccF (var 3) (var 2) (var 0))
    _ hAdd hCode x (choraPushEnv lVal (choraPushEnv cVal env)) cEnv] at hRestEval
  rcases hRestEval with ⟨hAddEval, hCodeEval⟩
  have hred8 := choraEvalTerm_var_two_pushes M cVal lVal x env 6 (by omega) tagv htag
  have hred7 := choraEvalTerm_var_two_pushes M cVal lVal x env 5 (by omega) t1v ht1
  have hred6 := choraEvalTerm_var_two_pushes M cVal lVal x env 4 (by omega) t2v ht2
  have hred5 := choraEvalTerm_var_two_pushes M cVal lVal x env 3 (by omega) dv hdv
  have hred4 := choraEvalTerm_var_two_pushes M cVal lVal x env 2 (by omega) cdv hcdv
  have hred3 := choraEvalTerm_var_two_pushes M cVal lVal x env 1 (by omega) l1v hl1
  have hred2 := choraEvalTerm_var_two_pushes M cVal lVal x env 0 (by omega) l2v hl2
  have hred1 : ChoraEvalTerm M (var 1) hv1' x
      (choraPushEnv lVal (choraPushEnv cVal env)) = cVal := by
    simp only [choraEvalTerm_var_succ_auto, choraEvalTerm_var_zero]
  have hred0 : ChoraEvalTerm M (var 0) hv0' x
      (choraPushEnv lVal (choraPushEnv cVal env)) = lVal := by
    simp only [choraEvalTerm_var_zero]
  rcases (pairTaggedVarF_eval M trPred (var 8) (var 7) (var 6) (var 1)
    hv8' hv7' hv6' hv1' hPair x (choraPushEnv lVal (choraPushEnv cVal env)) cEnv).1
      hPairEval with
    ⟨tpv, apv, bpv, rpv, hp8, hp7, hp6, hp1, hpairEq⟩
  have htpv : tpv = tagv :=
    M.natEmbed_inj (baseObj_injective M (hp8.symm.trans hred8))
  have hapv : apv = t1v :=
    M.natEmbed_inj (baseObj_injective M (hp7.symm.trans hred7))
  have hbpv : bpv = t2v :=
    M.natEmbed_inj (baseObj_injective M (hp6.symm.trans hred6))
  have hcVal : cVal = baseObj M (M.natEmbed rpv) :=
    (hp1.symm.trans hred1).symm
  have hpairEq' : rpv = 1 + Nat.pair tagv (Nat.pair t1v t2v) := by
    rw [hpairEq, htpv, hapv, hbpv]
  rcases (addSuccF_eval M trPred (var 3) (var 2) (var 0)
    hv3' hv2' hv0' hAdd x (choraPushEnv lVal (choraPushEnv cVal env)) cEnv).1
      hAddEval with
    ⟨a1, a2, out, ha1, ha2, ha0, hsum⟩
  have ha1' : a1 = l1v :=
    M.natEmbed_inj (baseObj_injective M (ha1.symm.trans hred3))
  have ha2' : a2 = l2v :=
    M.natEmbed_inj (baseObj_injective M (ha2.symm.trans hred2))
  have hlVal : lVal = baseObj M (M.natEmbed out) :=
    (ha0.symm.trans hred0).symm
  have hsum' : out = l1v + l2v + 1 := by
    rw [hsum, ha1', ha2']
  rcases (choraCode4MemF_eval M trPred (var 1) (var 5) (var 4) (var 0) S9
    hv1' hv5' hv4' hv0' hS9 hCode x (choraPushEnv lVal (choraPushEnv cVal env))
      cEnv).1 hCodeEval with
    ⟨c4v, d4v, cd4v, l4v, pv, hc4, hd4, hcd4, hl4, hcodeEq, hmem⟩
  have hc4v : c4v = rpv := by
    have heq := (hc4.symm.trans hred1).trans hcVal
    exact M.natEmbed_inj (baseObj_injective M heq)
  have hd4v : d4v = dv :=
    M.natEmbed_inj (baseObj_injective M (hd4.symm.trans hred5))
  have hcd4v : cd4v = cdv :=
    M.natEmbed_inj (baseObj_injective M (hcd4.symm.trans hred4))
  have hl4v : l4v = out := by
    have heq := (hl4.symm.trans hred0).trans hlVal
    exact M.natEmbed_inj (baseObj_injective M heq)
  have hcodeTarget : pv = code4 rpv dv cdv out := by
    rw [← hcodeEq, hc4v, hd4v, hcd4v, hl4v]
  rw [hcodeTarget, hcVal, hlVal] at hmem
  exact ⟨rpv, out, hpairEq', hsum', hmem⟩
