/-
Copyright (c) 2026 Project Chora. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Project Chora
-/
module

public import Chora.ChoraFormRulesAtomBase

/-! # Forward evaluation of the class-membership consequent -/

set_option linter.style.longLine false
set_option linter.unusedSimpArgs false
set_option linter.style.multiGoal false
@[expose] public section

universe u

theorem choraFormCMemConseqF_eval_forward (M : UniverseModel.{u})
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
    ChoraEvalWith M trPred (choraFormCMemConseqF S8) h x env cEnv →
      ∃ liv cv lv : ℕ,
        liv = iv + 1 ∧
        cv = 1 + Nat.pair 4 (Nat.pair iv tv) ∧
        lv = liv + ltv + 1 ∧
        higherMem M (baseObj M (M.natEmbed (code4 cv dv cdv lv)))
          (ChoraEvalTerm M S8 hS8 x
            (choraPushEnv (baseObj M (M.natEmbed lv))
              (choraPushEnv (baseObj M (M.natEmbed cv))
                (choraPushEnv (baseObj M (M.natEmbed liv)) env)))) := by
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
  intro he
  rw [existsF_eval_canon M trPred _ hExp hE1 x env cEnv] at he
  rcases he with ⟨liVal, hliE⟩
  rw [existsF_eval_canon M trPred _ hE1 hE2
    x (choraPushEnv liVal env) cEnv] at hliE
  rcases hliE with ⟨cVal, hcE⟩
  rw [existsF_eval_canon M trPred _ hE2 hBody
    x (choraPushEnv cVal (choraPushEnv liVal env)) cEnv] at hcE
  rcases hcE with ⟨lVal, hbody⟩
  rw [andF_eval_canonical M trPred (succF (var 7) (var 2))
    _ hSucc hR1 x
    (choraPushEnv lVal (choraPushEnv cVal (choraPushEnv liVal env))) cEnv] at hbody
  rcases hbody with ⟨hSuccE, hRestE⟩
  rw [andF_eval_canonical M trPred (choraTagPairF 4 (var 7) (var 6) (var 1))
    _ hTag hR2 x
    (choraPushEnv lVal (choraPushEnv cVal (choraPushEnv liVal env))) cEnv] at hRestE
  rcases hRestE with ⟨hTagE, hRest2E⟩
  rw [andF_eval_canonical M trPred (addSuccF (var 2) (var 3) (var 0))
    _ hAdd hCode x
    (choraPushEnv lVal (choraPushEnv cVal (choraPushEnv liVal env))) cEnv] at hRest2E
  rcases hRest2E with ⟨hAddE, hCodeE⟩
  have hred7 := choraEvalTerm_var_three_pushes M liVal cVal lVal x env
    4 (by omega) iv hiv
  have hred6 := choraEvalTerm_var_three_pushes M liVal cVal lVal x env
    3 (by omega) tv htv
  have hred5 := choraEvalTerm_var_three_pushes M liVal cVal lVal x env
    2 (by omega) dv hdv
  have hred4 := choraEvalTerm_var_three_pushes M liVal cVal lVal x env
    1 (by omega) cdv hcdv
  have hred3 := choraEvalTerm_var_three_pushes M liVal cVal lVal x env
    0 (by omega) ltv hltv
  have hred2 : ChoraEvalTerm M (var 2) hv2' x
      (choraPushEnv lVal (choraPushEnv cVal (choraPushEnv liVal env))) =
        liVal := by
    simp only [choraEvalTerm_var_succ_auto, choraEvalTerm_var_zero]
  have hred1 : ChoraEvalTerm M (var 1) hv1' x
      (choraPushEnv lVal (choraPushEnv cVal (choraPushEnv liVal env))) =
        cVal := by
    simp only [choraEvalTerm_var_succ_auto, choraEvalTerm_var_zero]
  have hred0 : ChoraEvalTerm M (var 0) hv0' x
      (choraPushEnv lVal (choraPushEnv cVal (choraPushEnv liVal env))) =
        lVal := by
    simp only [choraEvalTerm_var_zero]
  have hsuccRes := (succF_eval_nat_left M trPred (var 7) (var 2)
    hSucc hv7' hv2' x
      (choraPushEnv lVal (choraPushEnv cVal (choraPushEnv liVal env))) cEnv
      iv hred7).1 hSuccE
  have hliVal : liVal = baseObj M (M.natEmbed (iv + 1)) :=
    hred2.symm.trans hsuccRes
  rcases (choraTagPairF_eval M trPred 4 (var 7) (var 6) (var 1)
    hv7' hv6' hv1' hTag x
      (choraPushEnv lVal (choraPushEnv cVal (choraPushEnv liVal env))) cEnv).1
        hTagE with
    ⟨av, bv, rv, hav, hbv, hrv, htagEq⟩
  have havEq : av = iv :=
    M.natEmbed_inj (baseObj_injective M (hav.symm.trans hred7))
  have hbvEq : bv = tv :=
    M.natEmbed_inj (baseObj_injective M (hbv.symm.trans hred6))
  have hcVal : cVal = baseObj M (M.natEmbed rv) :=
    (hrv.symm.trans hred1).symm
  have htagEq' : rv = 1 + Nat.pair 4 (Nat.pair iv tv) := by
    rw [htagEq, havEq, hbvEq]
  rcases (addSuccF_eval M trPred (var 2) (var 3) (var 0)
    hv2' hv3' hv0' hAdd x
      (choraPushEnv lVal (choraPushEnv cVal (choraPushEnv liVal env))) cEnv).1
        hAddE with
    ⟨a1, a2, out, ha1, ha2, ha0, hsum⟩
  have ha1Eq : a1 = iv + 1 := by
    have heq := (ha1.symm.trans hred2).trans hliVal
    exact M.natEmbed_inj (baseObj_injective M heq)
  have ha2Eq : a2 = ltv :=
    M.natEmbed_inj (baseObj_injective M (ha2.symm.trans hred3))
  have hlVal : lVal = baseObj M (M.natEmbed out) :=
    (ha0.symm.trans hred0).symm
  have hsum' : out = (iv + 1) + ltv + 1 := by
    rw [hsum, ha1Eq, ha2Eq]
  rcases (choraCode4MemF_eval M trPred (var 1) (var 5) (var 4) (var 0) S8
    hv1' hv5' hv4' hv0' hS8 hCode x
      (choraPushEnv lVal (choraPushEnv cVal (choraPushEnv liVal env))) cEnv).1
        hCodeE with
    ⟨c4v, d4v, cd4v, l4v, pv, hc4, hd4, hcd4, hl4, hcodeEq, hmem⟩
  have hc4v : c4v = rv := by
    have heq := (hc4.symm.trans hred1).trans hcVal
    exact M.natEmbed_inj (baseObj_injective M heq)
  have hd4v : d4v = dv :=
    M.natEmbed_inj (baseObj_injective M (hd4.symm.trans hred5))
  have hcd4v : cd4v = cdv :=
    M.natEmbed_inj (baseObj_injective M (hcd4.symm.trans hred4))
  have hl4v : l4v = out := by
    have heq := (hl4.symm.trans hred0).trans hlVal
    exact M.natEmbed_inj (baseObj_injective M heq)
  have hcodeTarget : pv = code4 rv dv cdv out := by
    rw [← hcodeEq, hc4v, hd4v, hcd4v, hl4v]
  rw [hcodeTarget, hliVal, hcVal, hlVal] at hmem
  exact ⟨iv + 1, rv, out, rfl, htagEq', hsum', hmem⟩
