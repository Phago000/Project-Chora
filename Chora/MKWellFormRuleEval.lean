/-
Copyright (c) 2026 Project Chora. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Project Chora
-/
module

public import Chora.MKWellFormSem
public import Chora.ChoraFormRulesAtom

/-!
# Evaluation of the mirrored MK closure rules

The five composite/class-membership rules are the canonical Stage 3C rules.
Only the shared variable/atomic rule needs a new evaluation proof, because its
tag set is restricted to `{e, m}` or `{e, m, tr}`.
-/

set_option linter.style.longLine false
set_option linter.unusedSimpArgs false
set_option linter.style.multiGoal false
set_option linter.longDeclaration false
@[expose] public section

universe u

private theorem mkFormTagAllowedF_eval (M : UniverseModel.{u})
    (trPred : HigherObj M.Carrier → HigherObj M.Carrier → Prop) {dep : ℕ}
    (allowTr : Bool) (t : ChoraTerm)
    (ht : WellScopedChoraTerm dep t = true)
    (h : WellScopedChora dep 0 (mkFormTagAllowedF allowTr t) = true)
    (x : HigherObj M.Carrier) (env : Fin dep → HigherObj M.Carrier)
    (cEnv : Fin 0 → MetaClass M.Carrier) (tv : ℕ)
    (htv : ChoraEvalTerm M t ht x env = baseObj M (M.natEmbed tv)) :
    ChoraEvalWith M trPred (mkFormTagAllowedF allowTr t) h x env cEnv ↔
      tv = 0 ∨ tv = 1 ∨ (allowTr = true ∧ tv = 5) := by
  have h0wf : WellScopedChora dep 0 (constNatF 0 t) = true :=
    constNatF_wellScoped 0 ht
  have h1wf : WellScopedChora dep 0 (constNatF 1 t) = true :=
    constNatF_wellScoped 1 ht
  have h5wf : WellScopedChora dep 0 (constNatF 5 t) = true :=
    constNatF_wellScoped 5 ht
  have h15wf : WellScopedChora dep 0
      (orF (constNatF 1 t) (constNatF 5 t)) = true :=
    orF_wellScoped h1wf h5wf
  have e0 := constNatF_eval_nat_eq M trPred 0 t (h := h0wf)
    (a := x) (env := env) (cEnv := cEnv) tv htv
  have e1 := constNatF_eval_nat_eq M trPred 1 t (h := h1wf)
    (a := x) (env := env) (cEnv := cEnv) tv htv
  have e5 := constNatF_eval_nat_eq M trPred 5 t (h := h5wf)
    (a := x) (env := env) (cEnv := cEnv) tv htv
  cases allowTr with
  | false =>
      change ChoraEvalWith M trPred
        (orF (constNatF 0 t) (constNatF 1 t)) h x env cEnv ↔
          tv = 0 ∨ tv = 1 ∨ (false = true ∧ tv = 5)
      rw [orF_eval_canon M trPred (constNatF 0 t) (constNatF 1 t)
        h h0wf h1wf x env cEnv]
      rw [e0, e1]
      simp
  | true =>
      change ChoraEvalWith M trPred
        (orF (constNatF 0 t) (orF (constNatF 1 t) (constNatF 5 t)))
          h x env cEnv ↔
          tv = 0 ∨ tv = 1 ∨ (true = true ∧ tv = 5)
      rw [orF_eval_canon M trPred (constNatF 0 t)
        (orF (constNatF 1 t) (constNatF 5 t)) h h0wf h15wf x env cEnv]
      rw [orF_eval_canon M trPred (constNatF 1 t) (constNatF 5 t)
        h15wf h1wf h5wf x env cEnv]
      rw [e0, e1, e5]
      simp

private theorem mkFormBinAnteF_eval (M : UniverseModel.{u})
    (trPred : HigherObj M.Carrier → HigherObj M.Carrier → Prop) {d : ℕ}
    (hd : 7 ≤ d) (allowTr : Bool)
    (h : WellScopedChora d 0 (mkFormBinAnteF allowTr) = true)
    (x : HigherObj M.Carrier) (env : Fin d → HigherObj M.Carrier)
    (cEnv : Fin 0 → MetaClass M.Carrier) :
    ChoraEvalWith M trPred (mkFormBinAnteF allowTr) h x env cEnv ↔
      ∃ tv t1v t2v dv cdv l1v l2v : ℕ,
        ChoraEvalTerm M (var 6)
          (wellScoped_var (d := d) (k := 6) (by omega)) x env =
            baseObj M (M.natEmbed tv) ∧
        ChoraEvalTerm M (var 5)
          (wellScoped_var (d := d) (k := 5) (by omega)) x env =
            baseObj M (M.natEmbed t1v) ∧
        ChoraEvalTerm M (var 4)
          (wellScoped_var (d := d) (k := 4) (by omega)) x env =
            baseObj M (M.natEmbed t2v) ∧
        ChoraEvalTerm M (var 3)
          (wellScoped_var (d := d) (k := 3) (by omega)) x env =
            baseObj M (M.natEmbed dv) ∧
        ChoraEvalTerm M (var 2)
          (wellScoped_var (d := d) (k := 2) (by omega)) x env =
            baseObj M (M.natEmbed cdv) ∧
        ChoraEvalTerm M (var 1)
          (wellScoped_var (d := d) (k := 1) (by omega)) x env =
            baseObj M (M.natEmbed l1v) ∧
        ChoraEvalTerm M (var 0)
          (wellScoped_var (d := d) (by omega)) x env =
            baseObj M (M.natEmbed l2v) ∧
        (tv = 0 ∨ tv = 1 ∨ (allowTr = true ∧ tv = 5)) ∧
        tv ≤ 5 ∧ tv ≠ 4 ∧ t1v ≤ dv ∧ l1v = choraTermLen t1v ∧
        t2v ≤ dv ∧ l2v = choraTermLen t2v := by
  have hExp : WellScopedChora d 0 (mkFormBinAnteF allowTr) = true := h
  unfold mkFormBinAnteF at hExp ⊢
  have hAnt := wf_andF_left hExp
  have hTag := wf_andF_right hExp
  rw [andF_eval_canonical M trPred choraFormBinAnteF
    (mkFormTagAllowedF allowTr (var 6)) (h := hExp) hAnt hTag x env cEnv]
  constructor
  · intro hh
    rcases (choraFormBinAnte_eval M trPred hd hAnt x env cEnv).1 hh.1 with
      ⟨tv, t1v, t2v, dv, cdv, l1v, l2v,
        h6, h5, h4, h3, h2, h1, h0,
        htag5, htag4, ht1, hl1, ht2, hl2⟩
    have hall : tv = 0 ∨ tv = 1 ∨ (allowTr = true ∧ tv = 5) :=
      (mkFormTagAllowedF_eval M trPred allowTr (var 6)
        (wellScoped_var (d := d) (k := 6) (by omega)) hTag x env cEnv tv h6).1 hh.2
    exact ⟨tv, t1v, t2v, dv, cdv, l1v, l2v,
      h6, h5, h4, h3, h2, h1, h0,
      hall, htag5, htag4, ht1, hl1, ht2, hl2⟩
  · rintro ⟨tv, t1v, t2v, dv, cdv, l1v, l2v, h6, h5, h4, h3, h2, h1, h0,
      hall, htag5, htag4, ht1, hl1, ht2, hl2⟩
    constructor
    · apply (choraFormBinAnte_eval M trPred hd hAnt x env cEnv).2
      exact ⟨tv, t1v, t2v, dv, cdv, l1v, l2v, h6, h5, h4, h3, h2, h1, h0,
        htag5, htag4, ht1, hl1, ht2, hl2⟩
    · exact (mkFormTagAllowedF_eval M trPred allowTr (var 6)
        (wellScoped_var (d := d) (k := 6) (by omega)) hTag x env cEnv tv h6).2 hall

private theorem mkFormRuleBinTermF_eval (M : UniverseModel.{u})
    (trPred : HigherObj M.Carrier → HigherObj M.Carrier → Prop) {dep : ℕ}
    (allowTr : Bool) (S : ChoraTerm)
    (hS : WellScopedChoraTerm dep S = true)
    (h : WellScopedChora dep 0 (mkFormRuleBinTermF allowTr S) = true)
    (x : HigherObj M.Carrier) (env : Fin dep → HigherObj M.Carrier)
    (cEnv : Fin 0 → MetaClass M.Carrier) :
    ChoraEvalWith M trPred (mkFormRuleBinTermF allowTr S) h x env cEnv ↔
      MkFormClosedBinTerm allowTr M (ChoraEvalTerm M S hS x env) := by
  have hExp : WellScopedChora dep 0 (mkFormRuleBinTermF allowTr S) = true := h
  unfold mkFormRuleBinTermF at hExp
  rw [choraEvalWith_proof_irrel M trPred (mkFormRuleBinTermF allowTr S) h hExp
    x env cEnv]
  unfold mkFormRuleBinTermF
  have hB1 := wf_forallF_body hExp
  have hB2 := wf_forallF_body hB1
  have hB3 := wf_forallF_body hB2
  have hB4 := wf_forallF_body hB3
  have hB5 := wf_forallF_body hB4
  have hB6 := wf_forallF_body hB5
  have hB7 := wf_forallF_body hB6
  have hAntProof : WellScopedChora (dep + 7) 0
      (mkFormBinAnteF allowTr) = true := wf_impF_left hB7
  have hConsProof : WellScopedChora (dep + 7) 0
      (choraFormBinConseqF (liftTerm 9 S)) = true := wf_impF_right hB7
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
  · intro H tag t1 t2 d cd l1 l2 hall ht1 ht2 hl1 hl2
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
    have htag5 : tag ≤ 5 := by
      rcases hall with rfl | rfl | ⟨_, rfl⟩ <;> omega
    have htag4 : tag ≠ 4 := by
      rcases hall with rfl | rfl | ⟨_, rfl⟩ <;> omega
    have hAnt : ChoraEvalWith M trPred (mkFormBinAnteF allowTr)
        hAntProof x env7 cEnv := by
      apply (mkFormBinAnteF_eval M trPred (d := dep + 7) (by omega) allowTr
        hAntProof x env7 cEnv).2
      exact ⟨tag, t1, t2, d, cd, l1, l2,
        hVar6, hVar5, hVar4, hVar3, hVar2, hVar1, hVar0,
        hall, htag5, htag4, ht1, hl1, ht2, hl2⟩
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
    have hAntEval' : ChoraEvalWith M trPred (mkFormBinAnteF allowTr)
        hAntProof x env7 cEnv := hAntEval
    rcases (mkFormBinAnteF_eval M trPred (d := dep + 7) (by omega) allowTr
      hAntProof x env7 cEnv).1 hAntEval' with
      ⟨tagv, t1v, t2v, dv, cdv, l1v, l2v,
        htagE, ht1E, ht2E, hdvE, hcdvE, hl1E, hl2E,
        hallv, htag5, htag4, ht1le, hl1eq, ht2le, hl2eq⟩
    have hmem := Hclosed tagv t1v t2v dv cdv l1v l2v
      hallv ht1le ht2le hl1eq hl2eq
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

theorem mkFormRuleConjF_eval (M : UniverseModel.{u})
    (trPred : HigherObj M.Carrier → HigherObj M.Carrier → Prop) {dep : ℕ}
    (allowTr : Bool) (S : ChoraTerm)
    (hS : WellScopedChoraTerm dep S = true)
    (h : WellScopedChora dep 0 (mkFormRuleConjF allowTr S) = true)
    (x : HigherObj M.Carrier) (env : Fin dep → HigherObj M.Carrier)
    (cEnv : Fin 0 → MetaClass M.Carrier) :
    ChoraEvalWith M trPred (mkFormRuleConjF allowTr S) h x env cEnv ↔
      MkFormClosed allowTr M (ChoraEvalTerm M S hS x env) := by
  have hExp : WellScopedChora dep 0 (mkFormRuleConjF allowTr S) = true := h
  unfold mkFormRuleConjF at hExp ⊢
  have hB := wf_andF_left hExp
  have hR1 := wf_andF_right hExp
  have hM := wf_andF_left hR1
  have hR2 := wf_andF_right hR1
  have hN := wf_andF_left hR2
  have hR3 := wf_andF_right hR2
  have hC := wf_andF_left hR3
  have hR4 := wf_andF_right hR3
  have hQ := wf_andF_left hR4
  have hQC := wf_andF_right hR4
  rw [andF_eval_canonical M trPred (mkFormRuleBinTermF allowTr S)
    (andF (choraFormRuleCMemF S)
      (andF (choraFormRuleNF S)
        (andF (choraFormRuleCF S)
          (andF (choraFormRuleQF S) (choraFormRuleQClassF S)))))
    (h := hExp) hB hR1 x env cEnv]
  rw [andF_eval_canonical M trPred (choraFormRuleCMemF S)
    (andF (choraFormRuleNF S)
      (andF (choraFormRuleCF S)
        (andF (choraFormRuleQF S) (choraFormRuleQClassF S))))
    (h := hR1) hM hR2 x env cEnv]
  rw [andF_eval_canonical M trPred (choraFormRuleNF S)
    (andF (choraFormRuleCF S)
      (andF (choraFormRuleQF S) (choraFormRuleQClassF S)))
    (h := hR2) hN hR3 x env cEnv]
  rw [andF_eval_canonical M trPred (choraFormRuleCF S)
    (andF (choraFormRuleQF S) (choraFormRuleQClassF S))
    (h := hR3) hC hR4 x env cEnv]
  rw [andF_eval_canonical M trPred (choraFormRuleQF S) (choraFormRuleQClassF S)
    (h := hR4) hQ hQC x env cEnv]
  constructor
  · rintro ⟨hBv, hMv, hNv, hCv, hQv, hQCv⟩
    exact ⟨(mkFormRuleBinTermF_eval M trPred allowTr S hS hB x env cEnv).1 hBv,
      (choraFormRuleCMemF_eval M trPred S hS hM x env cEnv).1 hMv,
      (choraFormRuleNF_eval M trPred S hS hN x env cEnv).1 hNv,
      (choraFormRuleCF_eval M trPred S hS hC x env cEnv).1 hCv,
      (choraFormRuleQF_eval M trPred S hS hQ x env cEnv).1 hQv,
      (choraFormRuleQClassF_eval M trPred S hS hQC x env cEnv).1 hQCv⟩
  · rintro ⟨hBc, hMc, hNc, hCc, hQc, hQCc⟩
    exact ⟨(mkFormRuleBinTermF_eval M trPred allowTr S hS hB x env cEnv).2 hBc,
      (choraFormRuleCMemF_eval M trPred S hS hM x env cEnv).2 hMc,
      (choraFormRuleNF_eval M trPred S hS hN x env cEnv).2 hNc,
      (choraFormRuleCF_eval M trPred S hS hC x env cEnv).2 hCc,
      (choraFormRuleQF_eval M trPred S hS hQ x env cEnv).2 hQc,
      (choraFormRuleQClassF_eval M trPred S hS hQC x env cEnv).2 hQCc⟩
