/-
Copyright (c) 2026 Project Chora. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Project Chora
-/
module

public import Chora.MKWellFormRuleEval

/-!
# Evaluation of the MK grammar closure formula

`wMkFormF_eval` identifies the object-language closure formula with the exact
semantic statement: there is a well-scoped MK formula of the requested depth
and encoded length, with the `tr` constructor allowed only in the truth-jump
branch.
-/

set_option linter.style.longLine false
set_option linter.unusedSimpArgs false
set_option linter.style.multiGoal false
set_option linter.longDeclaration false
@[expose] public section

universe u

private theorem wMkFormF_forall_eval (M : UniverseModel.{u})
    (trPred : HigherObj M.Carrier → HigherObj M.Carrier → Prop) {dep : ℕ}
    (allowTr : Bool) (c d cd l : ChoraTerm)
    (hc : WellScopedChoraTerm dep c = true)
    (hd : WellScopedChoraTerm dep d = true)
    (hcd : WellScopedChoraTerm dep cd = true)
    (hl : WellScopedChoraTerm dep l = true)
    (h : WellScopedChora dep 0
      (forallF (impF (mkFormRuleConjF allowTr (var 0))
        (choraCode4MemF (liftTerm 1 c) (liftTerm 1 d)
          (liftTerm 1 cd) (liftTerm 1 l) (var 0)))) = true)
    (x : HigherObj M.Carrier) (env : Fin dep → HigherObj M.Carrier)
    (cEnv : Fin 0 → MetaClass M.Carrier) :
    ChoraEvalWith M trPred
      (forallF (impF (mkFormRuleConjF allowTr (var 0))
        (choraCode4MemF (liftTerm 1 c) (liftTerm 1 d)
          (liftTerm 1 cd) (liftTerm 1 l) (var 0))))
      h x env cEnv ↔
      ∀ S : HigherObj M.Carrier, MkFormClosed allowTr M S →
        ∃ cv dv cdv lv : ℕ,
          ChoraEvalTerm M c hc x env = baseObj M (M.natEmbed cv) ∧
          ChoraEvalTerm M d hd x env = baseObj M (M.natEmbed dv) ∧
          ChoraEvalTerm M cd hcd x env = baseObj M (M.natEmbed cdv) ∧
          ChoraEvalTerm M l hl x env = baseObj M (M.natEmbed lv) ∧
          higherMem M (baseObj M (M.natEmbed (code4 cv dv cdv lv))) S := by
  have hBody : WellScopedChora (dep + 1) 0
      (impF (mkFormRuleConjF allowTr (var 0))
        (choraCode4MemF (liftTerm 1 c) (liftTerm 1 d)
          (liftTerm 1 cd) (liftTerm 1 l) (var 0))) = true := h
  have hRulesProof := wf_impF_left hBody
  have hCodeProof := wf_impF_right hBody
  have hS0 : WellScopedChoraTerm (dep + 1) (var 0) = true :=
    wellScoped_var (d := dep + 1) (by omega)
  rw [forallF_eval_canon2 M trPred _ h hBody x env cEnv]
  constructor
  · intro H S hSclosed
    have hImp := H S
    rw [impF_eval M trPred] at hImp
    have hRuleEval : ChoraEvalWith M trPred
        (mkFormRuleConjF allowTr (var 0)) hRulesProof x (choraPushEnv S env) cEnv := by
      apply (mkFormRuleConjF_eval M trPred allowTr (var 0) hS0
        hRulesProof x (choraPushEnv S env) cEnv).2
      simpa only [choraEvalTerm_var_zero] using hSclosed
    have hCodeEval := hImp hRuleEval
    rcases (choraCode4MemF_eval M trPred (liftTerm 1 c) (liftTerm 1 d)
      (liftTerm 1 cd) (liftTerm 1 l) (var 0)
      (wellScoped_liftTerm 1 hc) (wellScoped_liftTerm 1 hd)
      (wellScoped_liftTerm 1 hcd) (wellScoped_liftTerm 1 hl) hS0
      hCodeProof x (choraPushEnv S env) cEnv).1 hCodeEval with
      ⟨cv, dv, cdv, lv, pv, hcv, hdv, hcdv, hlv, hcode, hmem⟩
    simp only [choraEvalTerm_liftTerm_succ, choraEvalTerm_liftTerm_zero_auto,
      choraEvalTerm_proof_irrel M dep c _ hc] at hcv
    simp only [choraEvalTerm_liftTerm_succ, choraEvalTerm_liftTerm_zero_auto,
      choraEvalTerm_proof_irrel M dep d _ hd] at hdv
    simp only [choraEvalTerm_liftTerm_succ, choraEvalTerm_liftTerm_zero_auto,
      choraEvalTerm_proof_irrel M dep cd _ hcd] at hcdv
    simp only [choraEvalTerm_liftTerm_succ, choraEvalTerm_liftTerm_zero_auto,
      choraEvalTerm_proof_irrel M dep l _ hl] at hlv
    simp only [choraEvalTerm_var_zero] at hmem
    rw [← hcode] at hmem
    exact ⟨cv, dv, cdv, lv, hcv, hdv, hcdv, hlv, hmem⟩
  · intro H S
    rw [impF_eval M trPred]
    intro hRulesEval
    have hClosedVal : MkFormClosed allowTr M
        (ChoraEvalTerm M (var 0) hS0 x (choraPushEnv S env)) :=
      (mkFormRuleConjF_eval M trPred allowTr (var 0) hS0
        hRulesProof x (choraPushEnv S env) cEnv).1 hRulesEval
    have hClosedS : MkFormClosed allowTr M S := by
      simpa only [choraEvalTerm_var_zero] using hClosedVal
    rcases H S hClosedS with ⟨cv, dv, cdv, lv, hcv, hdv, hcdv, hlv, hmem⟩
    apply (choraCode4MemF_eval M trPred (liftTerm 1 c) (liftTerm 1 d)
      (liftTerm 1 cd) (liftTerm 1 l) (var 0)
      (wellScoped_liftTerm 1 hc) (wellScoped_liftTerm 1 hd)
      (wellScoped_liftTerm 1 hcd) (wellScoped_liftTerm 1 hl) hS0
      hCodeProof x (choraPushEnv S env) cEnv).2
    refine ⟨cv, dv, cdv, lv, code4 cv dv cdv lv, ?_, ?_, ?_, ?_, rfl, ?_⟩
    · simp only [choraEvalTerm_liftTerm_succ, choraEvalTerm_liftTerm_zero_auto,
        choraEvalTerm_proof_irrel M dep c _ hc, hcv]
    · simp only [choraEvalTerm_liftTerm_succ, choraEvalTerm_liftTerm_zero_auto,
        choraEvalTerm_proof_irrel M dep d _ hd, hdv]
    · simp only [choraEvalTerm_liftTerm_succ, choraEvalTerm_liftTerm_zero_auto,
        choraEvalTerm_proof_irrel M dep cd _ hcd, hcdv]
    · simp only [choraEvalTerm_liftTerm_succ, choraEvalTerm_liftTerm_zero_auto,
        choraEvalTerm_proof_irrel M dep l _ hl, hlv]
    · simpa only [choraEvalTerm_var_zero] using hmem

/-- Exact evaluation of the mirrored MK grammar closure formula. -/
theorem wMkFormF_eval (M : UniverseModel.{u})
    (trPred : HigherObj M.Carrier → HigherObj M.Carrier → Prop) {dep : ℕ}
    (allowTr : Bool) (c d cd l : ChoraTerm)
    (hc : WellScopedChoraTerm dep c = true)
    (hd : WellScopedChoraTerm dep d = true)
    (hcd : WellScopedChoraTerm dep cd = true)
    (hl : WellScopedChoraTerm dep l = true)
    (h : WellScopedChora dep 0 (wMkFormF allowTr c d cd l) = true)
    (x : HigherObj M.Carrier) (env : Fin dep → HigherObj M.Carrier)
    (cEnv : Fin 0 → MetaClass M.Carrier) :
    ChoraEvalWith M trPred (wMkFormF allowTr c d cd l) h x env cEnv ↔
      ∃ cv dv cdv lv : ℕ,
        ChoraEvalTerm M c hc x env = baseObj M (M.natEmbed cv) ∧
        ChoraEvalTerm M d hd x env = baseObj M (M.natEmbed dv) ∧
        ChoraEvalTerm M cd hcd x env = baseObj M (M.natEmbed cdv) ∧
        ChoraEvalTerm M l hl x env = baseObj M (M.natEmbed lv) ∧
        ∃ φ : SDMKFormula, SDMKFormula.WellScoped dv cdv φ = true ∧
          (allowTr = true ∨ φ.noTr = true) ∧ cv = sdMkAstNat φ ∧ lv = φ.len := by
  have hExp : WellScopedChora dep 0 (wMkFormF allowTr c d cd l) = true := h
  unfold wMkFormF at hExp
  rw [choraEvalWith_proof_irrel M trPred (wMkFormF allowTr c d cd l) h hExp
    x env cEnv]
  unfold wMkFormF
  have hStdC := wf_andF_left hExp
  have hR1 := wf_andF_right hExp
  have hStdD := wf_andF_left hR1
  have hR2 := wf_andF_right hR1
  have hStdCd := wf_andF_left hR2
  have hR3 := wf_andF_right hR2
  have hStdL := wf_andF_left hR3
  have hForall := wf_andF_right hR3
  rw [andF_eval_canonical M trPred (stdNatF c) _ (h := hExp) hStdC hR1 x env cEnv]
  rw [andF_eval_canonical M trPred (stdNatF d) _ (h := hR1) hStdD hR2 x env cEnv]
  rw [andF_eval_canonical M trPred (stdNatF cd) _ (h := hR2) hStdCd hR3 x env cEnv]
  rw [andF_eval_canonical M trPred (stdNatF l) _ (h := hR3) hStdL hForall x env cEnv]
  constructor
  · rintro ⟨hCe, hDe, hCde, hLe, hAllE⟩
    rcases (stdNatF_eval M trPred c hStdC hc x env cEnv).1 hCe with ⟨cv, hcv⟩
    rcases (stdNatF_eval M trPred d hStdD hd x env cEnv).1 hDe with ⟨dv, hdv⟩
    rcases (stdNatF_eval M trPred cd hStdCd hcd x env cEnv).1 hCde with
      ⟨cdv, hcdv⟩
    rcases (stdNatF_eval M trPred l hStdL hl x env cEnv).1 hLe with ⟨lv, hlv⟩
    have hAll := (wMkFormF_forall_eval M trPred allowTr c d cd l hc hd hcd hl
      hForall x env cEnv).1 hAllE
    rcases hAll (goodMkFormS allowTr M) (mkForm_closed_good M allowTr) with
      ⟨gc, gd, gcd, gl, hgc, hgd, hgcd, hgl, hmemG⟩
    have egc : gc = cv :=
      M.natEmbed_inj (baseObj_injective M (hgc.symm.trans hcv))
    have egd : gd = dv :=
      M.natEmbed_inj (baseObj_injective M (hgd.symm.trans hdv))
    have egcd : gcd = cdv :=
      M.natEmbed_inj (baseObj_injective M (hgcd.symm.trans hcdv))
    have egl : gl = lv :=
      M.natEmbed_inj (baseObj_injective M (hgl.symm.trans hlv))
    rcases (goodMkFormS_mem_iff M allowTr (code4 gc gd gcd gl)).1 hmemG with
      ⟨φ, dv', cdv', hws, hno, hcode⟩
    rcases code4_injective hcode with ⟨hgcAst, hgdD, hgcdD, hglLen⟩
    have hcvAst : cv = sdMkAstNat φ := by
      rw [← egc]
      exact hgcAst
    have hlvLen : lv = φ.len := by
      rw [← egl]
      exact hglLen
    have hdvEq : dv = dv' := egd.symm.trans hgdD
    have hcdEq : cdv = cdv' := egcd.symm.trans hgcdD
    have hws2 : SDMKFormula.WellScoped dv cdv φ = true := by
      simpa only [hdvEq, hcdEq] using hws
    exact ⟨cv, dv, cdv, lv, hcv, hdv, hcdv, hlv,
      φ, hws2, hno, hcvAst, hlvLen⟩
  · rintro ⟨cv, dv, cdv, lv, hcv, hdv, hcdv, hlv,
      φ, hws, hno, hcvAst, hlvLen⟩
    have hCe : ChoraEvalWith M trPred (stdNatF c) hStdC x env cEnv :=
      (stdNatF_eval M trPred c hStdC hc x env cEnv).2 ⟨cv, hcv⟩
    have hDe : ChoraEvalWith M trPred (stdNatF d) hStdD x env cEnv :=
      (stdNatF_eval M trPred d hStdD hd x env cEnv).2 ⟨dv, hdv⟩
    have hCde : ChoraEvalWith M trPred (stdNatF cd) hStdCd x env cEnv :=
      (stdNatF_eval M trPred cd hStdCd hcd x env cEnv).2 ⟨cdv, hcdv⟩
    have hLe : ChoraEvalWith M trPred (stdNatF l) hStdL x env cEnv :=
      (stdNatF_eval M trPred l hStdL hl x env cEnv).2 ⟨lv, hlv⟩
    have hAllE : ChoraEvalWith M trPred
        (forallF (impF (mkFormRuleConjF allowTr (var 0))
          (choraCode4MemF (liftTerm 1 c) (liftTerm 1 d)
            (liftTerm 1 cd) (liftTerm 1 l) (var 0))))
        hForall x env cEnv := by
      apply (wMkFormF_forall_eval M trPred allowTr c d cd l hc hd hcd hl
        hForall x env cEnv).2
      intro S hSclosed
      have hmem := mkForm_closed_mem M allowTr S hSclosed φ dv cdv hws hno
      refine ⟨cv, dv, cdv, lv, hcv, hdv, hcdv, hlv, ?_⟩
      simpa only [hcvAst, hlvLen] using hmem
    exact ⟨hCe, hDe, hCde, hLe, hAllE⟩

/-- Numeric reading of the MK grammar closure formula. -/
theorem wMkFormF_eval_nat (M : UniverseModel.{u})
    (trPred : HigherObj M.Carrier → HigherObj M.Carrier → Prop) {dep : ℕ}
    (allowTr : Bool) (c d cd l : ChoraTerm)
    (hc : WellScopedChoraTerm dep c = true)
    (hd : WellScopedChoraTerm dep d = true)
    (hcd : WellScopedChoraTerm dep cd = true)
    (hl : WellScopedChoraTerm dep l = true)
    (h : WellScopedChora dep 0 (wMkFormF allowTr c d cd l) = true)
    (x : HigherObj M.Carrier) (env : Fin dep → HigherObj M.Carrier)
    (cEnv : Fin 0 → MetaClass M.Carrier)
    (cv dv cdv lv : ℕ)
    (hcv : ChoraEvalTerm M c hc x env = baseObj M (M.natEmbed cv))
    (hdv : ChoraEvalTerm M d hd x env = baseObj M (M.natEmbed dv))
    (hcdv : ChoraEvalTerm M cd hcd x env = baseObj M (M.natEmbed cdv))
    (hlv : ChoraEvalTerm M l hl x env = baseObj M (M.natEmbed lv)) :
    ChoraEvalWith M trPred (wMkFormF allowTr c d cd l) h x env cEnv ↔
      ∃ φ : SDMKFormula, SDMKFormula.WellScoped dv cdv φ = true ∧
        (allowTr = true ∨ φ.noTr = true) ∧
        cv = sdMkAstNat φ ∧ lv = φ.len := by
  rw [wMkFormF_eval M trPred allowTr c d cd l hc hd hcd hl h x env cEnv]
  constructor
  · rintro ⟨cv', dv', cdv', lv', hcv', hdv', hcdv', hlv', φ, hws, hno, hcast, hlen⟩
    have e1 : cv' = cv :=
      M.natEmbed_inj (baseObj_injective M (hcv'.symm.trans hcv))
    have e2 : dv' = dv :=
      M.natEmbed_inj (baseObj_injective M (hdv'.symm.trans hdv))
    have e3 : cdv' = cdv :=
      M.natEmbed_inj (baseObj_injective M (hcdv'.symm.trans hcdv))
    have e4 : lv' = lv :=
      M.natEmbed_inj (baseObj_injective M (hlv'.symm.trans hlv))
    refine ⟨φ, ?_, ?_, ?_, ?_⟩
    · simpa only [e2, e3] using hws
    · simpa only [e2, e3] using hno
    · rw [← e1]
      exact hcast
    · rw [← e4]
      exact hlen
  · rintro ⟨φ, hws, hno, hcast, hlen⟩
    exact ⟨cv, dv, cdv, lv, hcv, hdv, hcdv, hlv, φ, hws, hno, hcast, hlen⟩
