/-
Copyright (c) 2026 Project Chora. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Project Chora
-/
module

public import Chora.ChoraAstLenEval

/-! # Evaluation of the closed-formula length-budget formula -/

set_option linter.style.longLine false
set_option linter.unusedSimpArgs false
set_option linter.style.multiGoal false
set_option linter.longDeclaration false
@[expose] public section

universe u

/-- Exact evaluation of `choraClosedLenLeF`. -/
theorem choraClosedLenLeF_eval (M : UniverseModel.{u})
    (trPred : HigherObj M.Carrier → HigherObj M.Carrier → Prop) {dep : ℕ}
    (c n : ChoraTerm)
    (hc : WellScopedChoraTerm dep c = true)
    (hn : WellScopedChoraTerm dep n = true)
    (h : WellScopedChora dep 0 (choraClosedLenLeF c n) = true)
    (x : HigherObj M.Carrier) (env : Fin dep → HigherObj M.Carrier)
    (cEnv : Fin 0 → MetaClass M.Carrier) :
    ChoraEvalWith M trPred (choraClosedLenLeF c n) h x env cEnv ↔
      ∃ cv nv : ℕ,
        ChoraEvalTerm M c hc x env = baseObj M (M.natEmbed cv) ∧
        ChoraEvalTerm M n hn x env = baseObj M (M.natEmbed nv) ∧
        ∃ φ : ChoraFormula, UnaryClosed φ = true ∧
          cv = astNat φ ∧ φ.len ≤ nv := by
  have hExp : WellScopedChora dep 0 (choraClosedLenLeF c n) = true := h
  unfold choraClosedLenLeF at hExp
  rw [choraEvalWith_proof_irrel M trPred (choraClosedLenLeF c n) h hExp
    x env cEnv]
  unfold choraClosedLenLeF
  have hStdC := wf_andF_left hExp
  have hR1 := wf_andF_right hExp
  have hStdN := wf_andF_left hR1
  have hExists := wf_andF_right hR1
  have hExists1 := wf_existsF_body hExists
  have hBody := wf_existsF_body hExists1
  have hZero := wf_andF_left hBody
  have hRest1 := wf_andF_right hBody
  have hStdL := wf_andF_left hRest1
  have hRest2 := wf_andF_right hRest1
  have hNatLe := wf_andF_left hRest2
  have hW := wf_andF_right hRest2
  have hv1 : WellScopedChoraTerm (dep + 2) (var 1) = true :=
    wellScoped_var (d := dep + 2) (k := 1) (by omega)
  have hv0 : WellScopedChoraTerm (dep + 2) (var 0) = true :=
    wellScoped_var (d := dep + 2) (by omega)
  rw [andF_eval_canonical M trPred (stdNatF c) _ hStdC hR1 x env cEnv]
  rw [andF_eval_canonical M trPred (stdNatF n) _ hStdN hExists x env cEnv]
  constructor
  · rintro ⟨hCe, hNe, hExistsE⟩
    rcases (stdNatF_eval M trPred c hStdC hc x env cEnv).1 hCe with ⟨cv, hcv⟩
    rcases (stdNatF_eval M trPred n hStdN hn x env cEnv).1 hNe with ⟨nv, hnv⟩
    rw [existsF_eval_canon M trPred _ hExists hExists1 x env cEnv] at hExistsE
    rcases hExistsE with ⟨zVal, hzE⟩
    rw [existsF_eval_canon M trPred _ hExists1 hBody
      x (choraPushEnv zVal env) cEnv] at hzE
    rcases hzE with ⟨lVal, hbody⟩
    let env2 : Fin (dep + 2) → HigherObj M.Carrier :=
      choraPushEnv lVal (choraPushEnv zVal env)
    rw [andF_eval_canonical M trPred (zeroF (var 1)) _ hZero hRest1
      x env2 cEnv] at hbody
    rcases hbody with ⟨hZeroE, hRest1E⟩
    rw [andF_eval_canonical M trPred (stdNatF (var 0)) _ hStdL hRest2
      x env2 cEnv] at hRest1E
    rcases hRest1E with ⟨hStdLE, hRest2E⟩
    rw [andF_eval_canonical M trPred (natLeF (var 0) (liftTerm 2 n))
      _ hNatLe hW x env2 cEnv] at hRest2E
    rcases hRest2E with ⟨hNatLeE, hWE⟩
    have hzEq := (zeroF_eval M trPred (var 1) hZero hv1 x env2 cEnv).1 hZeroE
    simp only [env2, choraEvalTerm_var_succ_auto, choraEvalTerm_var_zero] at hzEq
    rcases (stdNatF_eval M trPred (var 0) hStdL hv0 x env2 cEnv).1 hStdLE with
      ⟨lv, hlvVar⟩
    have hLiftN : ChoraEvalTerm M (liftTerm 2 n) (wellScoped_liftTerm 2 hn)
        x env2 = baseObj M (M.natEmbed nv) := by
      simp only [env2, choraEvalTerm_liftTerm_succ, choraEvalTerm_liftTerm_zero_auto,
        choraEvalTerm_proof_irrel M dep n _ hn, hnv]
    have hle := (natLeF_eval_nat M trPred (var 0) (liftTerm 2 n)
      hNatLe hv0 (wellScoped_liftTerm 2 hn) x env2 cEnv lv nv hlvVar hLiftN).1 hNatLeE
    have hLiftC : ChoraEvalTerm M (liftTerm 2 c) (wellScoped_liftTerm 2 hc)
        x env2 = baseObj M (M.natEmbed cv) := by
      simp only [env2, choraEvalTerm_liftTerm_succ, choraEvalTerm_liftTerm_zero_auto,
        choraEvalTerm_proof_irrel M dep c _ hc, hcv]
    have hVar1 : ChoraEvalTerm M (var 1) hv1 x env2 =
        baseObj M (M.natEmbed 0) := by
      simpa only [env2, choraEvalTerm_var_succ_auto,
        choraEvalTerm_var_zero] using hzEq
    have hVar0 : ChoraEvalTerm M (var 0) hv0 x env2 =
        baseObj M (M.natEmbed lv) := hlvVar
    rcases (wChoraFormF_eval M trPred (liftTerm 2 c) (var 1) (var 1) (var 0)
      (wellScoped_liftTerm 2 hc) hv1 hv1 hv0 hW x env2 cEnv).1 hWE with
      ⟨cv', dv', cdv', lv', hcvE, hdvE, hcdvE, hlvE, φ, hws, hcast, hlen⟩
    have e1 : cv' = cv :=
      M.natEmbed_inj (baseObj_injective M (hcvE.symm.trans hLiftC))
    have e2 : dv' = 0 :=
      M.natEmbed_inj (baseObj_injective M (hdvE.symm.trans hVar1))
    have e3 : cdv' = 0 :=
      M.natEmbed_inj (baseObj_injective M (hcdvE.symm.trans hVar1))
    have e4 : lv' = lv :=
      M.natEmbed_inj (baseObj_injective M (hlvE.symm.trans hVar0))
    have hws0 : UnaryClosed φ = true := by
      simpa only [UnaryClosed, e2, e3] using hws
    have hcvAst : cv = astNat φ := by
      rw [← e1]
      exact hcast
    have hphiLen : φ.len = lv :=
      hlen.symm.trans e4
    exact ⟨cv, nv, hcv, hnv, φ, hws0, hcvAst, by omega⟩
  · rintro ⟨cv, nv, hcv, hnv, φ, hws, hcast, hlen⟩
    have hCe : ChoraEvalWith M trPred (stdNatF c) hStdC x env cEnv :=
      (stdNatF_eval M trPred c hStdC hc x env cEnv).2 ⟨cv, hcv⟩
    have hNe : ChoraEvalWith M trPred (stdNatF n) hStdN x env cEnv :=
      (stdNatF_eval M trPred n hStdN hn x env cEnv).2 ⟨nv, hnv⟩
    let env2 : Fin (dep + 2) → HigherObj M.Carrier :=
      choraPushEnv (baseObj M (M.natEmbed φ.len))
        (choraPushEnv (baseObj M (M.natEmbed 0)) env)
    have hZeroTerm : ChoraEvalTerm M (var 1) hv1 x env2 =
        baseObj M (M.natEmbed 0) := by
      simp only [env2, choraEvalTerm_var_succ_auto, choraEvalTerm_var_zero]
    have hVar0Term : ChoraEvalTerm M (var 0) hv0 x env2 =
        baseObj M (M.natEmbed φ.len) := by
      simp only [env2, choraEvalTerm_var_zero]
    have hLiftN : ChoraEvalTerm M (liftTerm 2 n) (wellScoped_liftTerm 2 hn)
        x env2 = baseObj M (M.natEmbed nv) := by
      simp only [env2, choraEvalTerm_liftTerm_succ, choraEvalTerm_liftTerm_zero_auto,
        choraEvalTerm_proof_irrel M dep n _ hn, hnv]
    have hLiftC : ChoraEvalTerm M (liftTerm 2 c) (wellScoped_liftTerm 2 hc)
        x env2 = baseObj M (M.natEmbed cv) := by
      simp only [env2, choraEvalTerm_liftTerm_succ, choraEvalTerm_liftTerm_zero_auto,
        choraEvalTerm_proof_irrel M dep c _ hc, hcv]
    have hZeroE : ChoraEvalWith M trPred (zeroF (var 1)) hZero x env2 cEnv :=
      (zeroF_eval M trPred (var 1) hZero hv1 x env2 cEnv).2 hZeroTerm
    have hStdLE : ChoraEvalWith M trPred (stdNatF (var 0)) hStdL x env2 cEnv :=
      (stdNatF_eval M trPred (var 0) hStdL hv0 x env2 cEnv).2
        ⟨φ.len, hVar0Term⟩
    have hNatLeE : ChoraEvalWith M trPred (natLeF (var 0) (liftTerm 2 n))
        hNatLe x env2 cEnv :=
      (natLeF_eval_nat M trPred (var 0) (liftTerm 2 n) hNatLe hv0
        (wellScoped_liftTerm 2 hn) x env2 cEnv φ.len nv
        hVar0Term hLiftN).2 hlen
    have hWE : ChoraEvalWith M trPred
        (wChoraFormF (liftTerm 2 c) (var 1) (var 1) (var 0))
        hW x env2 cEnv :=
      (wChoraFormF_eval M trPred (liftTerm 2 c) (var 1) (var 1) (var 0)
        (wellScoped_liftTerm 2 hc) hv1 hv1 hv0 hW x env2 cEnv).2
        ⟨cv, 0, 0, φ.len, hLiftC, hZeroTerm, hZeroTerm, hVar0Term,
          φ, hws, hcast, rfl⟩
    have hBodyE : ChoraEvalWith M trPred
        (andF (zeroF (var 1))
          (andF (stdNatF (var 0))
            (andF (natLeF (var 0) (liftTerm 2 n))
              (wChoraFormF (liftTerm 2 c) (var 1) (var 1) (var 0)))))
        hBody x env2 cEnv := by
      apply (andF_eval_canonical M trPred (zeroF (var 1))
        _ (h := hBody) hZero hRest1 x env2 cEnv).2
      refine ⟨hZeroE, ?_⟩
      apply (andF_eval_canonical M trPred (stdNatF (var 0))
        _ (h := hRest1) hStdL hRest2 x env2 cEnv).2
      refine ⟨hStdLE, ?_⟩
      exact (andF_eval_canonical M trPred (natLeF (var 0) (liftTerm 2 n))
        _ (h := hRest2) hNatLe hW x env2 cEnv).2 ⟨hNatLeE, hWE⟩
    have hExistsE : ChoraEvalWith M trPred
        (existsF (existsF
          (andF (zeroF (var 1))
            (andF (stdNatF (var 0))
              (andF (natLeF (var 0) (liftTerm 2 n))
                (wChoraFormF (liftTerm 2 c) (var 1) (var 1) (var 0)))))))
        hExists x env cEnv := by
      apply (existsF_eval_canon M trPred _ hExists hExists1 x env cEnv).2
      refine ⟨baseObj M (M.natEmbed 0), ?_⟩
      apply (existsF_eval_canon M trPred _ hExists1 hBody
        x (choraPushEnv (baseObj M (M.natEmbed 0)) env) cEnv).2
      refine ⟨baseObj M (M.natEmbed φ.len), ?_⟩
      exact hBodyE
    exact ⟨hCe, hNe, hExistsE⟩

theorem choraClosedLenLeF_eval_nat (M : UniverseModel.{u})
    (trPred : HigherObj M.Carrier → HigherObj M.Carrier → Prop) {dep : ℕ}
    (c n : ChoraTerm)
    (hc : WellScopedChoraTerm dep c = true)
    (hn : WellScopedChoraTerm dep n = true)
    (h : WellScopedChora dep 0 (choraClosedLenLeF c n) = true)
    (x : HigherObj M.Carrier) (env : Fin dep → HigherObj M.Carrier)
    (cEnv : Fin 0 → MetaClass M.Carrier) (cv nv : ℕ)
    (hcv : ChoraEvalTerm M c hc x env = baseObj M (M.natEmbed cv))
    (hnv : ChoraEvalTerm M n hn x env = baseObj M (M.natEmbed nv)) :
    ChoraEvalWith M trPred (choraClosedLenLeF c n) h x env cEnv ↔
      ∃ φ : ChoraFormula, UnaryClosed φ = true ∧
        cv = astNat φ ∧ φ.len ≤ nv := by
  rw [choraClosedLenLeF_eval M trPred c n hc hn h x env cEnv]
  constructor
  · rintro ⟨cv', nv', hcv', hnv', φ, hws, hcast, hlen⟩
    have e1 : cv' = cv :=
      M.natEmbed_inj (baseObj_injective M (hcv'.symm.trans hcv))
    have e2 : nv' = nv :=
      M.natEmbed_inj (baseObj_injective M (hnv'.symm.trans hnv))
    refine ⟨φ, hws, ?_, ?_⟩
    · rw [← e1]
      exact hcast
    · simpa only [e2] using hlen
  · rintro ⟨φ, hws, hcast, hlen⟩
    exact ⟨cv, nv, hcv, hnv, φ, hws, hcast, hlen⟩
