/-
Copyright (c) 2026 Project Chora. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Project Chora
-/
module

public import Chora.CNFOrdDefValidBase

/-!
# Object-language normality: the V2 rule evaluation
-/

set_option linter.style.longLine false
set_option linter.unusedSimpArgs false
set_option linter.style.multiGoal false
set_option linter.constructorNameAsVariable false
@[expose] public section

universe u

theorem preCnfValidRule2F_eval (M : UniverseModel.{u})
    (trPred : HigherObj M.Carrier → HigherObj M.Carrier → Prop) {d : ℕ}
    (S : ChoraTerm) (hS : WellScopedChoraTerm d S = true)
    (h : WellScopedChora d 0 (preCnfValidRule2F S) = true)
    (pt : HigherObj M.Carrier) (env : Fin d → HigherObj M.Carrier)
    (cEnv : Fin 0 → MetaClass M.Carrier) :
    ChoraEvalWith M trPred (preCnfValidRule2F S) h pt env cEnv ↔
      ∀ a b c d0 x : ℕ, 1 + Nat.pair a b = x → 1 + Nat.pair c d0 = b →
        ¬ (PreCNF.decode a).lt (PreCNF.decode c) = true →
        higherMem M (baseObj M (M.natEmbed a)) (ChoraEvalTerm M S hS pt env) →
        higherMem M (baseObj M (M.natEmbed b)) (ChoraEvalTerm M S hS pt env) →
        higherMem M (baseObj M (M.natEmbed x)) (ChoraEvalTerm M S hS pt env) := by
  let body : ChoraFormula := impF
    (andF (stdNatF (var 4)) (andF (.m (var 4) (liftTerm 5 S))
      (andF (stdNatF (var 3)) (andF (.m (var 3) (liftTerm 5 S))
        (andF (taggedCodeF_pair (var 2) (var 1) (var 3))
          (andF (notF (preCnfLtF (var 4) (var 2)))
            (taggedCodeF_pair (var 4) (var 3) (var 0))))))))
    (.m (var 0) (liftTerm 5 S))
  have h' : WellScopedChora d 0
      (forallF (forallF (forallF (forallF (forallF body))))) = true := by
    simpa only [preCnfValidRule2F, body] using h
  rw [choraEvalWith_proof_irrel M trPred (preCnfValidRule2F S) h h' pt env cEnv]
  delta preCnfValidRule2F
  have h1 : WellScopedChora (d + 1) 0 (forallF (forallF (forallF (forallF body)))) = true := h'
  have h2 : WellScopedChora (d + 2) 0 (forallF (forallF (forallF body))) = true := h1
  have h3 : WellScopedChora (d + 3) 0 (forallF (forallF body)) = true := h2
  have h4 : WellScopedChora (d + 4) 0 (forallF body) = true := h3
  have h5 : WellScopedChora (d + 5) 0 body = true := h4
  change ChoraEvalWith M trPred
    (forallF (forallF (forallF (forallF (forallF body))))) h' pt env cEnv ↔ _
  simp only [forallF_eval_canon2 M trPred (forallF (forallF (forallF (forallF body)))) h' h1,
    forallF_eval_canon2 M trPred (forallF (forallF (forallF body))) h1 h2,
    forallF_eval_canon2 M trPred (forallF (forallF body)) h2 h3,
    forallF_eval_canon2 M trPred (forallF body) h3 h4,
    forallF_eval_canon2 M trPred body h4 h5]
  simp only [body, impF_eval M trPred, andF_eval M trPred, notF_eval M trPred,
    stdNatF_eval_auto M trPred (var 4), stdNatF_eval_auto M trPred (var 3),
    taggedCodeF_pair_eval_exists M trPred (var 2) (var 1) (var 3)
      (wellScoped_var (d := d + 5) (k := 2) (by omega))
      (wellScoped_var (d := d + 5) (k := 1) (by omega))
      (wellScoped_var (d := d + 5) (k := 3) (by omega)),
    taggedCodeF_pair_eval_exists M trPred (var 4) (var 3) (var 0)
      (wellScoped_var (d := d + 5) (k := 4) (by omega))
      (wellScoped_var (d := d + 5) (k := 3) (by omega))
      (wellScoped_var (d := d + 5) (k := 0) (by omega)),
    choraEvalTerm_var_zero, choraEvalTerm_var_succ_auto,
    choraEvalTerm_liftTerm_succ, choraEvalTerm_liftTerm_zero_auto]
  simp only [ChoraEvalWith, choraEvalTerm_var_zero, choraEvalTerm_var_succ_auto,
    choraEvalTerm_liftTerm_succ, choraEvalTerm_liftTerm_zero_auto]
  constructor
  · intro H a b c d0 x hx hb hnotsem hmemA hmemB
    let E5 : Fin (d + 5) → HigherObj M.Carrier :=
      choraPushEnv (baseObj M (M.natEmbed x))
        (choraPushEnv (baseObj M (M.natEmbed d0))
          (choraPushEnv (baseObj M (M.natEmbed c))
            (choraPushEnv (baseObj M (M.natEmbed b))
              (choraPushEnv (baseObj M (M.natEmbed a)) env))))
    have hsc4 : WellScopedChoraTerm (d + 5) (var 4) = true :=
      wellScoped_var (d := d + 5) (by omega)
    have hsc2 : WellScopedChoraTerm (d + 5) (var 2) = true :=
      wellScoped_var (d := d + 5) (by omega)
    have hFscope : WellScopedChora (d + 5) 0 (preCnfLtF (var 4) (var 2)) = true :=
      preCnfLtF_wellScoped hsc4 hsc2
    have h4 : ChoraEvalTerm M (var 4) hsc4 pt E5 = baseObj M (M.natEmbed a) := by
      simp [E5, choraEvalTerm_var_succ_auto, choraEvalTerm_var_zero]
    have h2 : ChoraEvalTerm M (var 2) hsc2 pt E5 = baseObj M (M.natEmbed c) := by
      simp [E5, choraEvalTerm_var_succ_auto, choraEvalTerm_var_zero]
    refine H (baseObj M (M.natEmbed a)) (baseObj M (M.natEmbed b))
      (baseObj M (M.natEmbed c)) (baseObj M (M.natEmbed d0))
      (baseObj M (M.natEmbed x))
      ⟨⟨a, rfl⟩, hmemA, ⟨b, rfl⟩, hmemB,
        ⟨c, d0, b, rfl, rfl, rfl, hb.symm⟩, ?_,
        ⟨a, b, x, rfl, rfl, rfl, hx.symm⟩⟩
    intro hpre
    apply hnotsem
    exact (preCnfLtF_eval_nat M trPred (var 4) (var 2) hsc4 hsc2 hFscope pt E5 cEnv
      a c h4 h2).1 hpre
  · intro H y y1 y2 y3 y4 hante
    let E5 : Fin (d + 5) → HigherObj M.Carrier :=
      choraPushEnv y4 (choraPushEnv y3 (choraPushEnv y2 (choraPushEnv y1
        (choraPushEnv y env))))
    have hsc4 : WellScopedChoraTerm (d + 5) (var 4) = true :=
      wellScoped_var (d := d + 5) (by omega)
    have hsc2 : WellScopedChoraTerm (d + 5) (var 2) = true :=
      wellScoped_var (d := d + 5) (by omega)
    have hFscope : WellScopedChora (d + 5) 0 (preCnfLtF (var 4) (var 2)) = true :=
      preCnfLtF_wellScoped hsc4 hsc2
    rcases hante with ⟨_hstdA, hmemA, _hstdB, hmemB, htagCD, hnot, htagAB⟩
    rcases htagCD with ⟨c, d0, b1, hy2, hy3, hy1b, hb⟩
    rcases htagAB with ⟨a, b2, x, hy, hy1b2, hy4, hx⟩
    have hb_eq : b1 = b2 :=
      M.natEmbed_inj (baseObj_injective M (hy1b.symm.trans hy1b2))
    subst b2
    have h4 : ChoraEvalTerm M (var 4) hsc4 pt E5 = baseObj M (M.natEmbed a) := by
      simp [E5, choraEvalTerm_var_succ_auto, choraEvalTerm_var_zero, hy]
    have h2 : ChoraEvalTerm M (var 2) hsc2 pt E5 = baseObj M (M.natEmbed c) := by
      simp [E5, choraEvalTerm_var_succ_auto, choraEvalTerm_var_zero, hy2]
    have hnotsem : ¬ (PreCNF.decode a).lt (PreCNF.decode c) = true := by
      intro hlt
      apply hnot
      exact (preCnfLtF_eval_nat M trPred (var 4) (var 2) hsc4 hsc2 hFscope pt E5 cEnv
        a c h4 h2).2 hlt
    have hmemA' : higherMem M (baseObj M (M.natEmbed a))
        (ChoraEvalTerm M S hS pt env) := by
      simpa [hy] using hmemA
    have hmemB' : higherMem M (baseObj M (M.natEmbed b1))
        (ChoraEvalTerm M S hS pt env) := by
      simpa [hy1b] using hmemB
    have hres := H a b1 c d0 x hx.symm hb.symm hnotsem hmemA' hmemB'
    rw [hy4]
    exact hres
