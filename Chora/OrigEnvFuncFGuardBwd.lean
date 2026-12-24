/-
Copyright (c) 2026 Project Chora. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Project Chora
-/
module
public import Chora.OrigEnvFuncFInnerEval
/-!
# Backward evaluation of the environment functionality guard
-/
set_option linter.style.longLine false
set_option linter.unusedSimpArgs false
set_option linter.style.multiGoal false
set_option linter.style.numericProjections false
set_option linter.longDeclaration false
@[expose] public section

theorem envFuncF_eval_bwd.{u} (M : UniverseModel.{u})
    (trPred : HigherObj M.Carrier → HigherObj M.Carrier → Prop) {d : ℕ}
    (E : ChoraTerm) (hE : WellScopedChoraTerm d E = true)
    (h : WellScopedChora d 0 (envFuncF E) = true)
    (a : HigherObj M.Carrier) (env : Fin d → HigherObj M.Carrier)
    (cEnv : Fin 0 → MetaClass M.Carrier) :
    EnvFuncSem M (ChoraEvalTerm M E hE a env) →
      ChoraEvalWith M trPred (envFuncF E) h a env cEnv := by
  intro H
  unfold envFuncF at h ⊢
  have hFor := wf_forallF_body h
  have hstd : WellScopedChora (d + 1) 0 (stdNatF (var 0)) = true :=
    stdNatF_wellScoped (wellScoped_var (d := d + 1) (by omega))
  have hv0 : WellScopedChoraTerm (d + 1) (var 0) = true :=
    wellScoped_var (d := d + 1) (by omega)
  rw [forallF_eval M trPred _ h a env cEnv]
  intro y
  rw [impF_eval M trPred _ _ hFor]
  intro hStdE
  rcases (stdNatF_eval M trPred (var 0) hstd hv0 a (choraPushEnv y env) cEnv).1 hStdE with
    ⟨k, hk⟩
  have hsem : ∀ (y₁ y₂ : M.Carrier),
      EnvLookupSem M
        (ChoraEvalTerm M (liftTerm 1 E) (wellScoped_liftTerm 1 hE) a
          (choraPushEnv y env)) k y₁ →
      EnvLookupSem M
        (ChoraEvalTerm M (liftTerm 1 E) (wellScoped_liftTerm 1 hE) a
          (choraPushEnv y env)) k y₂ → y₁ = y₂ := by
    intro y₁ y₂ hy1 hy2
    have hE' : ChoraEvalTerm M (liftTerm 1 E) (wellScoped_liftTerm 1 hE) a
        (choraPushEnv y env) = ChoraEvalTerm M E hE a env :=
      eval_lift1 M E (wellScoped_liftTerm 1 hE) y a env hE
    exact H k y₁ y₂ (by simpa [hE'] using hy1) (by simpa [hE'] using hy2)
  exact (envFuncInnerF_eval M trPred (liftTerm 1 E) (var 0)
    (wellScoped_liftTerm 1 hE) hv0 _ a (choraPushEnv y env) cEnv k hk).2 hsem
