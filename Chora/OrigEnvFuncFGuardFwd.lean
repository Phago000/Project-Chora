/-
Copyright (c) 2026 Project Chora. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Project Chora
-/
module
public import Chora.OrigEnvFuncFInnerEval
/-!
# Forward evaluation of the environment functionality guard
-/
set_option linter.style.longLine false
set_option linter.unusedSimpArgs false
set_option linter.style.multiGoal false
set_option linter.style.numericProjections false
set_option linter.longDeclaration false
@[expose] public section

theorem envFuncF_eval_fwd.{u} (M : UniverseModel.{u})
    (trPred : HigherObj M.Carrier → HigherObj M.Carrier → Prop) {d : ℕ}
    (E : ChoraTerm) (hE : WellScopedChoraTerm d E = true)
    (h : WellScopedChora d 0 (envFuncF E) = true)
    (a : HigherObj M.Carrier) (env : Fin d → HigherObj M.Carrier)
    (cEnv : Fin 0 → MetaClass M.Carrier) :
    ChoraEvalWith M trPred (envFuncF E) h a env cEnv →
      EnvFuncSem M (ChoraEvalTerm M E hE a env) := by
  intro H
  unfold envFuncF at h H
  have hFor := wf_forallF_body h
  have hstd : WellScopedChora (d + 1) 0 (stdNatF (var 0)) = true :=
    stdNatF_wellScoped (wellScoped_var (d := d + 1) (by omega))
  have hv0 : WellScopedChoraTerm (d + 1) (var 0) = true :=
    wellScoped_var (d := d + 1) (by omega)
  rw [forallF_eval M trPred _ h a env cEnv] at H
  intro k y₁ y₂ hy1 hy2
  have h1 := H (baseObj M (M.natEmbed k))
  rw [impF_eval M trPred _ _ hFor] at h1
  have hStdE : ChoraEvalWith M trPred (stdNatF (var 0)) hstd a
      (choraPushEnv (baseObj M (M.natEmbed k)) env) cEnv := by
    exact (stdNatF_eval M trPred (var 0) hstd hv0 a _ cEnv).2
      ⟨k, choraEvalTerm_var_zero M (baseObj M (M.natEmbed k)) a env hv0⟩
  have hInner := h1 hStdE
  have hkv : ChoraEvalTerm M (var 0) hv0 a
      (choraPushEnv (baseObj M (M.natEmbed k)) env) = baseObj M (M.natEmbed k) :=
    choraEvalTerm_var_zero M _ a env hv0
  have hE' : ChoraEvalTerm M (liftTerm 1 E) (wellScoped_liftTerm 1 hE) a
      (choraPushEnv (baseObj M (M.natEmbed k)) env) =
      ChoraEvalTerm M E hE a env :=
    eval_lift1 M E (wellScoped_liftTerm 1 hE) (baseObj M (M.natEmbed k)) a env hE
  have hInner' := (envFuncInnerF_eval M trPred (liftTerm 1 E) (var 0)
    (wellScoped_liftTerm 1 hE) hv0 _ a _ cEnv k hkv).1 hInner
  have hy1' : EnvLookupSem M
      (ChoraEvalTerm M (liftTerm 1 E) (wellScoped_liftTerm 1 hE) a
        (choraPushEnv (baseObj M (M.natEmbed k)) env)) k y₁ := by
    simpa [hE'] using hy1
  have hy2' : EnvLookupSem M
      (ChoraEvalTerm M (liftTerm 1 E) (wellScoped_liftTerm 1 hE) a
        (choraPushEnv (baseObj M (M.natEmbed k)) env)) k y₂ := by
    simpa [hE'] using hy2
  exact hInner' y₁ y₂ hy1' hy2'
