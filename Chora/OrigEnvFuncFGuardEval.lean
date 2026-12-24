/-
Copyright (c) 2026 Project Chora. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Project Chora
-/
module
public import Chora.OrigEnvFuncFGuardFwd
public import Chora.OrigEnvFuncFGuardBwd
/-!
# Evaluation of the environment functionality guard
-/
set_option linter.style.longLine false
set_option linter.unusedSimpArgs false
set_option linter.style.multiGoal false
set_option linter.style.numericProjections false
set_option linter.longDeclaration false
@[expose] public section

theorem envFuncF_eval.{u} (M : UniverseModel.{u})
    (trPred : HigherObj M.Carrier → HigherObj M.Carrier → Prop) {d : ℕ}
    (E : ChoraTerm) (hE : WellScopedChoraTerm d E = true)
    (h : WellScopedChora d 0 (envFuncF E) = true)
    (a : HigherObj M.Carrier) (env : Fin d → HigherObj M.Carrier)
    (cEnv : Fin 0 → MetaClass M.Carrier) :
    ChoraEvalWith M trPred (envFuncF E) h a env cEnv ↔
      EnvFuncSem M (ChoraEvalTerm M E hE a env) :=
  ⟨envFuncF_eval_fwd M trPred E hE h a env cEnv,
    envFuncF_eval_bwd M trPred E hE h a env cEnv⟩
