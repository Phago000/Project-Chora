/-
Copyright (c) 2026 Project Chora. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Project Chora
-/
module
public import Chora.OrigEnvFuncFGuardEval
/-!
# Full evaluation of the functional total-environment predicate
-/
set_option linter.style.longLine false
set_option linter.unusedSimpArgs false
set_option linter.style.multiGoal false
set_option linter.style.numericProjections false
set_option linter.longDeclaration false
set_option maxRecDepth 100000
@[expose] public section

theorem isTotalFuncEnvInUF_eval.{u} (M : UniverseModel.{u})
    (trPred : HigherObj M.Carrier → HigherObj M.Carrier → Prop) {d : ℕ}
    (u E : ChoraTerm) (hu : WellScopedChoraTerm d u = true)
    (hE : WellScopedChoraTerm d E = true)
    (h : WellScopedChora d 0 (isTotalFuncEnvInUF u E) = true)
    (a : HigherObj M.Carrier) (env : Fin d → HigherObj M.Carrier)
    (cEnv : Fin 0 → MetaClass M.Carrier) :
    ChoraEvalWith M trPred (isTotalFuncEnvInUF u E) h a env cEnv ↔
      ∃ uv : M.Carrier, ChoraEvalTerm M u hu a env = baseObj M uv ∧
        IsTotalFuncEnvInUSem M (ChoraEvalTerm M E hE a env) uv := by
  unfold isTotalFuncEnvInUF at h ⊢
  have h1 := wf_andF_left h
  have h2 := wf_andF_right h
  rw [andF_eval M trPred]
  rw [isTotalEnvInUF_eval M trPred u E hu hE h1 a env cEnv]
  rw [envFuncF_eval M trPred E hE h2 a env cEnv]
  constructor
  · rintro ⟨⟨uv, huv, htotal⟩, hfun⟩
    exact ⟨uv, huv, ⟨htotal, hfun⟩⟩
  · rintro ⟨uv, huv, htotal, hfun⟩
    exact ⟨⟨uv, huv, htotal⟩, hfun⟩
