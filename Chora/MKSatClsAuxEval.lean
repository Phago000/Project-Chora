/-
Copyright (c) 2026 Project Chora. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Project Chora
-/
module
public import Chora.MKSatClsAuxFwd
public import Chora.MKSatClsAuxBwd
/-! Exact evaluation of the class-membership clause right-hand side. -/
set_option linter.style.longLine false
set_option linter.unusedSimpArgs false
set_option linter.style.multiGoal false
set_option linter.longDeclaration false
@[expose] public section
universe u
theorem mkClauseMCRhsF_eval (M : UniverseModel.{u})
    (trPred : HigherObj M.Carrier → HigherObj M.Carrier → Prop)
    {d : ℕ} (u cIdx a E : ChoraTerm)
    (hu : WellScopedChoraTerm d u = true)
    (hc : WellScopedChoraTerm d cIdx = true)
    (ha : WellScopedChoraTerm d a = true)
    (hE : WellScopedChoraTerm d E = true)
    (h : WellScopedChora d 0 (mkClauseMCRhsF u cIdx a E) = true)
    (x : HigherObj M.Carrier) (env : Fin d → HigherObj M.Carrier)
    (cEnv : Fin 0 → MetaClass M.Carrier)
    (uv cidx : ℕ) (av : M.Carrier) (Ev : HigherObj M.Carrier)
    (huv : ChoraEvalTerm M u hu x env = baseObj M (M.natEmbed uv))
    (hcidx : ChoraEvalTerm M cIdx hc x env = baseObj M (M.natEmbed cidx))
    (hav : ChoraEvalTerm M a ha x env = baseObj M av)
    (hEv : ChoraEvalTerm M E hE x env = Ev) :
    ChoraEvalWith M trPred (mkClauseMCRhsF u cIdx a E) h x env cEnv ↔
      ∃ valv : M.Carrier, MkVarEvalSem M uv av Ev valv ∧
        ClsLookupSem M Ev cidx valv := by
  constructor
  · exact mkClauseMCRhsF_eval_fwd M trPred u cIdx a E hu hc ha hE h x env cEnv uv cidx av Ev huv hcidx hav hEv
  · exact mkClauseMCRhsF_eval_bwd M trPred u cIdx a E hu hc ha hE h x env cEnv uv cidx av Ev huv hcidx hav hEv
