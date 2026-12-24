/-
Copyright (c) 2026 Project Chora. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Project Chora
-/
module

public import Chora.LNGNRefStepDef
public import Chora.Hyper10Formula

/-!
# Universal domination for the relative LNGN benchmark

The relative ten-step name is a closed `noTr` formula of googol-bounded
length, so the Chora engine dominates the capped reference function.  The
Stage 1 comparison lemmas then transfer this strict bound to the exact-sum
and arbitrary dominating-code versions.
-/

set_option linter.style.longLine false
set_option linter.unusedSimpArgs false
set_option linter.style.multiGoal false
@[expose] public section

universe u

/-- The capped relative LNGN reference is universally dominated by the
googol reflection engine. -/
theorem universal_lngn_ref_domination (M : LNGNAdmissibleModel.{u})
    (hM : CoherentLNGNModel M) :
    ReferenceLNGN M < ChoraEngine M.toUniverseModel (10 ^ 100) := by
  have hlen : googolFormula.len ≤ 10 ^ 100 :=
    le_trans googolFormula_len_le (by norm_num)
  exact lt_choraEngine_of_noTr_pair M.toUniverseModel (10 ^ 100) (ReferenceLNGN M)
    googolFormula refLngnFormula googolFormula_noTr refLngnFormula_noTr hlen
    refLngnFormula_len_le (googolFormula_name M.toUniverseModel)
    (refLngnFormula_name M hM)

/-- The uncapped exact-sum relative LNGN reference is universally dominated
by the same engine bound. -/
theorem universal_lngn_exactSum_domination (M : LNGNAdmissibleModel.{u})
    (hM : CoherentLNGNModel M) :
    ReferenceLNGN_ExactSum M < ChoraEngine M.toUniverseModel (10 ^ 100) :=
  lt_of_le_of_lt (referenceLNGN_exactSum_le M)
    (universal_lngn_ref_domination M hM)

/-- Every dominating syntax code gives a ten-fold sum below the same
universal engine bound. -/
theorem universal_lngn_code_domination (M : LNGNAdmissibleModel.{u})
    (hM : CoherentLNGNModel M) (code : LNGNFormula → ℕ)
    (hle : ∀ φ, φ.len ≤ code φ) :
    (fun n => (finite_lngnCodeCandidates M code hle n).toFinset.sum id)^[10]
      hyper10 < ChoraEngine M.toUniverseModel (10 ^ 100) :=
  lt_of_le_of_lt (referenceLNGN_code_le_exactSum M code hle)
    (universal_lngn_exactSum_domination M hM)

end
