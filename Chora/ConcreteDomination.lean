/-
Copyright (c) 2026 Project Chora. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Project Chora
-/
module

public import Chora.StandardLNGNModel
public import Chora.LNGNRefDomination
public import Chora.FOUDomination

/-!
# Concrete domination at the standard models

The universal domination theorems are specialized to the minimal model at
`κ_{ε₀}` and to the model at `leastTI`.  Equality of the reference functions
at these two models transfers both the capped and uncapped bounds.
-/

set_option linter.style.longLine false
set_option linter.unusedSimpArgs false
set_option linter.style.multiGoal false
@[expose] public section

/-- The capped reference at the minimal model is killed by the Chora engine. -/
theorem concrete_lngn_inplace_kill (h : ∃ κ : Ordinal.{0}, TI κ) :
    ReferenceLNGN (I_min h) <
      ChoraEngine (I_min h).toUniverseModel (10 ^ 100) :=
  universal_lngn_ref_domination (I_min h) (I_min_coherent h)

/-- The uncapped exact-sum reference at the minimal model is killed. -/
theorem concrete_lngn_inplace_exactSum_kill (h : ∃ κ : Ordinal.{0}, TI κ) :
    ReferenceLNGN_ExactSum (I_min h) <
      ChoraEngine (I_min h).toUniverseModel (10 ^ 100) :=
  universal_lngn_exactSum_domination (I_min h) (I_min_coherent h)

/-- Every dominating syntax code at the minimal model is killed. -/
theorem concrete_lngn_inplace_code_kill (h : ∃ κ : Ordinal.{0}, TI κ)
    (code : LNGNFormula → ℕ) (hle : ∀ φ, φ.len ≤ code φ) :
    (fun n : ℕ =>
        (finite_lngnCodeCandidates (I_min h) code hle n).toFinset.sum id)^[10]
      hyper10 <
      ChoraEngine (I_min h).toUniverseModel (10 ^ 100) :=
  universal_lngn_code_domination (I_min h) (I_min_coherent h) code hle

/-- The minimal reference is killed using the larger `V_{leastTI}` engine. -/
theorem concrete_lngn_V_kappa0_kill (h : ∃ κ : Ordinal.{0}, TI κ) :
    ReferenceLNGN (I_min h) <
      ChoraEngine (V_kappa0_Model h).toUniverseModel (10 ^ 100) := by
  rw [referenceLNGN_I_min_eq_V_kappa0 h]
  exact universal_lngn_ref_domination (V_kappa0_Model h) (V_kappa0_coherent h)

/-- The exact-sum reference is killed using the `V_{leastTI}` engine. -/
theorem concrete_lngn_V_kappa0_exactSum_kill (h : ∃ κ : Ordinal.{0}, TI κ) :
    ReferenceLNGN_ExactSum (I_min h) <
      ChoraEngine (V_kappa0_Model h).toUniverseModel (10 ^ 100) := by
  rw [referenceLNGN_ExactSum_I_min_eq_V_kappa0 h]
  exact universal_lngn_exactSum_domination (V_kappa0_Model h) (V_kappa0_coherent h)

/-- Every dominating syntax code is killed using the `V_{leastTI}` engine. -/
theorem concrete_lngn_V_kappa0_code_kill (h : ∃ κ : Ordinal.{0}, TI κ)
    (code : LNGNFormula → ℕ) (hle : ∀ φ, φ.len ≤ code φ) :
    (fun n : ℕ =>
        (finite_lngnCodeCandidates (I_min h) code hle n).toFinset.sum id)^[10]
      hyper10 <
      ChoraEngine (V_kappa0_Model h).toUniverseModel (10 ^ 100) := by
  rw [referenceLNGN_code_I_min_eq_V_kappa0 h code hle]
  exact universal_lngn_code_domination (V_kappa0_Model h) (V_kappa0_coherent h) code hle

/-- The concrete `FOU10` benchmark is dominated at `V_{leastTI}`. -/
theorem concrete_fou10_V_kappa0_kill (h : ∃ κ : Ordinal.{0}, TI κ) :
    FOU10 (V_kappa0_Model h).toUniverseModel <
      ChoraEngine (V_kappa0_Model h).toUniverseModel (10 ^ 100) :=
  universal_fou10_domination (V_kappa0_Model h).toUniverseModel
