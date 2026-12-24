/-
Copyright (c) 2026 Project Chora. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Project Chora
-/
module
public import Chora.OrigLNGNFormula
public import Chora.Hyper10Formula
public import Chora.OrigDomModel
/-!
# Domination by the original LNGN step sum

The formula `origLngnFormula` names `OrigLNGN h` at both the full `leastTI`
model and the minimal model `I_min`.  The public googol formula bounds the
length budget, so the four final domination inequalities follow from the
Chora hierarchy and engine domination theorems.
-/ 
set_option linter.style.longLine false
set_option linter.unusedSimpArgs false
set_option linter.style.multiGoal false
set_option linter.style.numericProjections false
set_option linter.longDeclaration false
set_option linter.unusedVariables false
@[expose] public section

theorem origLNGN_lt_choraHier_zero_V_leastTI (h : ∃ κ : Ordinal.{0}, TI κ) :
    OrigLNGN h < ChoraHier (V_leastTI_FullModel h) 0 (10 ^ 100) := by
  have hname : ChoraName (V_leastTI_FullModel h) 0 origLngnFormula (OrigLNGN h) :=
    origLngnFormula_name_of_domModel (origDomModel_V_leastTI_FullLNGN h)
  exact lt_choraHier_of_noTr_name (M := V_leastTI_FullModel h) (level := 0)
    (n := 10 ^ 100) origLngnFormula origLngnFormula_noTr origLngnFormula_len_le hname

theorem origLNGN_lt_choraEngine_V_leastTI (h : ∃ κ : Ordinal.{0}, TI κ) :
    OrigLNGN h < ChoraEngine (V_leastTI_FullModel h) (10 ^ 100) := by
  have hname : ChoraName (V_leastTI_FullModel h) 0 origLngnFormula (OrigLNGN h) :=
    origLngnFormula_name_of_domModel (origDomModel_V_leastTI_FullLNGN h)
  have hbase : googolFormula.len ≤ 10 ^ 100 :=
    le_trans googolFormula_len_le (by norm_num)
  exact lt_choraEngine_of_noTr_pair (V_leastTI_FullModel h) (10 ^ 100) (OrigLNGN h)
    googolFormula origLngnFormula googolFormula_noTr origLngnFormula_noTr hbase
    origLngnFormula_len_le (googolFormula_name _) hname

theorem origLNGN_lt_choraHier_zero_I_min (h : ∃ κ : Ordinal.{0}, TI κ) :
    OrigLNGN h < ChoraHier (I_min h).toUniverseModel 0 (10 ^ 100) := by
  have hname : ChoraName (I_min h).toUniverseModel 0 origLngnFormula (OrigLNGN h) :=
    origLngnFormula_name_of_domModel (origDomModel_I_min h)
  exact lt_choraHier_of_noTr_name (M := (I_min h).toUniverseModel) (level := 0)
    (n := 10 ^ 100) origLngnFormula origLngnFormula_noTr origLngnFormula_len_le hname

theorem origLNGN_lt_choraEngine_I_min (h : ∃ κ : Ordinal.{0}, TI κ) :
    OrigLNGN h < ChoraEngine (I_min h).toUniverseModel (10 ^ 100) := by
  have hname : ChoraName (I_min h).toUniverseModel 0 origLngnFormula (OrigLNGN h) :=
    origLngnFormula_name_of_domModel (origDomModel_I_min h)
  have hbase : googolFormula.len ≤ 10 ^ 100 :=
    le_trans googolFormula_len_le (by norm_num)
  exact lt_choraEngine_of_noTr_pair (I_min h).toUniverseModel (10 ^ 100) (OrigLNGN h)
    googolFormula origLngnFormula googolFormula_noTr origLngnFormula_noTr hbase
    origLngnFormula_len_le (googolFormula_name _) hname
