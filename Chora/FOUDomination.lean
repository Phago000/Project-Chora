/-
Copyright (c) 2026 Project Chora. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Project Chora
-/
module

public import Chora.FOUStepDef

/-!
# Universal domination of the tenth forward-iteration benchmark

The closed formula `fou10Formula` names `FOU10` and has length at most a
googol; the public googol formula does the same for `10 ^ 100`.  The
pair-domination theorem for the Chora engine therefore yields the strict
universal inequality for every universe model, and in particular for the
standard natural-number model.
-/

set_option linter.style.longLine false
@[expose] public section

universe u

theorem universal_fou10_domination (M : UniverseModel.{u}) :
    FOU10 M < ChoraEngine M (10 ^ 100) := by
  have hlen : googolFormula.len ≤ 10 ^ 100 :=
    le_trans googolFormula_len_le (by norm_num)
  exact lt_choraEngine_of_noTr_pair M (10 ^ 100) (FOU10 M)
    googolFormula fou10Formula googolFormula_noTr fou10Formula_noTr hlen
    fou10Formula_len_le (googolFormula_name M) (fou10Formula_name M)

theorem natLT_fou10_lt_choraEngine :
    FOU10 NatLTModel < ChoraEngine NatLTModel (10 ^ 100) :=
  universal_fou10_domination NatLTModel

end
