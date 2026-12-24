/-
Copyright (c) 2026 Project Chora. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Project Chora
-/
module
public import Chora.SeventhDayFinal
public import Chora.Hyper10Formula
/-! The seventh day lies below the diagonal engine and its first hierarchy value. -/
set_option linter.style.longLine false
set_option linter.unusedSimpArgs false
set_option linter.style.multiGoal false
set_option linter.longDeclaration false
@[expose] public section
universe u
theorem seventhDay_lt_choraEngine :
    sdSeventhDayNumber < ChoraEngine ZFSetModel (10 ^ 100) := by
  have hbase : googolFormula.len ≤ 10 ^ 100 :=
    le_trans googolFormula_len_le (by norm_num)
  exact lt_choraEngine_of_noTr_pair ZFSetModel (10 ^ 100) sdSeventhDayNumber
    googolFormula seventhDayFormula googolFormula_noTr seventhDayFormula_noTr
    hbase seventhDayFormula_len_le (googolFormula_name ZFSetModel)
    seventhDayFormula_name
theorem seventhDay_lt_choraHier_zero :
    sdSeventhDayNumber < ChoraHier ZFSetModel 0 (10 ^ 100) := by
  exact lt_choraHier_of_noTr_name (M := ZFSetModel) (level := 0) (n := 10 ^ 100)
    seventhDayFormula seventhDayFormula_noTr seventhDayFormula_len_le
    seventhDayFormula_name
