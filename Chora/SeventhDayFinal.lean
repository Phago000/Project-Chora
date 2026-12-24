/-
Copyright (c) 2026 Project Chora. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Project Chora
-/
module
public import Chora.SeventhDayFormulaEval
public import Chora.MKSatClosed
/-! Exact naming of the final seventh-day formula. -/
set_option linter.style.longLine false
set_option linter.unusedSimpArgs false
set_option linter.style.multiGoal false
set_option linter.longDeclaration false
@[expose] public section
universe u
theorem seventhDayFormula_name : ChoraName ZFSetModel 0 seventhDayFormula
    sdSeventhDayNumber := by
  refine ⟨seventhDayFormula_unaryClosed, fun a => ?_⟩
  have hE := seventhDayFormula_eval (trPred := fun _ _ => False)
    seventhDayFormula_unaryClosed a
  have hClose : SDMKClosed sdMkSatMetaClass := sdMkClosed_sdMkSatMetaClass
  constructor
  · intro h
    rcases hE.1 h with ⟨S, _hS, bv, hbv, hrel⟩
    have hnum := (sdIter7Rel_SDStepNatRel (10 ^ 100) bv).1 hrel
    exact hbv.trans (by rw [show bv = sdSeventhDayNumber from hnum])
  · intro h
    refine hE.2 ⟨sdMkSatMetaClass, hClose, sdSeventhDayNumber, ?_, ?_⟩
    · exact h
    · exact (sdIter7Rel_SDStepNatRel (10 ^ 100) sdSeventhDayNumber).2 rfl
