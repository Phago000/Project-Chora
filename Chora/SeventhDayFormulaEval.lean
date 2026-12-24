/-
Copyright (c) 2026 Project Chora. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Project Chora
-/
module
public import Chora.SeventhDayFormulaEvalFwd
public import Chora.SeventhDayFormulaEvalBwd
/-! Evaluation of the final seventh-day formula. -/
set_option linter.style.longLine false
set_option linter.unusedSimpArgs false
set_option linter.style.multiGoal false
set_option linter.longDeclaration false
@[expose] public section
universe u
theorem seventhDayFormula_eval
    (trPred : HigherObj ZFSetModel.Carrier → HigherObj ZFSetModel.Carrier → Prop)
    (h : WellScopedChora 0 0 seventhDayFormula = true)
    (a : HigherObj ZFSetModel.Carrier) :
    ChoraEvalWith ZFSetModel trPred seventhDayFormula h a Fin.elim0 Fin.elim0 ↔
      ∃ S : MetaClass ZFSetModel.Carrier, SDMKClosed S ∧
        ∃ bv : ℕ, a = baseObj ZFSetModel (ZFSetModel.natEmbed bv) ∧
          sdIter7Rel SDStepNatRel (10 ^ 100) bv := by
  constructor
  · exact seventhDayFormula_eval_fwd trPred h a
  · exact seventhDayFormula_eval_bwd trPred h a
