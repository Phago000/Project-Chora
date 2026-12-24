/-
Copyright (c) 2026 Project Chora. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Project Chora
-/
module
public import Chora.SeventhDayFormulaDefs
/-! Evaluation of the final seventh-day formula. -/
set_option linter.style.longLine false
set_option linter.unusedSimpArgs false
set_option linter.style.multiGoal false
set_option linter.longDeclaration false
@[expose] public section
universe u
theorem seventhDayFormula_eval_bwd
    (trPred : HigherObj ZFSetModel.Carrier → HigherObj ZFSetModel.Carrier → Prop)
    (h : WellScopedChora 0 0 seventhDayFormula = true)
    (a : HigherObj ZFSetModel.Carrier) :
    (∃ S : MetaClass ZFSetModel.Carrier, SDMKClosed S ∧
        ∃ bv : ℕ, a = baseObj ZFSetModel (ZFSetModel.natEmbed bv) ∧
          sdIter7Rel SDStepNatRel (10 ^ 100) bv) →
    ChoraEvalWith ZFSetModel trPred seventhDayFormula h a Fin.elim0 Fin.elim0 := by
  unfold seventhDayFormula at h ⊢
  rw [existsClassF_eval ZFSetModel trPred _ h a Fin.elim0 Fin.elim0]
  intro ⟨S, hS, bv, hbv, hrel⟩
  have hB := wf_existsClassF_body h
  have hL := wf_andF_left hB
  have hR := wf_andF_right hB
  have hclosed : ChoraEvalWith ZFSetModel trPred sdMkSatClosedF hL
      a Fin.elim0 (choraPushEnv S Fin.elim0) :=
    (sdMkSatClosedF_eval trPred hL a (choraPushEnv S Fin.elim0)).2 hS
  have hiter : ChoraEvalWith ZFSetModel trPred (sdIter7FromGoogolSF .x)
      hR a Fin.elim0 (choraPushEnv S Fin.elim0) :=
    (sdIter7FromGoogolSF_eval_closed trPred (d := 0) .x (by decide)
      hR a Fin.elim0 (choraPushEnv S Fin.elim0) hS).2 ⟨bv, hbv, hrel⟩
  exact ⟨S, (andF_eval_canon ZFSetModel trPred _ _ hB hL hR
    a Fin.elim0 (choraPushEnv S Fin.elim0)).2 ⟨hclosed, hiter⟩⟩
