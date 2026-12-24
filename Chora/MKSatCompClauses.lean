/-
Copyright (c) 2026 Project Chora. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Project Chora
-/
module
public import Chora.MKSatAtomEval
public import Chora.MKSatAtomMCEval
public import Chora.MKSatTrEval
public import Chora.MKSatTrSuccEval
public import Chora.MKSatCompN
public import Chora.MKSatCompCEval
public import Chora.MKSatCompQ
public import Chora.MKSatCompQC
/-! The single closed MK satisfaction formula and its nine Tarski clauses. -/
set_option linter.style.longLine false
set_option linter.unusedSimpArgs false
set_option linter.style.multiGoal false
set_option linter.longDeclaration false
@[expose] public section
universe u
def sdMkSatClosedF : ChoraFormula :=
  andF (mkClauseBinObjRuleF false)
    (andF (mkClauseBinObjRuleF true)
      (andF mkClauseMCObjRuleF
        (andF mkClauseTrZeroRuleF
          (andF mkClauseTrSuccRuleF
            (andF mkClauseNRuleF
              (andF mkClauseCRuleF
                (andF mkClauseQRuleF mkClauseQCRuleF)))))))
theorem sdMkSatClosedF_wellScoped :
    WellScopedChora 0 1 sdMkSatClosedF = true := by
  unfold sdMkSatClosedF
  apply andF_wellScoped
  · exact mkClauseBinObjRuleF_wellScoped false
  apply andF_wellScoped
  · exact mkClauseBinObjRuleF_wellScoped true
  apply andF_wellScoped
  · exact mkClauseMCObjRuleF_wellScoped
  apply andF_wellScoped
  · exact mkClauseTrZeroRuleF_wellScoped
  apply andF_wellScoped
  · exact mkClauseTrSuccRuleF_wellScoped
  apply andF_wellScoped
  · exact mkClauseNRuleF_wellScoped
  apply andF_wellScoped
  · exact mkClauseCRuleF_wellScoped
  apply andF_wellScoped
  · exact mkClauseQRuleF_wellScoped
  · exact mkClauseQCRuleF_wellScoped
theorem sdMkSatClosedF_noTr : noTr sdMkSatClosedF = true := by
  unfold sdMkSatClosedF
  exact andF_noTr (mkClauseBinObjRuleF_noTr false)
    (andF_noTr (mkClauseBinObjRuleF_noTr true)
      (andF_noTr mkClauseMCObjRuleF_noTr
        (andF_noTr mkClauseTrZeroRuleF_noTr
          (andF_noTr mkClauseTrSuccRuleF_noTr
            (andF_noTr mkClauseNRuleF_noTr
              (andF_noTr mkClauseCRuleF_noTr
                (andF_noTr mkClauseQRuleF_noTr mkClauseQCRuleF_noTr)))))))
theorem sdMkSatClosedF_eval
    (trPred : HigherObj ZFSetModel.Carrier → HigherObj ZFSetModel.Carrier → Prop)
    (h : WellScopedChora 0 1 sdMkSatClosedF = true)
    (x : HigherObj ZFSetModel.Carrier) (cEnv : Fin 1 → MetaClass ZFSetModel.Carrier) :
    ChoraEvalWith ZFSetModel trPred sdMkSatClosedF h x Fin.elim0 cEnv ↔
      SDMKClosed (cEnv ⟨0, by omega⟩) := by
  unfold sdMkSatClosedF at h ⊢
  have hA1 := wf_andF_left h
  have hR1 := wf_andF_right h
  have hA2 := wf_andF_left hR1
  have hR2 := wf_andF_right hR1
  have hA3 := wf_andF_left hR2
  have hR3 := wf_andF_right hR2
  have hA4 := wf_andF_left hR3
  have hR4 := wf_andF_right hR3
  have hA5 := wf_andF_left hR4
  have hR5 := wf_andF_right hR4
  have hA6 := wf_andF_left hR5
  have hR6 := wf_andF_right hR5
  have hA7 := wf_andF_left hR6
  have hR7 := wf_andF_right hR6
  have hA8 := wf_andF_left hR7
  have hA9 := wf_andF_right hR7
  rw [andF_eval_canon ZFSetModel trPred _ _ h hA1 hR1 x Fin.elim0 cEnv]
  rw [andF_eval_canon ZFSetModel trPred _ _ hR1 hA2 hR2 x Fin.elim0 cEnv]
  rw [andF_eval_canon ZFSetModel trPred _ _ hR2 hA3 hR3 x Fin.elim0 cEnv]
  rw [andF_eval_canon ZFSetModel trPred _ _ hR3 hA4 hR4 x Fin.elim0 cEnv]
  rw [andF_eval_canon ZFSetModel trPred _ _ hR4 hA5 hR5 x Fin.elim0 cEnv]
  rw [andF_eval_canon ZFSetModel trPred _ _ hR5 hA6 hR6 x Fin.elim0 cEnv]
  rw [andF_eval_canon ZFSetModel trPred _ _ hR6 hA7 hR7 x Fin.elim0 cEnv]
  rw [andF_eval_canon ZFSetModel trPred _ _ hR7 hA8 hA9 x Fin.elim0 cEnv]
  have hE : ChoraEvalWith ZFSetModel trPred (mkClauseBinObjRuleF false)
      hA1 x Fin.elim0 cEnv ↔ SDMKClauseE (cEnv ⟨0, by omega⟩) := by
    have h0 := mkClauseBinObjRuleF_eval trPred false hA1 x cEnv
    simpa only [SDMKClauseE, Bool.false_eq_true, ite_false] using h0
  have hM : ChoraEvalWith ZFSetModel trPred (mkClauseBinObjRuleF true)
      hA2 x Fin.elim0 cEnv ↔ SDMKClauseM (cEnv ⟨0, by omega⟩) := by
    have h0 := mkClauseBinObjRuleF_eval trPred true hA2 x cEnv
    simpa only [SDMKClauseM, ite_true] using h0
  have hMC := mkClauseMCObjRuleF_eval trPred hA3 x cEnv
  have hTZ := mkClauseTrZeroRuleF_eval trPred hA4 x cEnv
  have hTS := mkClauseTrSuccRuleF_eval trPred hA5 x cEnv
  have hN := mkClauseNRuleF_eval trPred hA6 x cEnv
  have hC := mkClauseCRuleF_eval trPred hA7 x cEnv
  have hQ := mkClauseQRuleF_eval trPred hA8 x cEnv
  have hQC := mkClauseQCRuleF_eval trPred hA9 x cEnv
  simp only [SDMKClosed]
  constructor
  · rintro ⟨hEe, hMe, hMCe, hTZe, hTSe, hNe, hCe, hQe, hQCe⟩
    exact ⟨hE.1 hEe, hM.1 hMe, hMC.1 hMCe, hTZ.1 hTZe, hTS.1 hTSe,
      hN.1 hNe, hC.1 hCe, hQ.1 hQe, hQC.1 hQCe⟩
  · rintro ⟨hEs, hMs, hMCs, hTZs, hTSs, hNs, hCs, hQs, hQCs⟩
    exact ⟨hE.2 hEs, hM.2 hMs, hMC.2 hMCs, hTZ.2 hTZs, hTS.2 hTSs,
      hN.2 hNs, hC.2 hCs, hQ.2 hQs, hQC.2 hQCs⟩
