/-
Copyright (c) 2026 Project Chora. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Project Chora
-/
module
public import Chora.SeventhDayDomination

/-!
# Axiom audit for Stage 5A-2

This file prints the axiom footprint of every public declaration in the
new Stage 5A-2 core modules and runs concrete regression probes.
-/

set_option linter.privateModule false
set_option linter.style.longLine false
#print axioms mkClauseBinGuardF
#print axioms mkClauseBinBodyF
#print axioms mkClauseBinObjRuleF
#print axioms mkClauseBinGuardF_wellScoped
#print axioms mkClauseBinBodyF_wellScoped
#print axioms mkClauseBinObjRuleF_wellScoped
#print axioms mkClauseBinGuardF_noTr
#print axioms mkClauseBinBodyF_noTr
#print axioms mkClauseBinObjRuleF_noTr
#print axioms mkClauseBinGuardF_len_le
#print axioms mkClauseBinBodyF_len_le
#print axioms mkClauseBinObjRuleF_len_le
#print axioms mkClauseBinEnv8
#print axioms mkClauseBinEnv8_evalVars
#print axioms mkClauseBinGuardF_eval_canon
#print axioms mkClauseBinObjRuleF_eval
#print axioms mkClauseMCGuardF
#print axioms mkClauseMCBodyF
#print axioms mkClauseMCObjRuleF
#print axioms mkClauseMCGuardF_wellScoped
#print axioms mkClauseMCBodyF_wellScoped
#print axioms mkClauseMCObjRuleF_wellScoped
#print axioms mkClauseMCGuardF_noTr
#print axioms mkClauseMCBodyF_noTr
#print axioms mkClauseMCObjRuleF_noTr
#print axioms mkClauseMCEnv8
#print axioms mkClauseMCEnv8_evalVars
#print axioms mkClauseMCGuardF_len_le
#print axioms mkClauseMCBodyF_len_le
#print axioms mkClauseMCObjRuleF_len_le
#print axioms mkClauseMCGuardF_eval_canon
#print axioms mkClauseMCObjRuleF_eval
#print axioms wMkFormAtF_eval_nat
#print axioms mkVarBinRhsF
#print axioms mkVarBinRhsF_wellScoped
#print axioms mkVarBinRhsF_noTr
#print axioms mkVarBinRhsF_len_le
#print axioms mkVarEvalF_eval_exists
#print axioms mkVarBinRhsF_eval
#print axioms wMkFormAtF
#print axioms wMkFormAtF_wellScoped
#print axioms wMkFormAtF_noTr
#print axioms wMkFormAtF_len_le
#print axioms MkVarEvalSem
#print axioms mkVarEvalF
#print axioms mkVarEvalF_wellScoped
#print axioms mkVarEvalF_noTr
#print axioms mkVarEvalF_len_le
#print axioms mkClsMemAtomF
#print axioms mkClsMemAtomF_wellScoped
#print axioms mkClsMemAtomF_noTr
#print axioms mkClsMemAtomF_len_le
#print axioms sdVarOfNat_wellScoped
#print axioms mkVarEvalF_eval
#print axioms choraEvalTerm_liftTerm_two
#print axioms sdMkClosed_sdMkSatMetaClass
#print axioms mkClauseMCRhsF_eval_bwd
#print axioms mkClsMemAtomF_eval_exists
#print axioms mkClauseMCRhsF
#print axioms mkClauseMCRhsF_wellScoped
#print axioms mkClauseMCRhsF_noTr
#print axioms mkClauseMCRhsF_len_le
#print axioms mkClauseMCRhsF_eval
#print axioms mkClauseMCRhsF_eval_fwd
#print axioms mkClauseCGuardF
#print axioms mkClauseCBodyF
#print axioms mkClauseCRuleF
#print axioms mkClauseCGuardF_wellScoped
#print axioms mkClauseCBodyF_wellScoped
#print axioms mkClauseCRuleF_wellScoped
#print axioms mkClauseCGuardF_noTr
#print axioms mkClauseCBodyF_noTr
#print axioms mkClauseCRuleF_noTr
#print axioms mkClauseCGuardF_len_le
#print axioms mkClauseCBodyF_len_le
#print axioms mkClauseCRuleF_len_le
#print axioms mkClauseCGuardF_eval_canon
#print axioms mkClauseCRuleF_eval
#print axioms sdMkSatClosedF
#print axioms sdMkSatClosedF_wellScoped
#print axioms sdMkSatClosedF_noTr
#print axioms sdMkSatClosedF_eval
#print axioms jointPushObjAtZeroF_len_le
#print axioms jointPushObjShiftF_len_le
#print axioms jointPushObjClsInvF_len_le
#print axioms jointPushObjF_len_le
#print axioms jointPushClsObjInvF_len_le
#print axioms jointPushClsAtZeroF_len_le
#print axioms jointPushClsShiftF_len_le
#print axioms jointPushClsF_len_le
#print axioms mkClauseQRhsF_len_le
#print axioms mkClauseQCRhsF_len_le
#print axioms mkClauseQGuardF_len_le
#print axioms mkClauseQCGuardF_len_le
#print axioms mkClauseQBodyF_len_le
#print axioms mkClauseQCBodyF_len_le
#print axioms mkClauseQRuleF_len_le
#print axioms mkClauseQCRuleF_len_le
#print axioms sdMkSatClosedF_len_le
#print axioms mkClauseNGuardF
#print axioms mkClauseNBodyF
#print axioms mkClauseNRuleF
#print axioms mkClauseNGuardF_wellScoped
#print axioms mkClauseNBodyF_wellScoped
#print axioms mkClauseNRuleF_wellScoped
#print axioms mkClauseNGuardF_noTr
#print axioms mkClauseNBodyF_noTr
#print axioms mkClauseNRuleF_noTr
#print axioms mkClauseNGuardF_len_le
#print axioms mkClauseNBodyF_len_le
#print axioms mkClauseNRuleF_len_le
#print axioms mkClauseNGuardF_eval_canon
#print axioms sdMkEval_cd_drop
#print axioms mkClauseNRuleF_eval
#print axioms mkClauseQRuleF_eval
#print axioms jointPushClsSem_mkClassObj_iff
#print axioms mkClauseQCRhsSem_iff
#print axioms mkClauseQCRuleF_eval
#print axioms mkClauseQCRhsF_eval
#print axioms jointPushObjF_wellScoped
#print axioms jointPushClsF_wellScoped
#print axioms jointPushObjF_noTr
#print axioms jointPushClsF_noTr
#print axioms mkClauseQGuardF
#print axioms mkClauseQRhsF
#print axioms mkClauseQBodyF
#print axioms mkClauseQRuleF
#print axioms mkClauseQCGuardF
#print axioms mkClauseQCRhsF
#print axioms mkClauseQCBodyF
#print axioms mkClauseQCRuleF
#print axioms mkClauseQGuardF_wellScoped
#print axioms mkClauseQRhsF_wellScoped
#print axioms mkClauseQBodyF_wellScoped
#print axioms mkClauseQRuleF_wellScoped
#print axioms mkClauseQCGuardF_wellScoped
#print axioms mkClauseQCRhsF_wellScoped
#print axioms mkClauseQCBodyF_wellScoped
#print axioms mkClauseQCRuleF_wellScoped
#print axioms mkClauseQGuardF_noTr
#print axioms mkClauseQRhsF_noTr
#print axioms mkClauseQBodyF_noTr
#print axioms mkClauseQRuleF_noTr
#print axioms mkClauseQCGuardF_noTr
#print axioms mkClauseQCRhsF_noTr
#print axioms mkClauseQCBodyF_noTr
#print axioms mkClauseQCRuleF_noTr
#print axioms sdMkEval_cd_lift
#print axioms mkClauseQGuardF_eval_canon
#print axioms mkClauseQCGuardF_eval_canon
#print axioms mkClauseQRhsF_eval
#print axioms jointPushObj
#print axioms jointPushCls
#print axioms jointPushObj_block1
#print axioms jointPushCls_block1
#print axioms jointPushObjSem_self
#print axioms jointPushClsSem_self
#print axioms exists_jointPushObj
#print axioms exists_jointPushCls
#print axioms sdMkEvalWith_cenv_agree
#print axioms sdMkEval_cenv_agree
#print axioms sdMkEval_cenv_agree_any
#print axioms sdMkSatFieldTruth
#print axioms sdMkSatMetaClass
#print axioms mkFormSatSem_sdMkSatMetaClass_iff
#print axioms SDMKClauseBin
#print axioms SDMKClauseE
#print axioms SDMKClauseM
#print axioms SDMKClauseMC
#print axioms SDMKClauseN
#print axioms SDMKClauseC
#print axioms SDMKClauseQ
#print axioms SDMKClauseQC
#print axioms SDMKClauseTrZero
#print axioms SDMKClauseTrSucc
#print axioms SDMKClosed
#print axioms wrap2F
#print axioms wrap2F_wellScoped
#print axioms wrap2F_eval
#print axioms wrap2F4_wellScoped
#print axioms wrap2F4_eval
#print axioms sdVarOfNat_sdVarNat
#print axioms sdWellScopedVar_sdVarOfNat_le
#print axioms sdEvalVar_proof_irrel
#print axioms mkVarEvalSem_sdEvalVar_iff
#print axioms mkVarEvalSem_sdVarOfNat_iff
#print axioms sdMkTrPred
#print axioms sdMkEval_eq_with
#print axioms sdMkEvalWith_sdMkTrPred_iff
#print axioms jointPushCls_objMatches_any
#print axioms jointPushCls_clsMatches
#print axioms jointPushObj_clsMatches
#print axioms sdMkSat_unique_of_closed
#print axioms mkTrSuccWitnessF
#print axioms mkTrSuccRhsF
#print axioms mkTrSuccWitnessF_wellScoped
#print axioms mkTrSuccRhsF_wellScoped
#print axioms mkTrSuccWitnessF_noTr
#print axioms mkTrSuccRhsF_noTr
#print axioms mkTrSuccWitnessF_len_le
#print axioms mkTrSuccRhsF_len_le
#print axioms mkClauseTrZeroGuardF
#print axioms mkClauseTrZeroBodyF
#print axioms mkClauseTrZeroRuleF
#print axioms mkClauseTrSuccGuardF
#print axioms mkClauseTrSuccBodyF
#print axioms mkClauseTrSuccRuleF
#print axioms mkClauseTrZeroRuleF_wellScoped
#print axioms mkClauseTrZeroRuleF_noTr
#print axioms mkClauseTrSuccRuleF_wellScoped
#print axioms mkClauseTrSuccRuleF_noTr
#print axioms mkClauseTrZeroBodyF_wellScoped
#print axioms mkClauseTrZeroRuleF_eval
#print axioms mkClauseTrZeroGuardF_wellScoped
#print axioms mkClauseTrSuccGuardF_wellScoped
#print axioms mkClauseTrZeroGuardF_eval_canon
#print axioms mkClauseTrSuccGuardF_eval_canon
#print axioms mkClauseTrZeroGuardF_len_le
#print axioms mkClauseTrSuccGuardF_len_le
#print axioms mkClauseTrZeroBodyF_len_le
#print axioms mkClauseTrSuccBodyF_len_le
#print axioms mkClauseTrZeroRuleF_len_le
#print axioms mkClauseTrSuccRuleF_len_le
#print axioms mkClauseTrEnv8
#print axioms mkClauseTrEnv8_evalVars
#print axioms mkTrSuccRhsF_eval
#print axioms mkClauseTrSuccBodyF_wellScoped
#print axioms mkClauseTrSuccRuleF_eval
#print axioms mkTrSuccWitnessF_eval
#print axioms mkDefBodyF
#print axioms mkDefAtSF
#print axioms mkCandAtSF
#print axioms mkHierPredF
#print axioms mkHierUpperF
#print axioms mkHierAtSF
#print axioms mkDefBodyF_wellScoped
#print axioms mkDefAtSF_wellScoped
#print axioms mkCandAtSF_wellScoped
#print axioms mkHierPredF_wellScoped
#print axioms mkHierUpperF_wellScoped
#print axioms mkHierAtSF_wellScoped
#print axioms mkDefBodyF_noTr
#print axioms mkDefAtSF_noTr
#print axioms mkCandAtSF_noTr
#print axioms mkHierPredF_noTr
#print axioms mkHierUpperF_noTr
#print axioms mkHierAtSF_noTr
#print axioms sdStepAtSF
#print axioms sdStepAtSF_wellScoped
#print axioms sdStepAtSF_noTr
#print axioms mkDefBodyF_len_le
#print axioms mkDefAtSF_len_le
#print axioms mkCandAtSF_len_le
#print axioms mkHierPredF_len_le
#print axioms mkHierUpperF_len_le
#print axioms mkHierAtSF_len_le
#print axioms sdStepAtSF_len_le
#print axioms mkDefBodyF_eval
#print axioms mkDefAtSF_eval
#print axioms mkCandAtSF_eval
#print axioms mkCandAtSF_mem
#print axioms mkHierPredF_eval
#print axioms mkHierUpperF_eval
#print axioms mkHierAtSF_eval
#print axioms sdStepAtSF_eval
#print axioms SDStepNatRel
#print axioms sdStepAtSF_eval_of_left
#print axioms sdIter2AtSF_eval_closed
#print axioms sdIter3AtSF_eval_closed
#print axioms sdIter4AtSF_eval_closed
#print axioms sdIter7AtSF_eval_closed
#print axioms seventhDay_lt_choraEngine
#print axioms seventhDay_lt_choraHier_zero
#print axioms seventhDayFormula_name
#print axioms SDStepEval
#print axioms choraEvalTerm_liftTerm_one_push
#print axioms sdIter2Rel
#print axioms sdIter3Rel
#print axioms sdIter4Rel
#print axioms sdIter7Rel
#print axioms sdIter2AtSF_eval
#print axioms sdIter3AtSF_eval
#print axioms sdIter4AtSF_eval
#print axioms sdIter7AtSF_eval
#print axioms sdIter7FromGoogolSF
#print axioms sdIter7FromGoogolSF_wellScoped
#print axioms sdIter7FromGoogolSF_noTr
#print axioms sdIter7FromGoogolSF_len_le
#print axioms sdIter7FromGoogolSF_eval
#print axioms exists2F
#print axioms exists3F
#print axioms exists2F_eval
#print axioms exists3F_eval
#print axioms googolInnerF
#print axioms googolAtF
#print axioms googolAtF_x_eq
#print axioms googolInnerF_wellScoped
#print axioms googolAtF_wellScoped
#print axioms googolAtF_wellScoped_cd
#print axioms googolInnerF_noTr
#print axioms googolAtF_noTr
#print axioms googolAtF_len_le
#print axioms hyperGraphGoogol_eval
#print axioms googolInnerF_eval
#print axioms googolAtF_eval
#print axioms googolAtF_name_termm
#print axioms sdIter2AtSF
#print axioms sdIter3AtSF
#print axioms sdIter4AtSF
#print axioms sdIter7AtSF
#print axioms sdIter2AtSF_wellScoped
#print axioms sdIter3AtSF_wellScoped
#print axioms sdIter4AtSF_wellScoped
#print axioms sdIter7AtSF_wellScoped
#print axioms sdIter2AtSF_noTr
#print axioms sdIter3AtSF_noTr
#print axioms sdIter4AtSF_noTr
#print axioms sdIter7AtSF_noTr
#print axioms sdIter2AtSF_len_le
#print axioms sdIter3AtSF_len_le
#print axioms sdIter4AtSF_len_le
#print axioms sdIter7AtSF_len_le
#print axioms sdIter2Rel_SDStepNatRel
#print axioms sdIter3Rel_SDStepNatRel
#print axioms sdIter4Rel_SDStepNatRel
#print axioms sdIter7Rel_SDStepNatRel
#print axioms seventhDayFormula
#print axioms seventhDayFormula_unaryClosed
#print axioms seventhDayFormula_noTr
#print axioms seventhDayFormula_len_le
#print axioms seventhDayFormula_eval
#print axioms seventhDayFormula_eval_bwd
#print axioms seventhDayFormula_eval_fwd
#print axioms sdIter7FromGoogolSF_eval_closed


/-! ## Regression probes -/

/-- Probe 1: the final formula is closed, `noTr`, and under the length budget. -/
example : UnaryClosed seventhDayFormula = true ∧ noTr seventhDayFormula = true ∧
    seventhDayFormula.len ≤ 10 ^ 100 :=
  ⟨seventhDayFormula_unaryClosed, seventhDayFormula_noTr, seventhDayFormula_len_le⟩

/-- Probe 2: the final formula names the seven-fold diagonal number exactly. -/
example : ChoraName ZFSetModel 0 seventhDayFormula sdSeventhDayNumber :=
  seventhDayFormula_name

/-- Probe 3: the seven-fold number lies below the engine and the level-zero hierarchy. -/
example : sdSeventhDayNumber < ChoraEngine ZFSetModel (10 ^ 100) ∧
    sdSeventhDayNumber < ChoraHier ZFSetModel 0 (10 ^ 100) :=
  ⟨seventhDay_lt_choraEngine, seventhDay_lt_choraHier_zero⟩

/-- Probe 4: both truth-atom clauses evaluate to their closed-clause semantics. -/
example : (ChoraEvalWith ZFSetModel (fun _ _ => False) mkClauseTrZeroRuleF
      mkClauseTrZeroRuleF_wellScoped (baseObj ZFSetModel (ZFSetModel.natEmbed 0))
      Fin.elim0 (fun _ => sdMkSatMetaClass) ↔ SDMKClauseTrZero sdMkSatMetaClass) ∧
    (ChoraEvalWith ZFSetModel (fun _ _ => False) mkClauseTrSuccRuleF
      mkClauseTrSuccRuleF_wellScoped (baseObj ZFSetModel (ZFSetModel.natEmbed 0))
      Fin.elim0 (fun _ => sdMkSatMetaClass) ↔ SDMKClauseTrSucc sdMkSatMetaClass) :=
  ⟨mkClauseTrZeroRuleF_eval _ mkClauseTrZeroRuleF_wellScoped _ _,
    mkClauseTrSuccRuleF_eval _ mkClauseTrSuccRuleF_wellScoped _ _⟩

/-- Probe 5: the closed satisfaction formula matches the canonical metaclass. -/
example : ChoraEvalWith ZFSetModel (fun _ _ => False) sdMkSatClosedF
      sdMkSatClosedF_wellScoped (baseObj ZFSetModel (ZFSetModel.natEmbed 0))
      Fin.elim0 (fun _ => sdMkSatMetaClass) ↔ SDMKClosed sdMkSatMetaClass := by
  exact sdMkSatClosedF_eval _ sdMkSatClosedF_wellScoped _ _
