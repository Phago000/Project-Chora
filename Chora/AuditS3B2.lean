/-
Copyright (c) 2026 Project Chora. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Project Chora
-/
module

public import Chora.ChoraCDLift
public import Chora.FOUSatDef
public import Chora.FOUStepDef
public import Chora.FOUDomination

/-!
# Stage 3B-2 public declaration audit

This module prints the axiom footprints of every public declaration in the four
Stage 3B-2 core modules and runs the five requested regression probes.
-/

set_option linter.privateModule false
set_option linter.style.longLine false
set_option linter.unusedSimpArgs false
set_option linter.style.multiGoal false

-- ChoraCDLift.lean
#print axioms wellScopedChora_mono_cd
#print axioms cMemF
#print axioms cMemF_eval_canon
#print axioms wf_existsClassF_body
#print axioms existsClassF_eval_canon
#print axioms choraEvalWith_cEnv_agree
#print axioms choraEvalWith_cd_drop
#print axioms envDepthTotalF
#print axioms envDepthBoundF
#print axioms envDepthUniqueF
#print axioms isEnvOfDepthF
#print axioms IsEnvOfDepthSem
#print axioms isEnvOfDepthF_wellScoped
#print axioms envDepthTotalF_noTr
#print axioms envDepthBoundF_noTr
#print axioms envDepthUniqueF_noTr
#print axioms isEnvOfDepthF_noTr
#print axioms isEnvOfDepthF_len_le
#print axioms isEnvOfDepthSem_iff
#print axioms isEnvOfDepthF_eval
#print axioms envMatchesExact_unique_depth
#print axioms envMatchesExact_unique_val
#print axioms envMatchesExact_unique_env

-- FOUSatDef.lean
#print axioms termSatF
#print axioms formSatF
#print axioms TermSatSem
#print axioms FormSatSem
#print axioms termSatF_wellScoped
#print axioms formSatF_wellScoped
#print axioms termSatF_noTr
#print axioms formSatF_noTr
#print axioms termSatF_len_le
#print axioms formSatF_len_le
#print axioms termSatF_eval
#print axioms formSatF_eval
#print axioms FOUTermTruth
#print axioms FOUFormTruth
#print axioms fouTermTruth_iff_eval
#print axioms fouFormTruth_iff_eval
#print axioms FOUSatTermX
#print axioms FOUSatTermB
#print axioms FOUSatTermU
#print axioms FOUSatTermTheta
#print axioms FOUSatFormE
#print axioms FOUSatFormM
#print axioms FOUSatFormN
#print axioms FOUSatFormC
#print axioms FOUSatFormQ
#print axioms FOUSatClosed
#print axioms FOUSatTruthClosed
#print axioms fouSatClosed_truthClosed
#print axioms FOUFieldTruth
#print axioms fouSatMetaClass
#print axioms fouSatClosed_fouSatMetaClass
#print axioms fouSat_term_iff
#print axioms fouSat_form_iff
#print axioms envRecordGuardF
#print axioms fouSatTermXClauseF
#print axioms fouSatTermBClauseF
#print axioms fouSatTermUnaryClauseF
#print axioms fouSatFormAtomClauseF
#print axioms fouSatFormNClauseF
#print axioms fouSatFormCClauseF
#print axioms fouSatFormQClauseF
#print axioms fouSatClosedF
#print axioms fouSatClosedF_wellScoped
#print axioms fouSatClosedF_noTr
#print axioms fouSatClosedF_len_le
#print axioms fouSatClosedF_eval

-- FOUStepDef.lean
#print axioms fouNameAtSF
#print axioms fouCandAtSF
#print axioms fouStepAtSF
#print axioms fouIterBaseRuleF
#print axioms fouIterStepRuleF
#print axioms fouIter10AtSF
#print axioms fou10Formula
#print axioms fouStepAtSF_eval_nat
#print axioms fou10Formula_unaryClosed
#print axioms fou10Formula_noTr
#print axioms fou10Formula_len_le
#print axioms fou10Formula_name

-- FOUDomination.lean
#print axioms universal_fou10_domination
#print axioms natLT_fou10_lt_choraEngine

example : UnaryClosed fou10Formula = true := fou10Formula_unaryClosed

example : noTr fou10Formula = true := fou10Formula_noTr

example : fou10Formula.len ≤ 10 ^ 100 := fou10Formula_len_le

example : ChoraName NatLTModel 0 fou10Formula (FOU10 NatLTModel) :=
  fou10Formula_name NatLTModel

example : FOU10 NatLTModel < ChoraEngine NatLTModel (10 ^ 100) :=
  natLT_fou10_lt_choraEngine
