/-
Copyright (c) 2026 Project Chora. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Project Chora
-/
/-
Audit for Stage 4B.  Every author-declared public symbol from the four new
core modules is listed below for an axiom check, followed by five regression
probes on `NatLTModel`.
-/
module

public import Chora

set_option linter.privateModule false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySimpa false
set_option linter.constructorNameAsVariable false

/- ChoraJumpDef.lean -/
#print axioms levelTrPred
#print axioms choraEval_succ_eq_evalWith
#print axioms levelTrPred_astNat_iff
#print axioms choraNameAtTrF
#print axioms choraNameAtTrF_wellScoped
#print axioms choraNameAtTrF_len_le
#print axioms choraNameAtTrF_eval_ast
#print axioms choraCandAtTrF
#print axioms choraCandAtTrF_wellScoped
#print axioms choraCandAtTrF_len_le
#print axioms choraCandAtTrF_eval_nat
#print axioms choraHierUpperTrF
#print axioms choraHierUpperTrF_wellScoped
#print axioms choraHierUpperTrF_len_le
#print axioms choraHierUpperTrF_eval_nat
#print axioms choraHierStepTrF
#print axioms choraHierStepTrF_wellScoped
#print axioms choraHierStepTrF_len_le_var0_x
#print axioms choraHierStepTrF_eval_nat
#print axioms choraJumpFormula
#print axioms choraJumpFormula_unaryClosed
#print axioms choraJumpFormula_len_le
#print axioms choraJumpFormula_name
#print axioms choraHier_step_strict_lt

/- ChoraGrowth.lean -/
#print axioms binNatClosedFormula
#print axioms binNatClosedFormula_name
#print axioms lt_choraHier_self
#print axioms lt_choraDiag_self
#print axioms choraHier_mono_level
#print axioms choraHier_strict_mono_level
#print axioms choraDiag_strict_mono_above
#print axioms choraDiag_iter_ge
#print axioms choraDiag_iter_step_lt
#print axioms choraDiag_iter_strict_mono
#print axioms choraDiag_lt_choraEngine
#print axioms choraEngine_googol_strict_chain

/- PartrecDef.lean -/
#print axioms ChoraGraphDefinable
#print axioms partrec_choraGraphDefinable

/- ChoraUncomputable.lean -/
#print axioms choraHier_dominates_computable
#print axioms choraDiag_dominates_computable
#print axioms choraEngine_dominates_computable
#print axioms choraHier_not_computable
#print axioms choraDiag_not_computable
#print axioms choraEngine_not_computable

/- Five NatLTModel regression probes. -/
example : ChoraHier NatLTModel 0 (10 ^ 10) <
    ChoraHier NatLTModel 1 (10 ^ 10) :=
  choraHier_step_strict_lt NatLTModel 0 (10 ^ 10) le_rfl

example : (choraJumpFormula (10 ^ 10)).len ≤ 10 ^ 10 :=
  choraJumpFormula_len_le le_rfl

example : (ChoraDiag NatLTModel)^[6] (10 ^ 100) <
    ChoraEngine NatLTModel (10 ^ 100) := by
  have h := choraDiag_iter_strict_mono NatLTModel
    (n := 10 ^ 100) (by norm_num) (k₁ := 6) (k₂ := 7) (by norm_num)
  simpa only [ChoraEngine] using h

example : ¬ Computable (ChoraHier NatLTModel 0) ∧
    ¬ Computable (ChoraDiag NatLTModel) :=
  ⟨choraHier_not_computable NatLTModel 0, choraDiag_not_computable NatLTModel⟩

example : ¬ Computable (ChoraEngine NatLTModel) :=
  choraEngine_not_computable NatLTModel
