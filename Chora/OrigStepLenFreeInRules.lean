/-
Copyright (c) 2026 Project Chora. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Project Chora
-/
module
public import Chora.OrigStepLenFreeIn
/-!
# Numeric length bounds for the free-in rules and closure

The free-in rule groups and the closed formula are bounded numerically using
the constructor-body bounds of `OrigStepLenFreeIn`.
-/
set_option linter.style.longLine false
set_option linter.unusedSimpArgs false
set_option linter.style.multiGoal false
set_option linter.style.numericProjections false
set_option linter.longDeclaration false
@[expose] public section

/-! ## Free-in rules, rule groups and the closure -/

private theorem origFreeInVarRuleF_num.{u} :
    (origFreeInVarRuleF.{u} (var 0)).len ≤ 10 ^ 56 := by
  have h := origFreeInVarRuleF_len_le (var 0)
  have h0 := var_len 0
  have h1 := var_len 1
  have hl := liftTerm_len_le 2 (var 0)
  have hl1 := liftTerm_len_le 1 (var 0)
  have hl2 := liftTerm_len_le 2 (liftTerm 1 (var 0))
  have hB := origFreeInVarBodyF_num (liftTerm 2 (var 0)) (var 1) (var 0)
    (liftTerm 2 (liftTerm 1 (var 0))) (by omega) (by omega) (by omega)
  have hM : (origSyntaxMemF (liftTerm 2 (var 0)) (var 1) (var 0)
      (liftTerm 2 (liftTerm 1 (var 0)))).len ≤ 10 ^ 8 :=
    origSyntaxMemF_len_le_num _ _ _ _ (by omega) (by omega) (by omega) (by omega)
  refine le_trans h ?_
  omega

private theorem origFreeInUnivRuleF_num.{u} :
    (origFreeInUnivRuleF.{u} (var 0)).len ≤ 10 ^ 56 := by
  have h := origFreeInUnivRuleF_len_le (var 0)
  have h0 := var_len 0
  have h1 := var_len 1
  have hl := liftTerm_len_le 2 (var 0)
  have hl1 := liftTerm_len_le 1 (var 0)
  have hl2 := liftTerm_len_le 2 (liftTerm 1 (var 0))
  have hB := origFreeInUnaryBodyF_num origSymUnivR 0 0 (liftTerm 2 (var 0)) (var 1)
    (var 0) (liftTerm 2 (liftTerm 1 (var 0))) origSymUnivR_C_le origSymUnivR_K_le
    (by norm_num) (by norm_num) (by omega) (by omega) (by omega) (by omega)
  have hM : (origSyntaxMemF (liftTerm 2 (var 0)) (var 1) (var 0)
      (liftTerm 2 (liftTerm 1 (var 0)))).len ≤ 10 ^ 8 :=
    origSyntaxMemF_len_le_num _ _ _ _ (by omega) (by omega) (by omega) (by omega)
  refine le_trans h ?_
  omega

private theorem origFreeInThetaRuleF_num.{u} :
    (origFreeInThetaRuleF.{u} (var 0)).len ≤ 10 ^ 56 := by
  have h := origFreeInThetaRuleF_len_le (var 0)
  have h0 := var_len 0
  have h1 := var_len 1
  have hl := liftTerm_len_le 2 (var 0)
  have hl1 := liftTerm_len_le 1 (var 0)
  have hl2 := liftTerm_len_le 2 (liftTerm 1 (var 0))
  have hB := origFreeInUnaryBodyF_num origSymThetaR 0 0 (liftTerm 2 (var 0)) (var 1)
    (var 0) (liftTerm 2 (liftTerm 1 (var 0))) origSymThetaR_C_le origSymThetaR_K_le
    (by norm_num) (by norm_num) (by omega) (by omega) (by omega) (by omega)
  have hM : (origSyntaxMemF (liftTerm 2 (var 0)) (var 1) (var 0)
      (liftTerm 2 (liftTerm 1 (var 0)))).len ≤ 10 ^ 8 :=
    origSyntaxMemF_len_le_num _ _ _ _ (by omega) (by omega) (by omega) (by omega)
  refine le_trans h ?_
  omega

private theorem origFreeInFuncRuleF_num.{u} :
    (origFreeInFuncRuleF.{u} (var 0)).len ≤ 10 ^ 64 := by
  have h := origFreeInFuncRuleF_len_le (var 0)
  have h0 := var_len 0
  have h1 := var_len 1
  have hl := liftTerm_len_le 2 (var 0)
  have hl1 := liftTerm_len_le 1 (var 0)
  have hl2 := liftTerm_len_le 2 (liftTerm 1 (var 0))
  have hB := origFreeInIdx3BodyF_num origSymFuncR 0 1 (liftTerm 2 (var 0)) (var 1)
    (var 0) (liftTerm 2 (liftTerm 1 (var 0))) origSymFuncR_C_le origSymFuncR_K_le
    (by norm_num) (by norm_num) (by omega) (by omega) (by omega) (by omega)
  have hM : (origSyntaxMemF (liftTerm 2 (var 0)) (var 1) (var 0)
      (liftTerm 2 (liftTerm 1 (var 0)))).len ≤ 10 ^ 8 :=
    origSyntaxMemF_len_le_num _ _ _ _ (by omega) (by omega) (by omega) (by omega)
  refine le_trans h ?_
  omega

private theorem origFreeInConsRuleF_num.{u} :
    (origFreeInConsRuleF.{u} (var 0)).len ≤ 10 ^ 65 := by
  have h := origFreeInConsRuleF_len_le (var 0)
  have h0 := var_len 0
  have h1 := var_len 1
  have hl := liftTerm_len_le 2 (var 0)
  have hl1 := liftTerm_len_le 1 (var 0)
  have hl2 := liftTerm_len_le 2 (liftTerm 1 (var 0))
  have hB := origFreeInConsBodyF_num (liftTerm 2 (var 0)) (var 1) (var 0)
    (liftTerm 2 (liftTerm 1 (var 0))) (by omega) (by omega) (by omega) (by omega)
  have hM : (origSyntaxMemF (liftTerm 2 (var 0)) (var 1) (var 0)
      (liftTerm 2 (liftTerm 1 (var 0)))).len ≤ 10 ^ 8 :=
    origSyntaxMemF_len_le_num _ _ _ _ (by omega) (by omega) (by omega) (by omega)
  refine le_trans h ?_
  omega

private theorem origFreeInMemRuleF_num.{u} :
    (origFreeInMemRuleF.{u} (var 0)).len ≤ 10 ^ 65 := by
  have h := origFreeInMemRuleF_len_le (var 0)
  have h0 := var_len 0
  have h1 := var_len 1
  have hl := liftTerm_len_le 2 (var 0)
  have hl1 := liftTerm_len_le 1 (var 0)
  have hl2 := liftTerm_len_le 2 (liftTerm 1 (var 0))
  have hB := origFreeInInfixBodyF_num origSymMemR 2 0 0 (liftTerm 2 (var 0)) (var 1)
    (var 0) (liftTerm 2 (liftTerm 1 (var 0))) origSymMemR_C_le origSymMemR_K_le
    (by norm_num) (by norm_num) (by norm_num) (by omega) (by omega) (by omega) (by omega)
  have hM : (origSyntaxMemF (liftTerm 2 (var 0)) (var 1) (var 0)
      (liftTerm 2 (liftTerm 1 (var 0)))).len ≤ 10 ^ 8 :=
    origSyntaxMemF_len_le_num _ _ _ _ (by omega) (by omega) (by omega) (by omega)
  refine le_trans h ?_
  omega

private theorem origFreeInRelRuleF_num.{u} :
    (origFreeInRelRuleF.{u} (var 0)).len ≤ 10 ^ 64 := by
  have h := origFreeInRelRuleF_len_le (var 0)
  have h0 := var_len 0
  have h1 := var_len 1
  have hl := liftTerm_len_le 2 (var 0)
  have hl1 := liftTerm_len_le 1 (var 0)
  have hl2 := liftTerm_len_le 2 (liftTerm 1 (var 0))
  have hB := origFreeInIdx3BodyF_num origSymRelR 2 1 (liftTerm 2 (var 0)) (var 1)
    (var 0) (liftTerm 2 (liftTerm 1 (var 0))) origSymRelR_C_le origSymRelR_K_le
    (by norm_num) (by norm_num) (by omega) (by omega) (by omega) (by omega)
  have hM : (origSyntaxMemF (liftTerm 2 (var 0)) (var 1) (var 0)
      (liftTerm 2 (liftTerm 1 (var 0)))).len ≤ 10 ^ 8 :=
    origSyntaxMemF_len_le_num _ _ _ _ (by omega) (by omega) (by omega) (by omega)
  refine le_trans h ?_
  omega

private theorem origFreeInNegRuleF_num.{u} :
    (origFreeInNegRuleF.{u} (var 0)).len ≤ 10 ^ 56 := by
  have h := origFreeInNegRuleF_len_le (var 0)
  have h0 := var_len 0
  have h1 := var_len 1
  have hl := liftTerm_len_le 2 (var 0)
  have hl1 := liftTerm_len_le 1 (var 0)
  have hl2 := liftTerm_len_le 2 (liftTerm 1 (var 0))
  have hB := origFreeInUnaryBodyF_num origSymNegR 2 2 (liftTerm 2 (var 0)) (var 1)
    (var 0) (liftTerm 2 (liftTerm 1 (var 0))) origSymNegR_C_le origSymNegR_K_le
    (by norm_num) (by norm_num) (by omega) (by omega) (by omega) (by omega)
  have hM : (origSyntaxMemF (liftTerm 2 (var 0)) (var 1) (var 0)
      (liftTerm 2 (liftTerm 1 (var 0)))).len ≤ 10 ^ 8 :=
    origSyntaxMemF_len_le_num _ _ _ _ (by omega) (by omega) (by omega) (by omega)
  refine le_trans h ?_
  omega

private theorem origFreeInImpRuleF_num.{u} :
    (origFreeInImpRuleF.{u} (var 0)).len ≤ 10 ^ 65 := by
  have h := origFreeInImpRuleF_len_le (var 0)
  have h0 := var_len 0
  have h1 := var_len 1
  have hl := liftTerm_len_le 2 (var 0)
  have hl1 := liftTerm_len_le 1 (var 0)
  have hl2 := liftTerm_len_le 2 (liftTerm 1 (var 0))
  have hB := origFreeInBinBodyF_num origSymImpR 2 2 2 (liftTerm 2 (var 0)) (var 1)
    (var 0) (liftTerm 2 (liftTerm 1 (var 0))) origSymImpR_C_le origSymImpR_K_le
    (by norm_num) (by norm_num) (by norm_num) (by omega) (by omega) (by omega) (by omega)
  have hM : (origSyntaxMemF (liftTerm 2 (var 0)) (var 1) (var 0)
      (liftTerm 2 (liftTerm 1 (var 0)))).len ≤ 10 ^ 8 :=
    origSyntaxMemF_len_le_num _ _ _ _ (by omega) (by omega) (by omega) (by omega)
  refine le_trans h ?_
  omega

private theorem origFreeInExRuleF_num.{u} :
    (origFreeInExRuleF.{u} (var 0)).len ≤ 10 ^ 58 := by
  have h := origFreeInExRuleF_len_le (var 0)
  have h0 := var_len 0
  have h1 := var_len 1
  have hl := liftTerm_len_le 2 (var 0)
  have hl1 := liftTerm_len_le 1 (var 0)
  have hl2 := liftTerm_len_le 2 (liftTerm 1 (var 0))
  have hB := origFreeInExBodyF_num (liftTerm 2 (var 0)) (var 1) (var 0)
    (liftTerm 2 (liftTerm 1 (var 0))) (by omega) (by omega) (by omega) (by omega)
  have hM : (origSyntaxMemF (liftTerm 2 (var 0)) (var 1) (var 0)
      (liftTerm 2 (liftTerm 1 (var 0)))).len ≤ 10 ^ 8 :=
    origSyntaxMemF_len_le_num _ _ _ _ (by omega) (by omega) (by omega) (by omega)
  refine le_trans h ?_
  omega

private theorem origFreeInTermRulesF_num.{u} :
    (origFreeInTermRulesF.{u} (var 0)).len ≤ 10 ^ 66 := by
  have h := origFreeInTermRulesF_len_le (var 0)
  have h1 := origFreeInVarRuleF_num
  have h2 := origFreeInUnivRuleF_num
  have h3 := origFreeInThetaRuleF_num
  have h4 := origFreeInFuncRuleF_num
  refine le_trans h ?_
  omega

private theorem origFreeInListRulesF_num.{u} :
    (origFreeInListRulesF.{u} (var 0)).len ≤ 10 ^ 66 := by
  have h := origFreeInListRulesF_len_le (var 0)
  have h1 := origFreeInConsRuleF_num
  refine le_trans h ?_
  omega

private theorem origFreeInFormRulesF_num.{u} :
    (origFreeInFormRulesF.{u} (var 0)).len ≤ 10 ^ 66 := by
  have h := origFreeInFormRulesF_len_le (var 0)
  have h1 := origFreeInMemRuleF_num
  have h2 := origFreeInRelRuleF_num
  have h3 := origFreeInNegRuleF_num
  have h4 := origFreeInImpRuleF_num
  have h5 := origFreeInExRuleF_num
  refine le_trans h ?_
  omega

theorem origFreeInClosedF_len_le_num.{u} :
    (origFreeInClosedF.{u} (var 0)).len ≤ 10 ^ 67 := by
  have h := origFreeInClosedF_len_le (var 0)
  have h1 := origFreeInTermRulesF_num
  have h2 := origFreeInListRulesF_num
  have h3 := origFreeInFormRulesF_num
  refine le_trans h ?_
  omega
