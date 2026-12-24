/-
Copyright (c) 2026 Project Chora. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Project Chora
-/
module
public import Chora.MKSatTrGuard
/-! Length bounds for the truth-atom guard and clause formulas. -/
set_option linter.style.longLine false
set_option linter.unusedSimpArgs false
set_option linter.style.multiGoal false
set_option linter.longDeclaration false
@[expose] public section
universe u
theorem mkClauseTrZeroGuardF_len_le : mkClauseTrZeroGuardF.len ≤ 10 ^ 18 := by
  have h7 := stdNatF_len_le (var 7)
  have hz := zeroF_len_le (var 7)
  have h5 := baseF_len_le (var 5)
  have h6 := stdNatF_len_le (var 6)
  have h3 := stdNatF_len_le (var 3)
  have h2 := stdNatF_len_le (var 2)
  have h1 := stdNatF_len_le (var 1)
  have h0 := stdNatF_len_le (var 0)
  have hJ := isJointEnvOfDepthF_len_le (var 4) (var 3)
  have hN1 := natLeF_len_le (var 1) (var 3)
  have hN0 := natLeF_len_le (var 0) (var 3)
  have hT := mkAstNatBinF_len_le 5 (var 1) (var 0) (var 6)
  unfold mkClauseTrZeroGuardF
  simp only [andF_len, var_len] at *
  omega
theorem mkClauseTrSuccGuardF_len_le : mkClauseTrSuccGuardF.len ≤ 10 ^ 18 := by
  have h7 := stdNatF_len_le (var 7)
  have hs := succF_len_le (var 2) (var 7)
  have h5 := baseF_len_le (var 5)
  have h6 := stdNatF_len_le (var 6)
  have h3 := stdNatF_len_le (var 3)
  have h2 := stdNatF_len_le (var 2)
  have h1 := stdNatF_len_le (var 1)
  have h0 := stdNatF_len_le (var 0)
  have hJ := isJointEnvOfDepthF_len_le (var 4) (var 3)
  have hN1 := natLeF_len_le (var 1) (var 3)
  have hN0 := natLeF_len_le (var 0) (var 3)
  have hT := mkAstNatBinF_len_le 5 (var 1) (var 0) (var 6)
  unfold mkClauseTrSuccGuardF
  simp only [andF_len, var_len] at *
  omega
theorem mkClauseTrZeroBodyF_len_le : mkClauseTrZeroBodyF.len ≤ 10 ^ 20 := by
  have hG := mkClauseTrZeroGuardF_len_le
  have hS := mkFormSatF_len_le (var 7) (var 6) (var 5) (var 4)
  simp only [var_len] at hS
  unfold mkClauseTrZeroBodyF
  simp only [impF_len, notF_len]
  omega
theorem mkClauseTrSuccBodyF_len_le : mkClauseTrSuccBodyF.len ≤ 10 ^ 20 := by
  have hG := mkClauseTrSuccGuardF_len_le
  have hS := mkFormSatF_len_le (var 7) (var 6) (var 5) (var 4)
  have hR := mkTrSuccRhsF_len_le
  simp only [var_len] at hS
  unfold mkClauseTrSuccBodyF
  simp only [impF_len, iffF_len]
  omega
theorem mkClauseTrZeroRuleF_len_le : mkClauseTrZeroRuleF.len ≤ 10 ^ 21 := by
  have hB := mkClauseTrZeroBodyF_len_le
  unfold mkClauseTrZeroRuleF wrap2F
  simp only [forallF_len]
  omega
theorem mkClauseTrSuccRuleF_len_le : mkClauseTrSuccRuleF.len ≤ 10 ^ 21 := by
  have hB := mkClauseTrSuccBodyF_len_le
  unfold mkClauseTrSuccRuleF wrap2F
  simp only [forallF_len]
  omega
