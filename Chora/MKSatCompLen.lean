/-
Copyright (c) 2026 Project Chora. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Project Chora
-/
module
public import Chora.MKSatCompClauses
public import Chora.MKSatTrLen
/-! Length bounds for the composite MK Tarski clauses. -/
set_option linter.style.longLine false
set_option linter.unusedSimpArgs false
set_option linter.style.multiGoal false
set_option linter.longDeclaration false
@[expose] public section
universe u
theorem jointPushObjAtZeroF_len_le (EC' y : ChoraTerm) :
    (jointPushObjAtZeroF EC' y).len ≤
      1000000000000 * ((encodeChoraTerm EC').length + (encodeChoraTerm y).length) +
        10 ^ 15 := by
  have hb := baseF_len_le (var 0)
  have hz := zeroF_len_le (var 0)
  have ho := objLookupF_len_le (liftTerm 2 EC') (var 0) (var 1)
  have he := eqF_len (var 0) (liftTerm 1 y)
  have hl := liftTerm_len_le 2 EC'
  have hy := liftTerm_len_le 1 y
  have h0 := var_len 0
  have h1 := var_len 1
  unfold jointPushObjAtZeroF
  simp only [forallF_len, impF_len, iffF_len, existsF_len, andF_len] at *
  omega
theorem jointPushObjShiftF_len_le (EC EC' : ChoraTerm) :
    (jointPushObjShiftF EC EC').len ≤
      1000000000000 * ((encodeChoraTerm EC).length +
        (encodeChoraTerm EC').length) + 10 ^ 15 := by
  have ha := stdNatF_len_le (var 2)
  have hb := succF_len_le (var 2) (var 1)
  have hc := baseF_len_le (var 0)
  have ho1 := objLookupF_len_le (liftTerm 3 EC') (var 1) (var 0)
  have ho2 := objLookupF_len_le (liftTerm 3 EC) (var 2) (var 0)
  have h1 := liftTerm_len_le 3 EC'
  have h2 := liftTerm_len_le 3 EC
  have h0 := var_len 0
  have hV1 := var_len 1
  have hV2 := var_len 2
  unfold jointPushObjShiftF
  simp only [forallF_len, impF_len, iffF_len, andF_len] at *
  omega
theorem jointPushObjClsInvF_len_le (EC EC' : ChoraTerm) :
    (jointPushObjClsInvF EC EC').len ≤
      1000000000000 * ((encodeChoraTerm EC).length +
        (encodeChoraTerm EC').length) + 10 ^ 15 := by
  have ho1 := clsLookupF_len_le (liftTerm 2 EC') (var 1) (var 0)
  have ho2 := clsLookupF_len_le (liftTerm 2 EC) (var 1) (var 0)
  have h1 := liftTerm_len_le 2 EC'
  have h2 := liftTerm_len_le 2 EC
  have h0 := var_len 0
  have hV1 := var_len 1
  unfold jointPushObjClsInvF
  simp only [forallF_len, iffF_len] at *
  omega
theorem jointPushObjF_len_le (EC y EC' : ChoraTerm) :
    (jointPushObjF EC y EC').len ≤
      10000000000000 * ((encodeChoraTerm EC).length +
        (encodeChoraTerm y).length + (encodeChoraTerm EC').length) + 10 ^ 18 := by
  have hb := baseF_len_le y
  have h1 := jointPushObjAtZeroF_len_le EC' y
  have h2 := jointPushObjShiftF_len_le EC EC'
  have h3 := jointPushObjClsInvF_len_le EC EC'
  unfold jointPushObjF
  simp only [andF_len] at *
  omega
theorem jointPushClsObjInvF_len_le (EC EC' : ChoraTerm) :
    (jointPushClsObjInvF EC EC').len ≤
      1000000000000 * ((encodeChoraTerm EC).length +
        (encodeChoraTerm EC').length) + 10 ^ 15 := by
  have ho1 := objLookupF_len_le (liftTerm 2 EC') (var 1) (var 0)
  have ho2 := objLookupF_len_le (liftTerm 2 EC) (var 1) (var 0)
  have h1 := liftTerm_len_le 2 EC'
  have h2 := liftTerm_len_le 2 EC
  have h0 := var_len 0
  have hV1 := var_len 1
  unfold jointPushClsObjInvF
  simp only [forallF_len, iffF_len] at *
  omega
theorem jointPushClsAtZeroF_len_le (EC' C : ChoraTerm) :
    (jointPushClsAtZeroF EC' C).len ≤
      1000000000000 * ((encodeChoraTerm EC').length +
        (encodeChoraTerm C).length) + 10 ^ 15 := by
  have hz := zeroF_len_le (var 1)
  have hb := baseF_len_le (var 0)
  have ho := clsLookupF_len_le (liftTerm 2 EC') (var 1) (var 0)
  have hm := memF_len (var 0) (liftTerm 2 C)
  have h1 := liftTerm_len_le 2 EC'
  have h2 := liftTerm_len_le 2 C
  have h0 := var_len 0
  have hV1 := var_len 1
  unfold jointPushClsAtZeroF
  simp only [forallF_len, impF_len, iffF_len, andF_len] at *
  omega
theorem jointPushClsShiftF_len_le (EC EC' : ChoraTerm) :
    (jointPushClsShiftF EC EC').len ≤
      1000000000000 * ((encodeChoraTerm EC).length +
        (encodeChoraTerm EC').length) + 10 ^ 15 := by
  have ha := stdNatF_len_le (var 2)
  have hb := succF_len_le (var 2) (var 1)
  have hc := baseF_len_le (var 0)
  have ho1 := clsLookupF_len_le (liftTerm 3 EC') (var 1) (var 0)
  have ho2 := clsLookupF_len_le (liftTerm 3 EC) (var 2) (var 0)
  have h1 := liftTerm_len_le 3 EC'
  have h2 := liftTerm_len_le 3 EC
  have h0 := var_len 0
  have hV1 := var_len 1
  have hV2 := var_len 2
  unfold jointPushClsShiftF
  simp only [forallF_len, impF_len, iffF_len, andF_len] at *
  omega
theorem jointPushClsF_len_le (EC C EC' : ChoraTerm) :
    (jointPushClsF EC C EC').len ≤
      10000000000000 * ((encodeChoraTerm EC).length +
        (encodeChoraTerm C).length + (encodeChoraTerm EC').length) + 10 ^ 18 := by
  have h1 := jointPushClsObjInvF_len_le EC EC'
  have h2 := jointPushClsAtZeroF_len_le EC' C
  have h3 := jointPushClsShiftF_len_le EC EC'
  unfold jointPushClsF
  simp only [andF_len] at *
  omega
theorem mkClauseQRhsF_len_le (lvl φc a E : ChoraTerm) :
    (mkClauseQRhsF lvl φc a E).len ≤
      100000000000000 * ((encodeChoraTerm lvl).length +
        (encodeChoraTerm φc).length + (encodeChoraTerm a).length +
        (encodeChoraTerm E).length) + 10 ^ 20 := by
  have hba := baseF_len_le (var 0)
  have hbb := isBlock1F_len_le (var 1)
  have hbl := isLayer12LikeF_len_le (var 1)
  have hjp := jointPushObjF_len_le (liftTerm 2 E) (var 0) (var 1)
  have hsat := mkFormSatF_len_le (liftTerm 2 lvl) (liftTerm 2 φc)
    (liftTerm 2 a) (var 1)
  have hl := liftTerm_len_le 2 lvl
  have hf := liftTerm_len_le 2 φc
  have ha := liftTerm_len_le 2 a
  have hE := liftTerm_len_le 2 E
  have h0 := var_len 0
  have h1 := var_len 1
  unfold mkClauseQRhsF
  simp only [existsF_len, andF_len] at *
  omega
theorem mkClauseQCRhsF_len_le (lvl φc a E : ChoraTerm) :
    (mkClauseQCRhsF lvl φc a E).len ≤
      100000000000000 * ((encodeChoraTerm lvl).length +
        (encodeChoraTerm φc).length + (encodeChoraTerm a).length +
        (encodeChoraTerm E).length) + 10 ^ 20 := by
  have hb0 := isBlock1F_len_le (var 0)
  have hb1 := isBlock1F_len_le (var 1)
  have hl1 := isLayer12LikeF_len_le (var 1)
  have hjp := jointPushClsF_len_le (liftTerm 2 E) (var 0) (var 1)
  have hsat := mkFormSatF_len_le (liftTerm 2 lvl) (liftTerm 2 φc)
    (liftTerm 2 a) (var 1)
  have hl := liftTerm_len_le 2 lvl
  have hf := liftTerm_len_le 2 φc
  have ha := liftTerm_len_le 2 a
  have hE := liftTerm_len_le 2 E
  have h0 := var_len 0
  have h1 := var_len 1
  unfold mkClauseQCRhsF
  simp only [existsF_len, andF_len] at *
  omega
theorem mkClauseQGuardF_len_le : mkClauseQGuardF.len ≤ 10 ^ 22 := by
  have h7 := stdNatF_len_le (var 7)
  have h5 := baseF_len_le (var 5)
  have h6 := stdNatF_len_le (var 6)
  have h3 := stdNatF_len_le (var 3)
  have h2 := stdNatF_len_le (var 2)
  have h1 := stdNatF_len_le (var 1)
  have h0 := stdNatF_len_le (var 0)
  have hJ := isJointEnvOfDepthF_len_le (var 4) (var 3)
  have hW1 := wMkFormAtF_len_le true (var 6) (var 3) (var 2)
  have hW2 := wMkFormAtF_len_le true (var 1) (var 0) (var 2)
  have hs := succF_len_le (var 3) (var 0)
  have hc := mkAstNatUnaryF_len_le 8 (var 1) (var 6)
  unfold mkClauseQGuardF
  simp only [andF_len, var_len] at *
  omega
theorem mkClauseQCGuardF_len_le : mkClauseQCGuardF.len ≤ 10 ^ 22 := by
  have h7 := stdNatF_len_le (var 7)
  have h5 := baseF_len_le (var 5)
  have h6 := stdNatF_len_le (var 6)
  have h3 := stdNatF_len_le (var 3)
  have h2 := stdNatF_len_le (var 2)
  have h1 := stdNatF_len_le (var 1)
  have h0 := stdNatF_len_le (var 0)
  have hJ := isJointEnvOfDepthF_len_le (var 4) (var 3)
  have hW1 := wMkFormAtF_len_le true (var 6) (var 3) (var 2)
  have hW2 := wMkFormAtF_len_le true (var 1) (var 3) (var 0)
  have hs := succF_len_le (var 2) (var 0)
  have hc := mkAstNatUnaryF_len_le 9 (var 1) (var 6)
  unfold mkClauseQCGuardF
  simp only [andF_len, var_len] at *
  omega
theorem mkClauseQBodyF_len_le : mkClauseQBodyF.len ≤ 10 ^ 24 := by
  have hG := mkClauseQGuardF_len_le
  have hS := mkFormSatF_len_le (var 7) (var 6) (var 5) (var 4)
  have hR := mkClauseQRhsF_len_le (var 7) (var 1) (var 5) (var 4)
  simp only [var_len] at hS hR
  unfold mkClauseQBodyF
  simp only [impF_len, iffF_len]
  omega
theorem mkClauseQCBodyF_len_le : mkClauseQCBodyF.len ≤ 10 ^ 24 := by
  have hG := mkClauseQCGuardF_len_le
  have hS := mkFormSatF_len_le (var 7) (var 6) (var 5) (var 4)
  have hR := mkClauseQCRhsF_len_le (var 7) (var 1) (var 5) (var 4)
  simp only [var_len] at hS hR
  unfold mkClauseQCBodyF
  simp only [impF_len, iffF_len]
  omega
theorem mkClauseQRuleF_len_le : mkClauseQRuleF.len ≤ 10 ^ 24 + 1000 := by
  have hB := mkClauseQBodyF_len_le
  unfold mkClauseQRuleF wrap2F
  simp only [forallF_len]
  omega
theorem mkClauseQCRuleF_len_le : mkClauseQCRuleF.len ≤ 10 ^ 24 + 1000 := by
  have hB := mkClauseQCBodyF_len_le
  unfold mkClauseQCRuleF wrap2F
  simp only [forallF_len]
  omega
theorem sdMkSatClosedF_len_le : sdMkSatClosedF.len ≤ 10 ^ 25 := by
  have hE := mkClauseBinObjRuleF_len_le false
  have hM := mkClauseBinObjRuleF_len_le true
  have hMC := mkClauseMCObjRuleF_len_le
  have hTZ := mkClauseTrZeroRuleF_len_le
  have hTS := mkClauseTrSuccRuleF_len_le
  have hN := mkClauseNRuleF_len_le
  have hC := mkClauseCRuleF_len_le
  have hQ := mkClauseQRuleF_len_le
  have hQC := mkClauseQCRuleF_len_le
  unfold sdMkSatClosedF
  simp only [andF_len] at *
  omega
