/-
Copyright (c) 2026 Project Chora. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Project Chora
-/
module
public import Chora.OrigSatTermCodeLenF
public import Chora.OrigHenkinAtFLen
/-!
# Coarse length bounds for the term clause extensions and rules

Constant `10 ^ k` bounds for the term clause extensions, right-hand sides and
rule formulas, using only linear natural-number `omega`.
-/
set_option linter.style.longLine false
set_option linter.unusedSimpArgs false
set_option linter.style.multiGoal false
set_option linter.style.numericProjections false
set_option linter.longDeclaration false
set_option linter.unusedVariables false
@[expose] public section

universe u
/-! ## Clause extensions and right-hand sides -/

theorem origSatTermVarExtraF_len_le (a b c d e f : ChoraTerm)
    (ha : (encodeChoraTerm a).length ≤ 50) (hb : (encodeChoraTerm b).length ≤ 50)
    (hc : (encodeChoraTerm c).length ≤ 50) (hd : (encodeChoraTerm d).length ≤ 50)
    (he : (encodeChoraTerm e).length ≤ 50) (hf : (encodeChoraTerm f).length ≤ 50) :
    (origSatTermVarExtraF.{u} a b c d e f).len ≤ 10 ^ 53 := by
  unfold origSatTermVarExtraF
  simp only [andF_len]
  have hb' := baseF_len_le d
  have hs := stdNatF_len_le e
  have hsf := stdNatF_len_le f
  have hi := origSyntaxSymIdxF_len_le_num origSymVarR e f
    (origSymVarR_CK.1) (origSymVarR_CK.2) (by omega) (by omega)
  omega

theorem origSatTermConstExtraF_len_le (a b c d e f : ChoraTerm)
    (ha : (encodeChoraTerm a).length ≤ 50) (hb : (encodeChoraTerm b).length ≤ 50)
    (hc : (encodeChoraTerm c).length ≤ 50) (hd : (encodeChoraTerm d).length ≤ 50)
    (he : (encodeChoraTerm e).length ≤ 50) (hf : (encodeChoraTerm f).length ≤ 50) :
    (origSatTermConstExtraF.{u} a b c d e f).len ≤ 10 ^ 53 := by
  unfold origSatTermConstExtraF
  simp only [andF_len]
  have hb' := baseF_len_le d
  have hs := stdNatF_len_le e
  have hsf := stdNatF_len_le f
  have hi := origSyntaxSymIdxF_len_le_num origSymConstR e f
    (origSymConstR_CK.1) (origSymConstR_CK.2) (by omega) (by omega)
  omega

theorem origSatTermFuncExtraF_len_le (useTheta : Bool) (a b c d e f : ChoraTerm)
    (ha : (encodeChoraTerm a).length ≤ 50) (hb : (encodeChoraTerm b).length ≤ 50)
    (hc : (encodeChoraTerm c).length ≤ 50) (hd : (encodeChoraTerm d).length ≤ 50)
    (he : (encodeChoraTerm e).length ≤ 50) (hf : (encodeChoraTerm f).length ≤ 50) :
    (origSatTermFuncExtraF.{u} useTheta a b c d e f).len ≤ 10 ^ 62 := by
  unfold origSatTermFuncExtraF
  simp only [andF_len]
  have hb' := baseF_len_le d
  have hse := stdNatF_len_le e
  have hsf := stdNatF_len_le f
  have hS := origCodeFuncShapeF_len_le useTheta e f (by omega) (by omega)
  omega

theorem origSatTermUnivExtraF_len_le (useTheta : Bool) (a b c d e f : ChoraTerm)
    (ha : (encodeChoraTerm a).length ≤ 50) (hb : (encodeChoraTerm b).length ≤ 50)
    (hc : (encodeChoraTerm c).length ≤ 50) (hd : (encodeChoraTerm d).length ≤ 50)
    (he : (encodeChoraTerm e).length ≤ 50) (hf : (encodeChoraTerm f).length ≤ 50) :
    (origSatTermUnivExtraF.{u} useTheta a b c d e f).len ≤ 10 ^ 61 := by
  unfold origSatTermUnivExtraF
  simp only [andF_len]
  have hb' := baseF_len_le d
  have hse := stdNatF_len_le e
  have hsf := stdNatF_len_le f
  have hU := origCodeUnivF_len_le e f (by omega) (by omega)
  have hCh := origSyntaxChildF_len_le 0 useTheta e (by omega) (by omega)
  omega

theorem origSatTermThetaExtraF_len_le (a b c d e f : ChoraTerm)
    (ha : (encodeChoraTerm a).length ≤ 50) (hb : (encodeChoraTerm b).length ≤ 50)
    (hc : (encodeChoraTerm c).length ≤ 50) (hd : (encodeChoraTerm d).length ≤ 50)
    (he : (encodeChoraTerm e).length ≤ 50) (hf : (encodeChoraTerm f).length ≤ 50) :
    (origSatTermThetaExtraF.{u} a b c d e f).len ≤ 10 ^ 61 := by
  unfold origSatTermThetaExtraF
  simp only [andF_len]
  have hb' := baseF_len_le d
  have hse := stdNatF_len_le e
  have hsf := stdNatF_len_le f
  have hU := origCodeThetaF_len_le e f (by omega) (by omega)
  have hCh := origSyntaxChildF_len_le 0 true e (by omega) (by omega)
  omega

theorem origSatTermVarRhsF_len_le (a b c d e f : ChoraTerm)
    (ha : (encodeChoraTerm a).length ≤ 50) (hb : (encodeChoraTerm b).length ≤ 50)
    (hc : (encodeChoraTerm c).length ≤ 50) (hd : (encodeChoraTerm d).length ≤ 50)
    (he : (encodeChoraTerm e).length ≤ 50) (hf : (encodeChoraTerm f).length ≤ 50) :
    (origSatTermVarRhsF a b c d e f).len ≤ 10 ^ 10 := by
  unfold origSatTermVarRhsF
  have h := envLookupF_len_le c e d
  omega

theorem origSatTermConstRhsF_len_le (a b c d e f : ChoraTerm)
    (ha : (encodeChoraTerm a).length ≤ 50) (hb : (encodeChoraTerm b).length ≤ 50)
    (hc : (encodeChoraTerm c).length ≤ 50) (hd : (encodeChoraTerm d).length ≤ 50)
    (he : (encodeChoraTerm e).length ≤ 50) (hf : (encodeChoraTerm f).length ≤ 50) :
    (origSatTermConstRhsF a b c d e f).len ≤ 10 ^ 3 := by
  unfold origSatTermConstRhsF
  have h := zeroF_len_le d
  omega

theorem origSatTermFuncRhsF_len_le (a b c d e f : ChoraTerm)
    (ha : (encodeChoraTerm a).length ≤ 50) (hb : (encodeChoraTerm b).length ≤ 50)
    (hc : (encodeChoraTerm c).length ≤ 50) (hd : (encodeChoraTerm d).length ≤ 50)
    (he : (encodeChoraTerm e).length ≤ 50) (hf : (encodeChoraTerm f).length ≤ 50) :
    (origSatTermFuncRhsF a b c d e f).len ≤ 10 ^ 3 := by
  unfold origSatTermFuncRhsF
  have h := zeroF_len_le d
  omega

theorem origSatTermUnivRhsF_len_le (cIdx : ChoraIndex) (hcIdx : cIdx.toNat ≤ 1)
    (a b c d e f : ChoraTerm)
    (ha : (encodeChoraTerm a).length ≤ 50) (hb : (encodeChoraTerm b).length ≤ 50)
    (hc : (encodeChoraTerm c).length ≤ 50) (hd : (encodeChoraTerm d).length ≤ 50)
    (he : (encodeChoraTerm e).length ≤ 50) (hf : (encodeChoraTerm f).length ≤ 50) :
    (origSatTermUnivRhsF cIdx a b c d e f).len ≤ 10 ^ 16 := by
  unfold origSatTermUnivRhsF
  simp only [existsF_len, andF_len, memF_len]
  have hsat := origTermSatAtF_len_le cIdx (liftTerm 1 a) (liftTerm 1 e) (var 0) (liftTerm 1 c)
  have huniv := univAtF_len_le (liftTerm 1 b) (var 0) (liftTerm 1 d)
  have hbase := baseF_len_le (var 0)
  have la := liftTerm_len_le 1 a
  have lb := liftTerm_len_le 1 b
  have lc := liftTerm_len_le 1 c
  have ld := liftTerm_len_le 1 d
  have le' := liftTerm_len_le 1 e
  have l0 := var_len 0
  omega

theorem origSatTermThetaRhsF_len_le (cIdx : ChoraIndex) (hcIdx : cIdx.toNat ≤ 1)
    (a b c d e f : ChoraTerm)
    (ha : (encodeChoraTerm a).length ≤ 50) (hb : (encodeChoraTerm b).length ≤ 50)
    (hc : (encodeChoraTerm c).length ≤ 50) (hd : (encodeChoraTerm d).length ≤ 50)
    (he : (encodeChoraTerm e).length ≤ 50) (hf : (encodeChoraTerm f).length ≤ 50)
    (hHenkin : (origHenkinAtF.{1} (liftTerm 1 a) (liftTerm 1 b) (var 0)
      (liftTerm 1 d)).len ≤ 10 ^ 78) :
    (origSatTermThetaRhsF cIdx a b c d e f).len ≤ 10 ^ 79 := by
  unfold origSatTermThetaRhsF
  simp only [existsF_len, andF_len, memF_len]
  have hsat := origTermSatAtF_len_le cIdx (liftTerm 1 a) (liftTerm 1 e) (var 0) (liftTerm 1 c)
  have hbase := baseF_len_le (var 0)
  have la := liftTerm_len_le 1 a
  have lb := liftTerm_len_le 1 b
  have lc := liftTerm_len_le 1 c
  have ld := liftTerm_len_le 1 d
  have le' := liftTerm_len_le 1 e
  have l0 := var_len 0
  omega

/-! ## Term rule formulas -/

private theorem termRule_gen {cIdx : ChoraIndex} (hcIdx : cIdx.toNat ≤ 1)
    {extra rhs : ChoraTerm → ChoraTerm → ChoraTerm → ChoraTerm → ChoraTerm →
      ChoraTerm → ChoraFormula}
    (hExtra : ∀ a b c d e f : ChoraTerm,
      (encodeChoraTerm a).length ≤ 50 → (encodeChoraTerm b).length ≤ 50 →
      (encodeChoraTerm c).length ≤ 50 → (encodeChoraTerm d).length ≤ 50 →
      (encodeChoraTerm e).length ≤ 50 → (encodeChoraTerm f).length ≤ 50 →
      (extra a b c d e f).len ≤ 10 ^ 62)
    (hRhs : ∀ a b c d e f : ChoraTerm,
      (encodeChoraTerm a).length ≤ 50 → (encodeChoraTerm b).length ≤ 50 →
      (encodeChoraTerm c).length ≤ 50 → (encodeChoraTerm d).length ≤ 50 →
      (encodeChoraTerm e).length ≤ 50 → (encodeChoraTerm f).length ≤ 50 →
      (rhs a b c d e f).len ≤ 10 ^ 80) :
    (origSatTermRuleF.{u} cIdx extra rhs).len ≤ 10 ^ 81 := by
  simp only [origSatTermRuleF, origSatTermMidF, origSatTermInnerF, origSatTermBodyF,
    origSatTermIffF, forallF_len, impF_len, andF_len, iffF_len]
  have lv0 := var_len 0
  have lv1 := var_len 1
  have l1 := liftTerm_len_le 2 (var 1)
  have l2 := liftTerm_len_le 2 (var 0)
  have l3 := liftTerm_len_le 2 (liftTerm 2 (var 1))
  have l4 := liftTerm_len_le 2 (liftTerm 2 (var 0))
  have hG := origSatDomGuardOrigF_len_le
    (liftTerm 2 (liftTerm 2 (var 1))) (liftTerm 2 (liftTerm 2 (var 0)))
    (liftTerm 2 (var 1))
  have hE := hExtra (liftTerm 2 (liftTerm 2 (var 1))) (liftTerm 2 (liftTerm 2 (var 0)))
    (liftTerm 2 (var 1)) (liftTerm 2 (var 0)) (var 1) (var 0)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  have hS := origTermSatAtF_len_le cIdx (liftTerm 2 (liftTerm 2 (var 1))) (var 0)
    (liftTerm 2 (var 0)) (liftTerm 2 (var 1))
  have hR := hRhs (liftTerm 2 (liftTerm 2 (var 1))) (liftTerm 2 (liftTerm 2 (var 0)))
    (liftTerm 2 (var 1)) (liftTerm 2 (var 0)) (var 1) (var 0)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  omega

theorem origSatTermVarRuleF_len_le (cIdx : ChoraIndex) (hcIdx : cIdx.toNat ≤ 1) :
    (origSatTermVarRuleF.{u} cIdx).len ≤ 10 ^ 81 := by
  unfold origSatTermVarRuleF
  exact termRule_gen hcIdx
    (fun a b c d e f ha hb hc hd he hf => by
      have := origSatTermVarExtraF_len_le a b c d e f ha hb hc hd he hf; omega)
    (fun a b c d e f ha hb hc hd he hf => by
      have := origSatTermVarRhsF_len_le a b c d e f ha hb hc hd he hf; omega)

theorem origSatTermConstRuleF_len_le (cIdx : ChoraIndex) (hcIdx : cIdx.toNat ≤ 1) :
    (origSatTermConstRuleF.{u} cIdx).len ≤ 10 ^ 81 := by
  unfold origSatTermConstRuleF
  exact termRule_gen hcIdx
    (fun a b c d e f ha hb hc hd he hf => by
      have := origSatTermConstExtraF_len_le a b c d e f ha hb hc hd he hf; omega)
    (fun a b c d e f ha hb hc hd he hf => by
      have := origSatTermConstRhsF_len_le a b c d e f ha hb hc hd he hf; omega)

theorem origSatTermFuncRuleF_len_le (useTheta : Bool) (cIdx : ChoraIndex)
    (hcIdx : cIdx.toNat ≤ 1) :
    (origSatTermFuncRuleF.{u} useTheta cIdx).len ≤ 10 ^ 81 := by
  unfold origSatTermFuncRuleF
  exact termRule_gen hcIdx
    (fun a b c d e f ha hb hc hd he hf =>
      origSatTermFuncExtraF_len_le useTheta a b c d e f ha hb hc hd he hf)
    (fun a b c d e f ha hb hc hd he hf => by
      have := origSatTermFuncRhsF_len_le a b c d e f ha hb hc hd he hf; omega)

theorem origSatTermUnivRuleF_len_le (useTheta : Bool) (cIdx : ChoraIndex)
    (hcIdx : cIdx.toNat ≤ 1) :
    (origSatTermUnivRuleF.{u} useTheta cIdx).len ≤ 10 ^ 81 := by
  unfold origSatTermUnivRuleF
  exact termRule_gen hcIdx
    (fun a b c d e f ha hb hc hd he hf => by
      have := origSatTermUnivExtraF_len_le useTheta a b c d e f ha hb hc hd he hf; omega)
    (fun a b c d e f ha hb hc hd he hf => by
      have := origSatTermUnivRhsF_len_le cIdx hcIdx a b c d e f ha hb hc hd he hf
      omega)

theorem origSatTermThetaRuleF_len_le (cIdx : ChoraIndex) (hcIdx : cIdx.toNat ≤ 1) :
    (origSatTermThetaRuleF.{u} cIdx).len ≤ 10 ^ 81 := by
  unfold origSatTermThetaRuleF
  have lv0 := var_len 0
  have lv1 := var_len 1
  have l1 := liftTerm_len_le 2 (var 1)
  have l2 := liftTerm_len_le 2 (var 0)
  have l3 := liftTerm_len_le 2 (liftTerm 2 (var 1))
  have l4 := liftTerm_len_le 2 (liftTerm 2 (var 0))
  exact termRule_gen hcIdx
    (fun a b c d e f ha hb hc hd he hf => by
      have := origSatTermThetaExtraF_len_le a b c d e f ha hb hc hd he hf; omega)
    (fun a b c d e f ha hb hc hd he hf => by
      have hh := origHenkinAtF_len_le (liftTerm 1 a) (liftTerm 1 b) (var 0) (liftTerm 1 d)
      have la := liftTerm_len_le 1 a
      have lb := liftTerm_len_le 1 b
      have ld := liftTerm_len_le 1 d
      have := origSatTermThetaRhsF_len_le cIdx hcIdx a b c d e f ha hb hc hd he hf (by omega)
      omega)
