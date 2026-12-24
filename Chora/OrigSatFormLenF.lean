/-
Copyright (c) 2026 Project Chora. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Project Chora
-/
module
public import Chora.OrigSatFormCodeLenF
/-!
# Coarse length bounds for the formula clause extensions and rules

Constant `10 ^ k` bounds for the formula clause extensions, right-hand sides
and rule formulas, using only linear natural-number `omega`.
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

theorem origSatFormBotExtraF_len_le (a b c d e f : ChoraTerm)
    (ha : (encodeChoraTerm a).length ≤ 46) (hb : (encodeChoraTerm b).length ≤ 46)
    (hc : (encodeChoraTerm c).length ≤ 46) (hd : (encodeChoraTerm d).length ≤ 46)
    (he : (encodeChoraTerm e).length ≤ 46) (hf : (encodeChoraTerm f).length ≤ 46) :
    (origSatFormBotExtraF.{u} a b c d e f).len ≤ 10 ^ 62 := by
  unfold origSatFormBotExtraF
  have := origCodeBotF_len_le f (by omega)
  omega

theorem origSatFormMemExtraF_len_le (useTheta : Bool) (a b c d e f : ChoraTerm)
    (ha : (encodeChoraTerm a).length ≤ 46) (hb : (encodeChoraTerm b).length ≤ 46)
    (hc : (encodeChoraTerm c).length ≤ 46) (hd : (encodeChoraTerm d).length ≤ 46)
    (he : (encodeChoraTerm e).length ≤ 46) (hf : (encodeChoraTerm f).length ≤ 46) :
    (origSatFormMemExtraF.{u} useTheta a b c d e f).len ≤ 10 ^ 62 := by
  unfold origSatFormMemExtraF
  simp only [andF_len]
  have h1 := origSyntaxChildF_len_le 0 useTheta d (by omega) (by omega)
  have h2 := origSyntaxChildF_len_le 0 useTheta e (by omega) (by omega)
  have h3 := origCodeMemF_len_le d e f (by omega) (by omega) (by omega)
  omega

theorem origSatFormRelExtraF_len_le (useTheta : Bool) (a b c d e f : ChoraTerm)
    (ha : (encodeChoraTerm a).length ≤ 46) (hb : (encodeChoraTerm b).length ≤ 46)
    (hc : (encodeChoraTerm c).length ≤ 46) (hd : (encodeChoraTerm d).length ≤ 46)
    (he : (encodeChoraTerm e).length ≤ 46) (hf : (encodeChoraTerm f).length ≤ 46) :
    (origSatFormRelExtraF.{u} useTheta a b c d e f).len ≤ 10 ^ 62 := by
  unfold origSatFormRelExtraF
  have := origCodeRelShapeF_len_le useTheta d f (by omega) (by omega)
  omega

theorem origSatFormNegExtraF_len_le (useTheta : Bool) (a b c d e f : ChoraTerm)
    (ha : (encodeChoraTerm a).length ≤ 46) (hb : (encodeChoraTerm b).length ≤ 46)
    (hc : (encodeChoraTerm c).length ≤ 46) (hd : (encodeChoraTerm d).length ≤ 46)
    (he : (encodeChoraTerm e).length ≤ 46) (hf : (encodeChoraTerm f).length ≤ 46) :
    (origSatFormNegExtraF.{u} useTheta a b c d e f).len ≤ 10 ^ 62 := by
  unfold origSatFormNegExtraF
  simp only [andF_len]
  have h1 := origSyntaxChildF_len_le 2 useTheta d (by omega) (by omega)
  have h2 := origCodeNegF_len_le d f (by omega) (by omega)
  omega

theorem origSatFormImpExtraF_len_le (useTheta : Bool) (a b c d e f : ChoraTerm)
    (ha : (encodeChoraTerm a).length ≤ 46) (hb : (encodeChoraTerm b).length ≤ 46)
    (hc : (encodeChoraTerm c).length ≤ 46) (hd : (encodeChoraTerm d).length ≤ 46)
    (he : (encodeChoraTerm e).length ≤ 46) (hf : (encodeChoraTerm f).length ≤ 46) :
    (origSatFormImpExtraF.{u} useTheta a b c d e f).len ≤ 10 ^ 62 := by
  unfold origSatFormImpExtraF
  simp only [andF_len]
  have h1 := origSyntaxChildF_len_le 2 useTheta d (by omega) (by omega)
  have h2 := origSyntaxChildF_len_le 2 useTheta e (by omega) (by omega)
  have h3 := origCodeImpF_len_le d e f (by omega) (by omega) (by omega)
  omega

theorem origSatFormExExtraF_len_le (useTheta : Bool) (a b c d e f : ChoraTerm)
    (ha : (encodeChoraTerm a).length ≤ 46) (hb : (encodeChoraTerm b).length ≤ 46)
    (hc : (encodeChoraTerm c).length ≤ 46) (hd : (encodeChoraTerm d).length ≤ 46)
    (he : (encodeChoraTerm e).length ≤ 46) (hf : (encodeChoraTerm f).length ≤ 46) :
    (origSatFormExExtraF.{u} useTheta a b c d e f).len ≤ 10 ^ 62 := by
  unfold origSatFormExExtraF
  simp only [andF_len]
  have hd' := stdNatF_len_le d
  have h1 := origSyntaxChildF_len_le 2 useTheta e (by omega) (by omega)
  have h3 := origCodeExF_len_le d e f (by omega) (by omega) (by omega)
  omega

theorem origSatFormBotExtraGF_len_le (a b c d e f : ChoraTerm)
    (ha : (encodeChoraTerm a).length ≤ 46) (hb : (encodeChoraTerm b).length ≤ 46)
    (hc : (encodeChoraTerm c).length ≤ 46) (hd : (encodeChoraTerm d).length ≤ 46)
    (he : (encodeChoraTerm e).length ≤ 46) (hf : (encodeChoraTerm f).length ≤ 46) :
    (origSatFormBotExtraGF.{u} a b c d e f).len ≤ 10 ^ 63 := by
  unfold origSatFormBotExtraGF
  simp only [andF_len]
  have h := origSatFormBotExtraF_len_le a b c d e f ha hb hc hd he hf
  have hs := stdNatF_len_le f
  omega

theorem origSatFormMemExtraGF_len_le (useTheta : Bool) (a b c d e f : ChoraTerm)
    (ha : (encodeChoraTerm a).length ≤ 46) (hb : (encodeChoraTerm b).length ≤ 46)
    (hc : (encodeChoraTerm c).length ≤ 46) (hd : (encodeChoraTerm d).length ≤ 46)
    (he : (encodeChoraTerm e).length ≤ 46) (hf : (encodeChoraTerm f).length ≤ 46) :
    (origSatFormMemExtraGF.{u} useTheta a b c d e f).len ≤ 10 ^ 63 := by
  unfold origSatFormMemExtraGF
  simp only [andF_len]
  have h := origSatFormMemExtraF_len_le useTheta a b c d e f ha hb hc hd he hf
  have hs := stdNatF_len_le d
  have ht := stdNatF_len_le e
  have hu := stdNatF_len_le f
  omega

theorem origSatFormRelExtraGF_len_le (useTheta : Bool) (a b c d e f : ChoraTerm)
    (ha : (encodeChoraTerm a).length ≤ 46) (hb : (encodeChoraTerm b).length ≤ 46)
    (hc : (encodeChoraTerm c).length ≤ 46) (hd : (encodeChoraTerm d).length ≤ 46)
    (he : (encodeChoraTerm e).length ≤ 46) (hf : (encodeChoraTerm f).length ≤ 46) :
    (origSatFormRelExtraGF.{u} useTheta a b c d e f).len ≤ 10 ^ 63 := by
  unfold origSatFormRelExtraGF
  simp only [andF_len]
  have h := origSatFormRelExtraF_len_le useTheta a b c d e f ha hb hc hd he hf
  have hs := stdNatF_len_le d
  have hu := stdNatF_len_le f
  omega

theorem origSatFormNegExtraGF_len_le (useTheta : Bool) (a b c d e f : ChoraTerm)
    (ha : (encodeChoraTerm a).length ≤ 46) (hb : (encodeChoraTerm b).length ≤ 46)
    (hc : (encodeChoraTerm c).length ≤ 46) (hd : (encodeChoraTerm d).length ≤ 46)
    (he : (encodeChoraTerm e).length ≤ 46) (hf : (encodeChoraTerm f).length ≤ 46) :
    (origSatFormNegExtraGF.{u} useTheta a b c d e f).len ≤ 10 ^ 63 := by
  unfold origSatFormNegExtraGF
  simp only [andF_len]
  have h := origSatFormNegExtraF_len_le useTheta a b c d e f ha hb hc hd he hf
  have hs := stdNatF_len_le d
  have hu := stdNatF_len_le f
  omega

theorem origSatFormImpExtraGF_len_le (useTheta : Bool) (a b c d e f : ChoraTerm)
    (ha : (encodeChoraTerm a).length ≤ 46) (hb : (encodeChoraTerm b).length ≤ 46)
    (hc : (encodeChoraTerm c).length ≤ 46) (hd : (encodeChoraTerm d).length ≤ 46)
    (he : (encodeChoraTerm e).length ≤ 46) (hf : (encodeChoraTerm f).length ≤ 46) :
    (origSatFormImpExtraGF.{u} useTheta a b c d e f).len ≤ 10 ^ 63 := by
  unfold origSatFormImpExtraGF
  simp only [andF_len]
  have h := origSatFormImpExtraF_len_le useTheta a b c d e f ha hb hc hd he hf
  have hs := stdNatF_len_le d
  have ht := stdNatF_len_le e
  have hu := stdNatF_len_le f
  omega

theorem origSatFormExExtraGF_len_le (useTheta : Bool) (a b c d e f : ChoraTerm)
    (ha : (encodeChoraTerm a).length ≤ 46) (hb : (encodeChoraTerm b).length ≤ 46)
    (hc : (encodeChoraTerm c).length ≤ 46) (hd : (encodeChoraTerm d).length ≤ 46)
    (he : (encodeChoraTerm e).length ≤ 46) (hf : (encodeChoraTerm f).length ≤ 46) :
    (origSatFormExExtraGF.{u} useTheta a b c d e f).len ≤ 10 ^ 63 := by
  unfold origSatFormExExtraGF
  simp only [andF_len]
  have h := origSatFormExExtraF_len_le useTheta a b c d e f ha hb hc hd he hf
  have hs := stdNatF_len_le e
  have ht := stdNatF_len_le f
  omega

theorem origSatFormBotRhsF_len_le (a b c d e f : ChoraTerm)
    (ha : (encodeChoraTerm a).length ≤ 46) (hb : (encodeChoraTerm b).length ≤ 46)
    (hc : (encodeChoraTerm c).length ≤ 46) (hd : (encodeChoraTerm d).length ≤ 46)
    (he : (encodeChoraTerm e).length ≤ 46) (hf : (encodeChoraTerm f).length ≤ 46) :
    (origSatFormBotRhsF a b c d e f).len ≤ 10 ^ 80 := by
  unfold origSatFormBotRhsF
  have h := eqF_len b b
  simp only [notF_len]
  omega

theorem origSatFormRelRhsF_len_le (a b c d e f : ChoraTerm)
    (ha : (encodeChoraTerm a).length ≤ 46) (hb : (encodeChoraTerm b).length ≤ 46)
    (hc : (encodeChoraTerm c).length ≤ 46) (hd : (encodeChoraTerm d).length ≤ 46)
    (he : (encodeChoraTerm e).length ≤ 46) (hf : (encodeChoraTerm f).length ≤ 46) :
    (origSatFormRelRhsF a b c d e f).len ≤ 10 ^ 80 := by
  unfold origSatFormRelRhsF
  have h := eqF_len b b
  simp only [notF_len]
  omega

theorem origSatFormMemRhsF_len_le (cIdx : ChoraIndex) (hcIdx : cIdx.toNat ≤ 1)
    (a b c d e f : ChoraTerm)
    (ha : (encodeChoraTerm a).length ≤ 46) (hb : (encodeChoraTerm b).length ≤ 46)
    (hc : (encodeChoraTerm c).length ≤ 46) (hd : (encodeChoraTerm d).length ≤ 46)
    (he : (encodeChoraTerm e).length ≤ 46) (hf : (encodeChoraTerm f).length ≤ 46) :
    (origSatFormMemRhsF cIdx a b c d e f).len ≤ 10 ^ 80 := by
  unfold origSatFormMemRhsF
  simp only [existsF_len, andF_len, memF_len]
  have s1 := origTermSatAtF_len_le cIdx (liftTerm 2 a) (liftTerm 2 d) (var 1) (liftTerm 2 c)
  have s2 := origTermSatAtF_len_le cIdx (liftTerm 2 a) (liftTerm 2 e) (var 0) (liftTerm 2 c)
  have b1 := baseF_len_le (var 1)
  have b0 := baseF_len_le (var 0)
  have la := liftTerm_len_le 2 a
  have lc := liftTerm_len_le 2 c
  have ld := liftTerm_len_le 2 d
  have le' := liftTerm_len_le 2 e
  have l0 := var_len 0
  have l1 := var_len 1
  omega

theorem origSatFormNegRhsF_len_le (cIdx : ChoraIndex) (hcIdx : cIdx.toNat ≤ 1)
    (a b c d e f : ChoraTerm)
    (ha : (encodeChoraTerm a).length ≤ 46) (hb : (encodeChoraTerm b).length ≤ 46)
    (hc : (encodeChoraTerm c).length ≤ 46) (hd : (encodeChoraTerm d).length ≤ 46)
    (he : (encodeChoraTerm e).length ≤ 46) (hf : (encodeChoraTerm f).length ≤ 46) :
    (origSatFormNegRhsF cIdx a b c d e f).len ≤ 10 ^ 80 := by
  unfold origSatFormNegRhsF
  simp only [notF_len]
  have h := origFormSatAtF_len_le cIdx a d c
  omega

theorem origSatFormImpRhsF_len_le (cIdx : ChoraIndex) (hcIdx : cIdx.toNat ≤ 1)
    (a b c d e f : ChoraTerm)
    (ha : (encodeChoraTerm a).length ≤ 46) (hb : (encodeChoraTerm b).length ≤ 46)
    (hc : (encodeChoraTerm c).length ≤ 46) (hd : (encodeChoraTerm d).length ≤ 46)
    (he : (encodeChoraTerm e).length ≤ 46) (hf : (encodeChoraTerm f).length ≤ 46) :
    (origSatFormImpRhsF cIdx a b c d e f).len ≤ 10 ^ 80 := by
  unfold origSatFormImpRhsF
  simp only [impF_len]
  have h1 := origFormSatAtF_len_le cIdx a d c
  have h2 := origFormSatAtF_len_le cIdx a e c
  omega

theorem origSatFormExRhsF_len_le (cIdx : ChoraIndex) (hcIdx : cIdx.toNat ≤ 1)
    (a b c d e f : ChoraTerm)
    (ha : (encodeChoraTerm a).length ≤ 46) (hb : (encodeChoraTerm b).length ≤ 46)
    (hc : (encodeChoraTerm c).length ≤ 46) (hd : (encodeChoraTerm d).length ≤ 46)
    (he : (encodeChoraTerm e).length ≤ 46) (hf : (encodeChoraTerm f).length ≤ 46) :
    (origSatFormExRhsF cIdx a b c d e f).len ≤ 10 ^ 80 := by
  unfold origSatFormExRhsF
  simp only [existsF_len, andF_len, memF_len]
  have h1 := baseF_len_le (var 1)
  have h2 := isBlock1F_len_le (var 0)
  have h3 := isLayer12LikeF_len_le (var 0)
  have h4 := envUpdateF_len_le (liftTerm 2 c) (liftTerm 2 d) (var 1) (var 0)
  have h5 := origFormSatAtF_len_le cIdx (liftTerm 2 a) (liftTerm 2 e) (var 0)
  have la := liftTerm_len_le 2 a
  have lc := liftTerm_len_le 2 c
  have ld := liftTerm_len_le 2 d
  have le' := liftTerm_len_le 2 e
  have lb := liftTerm_len_le 2 b
  have l0 := var_len 0
  have l1 := var_len 1
  omega

/-! ## Formula rule formulas -/

private theorem formRule_gen {cIdx : ChoraIndex} (hcIdx : cIdx.toNat ≤ 1)
    {extra rhs : ChoraTerm → ChoraTerm → ChoraTerm → ChoraTerm → ChoraTerm →
      ChoraTerm → ChoraFormula}
    (hExtra : ∀ a b c d e f : ChoraTerm,
      (encodeChoraTerm a).length ≤ 46 → (encodeChoraTerm b).length ≤ 46 →
      (encodeChoraTerm c).length ≤ 46 → (encodeChoraTerm d).length ≤ 46 →
      (encodeChoraTerm e).length ≤ 46 → (encodeChoraTerm f).length ≤ 46 →
      (extra a b c d e f).len ≤ 10 ^ 63)
    (hRhs : ∀ a b c d e f : ChoraTerm,
      (encodeChoraTerm a).length ≤ 46 → (encodeChoraTerm b).length ≤ 46 →
      (encodeChoraTerm c).length ≤ 46 → (encodeChoraTerm d).length ≤ 46 →
      (encodeChoraTerm e).length ≤ 46 → (encodeChoraTerm f).length ≤ 46 →
      (rhs a b c d e f).len ≤ 10 ^ 80) :
    (origSatFormRuleF.{u} cIdx extra rhs).len ≤ 10 ^ 81 := by
  simp only [origSatFormRuleF, origSatFormMidF, origSatFormInnerF, origSatFormBodyF,
    origSatFormIffF, forallF_len, impF_len, andF_len, iffF_len]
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
  have hS := origFormSatAtF_len_le cIdx (liftTerm 2 (liftTerm 2 (var 1))) (var 0)
    (liftTerm 2 (var 1))
  have hR := hRhs (liftTerm 2 (liftTerm 2 (var 1))) (liftTerm 2 (liftTerm 2 (var 0)))
    (liftTerm 2 (var 1)) (liftTerm 2 (var 0)) (var 1) (var 0)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  omega

theorem origSatFormBotRuleF_len_le (cIdx : ChoraIndex) (hcIdx : cIdx.toNat ≤ 1) :
    (origSatFormBotRuleF.{u} cIdx).len ≤ 10 ^ 81 := by
  unfold origSatFormBotRuleF
  exact formRule_gen hcIdx
    (fun a b c d e f ha hb hc hd he hf =>
      origSatFormBotExtraGF_len_le a b c d e f ha hb hc hd he hf)
    (fun a b c d e f ha hb hc hd he hf =>
      origSatFormBotRhsF_len_le a b c d e f ha hb hc hd he hf)

theorem origSatFormMemRuleF_len_le (useTheta : Bool) (cIdx : ChoraIndex)
    (hcIdx : cIdx.toNat ≤ 1) :
    (origSatFormMemRuleF.{u} useTheta cIdx).len ≤ 10 ^ 81 := by
  unfold origSatFormMemRuleF
  exact formRule_gen hcIdx
    (fun a b c d e f ha hb hc hd he hf =>
      origSatFormMemExtraGF_len_le useTheta a b c d e f ha hb hc hd he hf)
    (fun a b c d e f ha hb hc hd he hf =>
      origSatFormMemRhsF_len_le cIdx hcIdx a b c d e f ha hb hc hd he hf)

theorem origSatFormRelRuleF_len_le (useTheta : Bool) (cIdx : ChoraIndex)
    (hcIdx : cIdx.toNat ≤ 1) :
    (origSatFormRelRuleF.{u} useTheta cIdx).len ≤ 10 ^ 81 := by
  unfold origSatFormRelRuleF
  exact formRule_gen hcIdx
    (fun a b c d e f ha hb hc hd he hf =>
      origSatFormRelExtraGF_len_le useTheta a b c d e f ha hb hc hd he hf)
    (fun a b c d e f ha hb hc hd he hf =>
      origSatFormRelRhsF_len_le a b c d e f ha hb hc hd he hf)

theorem origSatFormNegRuleF_len_le (useTheta : Bool) (cIdx : ChoraIndex)
    (hcIdx : cIdx.toNat ≤ 1) :
    (origSatFormNegRuleF.{u} useTheta cIdx).len ≤ 10 ^ 81 := by
  unfold origSatFormNegRuleF
  exact formRule_gen hcIdx
    (fun a b c d e f ha hb hc hd he hf =>
      origSatFormNegExtraGF_len_le useTheta a b c d e f ha hb hc hd he hf)
    (fun a b c d e f ha hb hc hd he hf =>
      origSatFormNegRhsF_len_le cIdx hcIdx a b c d e f ha hb hc hd he hf)

theorem origSatFormImpRuleF_len_le (useTheta : Bool) (cIdx : ChoraIndex)
    (hcIdx : cIdx.toNat ≤ 1) :
    (origSatFormImpRuleF.{u} useTheta cIdx).len ≤ 10 ^ 81 := by
  unfold origSatFormImpRuleF
  exact formRule_gen hcIdx
    (fun a b c d e f ha hb hc hd he hf =>
      origSatFormImpExtraGF_len_le useTheta a b c d e f ha hb hc hd he hf)
    (fun a b c d e f ha hb hc hd he hf =>
      origSatFormImpRhsF_len_le cIdx hcIdx a b c d e f ha hb hc hd he hf)

theorem origSatFormExRuleF_len_le (useTheta : Bool) (cIdx : ChoraIndex)
    (hcIdx : cIdx.toNat ≤ 1) :
    (origSatFormExRuleF.{u} useTheta cIdx).len ≤ 10 ^ 81 := by
  unfold origSatFormExRuleF
  exact formRule_gen hcIdx
    (fun a b c d e f ha hb hc hd he hf =>
      origSatFormExExtraGF_len_le useTheta a b c d e f ha hb hc hd he hf)
    (fun a b c d e f ha hb hc hd he hf =>
      origSatFormExRhsF_len_le cIdx hcIdx a b c d e f ha hb hc hd he hf)
