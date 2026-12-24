/-
Copyright (c) 2026 Project Chora. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Project Chora
-/
module
public import Chora.OrigSatFormDefs
/-!
# The six original formula clauses

Each formula clause is the generic five-layer formula rule instantiated with
its own antecedent extension and right-hand side.  The false-formula clause
is unconditional; all other clauses are parameterized by `useTheta`.
-/
set_option linter.style.longLine false
set_option linter.unusedSimpArgs false
set_option linter.style.multiGoal false
set_option linter.style.numericProjections false
set_option linter.longDeclaration false
set_option linter.unusedVariables false
@[expose] public section

/-- Tarski clause for the false formula. -/
noncomputable def origSatFormBotRuleF.{u} (cIdx : ChoraIndex) : ChoraFormula :=
  origSatFormRuleF.{u} cIdx origSatFormBotExtraGF.{u} origSatFormBotRhsF

/-- Tarski clause for membership formulas. -/
noncomputable def origSatFormMemRuleF.{u} (useTheta : Bool) (cIdx : ChoraIndex) :
    ChoraFormula :=
  origSatFormRuleF.{u} cIdx (origSatFormMemExtraGF.{u} useTheta)
    (origSatFormMemRhsF cIdx)

/-- Tarski clause for relation-application formulas. -/
noncomputable def origSatFormRelRuleF.{u} (useTheta : Bool) (cIdx : ChoraIndex) :
    ChoraFormula :=
  origSatFormRuleF.{u} cIdx (origSatFormRelExtraGF.{u} useTheta)
    origSatFormRelRhsF

/-- Tarski clause for negations. -/
noncomputable def origSatFormNegRuleF.{u} (useTheta : Bool) (cIdx : ChoraIndex) :
    ChoraFormula :=
  origSatFormRuleF.{u} cIdx (origSatFormNegExtraGF.{u} useTheta)
    (origSatFormNegRhsF cIdx)

/-- Tarski clause for implications. -/
noncomputable def origSatFormImpRuleF.{u} (useTheta : Bool) (cIdx : ChoraIndex) :
    ChoraFormula :=
  origSatFormRuleF.{u} cIdx (origSatFormImpExtraGF.{u} useTheta)
    (origSatFormImpRhsF cIdx)

/-- Tarski clause for existential formulas. -/
noncomputable def origSatFormExRuleF.{u} (useTheta : Bool) (cIdx : ChoraIndex) :
    ChoraFormula :=
  origSatFormRuleF.{u} cIdx (origSatFormExExtraGF.{u} useTheta)
    (origSatFormExRhsF cIdx)

theorem origSatFormBotRuleF_wellScoped.{u} {cd : ℕ} {cIdx : ChoraIndex}
    (hcd : cIdx.toNat < cd) :
    WellScopedChora 0 cd (origSatFormBotRuleF.{u} cIdx) = true := by
  simp only [origSatFormBotRuleF, origSatFormRuleF, origSatFormMidF, origSatFormInnerF,
    origSatFormBodyF, origSatFormIffF, origSatFormBotRhsF]
  apply forallF_wellScoped; apply forallF_wellScoped
  apply forallF_wellScoped; apply forallF_wellScoped
  apply forallF_wellScoped; apply forallF_wellScoped
  apply impF_wellScoped
  · apply andF_wellScoped
    · exact wellScopedChora_mono_cd (Nat.zero_le cd)
        (origSatDomGuardOrigF_wellScoped (d := 6) (wellScoped_var (d := 6) (k := 5) (by omega))
          (wellScoped_var (d := 6) (k := 4) (by omega))
          (wellScoped_var (d := 6) (k := 3) (by omega)))
    · exact wellScopedChora_mono_cd (Nat.zero_le cd)
        (origSatFormBotExtraGF_wellScoped (d := 6)
          (wellScoped_var (d := 6) (k := 5) (by omega))
          (wellScoped_var (d := 6) (k := 4) (by omega))
          (wellScoped_var (d := 6) (k := 3) (by omega))
          (wellScoped_var (d := 6) (k := 2) (by omega))
          (wellScoped_var (d := 6) (k := 1) (by omega))
          (wellScoped_var (d := 6) (k := 0) (by omega)))
  · apply iffF_wellScoped
    · exact origFormSatAtF_wellScoped (d := 6) (cd := cd) (cIdx := cIdx) hcd
        (wellScoped_var (d := 6) (k := 5) (by omega))
        (wellScoped_var (d := 6) (k := 0) (by omega))
        (wellScoped_var (d := 6) (k := 3) (by omega))
    · exact notF_wellScoped (eqF_wellScoped
        (wellScoped_var (d := 6) (k := 4) (by omega))
        (wellScoped_var (d := 6) (k := 4) (by omega)))

theorem origSatFormBotRuleF_noTr.{u} (cIdx : ChoraIndex) :
    noTr (origSatFormBotRuleF.{u} cIdx) = true := by
  simp [origSatFormBotRuleF, origSatFormRuleF, origSatFormMidF, origSatFormInnerF,
    origSatFormBodyF, origSatFormIffF, origSatFormBotRhsF,
    forallF, impF, iffF, andF, existsF, notF, orF, noTr,
    origSatDomGuardOrigF_noTr, origFormSatAtF_noTr, origCodeBotF_noTr, stdNatF_noTr,
    origSatFormBotExtraGF_noTr]

theorem origSatFormMemRuleF_wellScoped.{u} {cd : ℕ} {cIdx : ChoraIndex}
    (useTheta : Bool) (hcd : cIdx.toNat < cd) :
    WellScopedChora 0 cd (origSatFormMemRuleF.{u} useTheta cIdx) = true := by
  simp only [origSatFormMemRuleF, origSatFormRuleF, origSatFormMidF, origSatFormInnerF,
    origSatFormBodyF, origSatFormIffF, origSatFormMemRhsF]
  apply forallF_wellScoped; apply forallF_wellScoped
  apply forallF_wellScoped; apply forallF_wellScoped
  apply forallF_wellScoped; apply forallF_wellScoped
  apply impF_wellScoped
  · apply andF_wellScoped
    · exact wellScopedChora_mono_cd (Nat.zero_le cd)
        (origSatDomGuardOrigF_wellScoped (d := 6) (wellScoped_var (d := 6) (k := 5) (by omega))
          (wellScoped_var (d := 6) (k := 4) (by omega))
          (wellScoped_var (d := 6) (k := 3) (by omega)))
    · exact origSatFormMemExtraGF_wellScoped (d := 6)
        (wellScoped_var (d := 6) (k := 5) (by omega))
        (wellScoped_var (d := 6) (k := 4) (by omega))
        (wellScoped_var (d := 6) (k := 3) (by omega))
        (wellScoped_var (d := 6) (k := 2) (by omega))
        (wellScoped_var (d := 6) (k := 1) (by omega))
        (wellScoped_var (d := 6) (k := 0) (by omega))
  · apply iffF_wellScoped
    · exact origFormSatAtF_wellScoped (d := 6) (cd := cd) (cIdx := cIdx) hcd
        (wellScoped_var (d := 6) (k := 5) (by omega))
        (wellScoped_var (d := 6) (k := 0) (by omega))
        (wellScoped_var (d := 6) (k := 3) (by omega))
    · exact origSatFormMemRhsF_wellScoped (d := 6) (cd := cd) (cIdx := cIdx) hcd
        (wellScoped_var (d := 6) (k := 5) (by omega))
        (wellScoped_var (d := 6) (k := 4) (by omega))
        (wellScoped_var (d := 6) (k := 3) (by omega))
        (wellScoped_var (d := 6) (k := 2) (by omega))
        (wellScoped_var (d := 6) (k := 1) (by omega))
        (wellScoped_var (d := 6) (k := 0) (by omega))

theorem origSatFormMemRuleF_noTr.{u} (useTheta : Bool) (cIdx : ChoraIndex) :
    noTr (origSatFormMemRuleF.{u} useTheta cIdx) = true := by
  simp [origSatFormMemRuleF, origSatFormRuleF, origSatFormMidF, origSatFormInnerF,
    origSatFormBodyF, origSatFormIffF, origSatFormMemRhsF,
    forallF, impF, iffF, andF, existsF, notF, orF, noTr,
    origSatDomGuardOrigF_noTr, origFormSatAtF_noTr, origTermSatAtF_noTr,
    origSyntaxChildF_noTr, origCodeMemF_noTr, baseF_noTr, stdNatF_noTr,
    origSatFormMemExtraGF_noTr]

theorem origSatFormRelRuleF_wellScoped.{u} {cd : ℕ} {cIdx : ChoraIndex}
    (useTheta : Bool) (hcd : cIdx.toNat < cd) :
    WellScopedChora 0 cd (origSatFormRelRuleF.{u} useTheta cIdx) = true := by
  simp only [origSatFormRelRuleF, origSatFormRuleF, origSatFormMidF, origSatFormInnerF,
    origSatFormBodyF, origSatFormIffF, origSatFormRelRhsF]
  apply forallF_wellScoped; apply forallF_wellScoped
  apply forallF_wellScoped; apply forallF_wellScoped
  apply forallF_wellScoped; apply forallF_wellScoped
  apply impF_wellScoped
  · apply andF_wellScoped
    · exact wellScopedChora_mono_cd (Nat.zero_le cd)
        (origSatDomGuardOrigF_wellScoped (d := 6) (wellScoped_var (d := 6) (k := 5) (by omega))
          (wellScoped_var (d := 6) (k := 4) (by omega))
          (wellScoped_var (d := 6) (k := 3) (by omega)))
    · exact origSatFormRelExtraGF_wellScoped (d := 6)
        (wellScoped_var (d := 6) (k := 5) (by omega))
        (wellScoped_var (d := 6) (k := 4) (by omega))
        (wellScoped_var (d := 6) (k := 3) (by omega))
        (wellScoped_var (d := 6) (k := 2) (by omega))
        (wellScoped_var (d := 6) (k := 1) (by omega))
        (wellScoped_var (d := 6) (k := 0) (by omega))
  · apply iffF_wellScoped
    · exact origFormSatAtF_wellScoped (d := 6) (cd := cd) (cIdx := cIdx) hcd
        (wellScoped_var (d := 6) (k := 5) (by omega))
        (wellScoped_var (d := 6) (k := 0) (by omega))
        (wellScoped_var (d := 6) (k := 3) (by omega))
    · exact notF_wellScoped (eqF_wellScoped
        (wellScoped_var (d := 6) (k := 4) (by omega))
        (wellScoped_var (d := 6) (k := 4) (by omega)))

theorem origSatFormRelRuleF_noTr.{u} (useTheta : Bool) (cIdx : ChoraIndex) :
    noTr (origSatFormRelRuleF.{u} useTheta cIdx) = true := by
  simp [origSatFormRelRuleF, origSatFormRuleF, origSatFormMidF, origSatFormInnerF,
    origSatFormBodyF, origSatFormIffF, origSatFormRelRhsF,
    forallF, impF, iffF, andF, existsF, notF, orF, noTr,
    origSatDomGuardOrigF_noTr, origFormSatAtF_noTr, origCodeRelShapeF_noTr, stdNatF_noTr,
    origSatFormRelExtraGF_noTr]

theorem origSatFormNegRuleF_wellScoped.{u} {cd : ℕ} {cIdx : ChoraIndex}
    (useTheta : Bool) (hcd : cIdx.toNat < cd) :
    WellScopedChora 0 cd (origSatFormNegRuleF.{u} useTheta cIdx) = true := by
  simp only [origSatFormNegRuleF, origSatFormRuleF, origSatFormMidF, origSatFormInnerF,
    origSatFormBodyF, origSatFormIffF, origSatFormNegRhsF]
  apply forallF_wellScoped; apply forallF_wellScoped
  apply forallF_wellScoped; apply forallF_wellScoped
  apply forallF_wellScoped; apply forallF_wellScoped
  apply impF_wellScoped
  · apply andF_wellScoped
    · exact wellScopedChora_mono_cd (Nat.zero_le cd)
        (origSatDomGuardOrigF_wellScoped (d := 6) (wellScoped_var (d := 6) (k := 5) (by omega))
          (wellScoped_var (d := 6) (k := 4) (by omega))
          (wellScoped_var (d := 6) (k := 3) (by omega)))
    · exact origSatFormNegExtraGF_wellScoped (d := 6)
        (wellScoped_var (d := 6) (k := 5) (by omega))
        (wellScoped_var (d := 6) (k := 4) (by omega))
        (wellScoped_var (d := 6) (k := 3) (by omega))
        (wellScoped_var (d := 6) (k := 2) (by omega))
        (wellScoped_var (d := 6) (k := 1) (by omega))
        (wellScoped_var (d := 6) (k := 0) (by omega))
  · apply iffF_wellScoped
    · exact origFormSatAtF_wellScoped (d := 6) (cd := cd) (cIdx := cIdx) hcd
        (wellScoped_var (d := 6) (k := 5) (by omega))
        (wellScoped_var (d := 6) (k := 0) (by omega))
        (wellScoped_var (d := 6) (k := 3) (by omega))
    · exact origSatFormNegRhsF_wellScoped (d := 6) (cd := cd) (cIdx := cIdx) hcd
        (wellScoped_var (d := 6) (k := 5) (by omega))
        (wellScoped_var (d := 6) (k := 4) (by omega))
        (wellScoped_var (d := 6) (k := 3) (by omega))
        (wellScoped_var (d := 6) (k := 2) (by omega))
        (wellScoped_var (d := 6) (k := 1) (by omega))
        (wellScoped_var (d := 6) (k := 0) (by omega))

theorem origSatFormNegRuleF_noTr.{u} (useTheta : Bool) (cIdx : ChoraIndex) :
    noTr (origSatFormNegRuleF.{u} useTheta cIdx) = true := by
  simp [origSatFormNegRuleF, origSatFormRuleF, origSatFormMidF, origSatFormInnerF,
    origSatFormBodyF, origSatFormIffF, origSatFormNegRhsF,
    forallF, impF, iffF, andF, existsF, notF, orF, noTr,
    origSatDomGuardOrigF_noTr, origFormSatAtF_noTr, origSyntaxChildF_noTr,
    origCodeNegF_noTr, stdNatF_noTr, origSatFormNegExtraGF_noTr]

theorem origSatFormImpRuleF_wellScoped.{u} {cd : ℕ} {cIdx : ChoraIndex}
    (useTheta : Bool) (hcd : cIdx.toNat < cd) :
    WellScopedChora 0 cd (origSatFormImpRuleF.{u} useTheta cIdx) = true := by
  simp only [origSatFormImpRuleF, origSatFormRuleF, origSatFormMidF, origSatFormInnerF,
    origSatFormBodyF, origSatFormIffF, origSatFormImpRhsF]
  apply forallF_wellScoped; apply forallF_wellScoped
  apply forallF_wellScoped; apply forallF_wellScoped
  apply forallF_wellScoped; apply forallF_wellScoped
  apply impF_wellScoped
  · apply andF_wellScoped
    · exact wellScopedChora_mono_cd (Nat.zero_le cd)
        (origSatDomGuardOrigF_wellScoped (d := 6) (wellScoped_var (d := 6) (k := 5) (by omega))
          (wellScoped_var (d := 6) (k := 4) (by omega))
          (wellScoped_var (d := 6) (k := 3) (by omega)))
    · exact origSatFormImpExtraGF_wellScoped (d := 6)
        (wellScoped_var (d := 6) (k := 5) (by omega))
        (wellScoped_var (d := 6) (k := 4) (by omega))
        (wellScoped_var (d := 6) (k := 3) (by omega))
        (wellScoped_var (d := 6) (k := 2) (by omega))
        (wellScoped_var (d := 6) (k := 1) (by omega))
        (wellScoped_var (d := 6) (k := 0) (by omega))
  · apply iffF_wellScoped
    · exact origFormSatAtF_wellScoped (d := 6) (cd := cd) (cIdx := cIdx) hcd
        (wellScoped_var (d := 6) (k := 5) (by omega))
        (wellScoped_var (d := 6) (k := 0) (by omega))
        (wellScoped_var (d := 6) (k := 3) (by omega))
    · exact origSatFormImpRhsF_wellScoped (d := 6) (cd := cd) (cIdx := cIdx) hcd
        (wellScoped_var (d := 6) (k := 5) (by omega))
        (wellScoped_var (d := 6) (k := 4) (by omega))
        (wellScoped_var (d := 6) (k := 3) (by omega))
        (wellScoped_var (d := 6) (k := 2) (by omega))
        (wellScoped_var (d := 6) (k := 1) (by omega))
        (wellScoped_var (d := 6) (k := 0) (by omega))

theorem origSatFormImpRuleF_noTr.{u} (useTheta : Bool) (cIdx : ChoraIndex) :
    noTr (origSatFormImpRuleF.{u} useTheta cIdx) = true := by
  simp [origSatFormImpRuleF, origSatFormRuleF, origSatFormMidF, origSatFormInnerF,
    origSatFormBodyF, origSatFormIffF, origSatFormImpRhsF,
    forallF, impF, iffF, andF, existsF, notF, orF, noTr,
    origSatDomGuardOrigF_noTr, origFormSatAtF_noTr, origSyntaxChildF_noTr,
    origCodeImpF_noTr, stdNatF_noTr, origSatFormImpExtraGF_noTr]

theorem origSatFormExRuleF_wellScoped.{u} {cd : ℕ} {cIdx : ChoraIndex}
    (useTheta : Bool) (hcd : cIdx.toNat < cd) :
    WellScopedChora 0 cd (origSatFormExRuleF.{u} useTheta cIdx) = true := by
  simp only [origSatFormExRuleF, origSatFormRuleF, origSatFormMidF, origSatFormInnerF,
    origSatFormBodyF, origSatFormIffF, origSatFormExRhsF]
  apply forallF_wellScoped; apply forallF_wellScoped
  apply forallF_wellScoped; apply forallF_wellScoped
  apply forallF_wellScoped; apply forallF_wellScoped
  apply impF_wellScoped
  · apply andF_wellScoped
    · exact wellScopedChora_mono_cd (Nat.zero_le cd)
        (origSatDomGuardOrigF_wellScoped (d := 6) (wellScoped_var (d := 6) (k := 5) (by omega))
          (wellScoped_var (d := 6) (k := 4) (by omega))
          (wellScoped_var (d := 6) (k := 3) (by omega)))
    · exact origSatFormExExtraGF_wellScoped (d := 6)
        (wellScoped_var (d := 6) (k := 5) (by omega))
        (wellScoped_var (d := 6) (k := 4) (by omega))
        (wellScoped_var (d := 6) (k := 3) (by omega))
        (wellScoped_var (d := 6) (k := 2) (by omega))
        (wellScoped_var (d := 6) (k := 1) (by omega))
        (wellScoped_var (d := 6) (k := 0) (by omega))
  · apply iffF_wellScoped
    · exact origFormSatAtF_wellScoped (d := 6) (cd := cd) (cIdx := cIdx) hcd
        (wellScoped_var (d := 6) (k := 5) (by omega))
        (wellScoped_var (d := 6) (k := 0) (by omega))
        (wellScoped_var (d := 6) (k := 3) (by omega))
    · exact origSatFormExRhsF_wellScoped (d := 6) (cd := cd) (cIdx := cIdx) hcd
        (wellScoped_var (d := 6) (k := 5) (by omega))
        (wellScoped_var (d := 6) (k := 4) (by omega))
        (wellScoped_var (d := 6) (k := 3) (by omega))
        (wellScoped_var (d := 6) (k := 2) (by omega))
        (wellScoped_var (d := 6) (k := 1) (by omega))
        (wellScoped_var (d := 6) (k := 0) (by omega))

theorem origSatFormExRuleF_noTr.{u} (useTheta : Bool) (cIdx : ChoraIndex) :
    noTr (origSatFormExRuleF.{u} useTheta cIdx) = true := by
  simp [origSatFormExRuleF, origSatFormRuleF, origSatFormMidF, origSatFormInnerF,
    origSatFormBodyF, origSatFormIffF, origSatFormExRhsF,
    forallF, impF, iffF, andF, existsF, notF, orF, noTr,
    origSatDomGuardOrigF_noTr, origFormSatAtF_noTr, origSyntaxChildF_noTr,
    origCodeExF_noTr, stdNatF_noTr, baseF_noTr, isBlock1F_noTr, isLayer12LikeF_noTr,
    envUpdateF_noTr, origTermSatAtF_noTr, origSatFormExExtraGF_noTr]

/-- The conjunction of the formula clauses available at the given `useTheta`. -/
noncomputable def origSatFormClosedFAt.{u} (useTheta : Bool) (cIdx : ChoraIndex) :
    ChoraFormula :=
  match useTheta with
  | false =>
      andF (origSatFormBotRuleF.{u} cIdx)
        (andF (origSatFormMemRuleF.{u} false cIdx)
          (andF (origSatFormRelRuleF.{u} false cIdx)
            (andF (origSatFormNegRuleF.{u} false cIdx)
              (andF (origSatFormImpRuleF.{u} false cIdx)
                (origSatFormExRuleF.{u} false cIdx)))))
  | true =>
      andF (origSatFormBotRuleF.{u} cIdx)
        (andF (origSatFormMemRuleF.{u} true cIdx)
          (andF (origSatFormRelRuleF.{u} true cIdx)
            (andF (origSatFormNegRuleF.{u} true cIdx)
              (andF (origSatFormImpRuleF.{u} true cIdx)
                (origSatFormExRuleF.{u} true cIdx)))))

theorem origSatFormClosedFAt_wellScoped.{u} {cd : ℕ} {cIdx : ChoraIndex}
    (hcd : cIdx.toNat < cd) :
    WellScopedChora 0 cd (origSatFormClosedFAt.{u} false cIdx) = true := by
  unfold origSatFormClosedFAt
  apply andF_wellScoped
  · exact origSatFormBotRuleF_wellScoped hcd
  apply andF_wellScoped
  · exact origSatFormMemRuleF_wellScoped false hcd
  apply andF_wellScoped
  · exact origSatFormRelRuleF_wellScoped false hcd
  apply andF_wellScoped
  · exact origSatFormNegRuleF_wellScoped false hcd
  apply andF_wellScoped
  · exact origSatFormImpRuleF_wellScoped false hcd
  · exact origSatFormExRuleF_wellScoped false hcd

theorem origSatFormClosedFAt_wellScoped_true.{u} {cd : ℕ} {cIdx : ChoraIndex}
    (hcd : cIdx.toNat < cd) :
    WellScopedChora 0 cd (origSatFormClosedFAt.{u} true cIdx) = true := by
  unfold origSatFormClosedFAt
  apply andF_wellScoped
  · exact origSatFormBotRuleF_wellScoped hcd
  apply andF_wellScoped
  · exact origSatFormMemRuleF_wellScoped true hcd
  apply andF_wellScoped
  · exact origSatFormRelRuleF_wellScoped true hcd
  apply andF_wellScoped
  · exact origSatFormNegRuleF_wellScoped true hcd
  apply andF_wellScoped
  · exact origSatFormImpRuleF_wellScoped true hcd
  · exact origSatFormExRuleF_wellScoped true hcd

theorem origSatFormClosedFAt_noTr.{u} (useTheta : Bool) (cIdx : ChoraIndex) :
    noTr (origSatFormClosedFAt.{u} useTheta cIdx) = true := by
  cases useTheta with
  | false =>
      unfold origSatFormClosedFAt
      simp [andF, noTr, origSatFormBotRuleF_noTr, origSatFormMemRuleF_noTr,
        origSatFormRelRuleF_noTr, origSatFormNegRuleF_noTr,
        origSatFormImpRuleF_noTr, origSatFormExRuleF_noTr]
  | true =>
      unfold origSatFormClosedFAt
      simp [andF, noTr, origSatFormBotRuleF_noTr, origSatFormMemRuleF_noTr,
        origSatFormRelRuleF_noTr, origSatFormNegRuleF_noTr,
        origSatFormImpRuleF_noTr, origSatFormExRuleF_noTr]
