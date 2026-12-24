/-
Copyright (c) 2026 Project Chora. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Project Chora
-/
module
public import Chora.OrigSatTermDefs
/-!
# The five original term clauses

Each clause is the generic five-layer rule instantiated with its own
antecedent extension and right-hand side.  The theta clause is only used at
`cd = 2` and `useTheta = true`; the aggregate for `useTheta = false` omits it.
-/
set_option linter.style.longLine false
set_option linter.unusedSimpArgs false
set_option linter.style.multiGoal false
set_option linter.style.numericProjections false
set_option linter.longDeclaration false
set_option linter.unusedVariables false
@[expose] public section

/-- Tarski clause for the variable term. -/
noncomputable def origSatTermVarRuleF.{u} (cIdx : ChoraIndex) : ChoraFormula :=
  origSatTermRuleF.{u} cIdx origSatTermVarExtraF.{u} origSatTermVarRhsF

/-- Tarski clause for the constant term. -/
noncomputable def origSatTermConstRuleF.{u} (cIdx : ChoraIndex) : ChoraFormula :=
  origSatTermRuleF.{u} cIdx origSatTermConstExtraF.{u} origSatTermConstRhsF

/-- Tarski clause for function-symbol terms. -/
noncomputable def origSatTermFuncRuleF.{u} (useTheta : Bool) (cIdx : ChoraIndex) :
    ChoraFormula :=
  origSatTermRuleF.{u} cIdx (origSatTermFuncExtraF.{u} useTheta) origSatTermFuncRhsF

/-- Tarski clause for universe-shift terms. -/
noncomputable def origSatTermUnivRuleF.{u} (useTheta : Bool) (cIdx : ChoraIndex) :
    ChoraFormula :=
  origSatTermRuleF.{u} cIdx (origSatTermUnivExtraF.{u} useTheta) (origSatTermUnivRhsF cIdx)

/-- Tarski clause for theta-shift terms (only for `useTheta = true`). -/
noncomputable def origSatTermThetaRuleF.{u} (cIdx : ChoraIndex) : ChoraFormula :=
  origSatTermRuleF.{u} cIdx origSatTermThetaExtraF.{u} (origSatTermThetaRhsF cIdx)

theorem origSatTermVarRuleF_wellScoped.{u} {cd : ℕ} {cIdx : ChoraIndex}
    (hcd : cIdx.toNat < cd) :
    WellScopedChora 0 cd (origSatTermVarRuleF.{u} cIdx) = true := by
  simp only [origSatTermVarRuleF, origSatTermRuleF, origSatTermMidF, origSatTermInnerF,
    origSatTermBodyF, origSatTermIffF, origSatTermVarExtraF, origSatTermVarRhsF]
  apply forallF_wellScoped; apply forallF_wellScoped
  apply forallF_wellScoped; apply forallF_wellScoped
  apply forallF_wellScoped; apply forallF_wellScoped
  apply impF_wellScoped
  · apply andF_wellScoped
    · exact wellScopedChora_mono_cd (Nat.zero_le cd)
        (origSatDomGuardOrigF_wellScoped (d := 6) (wellScoped_var (d := 6) (k := 5) (by omega))
          (wellScoped_var (d := 6) (k := 4) (by omega))
          (wellScoped_var (d := 6) (k := 3) (by omega)))
    · exact origSatTermVarExtraF_wellScoped (d := 6) (wellScoped_var (d := 6) (k := 5) (by omega))
        (wellScoped_var (d := 6) (k := 4) (by omega))
        (wellScoped_var (d := 6) (k := 3) (by omega))
        (wellScoped_var (d := 6) (k := 2) (by omega))
        (wellScoped_var (d := 6) (k := 1) (by omega))
        (wellScoped_var (d := 6) (k := 0) (by omega))
  · apply iffF_wellScoped
    · exact origTermSatAtF_wellScoped (d := 6) (cd := cd) (cIdx := cIdx) hcd
        (wellScoped_var (d := 6) (k := 5) (by omega))
        (wellScoped_var (d := 6) (k := 0) (by omega))
        (wellScoped_var (d := 6) (k := 2) (by omega))
        (wellScoped_var (d := 6) (k := 3) (by omega))
    · exact origSatTermVarRhsF_wellScoped (d := 6) (cd := cd)
        (wellScoped_var (d := 6) (k := 5) (by omega))
        (wellScoped_var (d := 6) (k := 4) (by omega))
        (wellScoped_var (d := 6) (k := 3) (by omega))
        (wellScoped_var (d := 6) (k := 2) (by omega))
        (wellScoped_var (d := 6) (k := 1) (by omega))
        (wellScoped_var (d := 6) (k := 0) (by omega))

theorem origSatTermVarRuleF_noTr.{u} (cIdx : ChoraIndex) :
    noTr (origSatTermVarRuleF.{u} cIdx) = true := by
  unfold origSatTermVarRuleF origSatTermRuleF origSatTermMidF origSatTermInnerF
    origSatTermBodyF origSatTermIffF origSatTermVarExtraF origSatTermVarRhsF
  simp [forallF, impF, iffF, andF, existsF, notF, orF, noTr, origSatDomGuardOrigF_noTr, origTermSatAtF_noTr, envLookupF_noTr,
    baseF_noTr, stdNatF_noTr, origSyntaxSymIdxF_noTr]

theorem origSatTermConstRuleF_wellScoped.{u} {cd : ℕ} {cIdx : ChoraIndex}
    (hcd : cIdx.toNat < cd) :
    WellScopedChora 0 cd (origSatTermConstRuleF.{u} cIdx) = true := by
  simp only [origSatTermConstRuleF, origSatTermRuleF, origSatTermMidF, origSatTermInnerF,
    origSatTermBodyF, origSatTermIffF, origSatTermConstExtraF, origSatTermConstRhsF]
  apply forallF_wellScoped; apply forallF_wellScoped
  apply forallF_wellScoped; apply forallF_wellScoped
  apply forallF_wellScoped; apply forallF_wellScoped
  apply impF_wellScoped
  · apply andF_wellScoped
    · exact wellScopedChora_mono_cd (Nat.zero_le cd)
        (origSatDomGuardOrigF_wellScoped (d := 6) (wellScoped_var (d := 6) (k := 5) (by omega))
          (wellScoped_var (d := 6) (k := 4) (by omega))
          (wellScoped_var (d := 6) (k := 3) (by omega)))
    · exact origSatTermConstExtraF_wellScoped (d := 6)
        (wellScoped_var (d := 6) (k := 5) (by omega))
        (wellScoped_var (d := 6) (k := 4) (by omega))
        (wellScoped_var (d := 6) (k := 3) (by omega))
        (wellScoped_var (d := 6) (k := 2) (by omega))
        (wellScoped_var (d := 6) (k := 1) (by omega))
        (wellScoped_var (d := 6) (k := 0) (by omega))
  · apply iffF_wellScoped
    · exact origTermSatAtF_wellScoped (d := 6) (cd := cd) (cIdx := cIdx) hcd
        (wellScoped_var (d := 6) (k := 5) (by omega))
        (wellScoped_var (d := 6) (k := 0) (by omega))
        (wellScoped_var (d := 6) (k := 2) (by omega))
        (wellScoped_var (d := 6) (k := 3) (by omega))
    · exact origSatTermConstRhsF_wellScoped (d := 6) (cd := cd)
        (wellScoped_var (d := 6) (k := 5) (by omega))
        (wellScoped_var (d := 6) (k := 4) (by omega))
        (wellScoped_var (d := 6) (k := 3) (by omega))
        (wellScoped_var (d := 6) (k := 2) (by omega))
        (wellScoped_var (d := 6) (k := 1) (by omega))
        (wellScoped_var (d := 6) (k := 0) (by omega))

theorem origSatTermConstRuleF_noTr.{u} (cIdx : ChoraIndex) :
    noTr (origSatTermConstRuleF.{u} cIdx) = true := by
  unfold origSatTermConstRuleF origSatTermRuleF origSatTermMidF origSatTermInnerF
    origSatTermBodyF origSatTermIffF origSatTermConstExtraF origSatTermConstRhsF
  simp [forallF, impF, iffF, andF, existsF, notF, orF, noTr, origSatDomGuardOrigF_noTr, origTermSatAtF_noTr, zeroF_noTr,
    baseF_noTr, stdNatF_noTr, origSyntaxSymIdxF_noTr]

theorem origSatTermFuncRuleF_wellScoped.{u} {cd : ℕ} {cIdx : ChoraIndex}
    (useTheta : Bool) (hcd : cIdx.toNat < cd) :
    WellScopedChora 0 cd (origSatTermFuncRuleF.{u} useTheta cIdx) = true := by
  simp only [origSatTermFuncRuleF, origSatTermRuleF, origSatTermMidF, origSatTermInnerF,
    origSatTermBodyF, origSatTermIffF, origSatTermFuncExtraF, origSatTermFuncRhsF]
  apply forallF_wellScoped; apply forallF_wellScoped
  apply forallF_wellScoped; apply forallF_wellScoped
  apply forallF_wellScoped; apply forallF_wellScoped
  apply impF_wellScoped
  · apply andF_wellScoped
    · exact wellScopedChora_mono_cd (Nat.zero_le cd)
        (origSatDomGuardOrigF_wellScoped (d := 6) (wellScoped_var (d := 6) (k := 5) (by omega))
          (wellScoped_var (d := 6) (k := 4) (by omega))
          (wellScoped_var (d := 6) (k := 3) (by omega)))
    · exact origSatTermFuncExtraF_wellScoped (d := 6)
        (wellScoped_var (d := 6) (k := 5) (by omega))
        (wellScoped_var (d := 6) (k := 4) (by omega))
        (wellScoped_var (d := 6) (k := 3) (by omega))
        (wellScoped_var (d := 6) (k := 2) (by omega))
        (wellScoped_var (d := 6) (k := 1) (by omega))
        (wellScoped_var (d := 6) (k := 0) (by omega))
  · apply iffF_wellScoped
    · exact origTermSatAtF_wellScoped (d := 6) (cd := cd) (cIdx := cIdx) hcd
        (wellScoped_var (d := 6) (k := 5) (by omega))
        (wellScoped_var (d := 6) (k := 0) (by omega))
        (wellScoped_var (d := 6) (k := 2) (by omega))
        (wellScoped_var (d := 6) (k := 3) (by omega))
    · exact origSatTermFuncRhsF_wellScoped (d := 6) (cd := cd)
        (wellScoped_var (d := 6) (k := 5) (by omega))
        (wellScoped_var (d := 6) (k := 4) (by omega))
        (wellScoped_var (d := 6) (k := 3) (by omega))
        (wellScoped_var (d := 6) (k := 2) (by omega))
        (wellScoped_var (d := 6) (k := 1) (by omega))
        (wellScoped_var (d := 6) (k := 0) (by omega))

theorem origSatTermFuncRuleF_noTr.{u} (useTheta : Bool) (cIdx : ChoraIndex) :
    noTr (origSatTermFuncRuleF.{u} useTheta cIdx) = true := by
  unfold origSatTermFuncRuleF origSatTermRuleF origSatTermMidF origSatTermInnerF
    origSatTermBodyF origSatTermIffF origSatTermFuncExtraF origSatTermFuncRhsF
  simp [forallF, impF, iffF, andF, existsF, notF, orF, noTr, origSatDomGuardOrigF_noTr, origTermSatAtF_noTr, zeroF_noTr,
    baseF_noTr, stdNatF_noTr, origCodeFuncShapeF_noTr]

theorem origSatTermUnivRuleF_wellScoped.{u} {cd : ℕ} {cIdx : ChoraIndex}
    (useTheta : Bool) (hcd : cIdx.toNat < cd) :
    WellScopedChora 0 cd (origSatTermUnivRuleF.{u} useTheta cIdx) = true := by
  simp only [origSatTermUnivRuleF, origSatTermRuleF, origSatTermMidF, origSatTermInnerF,
    origSatTermBodyF, origSatTermIffF, origSatTermUnivExtraF, origSatTermUnivRhsF]
  apply forallF_wellScoped; apply forallF_wellScoped
  apply forallF_wellScoped; apply forallF_wellScoped
  apply forallF_wellScoped; apply forallF_wellScoped
  apply impF_wellScoped
  · apply andF_wellScoped
    · exact wellScopedChora_mono_cd (Nat.zero_le cd)
        (origSatDomGuardOrigF_wellScoped (d := 6) (wellScoped_var (d := 6) (k := 5) (by omega))
          (wellScoped_var (d := 6) (k := 4) (by omega))
          (wellScoped_var (d := 6) (k := 3) (by omega)))
    · exact origSatTermUnivExtraF_wellScoped (d := 6)
        (wellScoped_var (d := 6) (k := 5) (by omega))
        (wellScoped_var (d := 6) (k := 4) (by omega))
        (wellScoped_var (d := 6) (k := 3) (by omega))
        (wellScoped_var (d := 6) (k := 2) (by omega))
        (wellScoped_var (d := 6) (k := 1) (by omega))
        (wellScoped_var (d := 6) (k := 0) (by omega))
  · apply iffF_wellScoped
    · exact origTermSatAtF_wellScoped (d := 6) (cd := cd) (cIdx := cIdx) hcd
        (wellScoped_var (d := 6) (k := 5) (by omega))
        (wellScoped_var (d := 6) (k := 0) (by omega))
        (wellScoped_var (d := 6) (k := 2) (by omega))
        (wellScoped_var (d := 6) (k := 3) (by omega))
    · exact origSatTermUnivRhsF_wellScoped (d := 6) (cd := cd) (cIdx := cIdx) hcd
        (wellScoped_var (d := 6) (k := 5) (by omega))
        (wellScoped_var (d := 6) (k := 4) (by omega))
        (wellScoped_var (d := 6) (k := 3) (by omega))
        (wellScoped_var (d := 6) (k := 2) (by omega))
        (wellScoped_var (d := 6) (k := 1) (by omega))
        (wellScoped_var (d := 6) (k := 0) (by omega))

theorem origSatTermUnivRuleF_noTr.{u} (useTheta : Bool) (cIdx : ChoraIndex) :
    noTr (origSatTermUnivRuleF.{u} useTheta cIdx) = true := by
  unfold origSatTermUnivRuleF origSatTermRuleF origSatTermMidF origSatTermInnerF
    origSatTermBodyF origSatTermIffF origSatTermUnivExtraF origSatTermUnivRhsF
  simp [forallF, impF, iffF, andF, existsF, notF, orF, noTr, origSatDomGuardOrigF_noTr, origTermSatAtF_noTr, univAtF_noTr,
    baseF_noTr, stdNatF_noTr, origCodeUnivF_noTr, origSyntaxChildF_noTr]

theorem origSatTermThetaRuleF_wellScoped.{u} {cIdx : ChoraIndex}
    (hcd : cIdx.toNat < 2) :
    WellScopedChora 0 2 (origSatTermThetaRuleF.{u} cIdx) = true := by
  simp only [origSatTermThetaRuleF, origSatTermRuleF, origSatTermMidF, origSatTermInnerF,
    origSatTermBodyF, origSatTermIffF, origSatTermThetaExtraF, origSatTermThetaRhsF]
  apply forallF_wellScoped; apply forallF_wellScoped
  apply forallF_wellScoped; apply forallF_wellScoped
  apply forallF_wellScoped; apply forallF_wellScoped
  apply impF_wellScoped
  · apply andF_wellScoped
    · exact wellScopedChora_mono_cd (Nat.zero_le 2)
        (origSatDomGuardOrigF_wellScoped (d := 6) (wellScoped_var (d := 6) (k := 5) (by omega))
          (wellScoped_var (d := 6) (k := 4) (by omega))
          (wellScoped_var (d := 6) (k := 3) (by omega)))
    · exact origSatTermThetaExtraF_wellScoped (d := 6)
        (wellScoped_var (d := 6) (k := 5) (by omega))
        (wellScoped_var (d := 6) (k := 4) (by omega))
        (wellScoped_var (d := 6) (k := 3) (by omega))
        (wellScoped_var (d := 6) (k := 2) (by omega))
        (wellScoped_var (d := 6) (k := 1) (by omega))
        (wellScoped_var (d := 6) (k := 0) (by omega))
  · apply iffF_wellScoped
    · exact origTermSatAtF_wellScoped (d := 6) (cd := 2) (cIdx := cIdx) hcd
        (wellScoped_var (d := 6) (k := 5) (by omega))
        (wellScoped_var (d := 6) (k := 0) (by omega))
        (wellScoped_var (d := 6) (k := 2) (by omega))
        (wellScoped_var (d := 6) (k := 3) (by omega))
    · exact origSatTermThetaRhsF_wellScoped (d := 6) (cIdx := cIdx) hcd
        (wellScoped_var (d := 6) (k := 5) (by omega))
        (wellScoped_var (d := 6) (k := 4) (by omega))
        (wellScoped_var (d := 6) (k := 3) (by omega))
        (wellScoped_var (d := 6) (k := 2) (by omega))
        (wellScoped_var (d := 6) (k := 1) (by omega))
        (wellScoped_var (d := 6) (k := 0) (by omega))

theorem origSatTermThetaRuleF_noTr.{u} (cIdx : ChoraIndex) :
    noTr (origSatTermThetaRuleF.{u} cIdx) = true := by
  unfold origSatTermThetaRuleF origSatTermRuleF origSatTermMidF origSatTermInnerF
    origSatTermBodyF origSatTermIffF origSatTermThetaExtraF origSatTermThetaRhsF
  simp [forallF, impF, iffF, andF, existsF, notF, orF, noTr, origSatDomGuardOrigF_noTr, origTermSatAtF_noTr, origHenkinAtF_noTr,
    baseF_noTr, stdNatF_noTr, origCodeThetaF_noTr, origSyntaxChildF_noTr]

/-- The conjunction of the term clauses available at the given `useTheta`. -/
noncomputable def origSatTermClosedFAt.{u} (useTheta : Bool) (cIdx : ChoraIndex) :
    ChoraFormula :=
  match useTheta with
  | false =>
      andF (origSatTermVarRuleF.{u} cIdx)
        (andF (origSatTermConstRuleF.{u} cIdx)
          (andF (origSatTermFuncRuleF.{u} false cIdx)
            (origSatTermUnivRuleF.{u} false cIdx)))
  | true =>
      andF (origSatTermVarRuleF.{u} cIdx)
        (andF (origSatTermConstRuleF.{u} cIdx)
          (andF (origSatTermFuncRuleF.{u} true cIdx)
            (andF (origSatTermUnivRuleF.{u} true cIdx)
              (origSatTermThetaRuleF.{u} cIdx))))

theorem origSatTermClosedFAt_wellScoped.{u} {cd : ℕ} {cIdx : ChoraIndex}
    (hcd : cIdx.toNat < cd) :
    WellScopedChora 0 cd (origSatTermClosedFAt.{u} false cIdx) = true := by
  unfold origSatTermClosedFAt
  apply andF_wellScoped
  · exact origSatTermVarRuleF_wellScoped hcd
  apply andF_wellScoped
  · exact origSatTermConstRuleF_wellScoped hcd
  apply andF_wellScoped
  · exact origSatTermFuncRuleF_wellScoped false hcd
  · exact origSatTermUnivRuleF_wellScoped false hcd

theorem origSatTermClosedFAt_true_wellScoped.{u} {cIdx : ChoraIndex}
    (hcd : cIdx.toNat < 2) :
    WellScopedChora 0 2 (origSatTermClosedFAt.{u} true cIdx) = true := by
  unfold origSatTermClosedFAt
  apply andF_wellScoped
  · exact origSatTermVarRuleF_wellScoped hcd
  apply andF_wellScoped
  · exact origSatTermConstRuleF_wellScoped hcd
  apply andF_wellScoped
  · exact origSatTermFuncRuleF_wellScoped true hcd
  apply andF_wellScoped
  · exact origSatTermUnivRuleF_wellScoped true hcd
  · exact origSatTermThetaRuleF_wellScoped hcd

theorem origSatTermClosedFAt_noTr.{u} (useTheta : Bool) (cIdx : ChoraIndex) :
    noTr (origSatTermClosedFAt.{u} useTheta cIdx) = true := by
  cases useTheta with
  | false =>
      unfold origSatTermClosedFAt
      simp [andF, noTr, origSatTermVarRuleF_noTr, origSatTermConstRuleF_noTr,
        origSatTermFuncRuleF_noTr, origSatTermUnivRuleF_noTr]
  | true =>
      unfold origSatTermClosedFAt
      simp [andF, noTr, origSatTermVarRuleF_noTr, origSatTermConstRuleF_noTr,
        origSatTermFuncRuleF_noTr, origSatTermUnivRuleF_noTr,
        origSatTermThetaRuleF_noTr]
