/-
Copyright (c) 2026 Project Chora. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Project Chora
-/
module
public import Chora.OrigSatTermCodeF
public import Chora.OrigHenkinAtF
/-!
# The five original term Tarski clauses as five-layer formulas

All term clauses share six quantified values: the CNF code, the universe
carrier, the environment, the value, a constructor payload and the term code.
The generic layers `origSatTermIffF`, `origSatTermBodyF`,
`origSatTermInnerF`, `origSatTermMidF`, `origSatTermRuleF` bind the last
`payload` and `code` (inner), then the environment and value (middle), then
the CNF code and carrier (rule).  Each clause supplies its own antecedent
extension `extra` and right-hand side `rhs`.
-/
set_option linter.style.longLine false
set_option linter.unusedSimpArgs false
set_option linter.style.multiGoal false
set_option linter.style.numericProjections false
set_option linter.longDeclaration false
set_option linter.unusedVariables false
@[expose] public section

/-! ## Generic layers -/

/-- Zero-quantifier `iff` leaf comparing record satisfaction with a clause RHS. -/
noncomputable def origSatTermIffF (cIdx : ChoraIndex)
    (rhs : ChoraTerm → ChoraTerm → ChoraTerm → ChoraTerm → ChoraTerm → ChoraTerm →
      ChoraFormula)
    (a b c d e f : ChoraTerm) : ChoraFormula :=
  iffF (origTermSatAtF cIdx a f d c) (rhs a b c d e f)

/-- Zero-quantifier implication from the domain guard and clause antecedent. -/
noncomputable def origSatTermBodyF.{u} (cIdx : ChoraIndex)
    (extra rhs : ChoraTerm → ChoraTerm → ChoraTerm → ChoraTerm → ChoraTerm →
      ChoraTerm → ChoraFormula)
    (a b c d e f : ChoraTerm) : ChoraFormula :=
  impF (andF (origSatDomGuardOrigF.{u} a b c) (extra a b c d e f))
    (origSatTermIffF cIdx rhs a b c d e f)

/-- Two quantifiers: the constructor payload `e` and the code `f`. -/
noncomputable def origSatTermInnerF.{u} (cIdx : ChoraIndex)
    (extra rhs : ChoraTerm → ChoraTerm → ChoraTerm → ChoraTerm → ChoraTerm →
      ChoraTerm → ChoraFormula)
    (a b c d : ChoraTerm) : ChoraFormula :=
  forallF (forallF (origSatTermBodyF.{u} cIdx extra rhs
    (liftTerm 2 a) (liftTerm 2 b) (liftTerm 2 c) (liftTerm 2 d) (var 1) (var 0)))

/-- Two quantifiers: the environment `c` and the value `d`. -/
noncomputable def origSatTermMidF.{u} (cIdx : ChoraIndex)
    (extra rhs : ChoraTerm → ChoraTerm → ChoraTerm → ChoraTerm → ChoraTerm →
      ChoraTerm → ChoraFormula)
    (a b : ChoraTerm) : ChoraFormula :=
  forallF (forallF (origSatTermInnerF.{u} cIdx extra rhs
    (liftTerm 2 a) (liftTerm 2 b) (var 1) (var 0)))

/-- Two quantifiers: the CNF code `a` and the universe carrier `b`. -/
noncomputable def origSatTermRuleF.{u} (cIdx : ChoraIndex)
    (extra rhs : ChoraTerm → ChoraTerm → ChoraTerm → ChoraTerm → ChoraTerm →
      ChoraTerm → ChoraFormula) : ChoraFormula :=
  forallF (forallF (origSatTermMidF.{u} cIdx extra rhs (var 1) (var 0)))

/-! ## Variable and constant clauses -/

/-- Antecedent extension for the variable clause. -/
noncomputable def origSatTermVarExtraF.{u} (a b c d e f : ChoraTerm) : ChoraFormula :=
  andF (baseF d) (andF (stdNatF e) (andF (stdNatF f)
    (origSyntaxSymIdxF.{u} origSymVarR.{u} e f)))

/-- Right-hand side of the variable clause. -/
noncomputable def origSatTermVarRhsF (a b c d e f : ChoraTerm) : ChoraFormula :=
  envLookupF c e d

/-- Antecedent extension for the constant clause. -/
noncomputable def origSatTermConstExtraF.{u} (a b c d e f : ChoraTerm) : ChoraFormula :=
  andF (baseF d) (andF (stdNatF e) (andF (stdNatF f)
    (origSyntaxSymIdxF.{u} origSymConstR.{u} e f)))

/-- Right-hand side of the constant clause. -/
noncomputable def origSatTermConstRhsF (a b c d e f : ChoraTerm) : ChoraFormula :=
  zeroF d

/-! ## Function-symbol clause -/

/-- Antecedent extension for the function-symbol clause. -/
noncomputable def origSatTermFuncExtraF.{u} (useTheta : Bool)
    (a b c d e f : ChoraTerm) : ChoraFormula :=
  andF (baseF d) (andF (stdNatF e) (andF (stdNatF f)
    (origCodeFuncShapeF.{u} useTheta e f)))

/-- Right-hand side of the function-symbol clause. -/
noncomputable def origSatTermFuncRhsF (a b c d e f : ChoraTerm) : ChoraFormula :=
  zeroF d

/-! ## Universe-shift clause -/

/-- Right-hand side of the universe-shift clause. -/
noncomputable def origSatTermUnivRhsF (cIdx : ChoraIndex)
    (a b c d e f : ChoraTerm) : ChoraFormula :=
  existsF (andF (baseF (var 0)) (andF (.m (var 0) (liftTerm 1 b))
    (andF (origTermSatAtF cIdx (liftTerm 1 a) (liftTerm 1 e) (var 0) (liftTerm 1 c))
      (univAtF (liftTerm 1 b) (var 0) (liftTerm 1 d)))))

/-- Antecedent extension for the universe-shift clause. -/
noncomputable def origSatTermUnivExtraF.{u} (useTheta : Bool)
    (a b c d e f : ChoraTerm) : ChoraFormula :=
  andF (baseF d) (andF (stdNatF e) (andF (stdNatF f)
    (andF (origCodeUnivF.{u} e f) (origSyntaxChildF.{u} 0 useTheta e))))

/-! ## Theta-shift clause (enabled only at `useTheta = true`) -/

/-- Right-hand side of the theta-shift clause. -/
noncomputable def origSatTermThetaRhsF (cIdx : ChoraIndex)
    (a b c d e f : ChoraTerm) : ChoraFormula :=
  existsF (andF (baseF (var 0)) (andF (.m (var 0) (liftTerm 1 b))
    (andF (origTermSatAtF cIdx (liftTerm 1 a) (liftTerm 1 e) (var 0) (liftTerm 1 c))
      (origHenkinAtF.{1} (liftTerm 1 a) (liftTerm 1 b) (var 0) (liftTerm 1 d)))))

/-- Antecedent extension for the theta-shift clause. -/
noncomputable def origSatTermThetaExtraF.{u}
    (a b c d e f : ChoraTerm) : ChoraFormula :=
  andF (baseF d) (andF (stdNatF e) (andF (stdNatF f)
    (andF (origCodeThetaF.{u} e f) (origSyntaxChildF.{u} 0 true e))))

/-! ## Well-scopedness of the clause extensions -/

theorem origSatTermVarExtraF_wellScoped.{u} {d cd : ℕ} {a b c d' e f : ChoraTerm}
    (ha : WellScopedChoraTerm d a = true) (hb : WellScopedChoraTerm d b = true)
    (hc : WellScopedChoraTerm d c = true) (hd : WellScopedChoraTerm d d' = true)
    (he : WellScopedChoraTerm d e = true) (hf : WellScopedChoraTerm d f = true) :
    WellScopedChora d cd (origSatTermVarExtraF.{u} a b c d' e f) = true := by
  unfold origSatTermVarExtraF
  apply andF_wellScoped
  · exact wellScopedChora_mono_cd (Nat.zero_le cd) (baseF_wellScoped hd)
  apply andF_wellScoped
  · exact wellScopedChora_mono_cd (Nat.zero_le cd) (stdNatF_wellScoped he)
  apply andF_wellScoped
  · exact wellScopedChora_mono_cd (Nat.zero_le cd) (stdNatF_wellScoped hf)
  · exact wellScopedChora_mono_cd (Nat.zero_le cd)
      (origSyntaxSymIdxF_wellScoped origSymVarR he hf)

theorem origSatTermVarExtraF_noTr.{u} (a b c d e f : ChoraTerm) :
    noTr (origSatTermVarExtraF.{u} a b c d e f) = true := by
  unfold origSatTermVarExtraF
  simp [andF, noTr, baseF_noTr, stdNatF_noTr, origSyntaxSymIdxF_noTr]

theorem origSatTermConstExtraF_wellScoped.{u} {d cd : ℕ} {a b c d' e f : ChoraTerm}
    (ha : WellScopedChoraTerm d a = true) (hb : WellScopedChoraTerm d b = true)
    (hc : WellScopedChoraTerm d c = true) (hd : WellScopedChoraTerm d d' = true)
    (he : WellScopedChoraTerm d e = true) (hf : WellScopedChoraTerm d f = true) :
    WellScopedChora d cd (origSatTermConstExtraF.{u} a b c d' e f) = true := by
  unfold origSatTermConstExtraF
  apply andF_wellScoped
  · exact wellScopedChora_mono_cd (Nat.zero_le cd) (baseF_wellScoped hd)
  apply andF_wellScoped
  · exact wellScopedChora_mono_cd (Nat.zero_le cd) (stdNatF_wellScoped he)
  apply andF_wellScoped
  · exact wellScopedChora_mono_cd (Nat.zero_le cd) (stdNatF_wellScoped hf)
  · exact wellScopedChora_mono_cd (Nat.zero_le cd)
      (origSyntaxSymIdxF_wellScoped origSymConstR he hf)

theorem origSatTermConstExtraF_noTr.{u} (a b c d e f : ChoraTerm) :
    noTr (origSatTermConstExtraF.{u} a b c d e f) = true := by
  unfold origSatTermConstExtraF
  simp [andF, noTr, baseF_noTr, stdNatF_noTr, origSyntaxSymIdxF_noTr]

theorem origSatTermFuncExtraF_wellScoped.{u} {d cd : ℕ} {useTheta : Bool}
    {a b c d' e f : ChoraTerm}
    (ha : WellScopedChoraTerm d a = true) (hb : WellScopedChoraTerm d b = true)
    (hc : WellScopedChoraTerm d c = true) (hd : WellScopedChoraTerm d d' = true)
    (he : WellScopedChoraTerm d e = true) (hf : WellScopedChoraTerm d f = true) :
    WellScopedChora d cd (origSatTermFuncExtraF.{u} useTheta a b c d' e f) = true := by
  unfold origSatTermFuncExtraF
  apply andF_wellScoped
  · exact wellScopedChora_mono_cd (Nat.zero_le cd) (baseF_wellScoped hd)
  apply andF_wellScoped
  · exact wellScopedChora_mono_cd (Nat.zero_le cd) (stdNatF_wellScoped he)
  apply andF_wellScoped
  · exact wellScopedChora_mono_cd (Nat.zero_le cd) (stdNatF_wellScoped hf)
  · exact wellScopedChora_mono_cd (Nat.zero_le cd) (origCodeFuncShapeF_wellScoped he hf)

theorem origSatTermFuncExtraF_noTr.{u} (useTheta : Bool) (a b c d e f : ChoraTerm) :
    noTr (origSatTermFuncExtraF.{u} useTheta a b c d e f) = true := by
  unfold origSatTermFuncExtraF
  simp [andF, noTr, baseF_noTr, stdNatF_noTr, origCodeFuncShapeF_noTr]

theorem origSatTermUnivExtraF_wellScoped.{u} {d cd : ℕ} {useTheta : Bool}
    {a b c d' e f : ChoraTerm}
    (ha : WellScopedChoraTerm d a = true) (hb : WellScopedChoraTerm d b = true)
    (hc : WellScopedChoraTerm d c = true) (hd : WellScopedChoraTerm d d' = true)
    (he : WellScopedChoraTerm d e = true) (hf : WellScopedChoraTerm d f = true) :
    WellScopedChora d cd (origSatTermUnivExtraF.{u} useTheta a b c d' e f) = true := by
  unfold origSatTermUnivExtraF
  apply andF_wellScoped
  · exact wellScopedChora_mono_cd (Nat.zero_le cd) (baseF_wellScoped hd)
  apply andF_wellScoped
  · exact wellScopedChora_mono_cd (Nat.zero_le cd) (stdNatF_wellScoped he)
  apply andF_wellScoped
  · exact wellScopedChora_mono_cd (Nat.zero_le cd) (stdNatF_wellScoped hf)
  apply andF_wellScoped
  · exact wellScopedChora_mono_cd (Nat.zero_le cd) (origCodeUnivF_wellScoped he hf)
  · exact wellScopedChora_mono_cd (Nat.zero_le cd)
      (origSyntaxChildF_wellScoped (useTheta := useTheta) he)

theorem origSatTermUnivExtraF_noTr.{u} (useTheta : Bool) (a b c d e f : ChoraTerm) :
    noTr (origSatTermUnivExtraF.{u} useTheta a b c d e f) = true := by
  unfold origSatTermUnivExtraF
  simp [andF, noTr, baseF_noTr, stdNatF_noTr, origCodeUnivF_noTr, origSyntaxChildF_noTr]

theorem origSatTermThetaExtraF_wellScoped.{u} {d cd : ℕ}
    {a b c d' e f : ChoraTerm}
    (ha : WellScopedChoraTerm d a = true) (hb : WellScopedChoraTerm d b = true)
    (hc : WellScopedChoraTerm d c = true) (hd : WellScopedChoraTerm d d' = true)
    (he : WellScopedChoraTerm d e = true) (hf : WellScopedChoraTerm d f = true) :
    WellScopedChora d cd (origSatTermThetaExtraF.{u} a b c d' e f) = true := by
  unfold origSatTermThetaExtraF
  apply andF_wellScoped
  · exact wellScopedChora_mono_cd (Nat.zero_le cd) (baseF_wellScoped hd)
  apply andF_wellScoped
  · exact wellScopedChora_mono_cd (Nat.zero_le cd) (stdNatF_wellScoped he)
  apply andF_wellScoped
  · exact wellScopedChora_mono_cd (Nat.zero_le cd) (stdNatF_wellScoped hf)
  apply andF_wellScoped
  · exact wellScopedChora_mono_cd (Nat.zero_le cd) (origCodeThetaF_wellScoped he hf)
  · exact wellScopedChora_mono_cd (Nat.zero_le cd)
      (origSyntaxChildF_wellScoped (useTheta := true) he)

theorem origSatTermThetaExtraF_noTr.{u} (a b c d e f : ChoraTerm) :
    noTr (origSatTermThetaExtraF.{u} a b c d e f) = true := by
  unfold origSatTermThetaExtraF
  simp [andF, noTr, baseF_noTr, stdNatF_noTr, origCodeThetaF_noTr, origSyntaxChildF_noTr]

/-! ## Well-scopedness and truth-freeness of the clause right-hand sides -/

theorem origSatTermVarRhsF_wellScoped {d cd : ℕ} {a b c d' e f : ChoraTerm}
    (ha : WellScopedChoraTerm d a = true) (hb : WellScopedChoraTerm d b = true)
    (hc : WellScopedChoraTerm d c = true) (hd : WellScopedChoraTerm d d' = true)
    (he : WellScopedChoraTerm d e = true) (hf : WellScopedChoraTerm d f = true) :
    WellScopedChora d cd (origSatTermVarRhsF a b c d' e f) = true :=
  wellScopedChora_mono_cd (Nat.zero_le cd) (envLookupF_wellScoped hc he hd)

theorem origSatTermVarRhsF_noTr (a b c d e f : ChoraTerm) :
    noTr (origSatTermVarRhsF a b c d e f) = true := by
  unfold origSatTermVarRhsF
  exact envLookupF_noTr _ _ _

theorem origSatTermConstRhsF_wellScoped {d cd : ℕ} {a b c d' e f : ChoraTerm}
    (ha : WellScopedChoraTerm d a = true) (hb : WellScopedChoraTerm d b = true)
    (hc : WellScopedChoraTerm d c = true) (hd : WellScopedChoraTerm d d' = true)
    (he : WellScopedChoraTerm d e = true) (hf : WellScopedChoraTerm d f = true) :
    WellScopedChora d cd (origSatTermConstRhsF a b c d' e f) = true :=
  wellScopedChora_mono_cd (Nat.zero_le cd) (zeroF_wellScoped hd)

theorem origSatTermConstRhsF_noTr (a b c d e f : ChoraTerm) :
    noTr (origSatTermConstRhsF a b c d e f) = true := by
  unfold origSatTermConstRhsF
  exact zeroF_noTr _

theorem origSatTermFuncRhsF_wellScoped {d cd : ℕ} {a b c d' e f : ChoraTerm}
    (ha : WellScopedChoraTerm d a = true) (hb : WellScopedChoraTerm d b = true)
    (hc : WellScopedChoraTerm d c = true) (hd : WellScopedChoraTerm d d' = true)
    (he : WellScopedChoraTerm d e = true) (hf : WellScopedChoraTerm d f = true) :
    WellScopedChora d cd (origSatTermFuncRhsF a b c d' e f) = true :=
  wellScopedChora_mono_cd (Nat.zero_le cd) (zeroF_wellScoped hd)

theorem origSatTermFuncRhsF_noTr (a b c d e f : ChoraTerm) :
    noTr (origSatTermFuncRhsF a b c d e f) = true := by
  unfold origSatTermFuncRhsF
  exact zeroF_noTr _

theorem origSatTermUnivRhsF_wellScoped {d cd : ℕ} {cIdx : ChoraIndex}
    (hcd : cIdx.toNat < cd) {a b c d' e f : ChoraTerm}
    (ha : WellScopedChoraTerm d a = true) (hb : WellScopedChoraTerm d b = true)
    (hc : WellScopedChoraTerm d c = true) (hd : WellScopedChoraTerm d d' = true)
    (he : WellScopedChoraTerm d e = true) (hf : WellScopedChoraTerm d f = true) :
    WellScopedChora d cd (origSatTermUnivRhsF cIdx a b c d' e f) = true := by
  unfold origSatTermUnivRhsF
  apply existsF_wellScoped
  apply andF_wellScoped
  · exact wellScopedChora_mono_cd (Nat.zero_le cd)
      (baseF_wellScoped (wellScoped_var (d := d + 1) (by omega)))
  apply andF_wellScoped
  · exact wellScopedChora_mono_cd (Nat.zero_le cd)
      (memF_wellScoped (wellScoped_var (d := d + 1) (by omega))
        (wellScoped_liftTerm 1 hb))
  apply andF_wellScoped
  · exact origTermSatAtF_wellScoped (d := d + 1) (cd := cd) (cIdx := cIdx) hcd
      (wellScoped_liftTerm 1 ha) (wellScoped_liftTerm 1 he)
      (wellScoped_var (d := d + 1) (by omega)) (wellScoped_liftTerm 1 hc)
  · exact wellScopedChora_mono_cd (Nat.zero_le cd)
      (univAtF_wellScoped (wellScoped_liftTerm 1 hb)
        (wellScoped_var (d := d + 1) (by omega)) (wellScoped_liftTerm 1 hd))

theorem origSatTermUnivRhsF_noTr (cIdx : ChoraIndex) (a b c d e f : ChoraTerm) :
    noTr (origSatTermUnivRhsF cIdx a b c d e f) = true := by
  unfold origSatTermUnivRhsF
  simp [existsF, andF, noTr, baseF_noTr, origTermSatAtF_noTr, univAtF_noTr]

theorem origSatTermThetaRhsF_wellScoped {d : ℕ} {cIdx : ChoraIndex}
    (hcd : cIdx.toNat < 2) {a b c d' e f : ChoraTerm}
    (ha : WellScopedChoraTerm d a = true) (hb : WellScopedChoraTerm d b = true)
    (hc : WellScopedChoraTerm d c = true) (hd : WellScopedChoraTerm d d' = true)
    (he : WellScopedChoraTerm d e = true) (hf : WellScopedChoraTerm d f = true) :
    WellScopedChora d 2 (origSatTermThetaRhsF cIdx a b c d' e f) = true := by
  unfold origSatTermThetaRhsF
  apply existsF_wellScoped
  apply andF_wellScoped
  · exact wellScopedChora_mono_cd (Nat.zero_le 2)
      (baseF_wellScoped (wellScoped_var (d := d + 1) (by omega)))
  apply andF_wellScoped
  · exact wellScopedChora_mono_cd (Nat.zero_le 2)
      (memF_wellScoped (wellScoped_var (d := d + 1) (by omega))
        (wellScoped_liftTerm 1 hb))
  apply andF_wellScoped
  · exact origTermSatAtF_wellScoped (d := d + 1) (cd := 2) (cIdx := cIdx) hcd
      (wellScoped_liftTerm 1 ha) (wellScoped_liftTerm 1 he)
      (wellScoped_var (d := d + 1) (by omega)) (wellScoped_liftTerm 1 hc)
  · exact origHenkinAtF_wellScoped (d := d + 1)
      (wellScoped_liftTerm 1 ha) (wellScoped_liftTerm 1 hb)
      (wellScoped_var (d := d + 1) (by omega)) (wellScoped_liftTerm 1 hd)

theorem origSatTermThetaRhsF_noTr (cIdx : ChoraIndex) (a b c d e f : ChoraTerm) :
    noTr (origSatTermThetaRhsF cIdx a b c d e f) = true := by
  unfold origSatTermThetaRhsF
  simp [existsF, andF, noTr, baseF_noTr, origTermSatAtF_noTr, origHenkinAtF_noTr]
