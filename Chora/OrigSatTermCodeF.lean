/-
Copyright (c) 2026 Project Chora. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Project Chora
-/
module
public import Chora.OrigSatDomF
public import Chora.OrigSyntaxDefsF
/-!
# Code-shape formulas for the original term constructors

Each constructor of the original syntax has a shallow object-language
characterisation of its meta-code relation.  Fixed symbol tokens are compared
through the existing symbol relations (`origSyntaxSymAtF`), never through
`constNatF` on an exponentially large code numeral.  Every definition below
introduces at most two quantifiers.
-/
set_option linter.style.longLine false
set_option linter.unusedSimpArgs false
set_option linter.style.multiGoal false
set_option linter.style.numericProjections false
set_option linter.longDeclaration false
set_option linter.unusedVariables false
@[expose] public section

/-- A symbol code for a ternary relation followed by a concatenated argument list. -/
noncomputable def origCodeHeadConcatF.{u} {R : ℕ → ℕ → ℕ → Prop} (r : ChoraRel3.{u} R)
    (i a argsCode code : ChoraTerm) : ChoraFormula :=
  existsF (andF (stdNatF (liftTerm 1 i)) (andF (stdNatF (liftTerm 1 a))
    (andF (stdNatF (var 0))
      (andF (origSyntaxSymIdx2F.{u} r (liftTerm 1 i) (liftTerm 1 a) (var 0))
        (origSeqConcatF.{u} (var 0) (liftTerm 1 argsCode) (liftTerm 1 code))))))

theorem origCodeHeadConcatF_wellScoped.{u} {d : ℕ} {R : ℕ → ℕ → ℕ → Prop}
    (r : ChoraRel3.{u} R) {i a argsCode code : ChoraTerm}
    (hi : WellScopedChoraTerm d i = true) (ha : WellScopedChoraTerm d a = true)
    (hargs : WellScopedChoraTerm d argsCode = true)
    (hcode : WellScopedChoraTerm d code = true) :
    WellScopedChora d 0 (origCodeHeadConcatF.{u} r i a argsCode code) = true := by
  unfold origCodeHeadConcatF
  apply existsF_wellScoped
  apply andF_wellScoped
  · exact stdNatF_wellScoped (wellScoped_liftTerm 1 hi)
  apply andF_wellScoped
  · exact stdNatF_wellScoped (wellScoped_liftTerm 1 ha)
  apply andF_wellScoped
  · exact stdNatF_wellScoped (wellScoped_var (d := d + 1) (by omega))
  apply andF_wellScoped
  · exact origSyntaxSymIdx2F_wellScoped r (wellScoped_liftTerm 1 hi)
      (wellScoped_liftTerm 1 ha) (wellScoped_var (d := d + 1) (by omega))
  · exact origSeqConcatF_wellScoped (wellScoped_var (d := d + 1) (by omega))
      (wellScoped_liftTerm 1 hargs) (wellScoped_liftTerm 1 hcode)

theorem origCodeHeadConcatF_noTr.{u} {R : ℕ → ℕ → ℕ → Prop} (r : ChoraRel3.{u} R)
    (i a argsCode code : ChoraTerm) :
    noTr (origCodeHeadConcatF.{u} r i a argsCode code) = true := by
  unfold origCodeHeadConcatF
  apply existsF_noTr
  apply andF_noTr
  · exact stdNatF_noTr _
  apply andF_noTr
  · exact stdNatF_noTr _
  apply andF_noTr
  · exact stdNatF_noTr _
  apply andF_noTr
  · exact origSyntaxSymIdx2F_noTr r _ _ _
  · exact origSeqConcatF_noTr _ _ _

/-- Code of a `func` term: function symbol plus argument-list code. -/
noncomputable def origCodeFuncF.{u} (f arity argsCode code : ChoraTerm) : ChoraFormula :=
  origCodeHeadConcatF.{u} origSymFuncR f arity argsCode code

/-- Code of a `rel` formula: relation symbol plus argument-list code. -/
noncomputable def origCodeRelF.{u} (r arity argsCode code : ChoraTerm) : ChoraFormula :=
  origCodeHeadConcatF.{u} origSymRelR r arity argsCode code

/-- A `func` shape with a given `kind` term. -/
noncomputable def origCodeFuncShapeKindF.{u} (useTheta : Bool)
    (kind argsCode code : ChoraTerm) : ChoraFormula :=
  existsF (existsF (andF (stdNatF (var 1))
    (andF (origSyntaxGenF.{u} useTheta (liftTerm 2 kind) (liftTerm 2 argsCode) (var 1))
      (origCodeFuncF.{u} (var 0) (var 1) (liftTerm 2 argsCode) (liftTerm 2 code)))))

/-- A `func` code together with a valid argument-list code of the right arity. -/
noncomputable def origCodeFuncShapeF.{u} (useTheta : Bool) (argsCode code : ChoraTerm) :
    ChoraFormula :=
  existsF (andF (constNatF 1 (var 0))
    (origCodeFuncShapeKindF.{u} useTheta (var 0) (liftTerm 1 argsCode) (liftTerm 1 code)))

/-- A `rel` shape with a given `kind` term. -/
noncomputable def origCodeRelShapeKindF.{u} (useTheta : Bool)
    (kind argsCode code : ChoraTerm) : ChoraFormula :=
  existsF (existsF (andF (stdNatF (var 1))
    (andF (origSyntaxGenF.{u} useTheta (liftTerm 2 kind) (liftTerm 2 argsCode) (var 1))
      (origCodeRelF.{u} (var 0) (var 1) (liftTerm 2 argsCode) (liftTerm 2 code)))))

/-- A `rel` code together with a valid argument-list code of the right arity. -/
noncomputable def origCodeRelShapeF.{u} (useTheta : Bool) (argsCode code : ChoraTerm) :
    ChoraFormula :=
  existsF (andF (constNatF 1 (var 0))
    (origCodeRelShapeKindF.{u} useTheta (var 0) (liftTerm 1 argsCode) (liftTerm 1 code)))

/-- Two fixed leading symbol tokens followed by a code. -/
noncomputable def origCodePre2F.{u} {R₁ R₂ : ℕ → Prop}
    (r₁ : ChoraRel1.{u} R₁) (r₂ : ChoraRel1.{u} R₂) (pre : ChoraTerm) : ChoraFormula :=
  existsF (existsF (andF (stdNatF (var 1)) (andF (stdNatF (var 0))
    (andF (origSyntaxSymAtF.{u} r₁ (var 1))
      (andF (origSyntaxSymAtF.{u} r₂ (var 0))
        (origSeqConcatF.{u} (var 1) (var 0) (liftTerm 2 pre)))))))

/-- A wrapped code `pre ++ t ++ post` where `pre` is a two-token prefix and
`post` is a single-token suffix. -/
noncomputable def origCodeWrapSymF.{u} {R₁ R₂ R₃ : ℕ → Prop}
    (r₁ : ChoraRel1.{u} R₁) (r₂ : ChoraRel1.{u} R₂) (r₃ : ChoraRel1.{u} R₃)
    (t code : ChoraTerm) : ChoraFormula :=
  existsF (existsF (andF (stdNatF (var 1)) (andF (stdNatF (var 0))
    (andF (origCodePre2F.{u} r₁ r₂ (var 1))
      (andF (origSyntaxSymAtF.{u} r₃ (var 0))
        (origSeqConcat3F.{u} (var 1) (liftTerm 2 t) (var 0) (liftTerm 2 code)))))))

/-- Code of `u t`. -/
noncomputable def origCodeUnivF.{u} (t code : ChoraTerm) : ChoraFormula :=
  origCodeWrapSymF.{u} origSymUnivR origSymLpR origSymRpR t code

/-- Code of `θ t`. -/
noncomputable def origCodeThetaF.{u} (t code : ChoraTerm) : ChoraFormula :=
  origCodeWrapSymF.{u} origSymThetaR origSymLpR origSymRpR t code

theorem origCodeFuncF_wellScoped.{u} {d : ℕ} {f arity argsCode code : ChoraTerm}
    (hf : WellScopedChoraTerm d f = true) (ha : WellScopedChoraTerm d arity = true)
    (hargs : WellScopedChoraTerm d argsCode = true)
    (hcode : WellScopedChoraTerm d code = true) :
    WellScopedChora d 0 (origCodeFuncF.{u} f arity argsCode code) = true :=
  origCodeHeadConcatF_wellScoped origSymFuncR hf ha hargs hcode

theorem origCodeFuncF_noTr.{u} (f arity argsCode code : ChoraTerm) :
    noTr (origCodeFuncF.{u} f arity argsCode code) = true :=
  origCodeHeadConcatF_noTr origSymFuncR f arity argsCode code

theorem origCodeRelF_wellScoped.{u} {d : ℕ} {r arity argsCode code : ChoraTerm}
    (hr : WellScopedChoraTerm d r = true) (ha : WellScopedChoraTerm d arity = true)
    (hargs : WellScopedChoraTerm d argsCode = true)
    (hcode : WellScopedChoraTerm d code = true) :
    WellScopedChora d 0 (origCodeRelF.{u} r arity argsCode code) = true :=
  origCodeHeadConcatF_wellScoped origSymRelR hr ha hargs hcode

theorem origCodeRelF_noTr.{u} (r arity argsCode code : ChoraTerm) :
    noTr (origCodeRelF.{u} r arity argsCode code) = true :=
  origCodeHeadConcatF_noTr origSymRelR r arity argsCode code

theorem origCodeFuncShapeKindF_wellScoped.{u} {d : ℕ} {useTheta : Bool}
    {kind argsCode code : ChoraTerm}
    (hkind : WellScopedChoraTerm d kind = true)
    (hargs : WellScopedChoraTerm d argsCode = true)
    (hcode : WellScopedChoraTerm d code = true) :
    WellScopedChora d 0 (origCodeFuncShapeKindF.{u} useTheta kind argsCode code) = true := by
  unfold origCodeFuncShapeKindF
  apply existsF_wellScoped; apply existsF_wellScoped
  apply andF_wellScoped
  · exact stdNatF_wellScoped (wellScoped_var (d := d + 2) (k := 1) (by omega))
  apply andF_wellScoped
  · exact origSyntaxGenF_wellScoped (wellScoped_liftTerm 2 hkind)
      (wellScoped_liftTerm 2 hargs) (wellScoped_var (d := d + 2) (k := 1) (by omega))
  · exact origCodeFuncF_wellScoped (wellScoped_var (d := d + 2) (by omega))
      (wellScoped_var (d := d + 2) (k := 1) (by omega))
      (wellScoped_liftTerm 2 hargs) (wellScoped_liftTerm 2 hcode)

theorem origCodeFuncShapeKindF_noTr.{u} (useTheta : Bool) (kind argsCode code : ChoraTerm) :
    noTr (origCodeFuncShapeKindF.{u} useTheta kind argsCode code) = true := by
  unfold origCodeFuncShapeKindF
  simp [existsF, andF, noTr, stdNatF_noTr, origSyntaxGenF_noTr,
    origCodeFuncF_noTr]

theorem origCodeFuncShapeF_wellScoped.{u} {d : ℕ} {useTheta : Bool}
    {argsCode code : ChoraTerm}
    (hargs : WellScopedChoraTerm d argsCode = true)
    (hcode : WellScopedChoraTerm d code = true) :
    WellScopedChora d 0 (origCodeFuncShapeF.{u} useTheta argsCode code) = true := by
  unfold origCodeFuncShapeF
  apply existsF_wellScoped
  apply andF_wellScoped
  · exact constNatF_wellScoped 1 (wellScoped_var (d := d + 1) (by omega))
  · exact origCodeFuncShapeKindF_wellScoped (wellScoped_var (d := d + 1) (by omega))
      (wellScoped_liftTerm 1 hargs) (wellScoped_liftTerm 1 hcode)

theorem origCodeFuncShapeF_noTr.{u} (useTheta : Bool) (argsCode code : ChoraTerm) :
    noTr (origCodeFuncShapeF.{u} useTheta argsCode code) = true := by
  unfold origCodeFuncShapeF
  simp [existsF, andF, noTr, constNatF_noTr, origCodeFuncShapeKindF_noTr]

theorem origCodeRelShapeKindF_wellScoped.{u} {d : ℕ} {useTheta : Bool}
    {kind argsCode code : ChoraTerm}
    (hkind : WellScopedChoraTerm d kind = true)
    (hargs : WellScopedChoraTerm d argsCode = true)
    (hcode : WellScopedChoraTerm d code = true) :
    WellScopedChora d 0 (origCodeRelShapeKindF.{u} useTheta kind argsCode code) = true := by
  unfold origCodeRelShapeKindF
  apply existsF_wellScoped; apply existsF_wellScoped
  apply andF_wellScoped
  · exact stdNatF_wellScoped (wellScoped_var (d := d + 2) (k := 1) (by omega))
  apply andF_wellScoped
  · exact origSyntaxGenF_wellScoped (wellScoped_liftTerm 2 hkind)
      (wellScoped_liftTerm 2 hargs) (wellScoped_var (d := d + 2) (k := 1) (by omega))
  · exact origCodeRelF_wellScoped (wellScoped_var (d := d + 2) (by omega))
      (wellScoped_var (d := d + 2) (k := 1) (by omega))
      (wellScoped_liftTerm 2 hargs) (wellScoped_liftTerm 2 hcode)

theorem origCodeRelShapeKindF_noTr.{u} (useTheta : Bool) (kind argsCode code : ChoraTerm) :
    noTr (origCodeRelShapeKindF.{u} useTheta kind argsCode code) = true := by
  unfold origCodeRelShapeKindF
  simp [existsF, andF, noTr, stdNatF_noTr, origSyntaxGenF_noTr,
    origCodeRelF_noTr]

theorem origCodeRelShapeF_wellScoped.{u} {d : ℕ} {useTheta : Bool}
    {argsCode code : ChoraTerm}
    (hargs : WellScopedChoraTerm d argsCode = true)
    (hcode : WellScopedChoraTerm d code = true) :
    WellScopedChora d 0 (origCodeRelShapeF.{u} useTheta argsCode code) = true := by
  unfold origCodeRelShapeF
  apply existsF_wellScoped
  apply andF_wellScoped
  · exact constNatF_wellScoped 1 (wellScoped_var (d := d + 1) (by omega))
  · exact origCodeRelShapeKindF_wellScoped (wellScoped_var (d := d + 1) (by omega))
      (wellScoped_liftTerm 1 hargs) (wellScoped_liftTerm 1 hcode)

theorem origCodeRelShapeF_noTr.{u} (useTheta : Bool) (argsCode code : ChoraTerm) :
    noTr (origCodeRelShapeF.{u} useTheta argsCode code) = true := by
  unfold origCodeRelShapeF
  simp [existsF, andF, noTr, constNatF_noTr, origCodeRelShapeKindF_noTr]

theorem origCodePre2F_wellScoped.{u} {d : ℕ} {R₁ R₂ : ℕ → Prop}
    (r₁ : ChoraRel1.{u} R₁) (r₂ : ChoraRel1.{u} R₂) {pre : ChoraTerm}
    (hpre : WellScopedChoraTerm d pre = true) :
    WellScopedChora d 0 (origCodePre2F.{u} r₁ r₂ pre) = true := by
  unfold origCodePre2F
  apply existsF_wellScoped; apply existsF_wellScoped
  apply andF_wellScoped
  · exact stdNatF_wellScoped (wellScoped_var (d := d + 2) (k := 1) (by omega))
  apply andF_wellScoped
  · exact stdNatF_wellScoped (wellScoped_var (d := d + 2) (by omega))
  apply andF_wellScoped
  · exact origSyntaxSymAtF_wellScoped r₁ (wellScoped_var (d := d + 2) (k := 1) (by omega))
  apply andF_wellScoped
  · exact origSyntaxSymAtF_wellScoped r₂ (wellScoped_var (d := d + 2) (by omega))
  · exact origSeqConcatF_wellScoped (wellScoped_var (d := d + 2) (k := 1) (by omega))
      (wellScoped_var (d := d + 2) (by omega)) (wellScoped_liftTerm 2 hpre)

theorem origCodePre2F_noTr.{u} {R₁ R₂ : ℕ → Prop}
    (r₁ : ChoraRel1.{u} R₁) (r₂ : ChoraRel1.{u} R₂) (pre : ChoraTerm) :
    noTr (origCodePre2F.{u} r₁ r₂ pre) = true := by
  unfold origCodePre2F
  simp [existsF, andF, noTr, stdNatF_noTr, origSyntaxSymAtF_noTr, origSeqConcatF_noTr]

theorem origCodeWrapSymF_wellScoped.{u} {d : ℕ} {R₁ R₂ R₃ : ℕ → Prop}
    (r₁ : ChoraRel1.{u} R₁) (r₂ : ChoraRel1.{u} R₂) (r₃ : ChoraRel1.{u} R₃)
    {t code : ChoraTerm} (ht : WellScopedChoraTerm d t = true)
    (hcode : WellScopedChoraTerm d code = true) :
    WellScopedChora d 0 (origCodeWrapSymF.{u} r₁ r₂ r₃ t code) = true := by
  unfold origCodeWrapSymF
  apply existsF_wellScoped; apply existsF_wellScoped
  apply andF_wellScoped
  · exact stdNatF_wellScoped (wellScoped_var (d := d + 2) (k := 1) (by omega))
  apply andF_wellScoped
  · exact stdNatF_wellScoped (wellScoped_var (d := d + 2) (by omega))
  apply andF_wellScoped
  · exact origCodePre2F_wellScoped r₁ r₂ (wellScoped_var (d := d + 2) (k := 1) (by omega))
  apply andF_wellScoped
  · exact origSyntaxSymAtF_wellScoped r₃ (wellScoped_var (d := d + 2) (by omega))
  · exact origSeqConcat3F_wellScoped (wellScoped_var (d := d + 2) (k := 1) (by omega))
      (wellScoped_liftTerm 2 ht) (wellScoped_var (d := d + 2) (by omega))
      (wellScoped_liftTerm 2 hcode)

theorem origCodeWrapSymF_noTr.{u} {R₁ R₂ R₃ : ℕ → Prop}
    (r₁ : ChoraRel1.{u} R₁) (r₂ : ChoraRel1.{u} R₂) (r₃ : ChoraRel1.{u} R₃)
    (t code : ChoraTerm) :
    noTr (origCodeWrapSymF.{u} r₁ r₂ r₃ t code) = true := by
  unfold origCodeWrapSymF
  simp [existsF, andF, noTr, stdNatF_noTr, origCodePre2F_noTr, origSyntaxSymAtF_noTr,
    origSeqConcat3F_noTr]

theorem origCodeUnivF_wellScoped.{u} {d : ℕ} {t code : ChoraTerm}
    (ht : WellScopedChoraTerm d t = true) (hc : WellScopedChoraTerm d code = true) :
    WellScopedChora d 0 (origCodeUnivF.{u} t code) = true :=
  origCodeWrapSymF_wellScoped origSymUnivR origSymLpR origSymRpR ht hc

theorem origCodeThetaF_wellScoped.{u} {d : ℕ} {t code : ChoraTerm}
    (ht : WellScopedChoraTerm d t = true) (hc : WellScopedChoraTerm d code = true) :
    WellScopedChora d 0 (origCodeThetaF.{u} t code) = true :=
  origCodeWrapSymF_wellScoped origSymThetaR origSymLpR origSymRpR ht hc

theorem origCodeUnivF_noTr.{u} (t code : ChoraTerm) :
    noTr (origCodeUnivF.{u} t code) = true :=
  origCodeWrapSymF_noTr _ _ _ t code

theorem origCodeThetaF_noTr.{u} (t code : ChoraTerm) :
    noTr (origCodeThetaF.{u} t code) = true :=
  origCodeWrapSymF_noTr _ _ _ t code

/-- A valid syntax triple with fixed kind `kc` and arity zero for the term or
formula code `c`. -/
noncomputable def origSyntaxChildF.{u} (kc : ℕ) (useTheta : Bool) (c : ChoraTerm) :
    ChoraFormula :=
  existsF (existsF (andF (constNatF kc (var 1)) (andF (constNatF 0 (var 0))
    (origSyntaxGenF.{u} useTheta (var 1) (liftTerm 2 c) (var 0)))))

theorem origSyntaxChildF_wellScoped.{u} {d : ℕ} {kc : ℕ} {useTheta : Bool}
    {c : ChoraTerm} (hc : WellScopedChoraTerm d c = true) :
    WellScopedChora d 0 (origSyntaxChildF.{u} kc useTheta c) = true := by
  unfold origSyntaxChildF
  apply existsF_wellScoped; apply existsF_wellScoped
  apply andF_wellScoped
  · exact constNatF_wellScoped kc (wellScoped_var (d := d + 2) (k := 1) (by omega))
  apply andF_wellScoped
  · exact constNatF_wellScoped 0 (wellScoped_var (d := d + 2) (by omega))
  · exact origSyntaxGenF_wellScoped (wellScoped_var (d := d + 2) (k := 1) (by omega))
      (wellScoped_liftTerm 2 hc) (wellScoped_var (d := d + 2) (by omega))

theorem origSyntaxChildF_noTr.{u} (kc : ℕ) (useTheta : Bool) (c : ChoraTerm) :
    noTr (origSyntaxChildF.{u} kc useTheta c) = true := by
  unfold origSyntaxChildF
  simp [existsF, andF, noTr, constNatF_noTr, origSyntaxGenF_noTr]
