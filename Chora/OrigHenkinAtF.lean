/-
Copyright (c) 2026 Project Chora. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Project Chora
-/
module
public import Chora.OrigSatSoundness
public import Chora.OrigUnaryNoThetaF
public import Chora.OrigEnvFuncFTotalEval
/-!
# The object-language Henkin value formula

`origHenkinAtF kArg u fc w` states that `w` is the result of applying the
level-`kArg` Henkin function to the value coded by `fc`.  The valid branch
requires a unary theta-free formula code and characterises its witness set
through the half-class `S_-` (class variable `1` at `cd = 2`).  The witness
set is related to the model's theta function by the graph atom `.h W w`, as in
`OrigHenkin.lean`.  All values of the invalid branch collapse to zero.
-/
set_option linter.style.longLine false
set_option linter.unusedSimpArgs false
set_option linter.style.multiGoal false
set_option linter.style.numericProjections false
set_option linter.longDeclaration false
set_option linter.constructorNameAsVariable false
set_option linter.unusedVariables false
@[expose] public section

/-- The two serialisations of an original term agree definitionally. -/
theorem origTermCode_eq_origSyntaxTermCode (t : OrigTerm) :
    origTermCode t = origSyntaxTermCode t := rfl

/-- Every environment lookup has value `x`. -/
noncomputable def origEnvAllF (E x : ChoraTerm) : ChoraFormula :=
  forallF (impF (stdNatF (var 0))
    (envLookupF (liftTerm 1 E) (var 0) (liftTerm 1 x)))

/-- Environment lookups are unique and all equal `x`. -/
noncomputable def origEnvUniqueF (E x : ChoraTerm) : ChoraFormula :=
  forallF (forallF (impF
    (envLookupF (liftTerm 2 E) (var 1) (var 0))
    (.e (var 0) (liftTerm 2 x))))

/-- A total environment inside `u` whose unique value is `x`. -/
noncomputable def origHenkinAtEnvF (u E x : ChoraTerm) : ChoraFormula :=
  andF (isTotalFuncEnvInUF u E) (andF (origEnvAllF E x) (origEnvUniqueF E x))

/-- Membership characterisation of the witness set of the unary formula
coded by `fc`, using the half-class variable `S_-`. -/
noncomputable def origHenkinAtWitnessF (kArg u fc W : ChoraTerm) : ChoraFormula :=
  forallF (impF (baseF (var 0))
    (iffF (.m (var 0) (liftTerm 1 W))
      (andF (.m (var 0) (liftTerm 1 u))
        (existsF (andF
          (origHenkinAtEnvF (liftTerm 2 u) (var 0) (var 1))
          (origFormSatAtF (.s .z) (liftTerm 2 kArg) (liftTerm 2 fc) (var 0)))))))

/-- Existence of a unary theta-free formula code together with its natural
code and variable index. -/
noncomputable def origUnaryNoThetaExistsF.{u} (fc : ChoraTerm) : ChoraFormula :=
  existsF (andF (stdNatF (var 0))
    (andF (stdNatF (liftTerm 1 fc))
      (origUnaryNoThetaF.{u} (liftTerm 1 fc) (var 0))))

theorem origUnaryNoThetaExistsF_wellScoped {d : ℕ} {fc : ChoraTerm}
    (hfc : WellScopedChoraTerm d fc = true) :
    WellScopedChora d 0 (origUnaryNoThetaExistsF.{u} fc) = true := by
  unfold origUnaryNoThetaExistsF
  apply existsF_wellScoped
  apply andF_wellScoped
  · exact stdNatF_wellScoped (wellScoped_var (d := d + 1) (k := 0) (by omega))
  apply andF_wellScoped
  · exact stdNatF_wellScoped (wellScoped_liftTerm 1 hfc)
  · exact origUnaryNoThetaF_wellScoped (wellScoped_liftTerm 1 hfc)
      (wellScoped_var (d := d + 1) (k := 0) (by omega))

theorem origUnaryNoThetaExistsF_noTr (fc : ChoraTerm) :
    noTr (origUnaryNoThetaExistsF.{u} fc) = true := by
  unfold origUnaryNoThetaExistsF
  simp [existsF, andF, noTr, stdNatF_noTr, origUnaryNoThetaF_noTr]

/-- First conjunct of the valid branch: the index is a natural. -/
noncomputable def origValidA : ChoraFormula := stdNatF (var 1)
/-- Second conjunct of the valid branch: the code is a natural. -/
noncomputable def origValidB (fc : ChoraTerm) : ChoraFormula := stdNatF (liftTerm 2 fc)
/-- Third conjunct of the valid branch: the code is a unary theta-free formula. -/
noncomputable def origValidC.{u} (fc : ChoraTerm) : ChoraFormula :=
  origUnaryNoThetaF.{u} (liftTerm 2 fc) (var 1)
/-- Fourth conjunct of the valid branch: the witness set is a base object. -/
noncomputable def origValidD : ChoraFormula := baseF (var 0)
/-- Fifth conjunct of the valid branch: witness-set membership characterisation. -/
noncomputable def origValidE (kArg u fc : ChoraTerm) : ChoraFormula :=
  origHenkinAtWitnessF (liftTerm 2 kArg) (liftTerm 2 u) (liftTerm 2 fc) (var 0)
/-- Sixth conjunct of the valid branch: the theta graph atom. -/
noncomputable def origValidH (w : ChoraTerm) : ChoraFormula :=
  .h (var 0) (liftTerm 2 w)

/-- Valid unary-formula branch of the Henkin value formula. -/
noncomputable def origHenkinAtValidF.{u} (kArg u fc w : ChoraTerm) : ChoraFormula :=
  existsF (existsF (andF origValidA
    (andF (origValidB fc)
      (andF (origValidC.{u} fc)
        (andF origValidD
          (andF (origValidE kArg u fc) (origValidH w)))))))

/-- Invalid branch of the Henkin value formula: the argument is not the code
of a unary theta-free formula, so the result is zero. -/
noncomputable def origHenkinAtInvalidF.{u} (kArg u fc w : ChoraTerm) : ChoraFormula :=
  andF (notF (origUnaryNoThetaExistsF.{u} fc))
    (zeroF w)

/-- The object-language Henkin value relation. -/
noncomputable def origHenkinAtF.{u} (kArg u fc w : ChoraTerm) : ChoraFormula :=
  orF (origHenkinAtValidF.{u} kArg u fc w)
    (origHenkinAtInvalidF.{u} kArg u fc w)

theorem origEnvAllF_wellScoped {d : ℕ} {E x : ChoraTerm}
    (hE : WellScopedChoraTerm d E = true) (hx : WellScopedChoraTerm d x = true) :
    WellScopedChora d 0 (origEnvAllF E x) = true := by
  unfold origEnvAllF
  apply forallF_wellScoped
  apply impF_wellScoped
  · exact stdNatF_wellScoped (wellScoped_var (d := d + 1) (by omega))
  · exact envLookupF_wellScoped (wellScoped_liftTerm 1 hE)
      (wellScoped_var (d := d + 1) (by omega)) (wellScoped_liftTerm 1 hx)

theorem origEnvAllF_noTr (E x : ChoraTerm) : noTr (origEnvAllF E x) = true := by
  unfold origEnvAllF
  simp [forallF, impF, noTr, stdNatF_noTr, envLookupF_noTr]

theorem origEnvUniqueF_wellScoped {d : ℕ} {E x : ChoraTerm}
    (hE : WellScopedChoraTerm d E = true) (hx : WellScopedChoraTerm d x = true) :
    WellScopedChora d 0 (origEnvUniqueF E x) = true := by
  unfold origEnvUniqueF
  apply forallF_wellScoped
  apply forallF_wellScoped
  apply impF_wellScoped
  · exact envLookupF_wellScoped (wellScoped_liftTerm 2 hE)
      (wellScoped_var (d := d + 2) (k := 1) (by omega))
      (wellScoped_var (d := d + 2) (by omega))
  · exact eqF_wellScoped (wellScoped_var (d := d + 2) (by omega))
      (wellScoped_liftTerm 2 hx)

theorem origEnvUniqueF_noTr (E x : ChoraTerm) : noTr (origEnvUniqueF E x) = true := by
  unfold origEnvUniqueF
  simp [forallF, impF, noTr, envLookupF_noTr]

theorem origHenkinAtEnvF_wellScoped {d : ℕ} {u E x : ChoraTerm}
    (hu : WellScopedChoraTerm d u = true) (hE : WellScopedChoraTerm d E = true)
    (hx : WellScopedChoraTerm d x = true) :
    WellScopedChora d 0 (origHenkinAtEnvF u E x) = true := by
  unfold origHenkinAtEnvF
  apply andF_wellScoped
  · exact isTotalFuncEnvInUF_wellScoped hu hE
  apply andF_wellScoped
  · exact origEnvAllF_wellScoped hE hx
  · exact origEnvUniqueF_wellScoped hE hx

theorem origHenkinAtEnvF_noTr (u E x : ChoraTerm) :
    noTr (origHenkinAtEnvF u E x) = true := by
  unfold origHenkinAtEnvF
  simp [andF, noTr, isTotalFuncEnvInUF_noTr, origEnvAllF_noTr, origEnvUniqueF_noTr]

private theorem s_z_toNat_lt_two : (ChoraIndex.s ChoraIndex.z).toNat < 2 := by
  decide

theorem origHenkinAtWitnessF_wellScoped {d : ℕ} {kArg u fc W : ChoraTerm}
    (hk : WellScopedChoraTerm d kArg = true) (hu : WellScopedChoraTerm d u = true)
    (hfc : WellScopedChoraTerm d fc = true) (hW : WellScopedChoraTerm d W = true) :
    WellScopedChora d 2 (origHenkinAtWitnessF kArg u fc W) = true := by
  unfold origHenkinAtWitnessF
  apply forallF_wellScoped
  apply impF_wellScoped
  · exact baseF_wellScoped (wellScoped_var (d := d + 1) (by omega))
  · apply iffF_wellScoped
    · exact memF_wellScoped (wellScoped_var (d := d + 1) (by omega))
        (wellScoped_liftTerm 1 hW)
    · apply andF_wellScoped
      · exact memF_wellScoped (wellScoped_var (d := d + 1) (by omega))
          (wellScoped_liftTerm 1 hu)
      · apply existsF_wellScoped
        apply andF_wellScoped
        · exact origHenkinAtEnvF_wellScoped (wellScoped_liftTerm 2 hu)
            (wellScoped_var (d := d + 2) (by omega))
            (wellScoped_var (d := d + 2) (k := 1) (by omega))
        · exact origFormSatAtF_wellScoped (d := d + 2) (cd := 2) (cIdx := .s .z)
            (cnfCode := liftTerm 2 kArg) (fc := liftTerm 2 fc) (E := var 0)
            s_z_toNat_lt_two (wellScoped_liftTerm 2 hk) (wellScoped_liftTerm 2 hfc)
            (wellScoped_var (d := d + 2) (by omega))

theorem origHenkinAtWitnessF_noTr (kArg u fc W : ChoraTerm) :
    noTr (origHenkinAtWitnessF kArg u fc W) = true := by
  unfold origHenkinAtWitnessF
  simp [forallF, iffF, impF, andF, existsF, noTr, baseF_noTr, origHenkinAtEnvF_noTr,
    origFormSatAtF_noTr]

theorem origHenkinAtValidF_wellScoped {d : ℕ} {kArg u fc w : ChoraTerm}
    (hk : WellScopedChoraTerm d kArg = true) (hu : WellScopedChoraTerm d u = true)
    (hfc : WellScopedChoraTerm d fc = true) (hw : WellScopedChoraTerm d w = true) :
    WellScopedChora d 2 (origHenkinAtValidF.{u} kArg u fc w) = true := by
  unfold origHenkinAtValidF
  apply existsF_wellScoped
  apply existsF_wellScoped
  apply andF_wellScoped
  · unfold origValidA
    exact stdNatF_wellScoped (wellScoped_var (d := d + 2) (k := 1) (by omega))
  apply andF_wellScoped
  · unfold origValidB
    exact stdNatF_wellScoped (wellScoped_liftTerm 2 hfc)
  apply andF_wellScoped
  · unfold origValidC
    exact wellScopedChora_mono_cd (Nat.zero_le 2)
      (origUnaryNoThetaF_wellScoped (wellScoped_liftTerm 2 hfc)
        (wellScoped_var (d := d + 2) (k := 1) (by omega)))
  apply andF_wellScoped
  · unfold origValidD
    exact baseF_wellScoped (wellScoped_var (d := d + 2) (by omega))
  apply andF_wellScoped
  · unfold origValidE
    exact origHenkinAtWitnessF_wellScoped (wellScoped_liftTerm 2 hk)
      (wellScoped_liftTerm 2 hu) (wellScoped_liftTerm 2 hfc)
      (wellScoped_var (d := d + 2) (by omega))
  · unfold origValidH
    simp [WellScopedChora, wellScoped_var (d := d + 2) (k := 0) (by omega),
      wellScoped_liftTerm 2 hw]

theorem origHenkinAtValidF_noTr (kArg u fc w : ChoraTerm) :
    noTr (origHenkinAtValidF.{u} kArg u fc w) = true := by
  unfold origHenkinAtValidF
  simp [existsF, andF, noTr, origValidA, origValidB, origValidC, origValidD,
    origValidE, origValidH, stdNatF_noTr, origUnaryNoThetaF_noTr, baseF_noTr,
    origHenkinAtWitnessF_noTr]

theorem origHenkinAtInvalidF_wellScoped {d : ℕ} {kArg u fc w : ChoraTerm}
    (hfc : WellScopedChoraTerm d fc = true) (hw : WellScopedChoraTerm d w = true) :
    WellScopedChora d 2 (origHenkinAtInvalidF.{u} kArg u fc w) = true := by
  unfold origHenkinAtInvalidF
  apply andF_wellScoped
  · apply notF_wellScoped
    exact wellScopedChora_mono_cd (Nat.zero_le 2)
      (origUnaryNoThetaExistsF_wellScoped hfc)
  · exact wellScopedChora_mono_cd (Nat.zero_le 2) (zeroF_wellScoped hw)

theorem origHenkinAtInvalidF_noTr (kArg u fc w : ChoraTerm) :
    noTr (origHenkinAtInvalidF.{u} kArg u fc w) = true := by
  unfold origHenkinAtInvalidF
  simp [andF, notF, noTr, origUnaryNoThetaExistsF_noTr, zeroF_noTr]

theorem origHenkinAtF_wellScoped {d : ℕ} {kArg u fc w : ChoraTerm}
    (hk : WellScopedChoraTerm d kArg = true) (hu : WellScopedChoraTerm d u = true)
    (hfc : WellScopedChoraTerm d fc = true) (hw : WellScopedChoraTerm d w = true) :
    WellScopedChora d 2 (origHenkinAtF.{u} kArg u fc w) = true := by
  unfold origHenkinAtF
  exact orF_wellScoped (origHenkinAtValidF_wellScoped hk hu hfc hw)
    (origHenkinAtInvalidF_wellScoped hfc hw)

theorem origHenkinAtF_noTr (kArg u fc w : ChoraTerm) :
    noTr (origHenkinAtF.{u} kArg u fc w) = true := by
  unfold origHenkinAtF
  exact orF_noTr (origHenkinAtValidF_noTr kArg u fc w)
    (origHenkinAtInvalidF_noTr kArg u fc w)
