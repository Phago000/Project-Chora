/-
Copyright (c) 2026 Project Chora. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Project Chora
-/
module
public import Chora.OrigStepDef
public import Chora.HyperGraphDef
public import Chora.OrigLNGNSemantics

/-!
# Auxiliary formulas for the ten-step iteration from `hyper10`

`hyper10AtF t` is the unary graph of `hyper10`.  The ten-step iteration is
represented by a binary tree of iterates `origIter2AtSF`, `origIter4AtSF`,
`origIter5AtSF` and `origIter10AtSF`, each with a single existential
quantifier.  `origIter10FromHyper10SF res` composes the two.
-/
set_option linter.style.longLine false
set_option linter.unusedSimpArgs false
set_option linter.style.multiGoal false
set_option linter.style.numericProjections false
set_option linter.longDeclaration false
@[expose] public section

/-- `r` is the result of the hyper-operation for `c10a`, `c10b` at `t`. -/
noncomputable def hyper10InnerF (c10a c10b t : ChoraTerm) : ChoraFormula :=
  existsF (andF (constNatF 10 (var 0))
    (hyperGraphF (liftTerm 1 c10a) (liftTerm 1 c10b) (var 0) (liftTerm 1 t)))

/-- Unary graph of `hyper10`: `t` is the tenth hyper-operation on ten. -/
noncomputable def hyper10AtF (t : ChoraTerm) : ChoraFormula :=
  existsF (existsF (andF (constNatF 10 (var 1))
    (andF (constNatF 10 (var 0))
      (hyper10InnerF (var 1) (var 0) (liftTerm 2 t)))))

/-- Two steps of `origStepAtSF` from `a` to `b`. -/
noncomputable def origIter2AtSF.{u} (a b : ChoraTerm) : ChoraFormula :=
  existsF (andF (origStepAtSF.{u} (liftTerm 1 a) (var 0))
    (origStepAtSF.{u} (var 0) (liftTerm 1 b)))

/-- Two-fold composition of `origIter2AtSF`. -/
noncomputable def origIter4AtSF.{u} (a b : ChoraTerm) : ChoraFormula :=
  existsF (andF (origIter2AtSF.{u} (liftTerm 1 a) (var 0))
    (origIter2AtSF.{u} (var 0) (liftTerm 1 b)))

/-- Four steps followed by one step. -/
noncomputable def origIter5AtSF.{u} (a b : ChoraTerm) : ChoraFormula :=
  existsF (andF (origIter4AtSF.{u} (liftTerm 1 a) (var 0))
    (origStepAtSF.{u} (var 0) (liftTerm 1 b)))

/-- Two-fold composition of `origIter5AtSF`. -/
noncomputable def origIter10AtSF.{u} (a b : ChoraTerm) : ChoraFormula :=
  existsF (andF (origIter5AtSF.{u} (liftTerm 1 a) (var 0))
    (origIter5AtSF.{u} (var 0) (liftTerm 1 b)))

/-- `res` is the tenth iterate of `origStepAtSF` above `hyper10`. -/
noncomputable def origIter10FromHyper10SF.{u} (res : ChoraTerm) : ChoraFormula :=
  existsF (andF (hyper10AtF (var 0))
    (origIter10AtSF.{u} (var 0) (liftTerm 1 res)))

theorem hyper10InnerF_wellScoped {d : ℕ} {c10a c10b t : ChoraTerm}
    (ha : WellScopedChoraTerm d c10a = true) (hb : WellScopedChoraTerm d c10b = true)
    (ht : WellScopedChoraTerm d t = true) :
    WellScopedChora d 0 (hyper10InnerF c10a c10b t) = true := by
  unfold hyper10InnerF
  apply existsF_wellScoped
  apply andF_wellScoped
  · exact constNatF_wellScoped 10 (wellScoped_var (d := d + 1) (by omega))
  · exact hyperGraphF_wellScoped (wellScoped_liftTerm 1 ha) (wellScoped_liftTerm 1 hb)
      (wellScoped_var (d := d + 1) (by omega)) (wellScoped_liftTerm 1 ht)

theorem hyper10AtF_wellScoped {d : ℕ} {t : ChoraTerm}
    (ht : WellScopedChoraTerm d t = true) :
    WellScopedChora d 0 (hyper10AtF t) = true := by
  unfold hyper10AtF
  apply existsF_wellScoped
  apply existsF_wellScoped
  apply andF_wellScoped
  · exact constNatF_wellScoped 10 (wellScoped_var (d := d + 2) (k := 1) (by omega))
  apply andF_wellScoped
  · exact constNatF_wellScoped 10 (wellScoped_var (d := d + 2) (by omega))
  · exact hyper10InnerF_wellScoped (wellScoped_var (d := d + 2) (k := 1) (by omega))
      (wellScoped_var (d := d + 2) (by omega)) (wellScoped_liftTerm 2 ht)

theorem origIter2AtSF_wellScoped.{u} {d cd : ℕ} (hcd : 0 < cd)
    {a b : ChoraTerm} (ha : WellScopedChoraTerm d a = true)
    (hb : WellScopedChoraTerm d b = true) :
    WellScopedChora d cd (origIter2AtSF.{u} a b) = true := by
  unfold origIter2AtSF
  apply existsF_wellScoped
  apply andF_wellScoped
  · exact origStepAtSF_wellScoped hcd (wellScoped_liftTerm 1 ha)
      (wellScoped_var (d := d + 1) (by omega))
  · exact origStepAtSF_wellScoped hcd (wellScoped_var (d := d + 1) (by omega))
      (wellScoped_liftTerm 1 hb)

theorem origIter4AtSF_wellScoped.{u} {d cd : ℕ} (hcd : 0 < cd)
    {a b : ChoraTerm} (ha : WellScopedChoraTerm d a = true)
    (hb : WellScopedChoraTerm d b = true) :
    WellScopedChora d cd (origIter4AtSF.{u} a b) = true := by
  unfold origIter4AtSF
  apply existsF_wellScoped
  apply andF_wellScoped
  · exact origIter2AtSF_wellScoped hcd (wellScoped_liftTerm 1 ha)
      (wellScoped_var (d := d + 1) (by omega))
  · exact origIter2AtSF_wellScoped hcd (wellScoped_var (d := d + 1) (by omega))
      (wellScoped_liftTerm 1 hb)

theorem origIter5AtSF_wellScoped.{u} {d cd : ℕ} (hcd : 0 < cd)
    {a b : ChoraTerm} (ha : WellScopedChoraTerm d a = true)
    (hb : WellScopedChoraTerm d b = true) :
    WellScopedChora d cd (origIter5AtSF.{u} a b) = true := by
  unfold origIter5AtSF
  apply existsF_wellScoped
  apply andF_wellScoped
  · exact origIter4AtSF_wellScoped hcd (wellScoped_liftTerm 1 ha)
      (wellScoped_var (d := d + 1) (by omega))
  · exact origStepAtSF_wellScoped hcd (wellScoped_var (d := d + 1) (by omega))
      (wellScoped_liftTerm 1 hb)

theorem origIter10AtSF_wellScoped.{u} {d cd : ℕ} (hcd : 0 < cd)
    {a b : ChoraTerm} (ha : WellScopedChoraTerm d a = true)
    (hb : WellScopedChoraTerm d b = true) :
    WellScopedChora d cd (origIter10AtSF.{u} a b) = true := by
  unfold origIter10AtSF
  apply existsF_wellScoped
  apply andF_wellScoped
  · exact origIter5AtSF_wellScoped hcd (wellScoped_liftTerm 1 ha)
      (wellScoped_var (d := d + 1) (by omega))
  · exact origIter5AtSF_wellScoped hcd (wellScoped_var (d := d + 1) (by omega))
      (wellScoped_liftTerm 1 hb)

theorem origIter10FromHyper10SF_wellScoped.{u} {d cd : ℕ} (hcd : 0 < cd)
    {res : ChoraTerm} (hres : WellScopedChoraTerm d res = true) :
    WellScopedChora d cd (origIter10FromHyper10SF.{u} res) = true := by
  unfold origIter10FromHyper10SF
  apply existsF_wellScoped
  apply andF_wellScoped
  · exact wellScopedChora_mono_cd (Nat.zero_le cd)
      (hyper10AtF_wellScoped (wellScoped_var (d := d + 1) (by omega)))
  · exact origIter10AtSF_wellScoped hcd (wellScoped_var (d := d + 1) (by omega))
      (wellScoped_liftTerm 1 hres)

theorem hyper10InnerF_noTr (c10a c10b t : ChoraTerm) :
    noTr (hyper10InnerF c10a c10b t) = true := by
  simp [hyper10InnerF, existsF, andF, noTr, constNatF_noTr, hyperGraphF_noTr]

theorem hyper10AtF_noTr (t : ChoraTerm) :
    noTr (hyper10AtF t) = true := by
  simp [hyper10AtF, existsF, andF, noTr, constNatF_noTr, hyper10InnerF_noTr]

theorem origIter2AtSF_noTr.{u} (a b : ChoraTerm) :
    noTr (origIter2AtSF.{u} a b) = true := by
  simp [origIter2AtSF, existsF, andF, noTr, origStepAtSF_noTr]

theorem origIter4AtSF_noTr.{u} (a b : ChoraTerm) :
    noTr (origIter4AtSF.{u} a b) = true := by
  simp [origIter4AtSF, existsF, andF, noTr, origIter2AtSF_noTr]

theorem origIter5AtSF_noTr.{u} (a b : ChoraTerm) :
    noTr (origIter5AtSF.{u} a b) = true := by
  simp [origIter5AtSF, existsF, andF, noTr, origIter4AtSF_noTr, origStepAtSF_noTr]

theorem origIter10AtSF_noTr.{u} (a b : ChoraTerm) :
    noTr (origIter10AtSF.{u} a b) = true := by
  simp [origIter10AtSF, existsF, andF, noTr, origIter5AtSF_noTr]

theorem origIter10FromHyper10SF_noTr.{u} (res : ChoraTerm) :
    noTr (origIter10FromHyper10SF.{u} res) = true := by
  simp [origIter10FromHyper10SF, existsF, andF, noTr, hyper10AtF_noTr,
    origIter10AtSF_noTr]

private theorem hyper10InnerF_len_le_gen (c10a c10b t : ChoraTerm)
    (g c : ℕ)
    (hg : (hyperGraphF (liftTerm 1 c10a) (liftTerm 1 c10b) (var 0)
      (liftTerm 1 t)).len ≤ g)
    (hc : (constNatF 10 (var 0)).len ≤ c) :
    (hyper10InnerF c10a c10b t).len ≤ g + c + 20 := by
  unfold hyper10InnerF
  simp only [existsF_len, andF_len]
  omega

theorem hyper10InnerF_len_le (c10a c10b t : ChoraTerm) :
    (hyper10InnerF c10a c10b t).len ≤
      200000000 * ((encodeChoraTerm c10a).length + (encodeChoraTerm c10b).length +
        (encodeChoraTerm t).length + 20) := by
  have ha1 := one_le_encodeChoraTerm_len c10a
  have hb1 := one_le_encodeChoraTerm_len c10b
  have ht1 := one_le_encodeChoraTerm_len t
  have hc : (constNatF 10 (var 0)).len ≤ 4220 := by
    have h := constNatF_len_le 10 (var 0)
    rw [var_len 0] at h
    omega
  have hg : (hyperGraphF (liftTerm 1 c10a) (liftTerm 1 c10b) (var 0)
      (liftTerm 1 t)).len ≤
      100000000 * ((encodeChoraTerm c10a).length + (encodeChoraTerm c10b).length +
        (encodeChoraTerm t).length + 20) := by
    have h := hyperGraphF_len_le (liftTerm 1 c10a) (liftTerm 1 c10b) (var 0)
      (liftTerm 1 t)
    have ha := liftTerm_len_le 1 c10a
    have hb := liftTerm_len_le 1 c10b
    have ht := liftTerm_len_le 1 t
    rw [var_len 0] at h
    refine le_trans h ?_
    omega
  refine le_trans (hyper10InnerF_len_le_gen c10a c10b t
    (100000000 * ((encodeChoraTerm c10a).length + (encodeChoraTerm c10b).length +
      (encodeChoraTerm t).length + 20)) 4220 hg hc) ?_
  omega

private theorem hyper10AtF_len_le_gen (t : ChoraTerm)
    (a b i : ℕ)
    (ha : (constNatF 10 (var 1)).len ≤ a)
    (hb : (constNatF 10 (var 0)).len ≤ b)
    (hi : (hyper10InnerF (var 1) (var 0) (liftTerm 2 t)).len ≤ i) :
    (hyper10AtF t).len ≤ a + b + i + 20 := by
  unfold hyper10AtF
  simp only [existsF_len, andF_len]
  omega

theorem hyper10AtF_len_le (t : ChoraTerm) :
    (hyper10AtF t).len ≤ 1000000000 * ((encodeChoraTerm t).length + 40) := by
  have hk1 := one_le_encodeChoraTerm_len t
  have ha : (constNatF 10 (var 1)).len ≤ 4170 := by
    have h := constNatF_len_le 10 (var 1)
    rw [var_len 1] at h
    omega
  have hb : (constNatF 10 (var 0)).len ≤ 4220 := by
    have h := constNatF_len_le 10 (var 0)
    rw [var_len 0] at h
    omega
  have hi : (hyper10InnerF (var 1) (var 0) (liftTerm 2 t)).len ≤
      400000000 * ((encodeChoraTerm t).length + 40) := by
    have h := hyper10InnerF_len_le (var 1) (var 0) (liftTerm 2 t)
    have ht := liftTerm_len_le 2 t
    have hh := hyper10InnerF_len_le (var 1) (var 0) (liftTerm 2 t)
    rw [var_len 1, var_len 0] at h
    refine le_trans h ?_
    omega
  refine le_trans (hyper10AtF_len_le_gen t 4170 4220
    (400000000 * ((encodeChoraTerm t).length + 40)) ha hb hi) ?_
  omega

