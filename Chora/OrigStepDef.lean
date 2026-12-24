/-
Copyright (c) 2026 Project Chora. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Project Chora
-/
module
public import Chora.OrigCnfF
public import Chora.OrigSatSoundness
public import Chora.FiniteSumDef
public import Chora.OrigFreeInDefsAuxF
public import Chora.OrigEnvFuncFEval
/-!
# Formulas for the original `DefIn`, candidate and step relations

The definition of `origDefAtSF` is split into four layers so that the `iff`
only occurs in the zero-quantifier leaf `origDefCheckBodyF`.  The candidate
relation `origCandAtSF` uses the strict bound `k < n` of `OrigCandidates`,
and the step relation `origStepAtSF` is the exact finite sum of the
candidates, with no extra increment.
-/
set_option linter.style.longLine false
set_option linter.unusedSimpArgs false
set_option linter.style.multiGoal false
set_option linter.style.numericProjections false
set_option linter.longDeclaration false
@[expose] public section

/-- `a` is the value defined by the formula code `c` at level `kArg` over the
environment `E`: some zero index `z0` and updated total environment `E'`
witness the point update and the satisfaction record at class `0`. -/
noncomputable def origFormAtUpdatedF (kArg c a E : ChoraTerm) : ChoraFormula :=
  existsF (existsF (andF (zeroF (var 1))
    (andF (isBlock1F (var 0))
      (andF (isLayer12LikeF (var 0))
        (andF (envUpdateF (liftTerm 2 E) (var 1) (liftTerm 2 a) (var 0))
          (origFormSatAtF .z (liftTerm 2 kArg) (liftTerm 2 c) (var 0)))))))

/-- Zero-quantifier leaf comparing "defined at `a`" with equality to `m`. -/
noncomputable def origDefCheckBodyF (kArg c m a E : ChoraTerm) : ChoraFormula :=
  iffF (origFormAtUpdatedF kArg c a E) (.e a m)

/-- `a` ranges over the base members of `u`; the leaf is checked for each. -/
noncomputable def origDefAllAF (kArg u c m E : ChoraTerm) : ChoraFormula :=
  forallF (impF (andF (baseF (var 0)) (.m (var 0) (liftTerm 1 u)))
    (origDefCheckBodyF (liftTerm 1 kArg) (liftTerm 1 c) (liftTerm 1 m)
      (var 0) (liftTerm 1 E)))

/-- `E` ranges over total environments contained in `u`. -/
noncomputable def origDefAllEF (kArg u c m : ChoraTerm) : ChoraFormula :=
  forallF (impF (isTotalFuncEnvInUF (liftTerm 1 u) (var 0))
    (origDefAllAF (liftTerm 1 kArg) (liftTerm 1 u) (liftTerm 1 c)
      (liftTerm 1 m) (var 0)))

/-- The formula code `c` defines `m` at level `i`, with all guards. -/
noncomputable def origDefAtSF.{u} (i c m : ChoraTerm) : ChoraFormula :=
  andF (stdNatF i) (andF (stdNatF c) (andF (stdNatF m)
    (existsF (andF (origUnivAtIF.{u} (liftTerm 1 i) (var 0))
      (origDefAllEF (liftTerm 1 i) (var 0) (liftTerm 1 c) (liftTerm 1 m))))))

/-- `m` lies in the candidate set at `n`: some `i < n` and formula code
`c < n` at arity zero define `m`. -/
noncomputable def origCandAtSF.{u} (n m : ChoraTerm) : ChoraFormula :=
  andF (stdNatF n) (andF (stdNatF m)
    (existsF (existsF (andF (stdNatF (var 1))
      (andF (natLtF (var 1) (liftTerm 2 n))
        (andF (natLtF (var 0) (liftTerm 2 n))
          (andF (stdNatF (var 0))
            (andF (origSyntaxGuardZeroF.{u} 2 (var 0))
              (origDefAtSF.{u} (var 1) (var 0) (liftTerm 2 m))))))))))

/-- Zero-quantifier body of the candidate set: `k` belongs to `A` exactly when
`k` is a candidate at `n`. -/
noncomputable def origCandMemBodyF.{u} (n A k : ChoraTerm) : ChoraFormula :=
  impF (stdNatF k) (iffF (.m k A) (origCandAtSF.{u} n k))

/-- One quantifier: `A` is precisely the candidate set at `n`. -/
noncomputable def origCandSetMatchF.{u} (n A : ChoraTerm) : ChoraFormula :=
  forallF (origCandMemBodyF.{u} (liftTerm 1 n) (liftTerm 1 A) (var 0))

/-- `s` is the exact finite sum of the candidates at `n` (no extra `+1`). -/
noncomputable def origStepAtSF.{u} (n s : ChoraTerm) : ChoraFormula :=
  andF (stdNatF n) (andF (stdNatF s)
    (existsF (andF (origCandSetMatchF.{u} (liftTerm 1 n) (var 0))
      (finiteSumF (var 0) (liftTerm 1 s)))))

theorem origFormAtUpdatedF_wellScoped {d cd : ℕ} (hcd : 0 < cd)
    {kArg c a E : ChoraTerm} (hk : WellScopedChoraTerm d kArg = true)
    (hc : WellScopedChoraTerm d c = true) (ha : WellScopedChoraTerm d a = true)
    (hE : WellScopedChoraTerm d E = true) :
    WellScopedChora d cd (origFormAtUpdatedF kArg c a E) = true := by
  unfold origFormAtUpdatedF
  apply existsF_wellScoped
  apply existsF_wellScoped
  apply andF_wellScoped
  · exact zeroF_wellScoped (wellScoped_var (d := d + 2) (k := 1) (by omega))
  apply andF_wellScoped
  · exact isBlock1F_wellScoped (wellScoped_var (d := d + 2) (by omega))
  apply andF_wellScoped
  · exact isLayer12LikeF_wellScoped (wellScoped_var (d := d + 2) (by omega))
  apply andF_wellScoped
  · exact wellScopedChora_mono_cd (Nat.zero_le cd)
      (envUpdateF_wellScoped (wellScoped_liftTerm 2 hE)
        (wellScoped_var (d := d + 2) (k := 1) (by omega))
        (wellScoped_liftTerm 2 ha) (wellScoped_var (d := d + 2) (by omega)))
  · exact origFormSatAtF_wellScoped (d := d + 2) (cd := cd) (cIdx := .z)
      hcd (wellScoped_liftTerm 2 hk) (wellScoped_liftTerm 2 hc)
      (wellScoped_var (d := d + 2) (by omega))

theorem origDefCheckBodyF_wellScoped {d cd : ℕ} (hcd : 0 < cd)
    {kArg c m a E : ChoraTerm} (hk : WellScopedChoraTerm d kArg = true)
    (hc : WellScopedChoraTerm d c = true) (hm : WellScopedChoraTerm d m = true)
    (ha : WellScopedChoraTerm d a = true) (hE : WellScopedChoraTerm d E = true) :
    WellScopedChora d cd (origDefCheckBodyF kArg c m a E) = true := by
  unfold origDefCheckBodyF
  exact iffF_wellScoped (origFormAtUpdatedF_wellScoped hcd hk hc ha hE)
    (eqF_wellScoped ha hm)

theorem origDefAllAF_wellScoped {d cd : ℕ} (hcd : 0 < cd)
    {kArg u c m E : ChoraTerm} (hk : WellScopedChoraTerm d kArg = true)
    (hu : WellScopedChoraTerm d u = true) (hc : WellScopedChoraTerm d c = true)
    (hm : WellScopedChoraTerm d m = true) (hE : WellScopedChoraTerm d E = true) :
    WellScopedChora d cd (origDefAllAF kArg u c m E) = true := by
  unfold origDefAllAF
  apply forallF_wellScoped
  apply impF_wellScoped
  · exact andF_wellScoped (baseF_wellScoped (wellScoped_var (d := d + 1) (by omega)))
      (memF_wellScoped (wellScoped_var (d := d + 1) (by omega))
        (wellScoped_liftTerm 1 hu))
  · exact origDefCheckBodyF_wellScoped hcd (wellScoped_liftTerm 1 hk)
      (wellScoped_liftTerm 1 hc) (wellScoped_liftTerm 1 hm)
      (wellScoped_var (d := d + 1) (by omega)) (wellScoped_liftTerm 1 hE)

theorem origDefAllEF_wellScoped {d cd : ℕ} (hcd : 0 < cd)
    {kArg u c m : ChoraTerm} (hk : WellScopedChoraTerm d kArg = true)
    (hu : WellScopedChoraTerm d u = true) (hc : WellScopedChoraTerm d c = true)
    (hm : WellScopedChoraTerm d m = true) :
    WellScopedChora d cd (origDefAllEF kArg u c m) = true := by
  unfold origDefAllEF
  apply forallF_wellScoped
  apply impF_wellScoped
  · exact isTotalFuncEnvInUF_wellScoped (wellScoped_liftTerm 1 hu)
      (wellScoped_var (d := d + 1) (by omega))
  · exact origDefAllAF_wellScoped hcd (wellScoped_liftTerm 1 hk)
      (wellScoped_liftTerm 1 hu) (wellScoped_liftTerm 1 hc)
      (wellScoped_liftTerm 1 hm) (wellScoped_var (d := d + 1) (by omega))

theorem origDefAtSF_wellScoped.{u} {d cd : ℕ} (hcd : 0 < cd)
    {i c m : ChoraTerm} (hi : WellScopedChoraTerm d i = true)
    (hc : WellScopedChoraTerm d c = true) (hm : WellScopedChoraTerm d m = true) :
    WellScopedChora d cd (origDefAtSF.{u} i c m) = true := by
  unfold origDefAtSF
  apply andF_wellScoped
  · exact stdNatF_wellScoped hi
  apply andF_wellScoped
  · exact stdNatF_wellScoped hc
  apply andF_wellScoped
  · exact stdNatF_wellScoped hm
  apply existsF_wellScoped
  apply andF_wellScoped
  · exact wellScopedChora_mono_cd (Nat.zero_le cd)
      (origUnivAtIF_wellScoped (wellScoped_liftTerm 1 hi)
        (wellScoped_var (d := d + 1) (by omega)))
  · exact origDefAllEF_wellScoped hcd (wellScoped_liftTerm 1 hi)
      (wellScoped_var (d := d + 1) (by omega)) (wellScoped_liftTerm 1 hc)
      (wellScoped_liftTerm 1 hm)

theorem origCandAtSF_wellScoped.{u} {d cd : ℕ} (hcd : 0 < cd)
    {n m : ChoraTerm} (hn : WellScopedChoraTerm d n = true)
    (hm : WellScopedChoraTerm d m = true) :
    WellScopedChora d cd (origCandAtSF.{u} n m) = true := by
  unfold origCandAtSF
  apply andF_wellScoped
  · exact stdNatF_wellScoped hn
  apply andF_wellScoped
  · exact stdNatF_wellScoped hm
  apply existsF_wellScoped
  apply existsF_wellScoped
  apply andF_wellScoped
  · exact stdNatF_wellScoped (wellScoped_var (d := d + 2) (k := 1) (by omega))
  apply andF_wellScoped
  · exact memF_wellScoped (wellScoped_var (d := d + 2) (k := 1) (by omega))
      (wellScoped_liftTerm 2 hn)
  apply andF_wellScoped
  · exact memF_wellScoped (wellScoped_var (d := d + 2) (by omega))
      (wellScoped_liftTerm 2 hn)
  apply andF_wellScoped
  · exact stdNatF_wellScoped (wellScoped_var (d := d + 2) (by omega))
  apply andF_wellScoped
  · exact wellScopedChora_mono_cd (Nat.zero_le cd)
      (origSyntaxGuardZeroF_wellScoped (wellScoped_var (d := d + 2) (by omega)))
  · exact origDefAtSF_wellScoped hcd
      (wellScoped_var (d := d + 2) (k := 1) (by omega))
      (wellScoped_var (d := d + 2) (by omega)) (wellScoped_liftTerm 2 hm)

theorem origCandMemBodyF_wellScoped.{u} {d cd : ℕ} (hcd : 0 < cd)
    {n A k : ChoraTerm} (hn : WellScopedChoraTerm d n = true)
    (hA : WellScopedChoraTerm d A = true) (hk : WellScopedChoraTerm d k = true) :
    WellScopedChora d cd (origCandMemBodyF.{u} n A k) = true := by
  unfold origCandMemBodyF
  exact impF_wellScoped (stdNatF_wellScoped hk)
    (iffF_wellScoped (memF_wellScoped hk hA) (origCandAtSF_wellScoped hcd hn hk))

theorem origCandSetMatchF_wellScoped.{u} {d cd : ℕ} (hcd : 0 < cd)
    {n A : ChoraTerm} (hn : WellScopedChoraTerm d n = true)
    (hA : WellScopedChoraTerm d A = true) :
    WellScopedChora d cd (origCandSetMatchF.{u} n A) = true := by
  unfold origCandSetMatchF
  apply forallF_wellScoped
  exact origCandMemBodyF_wellScoped hcd (wellScoped_liftTerm 1 hn)
    (wellScoped_liftTerm 1 hA) (wellScoped_var (d := d + 1) (by omega))

theorem origStepAtSF_wellScoped.{u} {d cd : ℕ} (hcd : 0 < cd)
    {n s : ChoraTerm} (hn : WellScopedChoraTerm d n = true)
    (hs : WellScopedChoraTerm d s = true) :
    WellScopedChora d cd (origStepAtSF.{u} n s) = true := by
  unfold origStepAtSF
  apply andF_wellScoped
  · exact stdNatF_wellScoped hn
  apply andF_wellScoped
  · exact stdNatF_wellScoped hs
  apply existsF_wellScoped
  apply andF_wellScoped
  · exact origCandSetMatchF_wellScoped hcd (wellScoped_liftTerm 1 hn)
      (wellScoped_var (d := d + 1) (by omega))
  · exact wellScopedChora_mono_cd (Nat.zero_le cd)
      (finiteSumF_wellScoped (wellScoped_var (d := d + 1) (by omega))
        (wellScoped_liftTerm 1 hs))

theorem origFormAtUpdatedF_noTr (kArg c a E : ChoraTerm) :
    noTr (origFormAtUpdatedF kArg c a E) = true := by
  simp [origFormAtUpdatedF, existsF, andF, noTr, zeroF_noTr, isBlock1F_noTr,
    isLayer12LikeF_noTr, envUpdateF_noTr, origFormSatAtF_noTr]

theorem origDefCheckBodyF_noTr (kArg c m a E : ChoraTerm) :
    noTr (origDefCheckBodyF kArg c m a E) = true := by
  simp [origDefCheckBodyF, iffF, andF, impF, noTr, origFormAtUpdatedF_noTr]

theorem origDefAllAF_noTr (kArg u c m E : ChoraTerm) :
    noTr (origDefAllAF kArg u c m E) = true := by
  simp [origDefAllAF, forallF, impF, andF, noTr, baseF_noTr, origDefCheckBodyF_noTr]

theorem origDefAllEF_noTr (kArg u c m : ChoraTerm) :
    noTr (origDefAllEF kArg u c m) = true := by
  simp [origDefAllEF, forallF, impF, noTr, isTotalFuncEnvInUF_noTr, origDefAllAF_noTr]

theorem origDefAtSF_noTr.{u} (i c m : ChoraTerm) :
    noTr (origDefAtSF.{u} i c m) = true := by
  simp [origDefAtSF, existsF, andF, noTr, stdNatF_noTr, origUnivAtIF_noTr,
    origDefAllEF_noTr]

theorem origCandAtSF_noTr.{u} (n m : ChoraTerm) :
    noTr (origCandAtSF.{u} n m) = true := by
  simp [origCandAtSF, existsF, andF, noTr, stdNatF_noTr, natLtF_noTr,
    origSyntaxGuardZeroF_noTr, origDefAtSF_noTr]

theorem origCandMemBodyF_noTr.{u} (n A k : ChoraTerm) :
    noTr (origCandMemBodyF.{u} n A k) = true := by
  simp [origCandMemBodyF, impF, iffF, andF, noTr, stdNatF_noTr, origCandAtSF_noTr]

theorem origCandSetMatchF_noTr.{u} (n A : ChoraTerm) :
    noTr (origCandSetMatchF.{u} n A) = true := by
  simp [origCandSetMatchF, forallF, noTr, origCandMemBodyF_noTr]

theorem origStepAtSF_noTr.{u} (n s : ChoraTerm) :
    noTr (origStepAtSF.{u} n s) = true := by
  simp [origStepAtSF, existsF, andF, noTr, stdNatF_noTr, origCandSetMatchF_noTr,
    finiteSumF_noTr]

/-! ## Length bounds -/

private theorem origFormAtUpdatedF_len_le_gen (kArg c a E : ChoraTerm)
    (z b l u p : ℕ)
    (hz : (zeroF (var 1)).len ≤ z)
    (hb : (isBlock1F (var 0)).len ≤ b)
    (hl : (isLayer12LikeF (var 0)).len ≤ l)
    (hu : (envUpdateF (liftTerm 2 E) (var 1) (liftTerm 2 a) (var 0)).len ≤ u)
    (hp : (origFormSatAtF .z (liftTerm 2 kArg) (liftTerm 2 c) (var 0)).len ≤ p) :
    (origFormAtUpdatedF kArg c a E).len ≤ z + b + l + u + p + 20 := by
  unfold origFormAtUpdatedF
  simp only [existsF_len, andF_len]
  omega

theorem origFormAtUpdatedF_len_le (kArg c a E : ChoraTerm) :
    (origFormAtUpdatedF kArg c a E).len ≤
      100000000000000 * ((encodeChoraTerm kArg).length + (encodeChoraTerm c).length +
        (encodeChoraTerm a).length + (encodeChoraTerm E).length + 10) := by
  have hz : (zeroF (var 1)).len ≤ 200 := by
    have h := zeroF_len_le (var 1)
    rw [var_len 1] at h
    omega
  have hb : (isBlock1F (var 0)).len ≤ 10200000 := by
    have h := isBlock1F_len_le (var 0)
    rw [var_len 0] at h
    omega
  have hl : (isLayer12LikeF (var 0)).len ≤ 10200000 := by
    have h := isLayer12LikeF_len_le (var 0)
    rw [var_len 0] at h
    omega
  have hu : (envUpdateF (liftTerm 2 E) (var 1) (liftTerm 2 a) (var 0)).len ≤
      10000000000000 * ((encodeChoraTerm kArg).length + (encodeChoraTerm c).length +
        (encodeChoraTerm a).length + (encodeChoraTerm E).length + 10) := by
    have h := envUpdateF_len_le (liftTerm 2 E) (var 1) (liftTerm 2 a) (var 0)
    have hE := liftTerm_len_le 2 E
    have ha := liftTerm_len_le 2 a
    rw [var_len 1, var_len 0] at h
    refine le_trans h ?_
    omega
  have hp : (origFormSatAtF .z (liftTerm 2 kArg) (liftTerm 2 c) (var 0)).len ≤
      10000000000000 * ((encodeChoraTerm kArg).length + (encodeChoraTerm c).length +
        (encodeChoraTerm a).length + (encodeChoraTerm E).length + 10) := by
    have h := origFormSatAtF_len_le .z (liftTerm 2 kArg) (liftTerm 2 c) (var 0)
    have hk := liftTerm_len_le 2 kArg
    have hc := liftTerm_len_le 2 c
    rw [var_len 0] at h
    simp only [ChoraIndex.toNat] at h
    refine le_trans h ?_
    omega
  refine le_trans (origFormAtUpdatedF_len_le_gen kArg c a E 200 10200000 10200000
    (10000000000000 * ((encodeChoraTerm kArg).length + (encodeChoraTerm c).length +
      (encodeChoraTerm a).length + (encodeChoraTerm E).length + 10))
    (10000000000000 * ((encodeChoraTerm kArg).length + (encodeChoraTerm c).length +
      (encodeChoraTerm a).length + (encodeChoraTerm E).length + 10)) hz hb hl hu hp) ?_
  omega

private theorem origDefCheckBodyF_len_le_gen (kArg c m a E : ChoraTerm)
    (f e : ℕ)
    (hf : (origFormAtUpdatedF kArg c a E).len ≤ f)
    (he : (ChoraFormula.e a m).len ≤ e) :
    (origDefCheckBodyF kArg c m a E).len ≤ f + f + e + e + 20 := by
  unfold origDefCheckBodyF
  simp only [iffF_len]
  omega

theorem origDefCheckBodyF_len_le (kArg c m a E : ChoraTerm) :
    (origDefCheckBodyF kArg c m a E).len ≤
      1000000000000000 * ((encodeChoraTerm kArg).length + (encodeChoraTerm c).length +
        (encodeChoraTerm m).length + (encodeChoraTerm a).length +
        (encodeChoraTerm E).length + 10) := by
  have hf : (origFormAtUpdatedF kArg c a E).len ≤
      100000000000000 * ((encodeChoraTerm kArg).length + (encodeChoraTerm c).length +
        (encodeChoraTerm m).length + (encodeChoraTerm a).length +
        (encodeChoraTerm E).length + 10) := by
    have h := origFormAtUpdatedF_len_le kArg c a E
    refine le_trans h ?_
    omega
  have he : (ChoraFormula.e a m).len ≤
      (encodeChoraTerm kArg).length + (encodeChoraTerm c).length +
        (encodeChoraTerm m).length + (encodeChoraTerm a).length +
        (encodeChoraTerm E).length + 10 := by
    rw [eqF_len]
    omega
  refine le_trans (origDefCheckBodyF_len_le_gen kArg c m a E
    (100000000000000 * ((encodeChoraTerm kArg).length + (encodeChoraTerm c).length +
      (encodeChoraTerm m).length + (encodeChoraTerm a).length +
      (encodeChoraTerm E).length + 10))
    ((encodeChoraTerm kArg).length + (encodeChoraTerm c).length +
      (encodeChoraTerm m).length + (encodeChoraTerm a).length +
      (encodeChoraTerm E).length + 10) hf he) ?_
  omega

private theorem origDefAllAF_len_le_gen (kArg u c m E : ChoraTerm)
    (b h q : ℕ)
    (hb : (baseF (var 0)).len ≤ b)
    (hh : (ChoraFormula.m (var 0) (liftTerm 1 u)).len ≤ h)
    (hq : (origDefCheckBodyF (liftTerm 1 kArg) (liftTerm 1 c) (liftTerm 1 m)
      (var 0) (liftTerm 1 E)).len ≤ q) :
    (origDefAllAF kArg u c m E).len ≤ b + h + q + 20 := by
  unfold origDefAllAF
  simp only [forallF_len, impF_len, andF_len]
  omega

theorem origDefAllAF_len_le (kArg u c m E : ChoraTerm) :
    (origDefAllAF kArg u c m E).len ≤
      10000000000000000 * ((encodeChoraTerm kArg).length + (encodeChoraTerm u).length +
        (encodeChoraTerm c).length + (encodeChoraTerm m).length +
        (encodeChoraTerm E).length + 10) := by
  have hb : (baseF (var 0)).len ≤ 108 := by
    have h := baseF_len_le (var 0)
    rw [var_len 0] at h
    omega
  have hh : (ChoraFormula.m (var 0) (liftTerm 1 u)).len ≤
      (encodeChoraTerm kArg).length + (encodeChoraTerm u).length +
        (encodeChoraTerm c).length + (encodeChoraTerm m).length +
        (encodeChoraTerm E).length + 10 := by
    rw [memF_len]
    have hu := liftTerm_len_le 1 u
    rw [var_len 0]
    omega
  have hq : (origDefCheckBodyF (liftTerm 1 kArg) (liftTerm 1 c) (liftTerm 1 m)
      (var 0) (liftTerm 1 E)).len ≤
      1000000000000000 * ((encodeChoraTerm kArg).length + (encodeChoraTerm u).length +
        (encodeChoraTerm c).length + (encodeChoraTerm m).length +
        (encodeChoraTerm E).length + 20) := by
    have h := origDefCheckBodyF_len_le (liftTerm 1 kArg) (liftTerm 1 c) (liftTerm 1 m)
      (var 0) (liftTerm 1 E)
    have hk := liftTerm_len_le 1 kArg
    have hc := liftTerm_len_le 1 c
    have hm := liftTerm_len_le 1 m
    have hE := liftTerm_len_le 1 E
    rw [var_len 0] at h
    refine le_trans h ?_
    omega
  refine le_trans (origDefAllAF_len_le_gen kArg u c m E 108
    ((encodeChoraTerm kArg).length + (encodeChoraTerm u).length +
      (encodeChoraTerm c).length + (encodeChoraTerm m).length +
      (encodeChoraTerm E).length + 10)
    (1000000000000000 * ((encodeChoraTerm kArg).length + (encodeChoraTerm u).length +
      (encodeChoraTerm c).length + (encodeChoraTerm m).length +
      (encodeChoraTerm E).length + 20)) hb hh hq) ?_
  omega

private theorem origDefAllEF_len_le_gen (kArg u c m : ChoraTerm)
    (g a : ℕ)
    (hg : (isTotalFuncEnvInUF (liftTerm 1 u) (var 0)).len ≤ g)
    (ha : (origDefAllAF (liftTerm 1 kArg) (liftTerm 1 u) (liftTerm 1 c)
      (liftTerm 1 m) (var 0)).len ≤ a) :
    (origDefAllEF kArg u c m).len ≤ g + a + 20 := by
  unfold origDefAllEF
  simp only [forallF_len, impF_len]
  omega

theorem origDefAllEF_len_le (kArg u c m : ChoraTerm) :
    (origDefAllEF kArg u c m).len ≤
      100000000000000000 * ((encodeChoraTerm kArg).length + (encodeChoraTerm u).length +
        (encodeChoraTerm c).length + (encodeChoraTerm m).length + 10) := by
  have hk1 := one_le_encodeChoraTerm_len kArg
  have hu1 := one_le_encodeChoraTerm_len u
  have hc1 := one_le_encodeChoraTerm_len c
  have hm1 := one_le_encodeChoraTerm_len m
  have hg : (isTotalFuncEnvInUF (liftTerm 1 u) (var 0)).len ≤
      10000000000 * ((encodeChoraTerm kArg).length + (encodeChoraTerm u).length +
        (encodeChoraTerm c).length + (encodeChoraTerm m).length + 10) := by
    have h := isTotalFuncEnvInUF_len_le (liftTerm 1 u) (var 0)
    have hu := liftTerm_len_le 1 u
    rw [var_len 0] at h
    refine le_trans h ?_
    omega
  have ha : (origDefAllAF (liftTerm 1 kArg) (liftTerm 1 u) (liftTerm 1 c)
      (liftTerm 1 m) (var 0)).len ≤
      10000000000000000 * ((encodeChoraTerm kArg).length + (encodeChoraTerm u).length +
        (encodeChoraTerm c).length + (encodeChoraTerm m).length + 20) := by
    have h := origDefAllAF_len_le (liftTerm 1 kArg) (liftTerm 1 u) (liftTerm 1 c)
      (liftTerm 1 m) (var 0)
    have hk := liftTerm_len_le 1 kArg
    have hu := liftTerm_len_le 1 u
    have hc := liftTerm_len_le 1 c
    have hm := liftTerm_len_le 1 m
    rw [var_len 0] at h
    refine le_trans h ?_
    omega
  refine le_trans (origDefAllEF_len_le_gen kArg u c m
    (10000000000 * ((encodeChoraTerm kArg).length + (encodeChoraTerm u).length +
      (encodeChoraTerm c).length + (encodeChoraTerm m).length + 10))
    (10000000000000000 * ((encodeChoraTerm kArg).length + (encodeChoraTerm u).length +
      (encodeChoraTerm c).length + (encodeChoraTerm m).length + 20)) hg ha) ?_
  omega
