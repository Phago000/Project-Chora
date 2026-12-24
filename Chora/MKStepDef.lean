/-
Copyright (c) 2026 Project Chora. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Project Chora
-/
module
public import Chora.MKSatSem
/-! The object-language finite-budget MK hierarchy step. -/
set_option linter.style.longLine false
set_option linter.unusedSimpArgs false
set_option linter.style.multiGoal false
set_option linter.longDeclaration false
@[expose] public section
universe u
def mkDefBodyF (lvl fc k E0 : ChoraTerm) : ChoraFormula :=
  forallF (impF (baseF (var 0))
    (iffF
      (mkFormSatF (liftTerm 1 lvl) (liftTerm 1 fc) (var 0) (liftTerm 1 E0))
      (.e (var 0) (liftTerm 1 k))))
def mkDefAtSF (lvl fc k : ChoraTerm) : ChoraFormula :=
  existsF (andF (isBlock1F (var 0))
    (andF (isLayer12LikeF (var 0))
      (andF (jointEnvEmptyF (var 0))
        (mkDefBodyF (liftTerm 1 lvl) (liftTerm 1 fc)
          (liftTerm 1 k) (var 0)))))
def mkCandAtSF (lvl n k : ChoraTerm) : ChoraFormula :=
  existsF (andF (stdNatF (var 0))
    (andF
      (mkValidClosedLenLeF (liftTerm 1 lvl) (var 0) (liftTerm 1 n))
      (mkDefAtSF (liftTerm 1 lvl) (var 0) (liftTerm 1 k))))
def mkHierPredF (lvl n y : ChoraTerm) : ChoraFormula :=
  existsF (andF (stdNatF (var 0))
    (andF (succF (var 0) (liftTerm 1 y))
      (orF (zeroF (var 0))
        (mkCandAtSF (liftTerm 1 lvl) (liftTerm 1 n) (var 0)))))
def mkHierUpperF (lvl n y : ChoraTerm) : ChoraFormula :=
  forallF (impF
    (andF (stdNatF (var 0))
      (mkCandAtSF (liftTerm 1 lvl) (liftTerm 1 n) (var 0)))
    (natLtF (var 0) (liftTerm 1 y)))
def mkHierAtSF (lvl n y : ChoraTerm) : ChoraFormula :=
  andF (stdNatF y)
    (andF (mkHierPredF lvl n y) (mkHierUpperF lvl n y))
theorem mkDefBodyF_wellScoped {dep : ℕ} {lvl fc k E0 : ChoraTerm}
    (hl : WellScopedChoraTerm dep lvl = true)
    (hf : WellScopedChoraTerm dep fc = true)
    (hk : WellScopedChoraTerm dep k = true)
    (hE : WellScopedChoraTerm dep E0 = true) :
    WellScopedChora dep 1 (mkDefBodyF lvl fc k E0) = true := by
  unfold mkDefBodyF
  apply forallF_wellScoped
  apply impF_wellScoped
  · exact wellScopedChora_mono_cd (Nat.zero_le 1)
      (baseF_wellScoped (wellScoped_var (d := dep + 1) (k := 0) (by omega)))
  apply iffF_wellScoped
  · exact mkFormSatF_wellScoped (wellScoped_liftTerm 1 hl)
      (wellScoped_liftTerm 1 hf)
      (wellScoped_var (d := dep + 1) (k := 0) (by omega))
      (wellScoped_liftTerm 1 hE)
  · exact wellScopedChora_mono_cd (Nat.zero_le 1)
      (by
        simpa [WellScopedChora] using And.intro
          (wellScoped_var (d := dep + 1) (k := 0) (by omega))
          (wellScoped_liftTerm 1 hk))
theorem mkDefAtSF_wellScoped {dep : ℕ} {lvl fc k : ChoraTerm}
    (hl : WellScopedChoraTerm dep lvl = true)
    (hf : WellScopedChoraTerm dep fc = true)
    (hk : WellScopedChoraTerm dep k = true) :
    WellScopedChora dep 1 (mkDefAtSF lvl fc k) = true := by
  unfold mkDefAtSF
  apply existsF_wellScoped
  apply andF_wellScoped
  · exact wellScopedChora_mono_cd (Nat.zero_le 1)
      (isBlock1F_wellScoped (wellScoped_var (d := dep + 1) (k := 0) (by omega)))
  apply andF_wellScoped
  · exact wellScopedChora_mono_cd (Nat.zero_le 1)
      (isLayer12LikeF_wellScoped (wellScoped_var (d := dep + 1) (k := 0) (by omega)))
  apply andF_wellScoped
  · exact wellScopedChora_mono_cd (Nat.zero_le 1)
      (jointEnvEmptyF_wellScoped (wellScoped_var (d := dep + 1) (k := 0) (by omega)))
  · exact mkDefBodyF_wellScoped (wellScoped_liftTerm 1 hl)
      (wellScoped_liftTerm 1 hf) (wellScoped_liftTerm 1 hk)
      (wellScoped_var (d := dep + 1) (k := 0) (by omega))
theorem mkCandAtSF_wellScoped {dep : ℕ} {lvl n k : ChoraTerm}
    (hl : WellScopedChoraTerm dep lvl = true)
    (hn : WellScopedChoraTerm dep n = true)
    (hk : WellScopedChoraTerm dep k = true) :
    WellScopedChora dep 1 (mkCandAtSF lvl n k) = true := by
  unfold mkCandAtSF
  apply existsF_wellScoped
  apply andF_wellScoped
  · exact wellScopedChora_mono_cd (Nat.zero_le 1)
      (stdNatF_wellScoped (wellScoped_var (d := dep + 1) (k := 0) (by omega)))
  apply andF_wellScoped
  · exact wellScopedChora_mono_cd (Nat.zero_le 1)
      (mkValidClosedLenLeF_wellScoped (wellScoped_liftTerm 1 hl)
        (wellScoped_var (d := dep + 1) (k := 0) (by omega))
        (wellScoped_liftTerm 1 hn))
  · exact mkDefAtSF_wellScoped (wellScoped_liftTerm 1 hl)
      (wellScoped_var (d := dep + 1) (k := 0) (by omega))
      (wellScoped_liftTerm 1 hk)
theorem mkHierPredF_wellScoped {dep : ℕ} {lvl n y : ChoraTerm}
    (hl : WellScopedChoraTerm dep lvl = true)
    (hn : WellScopedChoraTerm dep n = true)
    (hy : WellScopedChoraTerm dep y = true) :
    WellScopedChora dep 1 (mkHierPredF lvl n y) = true := by
  unfold mkHierPredF
  apply existsF_wellScoped
  apply andF_wellScoped
  · exact wellScopedChora_mono_cd (Nat.zero_le 1)
      (stdNatF_wellScoped (wellScoped_var (d := dep + 1) (k := 0) (by omega)))
  apply andF_wellScoped
  · exact wellScopedChora_mono_cd (Nat.zero_le 1)
      (succF_wellScoped (wellScoped_var (d := dep + 1) (k := 0) (by omega))
        (wellScoped_liftTerm 1 hy))
  · apply orF_wellScoped
    · exact wellScopedChora_mono_cd (Nat.zero_le 1)
        (zeroF_wellScoped (wellScoped_var (d := dep + 1) (k := 0) (by omega)))
    · exact mkCandAtSF_wellScoped (wellScoped_liftTerm 1 hl)
        (wellScoped_liftTerm 1 hn)
        (wellScoped_var (d := dep + 1) (k := 0) (by omega))
theorem mkHierUpperF_wellScoped {dep : ℕ} {lvl n y : ChoraTerm}
    (hl : WellScopedChoraTerm dep lvl = true)
    (hn : WellScopedChoraTerm dep n = true)
    (hy : WellScopedChoraTerm dep y = true) :
    WellScopedChora dep 1 (mkHierUpperF lvl n y) = true := by
  unfold mkHierUpperF
  apply forallF_wellScoped
  apply impF_wellScoped
  · apply andF_wellScoped
    · exact wellScopedChora_mono_cd (Nat.zero_le 1)
        (stdNatF_wellScoped (wellScoped_var (d := dep + 1) (k := 0) (by omega)))
    · exact mkCandAtSF_wellScoped (wellScoped_liftTerm 1 hl)
        (wellScoped_liftTerm 1 hn)
        (wellScoped_var (d := dep + 1) (k := 0) (by omega))
  · exact wellScopedChora_mono_cd (Nat.zero_le 1)
      (natLtF_wellScoped (wellScoped_var (d := dep + 1) (k := 0) (by omega))
        (wellScoped_liftTerm 1 hy))
theorem mkHierAtSF_wellScoped {dep : ℕ} {lvl n y : ChoraTerm}
    (hl : WellScopedChoraTerm dep lvl = true)
    (hn : WellScopedChoraTerm dep n = true)
    (hy : WellScopedChoraTerm dep y = true) :
    WellScopedChora dep 1 (mkHierAtSF lvl n y) = true := by
  unfold mkHierAtSF
  apply andF_wellScoped
  · exact wellScopedChora_mono_cd (Nat.zero_le 1) (stdNatF_wellScoped hy)
  apply andF_wellScoped
  · exact mkHierPredF_wellScoped hl hn hy
  · exact mkHierUpperF_wellScoped hl hn hy
theorem mkDefBodyF_noTr (lvl fc k E0 : ChoraTerm) :
    noTr (mkDefBodyF lvl fc k E0) = true := by
  unfold mkDefBodyF
  apply forallF_noTr
  apply impF_noTr
  · exact baseF_noTr _
  apply iffF_noTr
  · exact mkFormSatF_noTr _ _ _ _
  · rfl
theorem mkDefAtSF_noTr (lvl fc k : ChoraTerm) :
    noTr (mkDefAtSF lvl fc k) = true := by
  unfold mkDefAtSF
  apply existsF_noTr
  apply andF_noTr
  · exact isBlock1F_noTr _
  apply andF_noTr
  · exact isLayer12LikeF_noTr _
  apply andF_noTr
  · exact jointEnvEmptyF_noTr _
  · exact mkDefBodyF_noTr _ _ _ _
theorem mkCandAtSF_noTr (lvl n k : ChoraTerm) :
    noTr (mkCandAtSF lvl n k) = true := by
  unfold mkCandAtSF
  apply existsF_noTr
  apply andF_noTr
  · exact stdNatF_noTr _
  apply andF_noTr
  · exact mkValidClosedLenLeF_noTr _ _ _
  · exact mkDefAtSF_noTr _ _ _
theorem mkHierPredF_noTr (lvl n y : ChoraTerm) :
    noTr (mkHierPredF lvl n y) = true := by
  unfold mkHierPredF
  apply existsF_noTr
  apply andF_noTr
  · exact stdNatF_noTr _
  apply andF_noTr
  · exact succF_noTr _ _
  · apply orF_noTr
    · exact zeroF_noTr _
    · exact mkCandAtSF_noTr _ _ _
theorem mkHierUpperF_noTr (lvl n y : ChoraTerm) :
    noTr (mkHierUpperF lvl n y) = true := by
  unfold mkHierUpperF
  apply forallF_noTr
  apply impF_noTr
  · apply andF_noTr
    · exact stdNatF_noTr _
    · exact mkCandAtSF_noTr _ _ _
  · exact natLtF_noTr _ _
theorem mkHierAtSF_noTr (lvl n y : ChoraTerm) :
    noTr (mkHierAtSF lvl n y) = true := by
  unfold mkHierAtSF
  exact andF_noTr (stdNatF_noTr _)
    (andF_noTr (mkHierPredF_noTr _ _ _) (mkHierUpperF_noTr _ _ _))
def sdStepAtSF (n y : ChoraTerm) : ChoraFormula := mkHierAtSF n n y
theorem sdStepAtSF_wellScoped {dep : ℕ} {n y : ChoraTerm}
    (hn : WellScopedChoraTerm dep n = true)
    (hy : WellScopedChoraTerm dep y = true) :
    WellScopedChora dep 1 (sdStepAtSF n y) = true :=
  mkHierAtSF_wellScoped hn hn hy
theorem sdStepAtSF_noTr (n y : ChoraTerm) :
    noTr (sdStepAtSF n y) = true := mkHierAtSF_noTr n n y
theorem mkDefBodyF_len_le (lvl fc k E0 : ChoraTerm) :
    (mkDefBodyF lvl fc k E0).len ≤
      1000000000 * ((encodeChoraTerm lvl).length +
        (encodeChoraTerm fc).length + (encodeChoraTerm k).length +
        (encodeChoraTerm E0).length) + 10 ^ 20 := by
  have hs := mkFormSatF_len_le (liftTerm 1 lvl) (liftTerm 1 fc)
    (var 0) (liftTerm 1 E0)
  have he := eqF_len (var 0) (liftTerm 1 k)
  have hb := baseF_len_le (var 0)
  have hl := liftTerm_len_le 1 lvl
  have hf := liftTerm_len_le 1 fc
  have hk := liftTerm_len_le 1 k
  have hE := liftTerm_len_le 1 E0
  have hv := var_len 0
  unfold mkDefBodyF
  simp only [forallF_len, impF_len, iffF_len] at *
  omega
theorem mkDefAtSF_len_le (lvl fc k : ChoraTerm) :
    (mkDefAtSF lvl fc k).len ≤
      10000000000 * ((encodeChoraTerm lvl).length +
        (encodeChoraTerm fc).length + (encodeChoraTerm k).length) + 10 ^ 22 := by
  have hb := isBlock1F_len_le (var 0)
  have hly := isLayer12LikeF_len_le (var 0)
  have hem := jointEnvEmptyF_len_le (var 0)
  have hbody := mkDefBodyF_len_le (liftTerm 1 lvl) (liftTerm 1 fc)
    (liftTerm 1 k) (var 0)
  have hl := liftTerm_len_le 1 lvl
  have hf := liftTerm_len_le 1 fc
  have hk := liftTerm_len_le 1 k
  have hv := var_len 0
  unfold mkDefAtSF
  simp only [existsF_len, andF_len] at *
  omega
theorem mkCandAtSF_len_le (lvl n k : ChoraTerm) :
    (mkCandAtSF lvl n k).len ≤
      100000000000 * ((encodeChoraTerm lvl).length +
        (encodeChoraTerm n).length + (encodeChoraTerm k).length) + 10 ^ 23 := by
  have hv := mkValidClosedLenLeF_len_le (liftTerm 1 lvl) (var 0) (liftTerm 1 n)
  have hd := mkDefAtSF_len_le (liftTerm 1 lvl) (var 0) (liftTerm 1 k)
  have hs := stdNatF_len_le (var 0)
  have hl := liftTerm_len_le 1 lvl
  have hn := liftTerm_len_le 1 n
  have hk := liftTerm_len_le 1 k
  have h0 := var_len 0
  unfold mkCandAtSF
  simp only [existsF_len, andF_len] at *
  omega
theorem mkHierPredF_len_le (lvl n y : ChoraTerm) :
    (mkHierPredF lvl n y).len ≤
      1000000000000 * ((encodeChoraTerm lvl).length +
        (encodeChoraTerm n).length + (encodeChoraTerm y).length) + 10 ^ 24 := by
  have hs := stdNatF_len_le (var 0)
  have hsu := succF_len_le (var 0) (liftTerm 1 y)
  have hc := mkCandAtSF_len_le (liftTerm 1 lvl) (liftTerm 1 n) (var 0)
  have hz := zeroF_len_le (var 0)
  have hy := liftTerm_len_le 1 y
  have hl := liftTerm_len_le 1 lvl
  have hn := liftTerm_len_le 1 n
  have h0 := var_len 0
  unfold mkHierPredF
  simp only [existsF_len, andF_len, orF_len] at *
  omega
theorem mkHierUpperF_len_le (lvl n y : ChoraTerm) :
    (mkHierUpperF lvl n y).len ≤
      1000000000000 * ((encodeChoraTerm lvl).length +
        (encodeChoraTerm n).length + (encodeChoraTerm y).length) + 10 ^ 24 := by
  have hs := stdNatF_len_le (var 0)
  have hc := mkCandAtSF_len_le (liftTerm 1 lvl) (liftTerm 1 n) (var 0)
  have hlt := natLtF_len (var 0) (liftTerm 1 y)
  have hy := liftTerm_len_le 1 y
  have hl := liftTerm_len_le 1 lvl
  have hn := liftTerm_len_le 1 n
  have h0 := var_len 0
  unfold mkHierUpperF
  simp only [forallF_len, impF_len, andF_len] at *
  omega
theorem mkHierAtSF_len_le (lvl n y : ChoraTerm) :
    (mkHierAtSF lvl n y).len ≤
      10000000000000 * ((encodeChoraTerm lvl).length +
        (encodeChoraTerm n).length + (encodeChoraTerm y).length) + 10 ^ 25 := by
  have hs := stdNatF_len_le y
  have hp := mkHierPredF_len_le lvl n y
  have hu := mkHierUpperF_len_le lvl n y
  unfold mkHierAtSF
  simp only [andF_len] at *
  omega
theorem sdStepAtSF_len_le (n y : ChoraTerm) :
    (sdStepAtSF n y).len ≤
      20000000000000 * (encodeChoraTerm n).length +
        10000000000000 * (encodeChoraTerm y).length + 10 ^ 25 := by
  have h := mkHierAtSF_len_le n n y
  dsimp only [sdStepAtSF]
  omega
