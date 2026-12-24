/-
Copyright (c) 2026 Project Chora. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Project Chora
-/
module
public import Chora.OrigStepLenHenkinAux
/-!
# Coarse numeric length bound for the object-language Henkin value formula

The valid branch contains the free-in closure through `origUnaryNoThetaF`; the
component bounds of `OrigStepLenHenkinAux` combine with the formula structure
of `OrigHenkinAtF`.
-/
set_option linter.style.longLine false
set_option linter.unusedSimpArgs false
set_option linter.style.multiGoal false
set_option linter.style.numericProjections false
set_option linter.longDeclaration false
@[expose] public section

private theorem origHenkinAtValidF_len_le_lin.{u} (kArg u fc w : ChoraTerm) :
    (origHenkinAtValidF.{u} kArg u fc w).len ≤
      10 ^ 73 * ((encodeChoraTerm kArg).length + (encodeChoraTerm u).length +
        (encodeChoraTerm fc).length + (encodeChoraTerm w).length + 100) := by
  unfold origHenkinAtValidF
  have h0 := var_len 0
  have h1 := var_len 1
  have hl := liftTerm_len_le 2 fc
  have hA : origValidA.len ≤ 2000 := by
    unfold origValidA
    have h' := stdNatF_len_le (var 1)
    rw [h1] at h'
    omega
  have hB : (origValidB fc).len ≤ 40 * (encodeChoraTerm fc).length + 1600 := by
    unfold origValidB
    have h' := stdNatF_len_le (liftTerm 2 fc)
    omega
  have hC : (origValidC.{u} fc).len ≤ 10 ^ 71 * ((encodeChoraTerm fc).length + 60) := by
    unfold origValidC
    have h' := origUnaryNoThetaF_len_le_lin.{u} (liftTerm 2 fc) (var 1)
    omega
  have hD : origValidD.len ≤ 200 := by
    unfold origValidD
    have h' := baseF_len_le (var 0)
    rw [h0] at h'
    omega
  have hE : (origValidE kArg u fc).len ≤
      10 ^ 72 * ((encodeChoraTerm kArg).length + (encodeChoraTerm u).length +
        (encodeChoraTerm fc).length + 60) := by
    unfold origValidE
    have h' := origHenkinAtWitnessF_len_le_lin (liftTerm 2 kArg) (liftTerm 2 u)
      (liftTerm 2 fc) (var 0)
    have hlk := liftTerm_len_le 2 kArg
    have hlu := liftTerm_len_le 2 u
    omega
  have hH : (origValidH w).len ≤ (encodeChoraTerm w).length + 10 := by
    unfold origValidH
    rw [hAtom_len]
    have h' := liftTerm_len_le 2 w
    omega
  simp only [existsF_len, andF_len]
  omega

private theorem origHenkinAtInvalidF_len_le_lin.{u} (kArg u fc w : ChoraTerm) :
    (origHenkinAtInvalidF.{u} kArg u fc w).len ≤
      10 ^ 73 * ((encodeChoraTerm kArg).length + (encodeChoraTerm u).length +
        (encodeChoraTerm fc).length + (encodeChoraTerm w).length + 100) := by
  unfold origHenkinAtInvalidF
  have h0 := var_len 0
  have hEx : (origUnaryNoThetaExistsF.{u} fc).len ≤
      10 ^ 72 * ((encodeChoraTerm fc).length + 60) := by
    unfold origUnaryNoThetaExistsF
    have h' := origUnaryNoThetaF_len_le_lin.{u} (liftTerm 1 fc) (var 0)
    have hlf1 := liftTerm_len_le 1 fc
    have hnc := stdNatF_len_le (var 0)
    have hnfc := stdNatF_len_le (liftTerm 1 fc)
    simp only [existsF_len, andF_len]
    omega
  have hnot : (notF (origUnaryNoThetaExistsF.{u} fc)).len ≤
      10 ^ 72 * ((encodeChoraTerm fc).length + 70) := by
    rw [notF_len]
    omega
  have hz : (zeroF w).len ≤ 6 * (encodeChoraTerm w).length + 140 := zeroF_len_le w
  simp only [andF_len]
  omega

theorem origHenkinAtF_len_le.{u} (kArg u fc w : ChoraTerm) :
    (origHenkinAtF.{u} kArg u fc w).len ≤
      10 ^ 75 * ((encodeChoraTerm kArg).length + (encodeChoraTerm u).length +
        (encodeChoraTerm fc).length + (encodeChoraTerm w).length + 10) + 10 ^ 75 := by
  unfold origHenkinAtF
  rw [orF_len]
  have hv := origHenkinAtValidF_len_le_lin.{u} kArg u fc w
  have hi := origHenkinAtInvalidF_len_le_lin.{u} kArg u fc w
  omega
