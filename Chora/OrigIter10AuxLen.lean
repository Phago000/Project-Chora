/-
Copyright (c) 2026 Project Chora. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Project Chora
-/
module
public import Chora.OrigIter10Aux
public import Chora.OrigStepDefLenAux
/-!
# Length bounds for the ten-step iteration

The numeric bound for `origIter10FromHyper10SF` is a pure composition of the
step bound with the fixed `hyper10` graph bound.
-/
set_option linter.style.longLine false
set_option linter.unusedSimpArgs false
set_option linter.style.multiGoal false
set_option linter.style.numericProjections false
set_option linter.longDeclaration false
@[expose] public section

private theorem origIter2AtSF_len_le_gen.{u} (a b : ChoraTerm)
    (h1 h2 : ℕ)
    (hh1 : (origStepAtSF.{u} (liftTerm 1 a) (var 0)).len ≤ h1)
    (hh2 : (origStepAtSF.{u} (var 0) (liftTerm 1 b)).len ≤ h2) :
    (origIter2AtSF.{u} a b).len ≤ h1 + h2 + 20 := by
  unfold origIter2AtSF
  simp only [existsF_len, andF_len]
  omega

theorem origIter2AtSF_len_le.{u} (a b : ChoraTerm) :
    (origIter2AtSF.{u} a b).len ≤
      10 ^ 77 * ((encodeChoraTerm a).length + (encodeChoraTerm b).length + 10) +
        10 ^ 77 := by
  have ha1 := one_le_encodeChoraTerm_len a
  have hb1 := one_le_encodeChoraTerm_len b
  have hla := liftTerm_len_le 1 a
  have hlb := liftTerm_len_le 1 b
  have h0 := var_len 0
  have h1 := origStepAtSF_len_le (liftTerm 1 a) (var 0)
  have h2 := origStepAtSF_len_le (var 0) (liftTerm 1 b)
  have hgen := origIter2AtSF_len_le_gen a b
    (10 ^ 75 * ((encodeChoraTerm (liftTerm 1 a)).length +
      (encodeChoraTerm (var 0)).length + 10) + 10 ^ 75)
    (10 ^ 75 * ((encodeChoraTerm (var 0)).length +
      (encodeChoraTerm (liftTerm 1 b)).length + 10) + 10 ^ 75)
    h1 h2
  refine le_trans hgen ?_
  omega

private theorem origIter4AtSF_len_le_gen.{u} (a b : ChoraTerm)
    (h1 h2 : ℕ)
    (hh1 : (origIter2AtSF.{u} (liftTerm 1 a) (var 0)).len ≤ h1)
    (hh2 : (origIter2AtSF.{u} (var 0) (liftTerm 1 b)).len ≤ h2) :
    (origIter4AtSF.{u} a b).len ≤ h1 + h2 + 20 := by
  unfold origIter4AtSF
  simp only [existsF_len, andF_len]
  omega

theorem origIter4AtSF_len_le.{u} (a b : ChoraTerm) :
    (origIter4AtSF.{u} a b).len ≤
      10 ^ 79 * ((encodeChoraTerm a).length + (encodeChoraTerm b).length + 10) +
        10 ^ 79 := by
  have ha1 := one_le_encodeChoraTerm_len a
  have hb1 := one_le_encodeChoraTerm_len b
  have hla := liftTerm_len_le 1 a
  have hlb := liftTerm_len_le 1 b
  have h0 := var_len 0
  have h1 := origIter2AtSF_len_le (liftTerm 1 a) (var 0)
  have h2 := origIter2AtSF_len_le (var 0) (liftTerm 1 b)
  have hgen := origIter4AtSF_len_le_gen a b
    (10 ^ 77 * ((encodeChoraTerm (liftTerm 1 a)).length +
      (encodeChoraTerm (var 0)).length + 10) + 10 ^ 77)
    (10 ^ 77 * ((encodeChoraTerm (var 0)).length +
      (encodeChoraTerm (liftTerm 1 b)).length + 10) + 10 ^ 77)
    h1 h2
  refine le_trans hgen ?_
  omega

private theorem origIter5AtSF_len_le_gen.{u} (a b : ChoraTerm)
    (h1 h2 : ℕ)
    (hh1 : (origIter4AtSF.{u} (liftTerm 1 a) (var 0)).len ≤ h1)
    (hh2 : (origStepAtSF.{u} (var 0) (liftTerm 1 b)).len ≤ h2) :
    (origIter5AtSF.{u} a b).len ≤ h1 + h2 + 20 := by
  unfold origIter5AtSF
  simp only [existsF_len, andF_len]
  omega

theorem origIter5AtSF_len_le.{u} (a b : ChoraTerm) :
    (origIter5AtSF.{u} a b).len ≤
      10 ^ 81 * ((encodeChoraTerm a).length + (encodeChoraTerm b).length + 10) +
        10 ^ 81 := by
  have ha1 := one_le_encodeChoraTerm_len a
  have hb1 := one_le_encodeChoraTerm_len b
  have hla := liftTerm_len_le 1 a
  have hlb := liftTerm_len_le 1 b
  have h0 := var_len 0
  have h1 := origIter4AtSF_len_le (liftTerm 1 a) (var 0)
  have h2 := origStepAtSF_len_le (var 0) (liftTerm 1 b)
  have hgen := origIter5AtSF_len_le_gen a b
    (10 ^ 79 * ((encodeChoraTerm (liftTerm 1 a)).length +
      (encodeChoraTerm (var 0)).length + 10) + 10 ^ 79)
    (10 ^ 75 * ((encodeChoraTerm (var 0)).length +
      (encodeChoraTerm (liftTerm 1 b)).length + 10) + 10 ^ 75)
    h1 h2
  refine le_trans hgen ?_
  omega

private theorem origIter10AtSF_len_le_gen.{u} (a b : ChoraTerm)
    (h1 h2 : ℕ)
    (hh1 : (origIter5AtSF.{u} (liftTerm 1 a) (var 0)).len ≤ h1)
    (hh2 : (origIter5AtSF.{u} (var 0) (liftTerm 1 b)).len ≤ h2) :
    (origIter10AtSF.{u} a b).len ≤ h1 + h2 + 20 := by
  unfold origIter10AtSF
  simp only [existsF_len, andF_len]
  omega

theorem origIter10AtSF_len_le.{u} (a b : ChoraTerm) :
    (origIter10AtSF.{u} a b).len ≤
      10 ^ 83 * ((encodeChoraTerm a).length + (encodeChoraTerm b).length + 10) +
        10 ^ 83 := by
  have ha1 := one_le_encodeChoraTerm_len a
  have hb1 := one_le_encodeChoraTerm_len b
  have hla := liftTerm_len_le 1 a
  have hlb := liftTerm_len_le 1 b
  have h0 := var_len 0
  have h1 := origIter5AtSF_len_le (liftTerm 1 a) (var 0)
  have h2 := origIter5AtSF_len_le (var 0) (liftTerm 1 b)
  have hgen := origIter10AtSF_len_le_gen a b
    (10 ^ 81 * ((encodeChoraTerm (liftTerm 1 a)).length +
      (encodeChoraTerm (var 0)).length + 10) + 10 ^ 81)
    (10 ^ 81 * ((encodeChoraTerm (var 0)).length +
      (encodeChoraTerm (liftTerm 1 b)).length + 10) + 10 ^ 81)
    h1 h2
  refine le_trans hgen ?_
  omega

private theorem origIter10FromHyper10SF_len_le_gen.{u} (res : ChoraTerm)
    (h1 h2 : ℕ)
    (hh1 : (hyper10AtF (var 0)).len ≤ h1)
    (hh2 : (origIter10AtSF.{u} (var 0) (liftTerm 1 res)).len ≤ h2) :
    (origIter10FromHyper10SF.{u} res).len ≤ h1 + h2 + 20 := by
  unfold origIter10FromHyper10SF
  simp only [existsF_len, andF_len]
  omega

theorem origIter10FromHyper10SF_len_le.{u} (res : ChoraTerm) :
    (origIter10FromHyper10SF.{u} res).len ≤
      10 ^ 85 * ((encodeChoraTerm res).length + 10) + 10 ^ 85 := by
  have hr1 := one_le_encodeChoraTerm_len res
  have hlr := liftTerm_len_le 1 res
  have h0 := var_len 0
  have h1 := hyper10AtF_len_le (var 0)
  have h2 := origIter10AtSF_len_le (var 0) (liftTerm 1 res)
  have hgen := origIter10FromHyper10SF_len_le_gen res
    (1000000000 * ((encodeChoraTerm (var 0)).length + 40))
    (10 ^ 83 * ((encodeChoraTerm (var 0)).length +
      (encodeChoraTerm (liftTerm 1 res)).length + 10) + 10 ^ 83)
    h1 h2
  refine le_trans hgen ?_
  omega
