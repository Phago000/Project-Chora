/-
Copyright (c) 2026 Project Chora. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Project Chora
-/
module
public import Chora.OrigSatTermClauses
public import Chora.OrigStepLenBody
/-!
# Coarse length bounds for the term code-shape helpers

Constant `10 ^ k` bounds for the term clause code-shape helpers over Worker 1's
public numeric bounds, using only linear natural-number `omega`.
-/
set_option linter.style.longLine false
set_option linter.unusedSimpArgs false
set_option linter.style.multiGoal false
set_option linter.style.numericProjections false
set_option linter.longDeclaration false
set_option linter.unusedVariables false
@[expose] public section

universe u


/-! ## Code-shape helpers -/

theorem origCodeHeadConcatF_len_le {R : ℕ → ℕ → ℕ → Prop} (r : ChoraRel3.{u} R)
    (i a argsCode code : ChoraTerm)
    (hC : r.C ≤ 10 ^ 50) (hK : r.K ≤ 10 ^ 50)
    (hi : (encodeChoraTerm i).length ≤ 48) (ha : (encodeChoraTerm a).length ≤ 48)
    (hargs : (encodeChoraTerm argsCode).length ≤ 60)
    (hcode : (encodeChoraTerm code).length ≤ 60) :
    (origCodeHeadConcatF.{u} r i a argsCode code).len ≤ 10 ^ 54 := by
  unfold origCodeHeadConcatF
  simp only [existsF_len, andF_len]
  have hsI := stdNatF_len_le (liftTerm 1 i)
  have hsA := stdNatF_len_le (liftTerm 1 a)
  have hs0 := stdNatF_len_le (var 0)
  have li := liftTerm_len_le 1 i
  have la := liftTerm_len_le 1 a
  have l0 := var_len 0
  have h1 := origSyntaxSymIdx2F_len_le_num r (liftTerm 1 i) (liftTerm 1 a) (var 0) hC hK
    (by have := liftTerm_len_le 1 i; omega)
    (by have := liftTerm_len_le 1 a; omega)
    (by rw [var_len 0]; omega)
  have h2 := origSeqConcatF_len_le_num (var 0) (liftTerm 1 argsCode) (liftTerm 1 code)
    (by have := liftTerm_len_le 1 argsCode; have := liftTerm_len_le 1 code; rw [var_len 0]; omega)
  omega

theorem origCodeFuncF_len_le (f arity argsCode code : ChoraTerm)
    (hf : (encodeChoraTerm f).length ≤ 48) (ha : (encodeChoraTerm arity).length ≤ 48)
    (hargs : (encodeChoraTerm argsCode).length ≤ 60)
    (hcode : (encodeChoraTerm code).length ≤ 60) :
    (origCodeFuncF.{u} f arity argsCode code).len ≤ 10 ^ 54 := by
  have hCK : origSymFuncR.{u}.C ≤ 10 ^ 50 ∧ origSymFuncR.{u}.K ≤ 10 ^ 50 :=
    origSymFuncR_CK
  exact origCodeHeadConcatF_len_le origSymFuncR f arity argsCode code hCK.1 hCK.2 hf ha hargs hcode

theorem origCodeRelF_len_le (r arity argsCode code : ChoraTerm)
    (hr : (encodeChoraTerm r).length ≤ 48) (ha : (encodeChoraTerm arity).length ≤ 48)
    (hargs : (encodeChoraTerm argsCode).length ≤ 60)
    (hcode : (encodeChoraTerm code).length ≤ 60) :
    (origCodeRelF.{u} r arity argsCode code).len ≤ 10 ^ 54 := by
  have hCK : origSymRelR.{u}.C ≤ 10 ^ 50 ∧ origSymRelR.{u}.K ≤ 10 ^ 50 :=
    origSymRelR_CK
  exact origCodeHeadConcatF_len_le origSymRelR r arity argsCode code hCK.1 hCK.2 hr ha hargs hcode

theorem origCodeFuncShapeKindF_len_le (useTheta : Bool) (kind argsCode code : ChoraTerm)
    (hk : (encodeChoraTerm kind).length ≤ 55) (ha : (encodeChoraTerm argsCode).length ≤ 55)
    (hc : (encodeChoraTerm code).length ≤ 55) :
    (origCodeFuncShapeKindF.{u} useTheta kind argsCode code).len ≤ 10 ^ 60 := by
  unfold origCodeFuncShapeKindF
  simp only [existsF_len, andF_len]
  have h1 := origSyntaxGenF_len_le_num useTheta (liftTerm 2 kind) (liftTerm 2 argsCode) (var 1)
    (by have := liftTerm_len_le 2 kind; omega)
    (by have := liftTerm_len_le 2 argsCode; omega)
    (by rw [var_len 1]; omega)
  have h2 := origCodeFuncF_len_le (var 0) (var 1) (liftTerm 2 argsCode) (liftTerm 2 code)
    (by rw [var_len 0]; omega) (by rw [var_len 1]; omega)
    (by have := liftTerm_len_le 2 argsCode; omega)
    (by have := liftTerm_len_le 2 code; omega)
  have hf : (stdNatF (var 1)).len ≤ 1520 := by
    have := stdNatF_len_le (var 1); rw [var_len 1] at this; omega
  omega

theorem origCodeFuncShapeF_len_le (useTheta : Bool) (argsCode code : ChoraTerm)
    (ha : (encodeChoraTerm argsCode).length ≤ 50)
    (hc : (encodeChoraTerm code).length ≤ 50) :
    (origCodeFuncShapeF.{u} useTheta argsCode code).len ≤ 10 ^ 61 := by
  unfold origCodeFuncShapeF
  simp only [existsF_len, andF_len]
  have hk := origCodeFuncShapeKindF_len_le useTheta (var 0) (liftTerm 1 argsCode) (liftTerm 1 code)
    (by rw [var_len 0]; omega)
    (by have := liftTerm_len_le 1 argsCode; omega)
    (by have := liftTerm_len_le 1 code; omega)
  have hc1 := constNatF_len_le 1 (var 0)
  have hc1' : (constNatF 1 (var 0)).len ≤ 600 := by
    have := constNatF_len_le 1 (var 0); rw [var_len 0] at this; omega
  omega

theorem origCodeRelShapeKindF_len_le (useTheta : Bool) (kind argsCode code : ChoraTerm)
    (hk : (encodeChoraTerm kind).length ≤ 55) (ha : (encodeChoraTerm argsCode).length ≤ 55)
    (hc : (encodeChoraTerm code).length ≤ 55) :
    (origCodeRelShapeKindF.{u} useTheta kind argsCode code).len ≤ 10 ^ 60 := by
  unfold origCodeRelShapeKindF
  simp only [existsF_len, andF_len]
  have h1 := origSyntaxGenF_len_le_num useTheta (liftTerm 2 kind) (liftTerm 2 argsCode) (var 1)
    (by have := liftTerm_len_le 2 kind; omega)
    (by have := liftTerm_len_le 2 argsCode; omega)
    (by rw [var_len 1]; omega)
  have h2 := origCodeRelF_len_le (var 0) (var 1) (liftTerm 2 argsCode) (liftTerm 2 code)
    (by rw [var_len 0]; omega) (by rw [var_len 1]; omega)
    (by have := liftTerm_len_le 2 argsCode; omega)
    (by have := liftTerm_len_le 2 code; omega)
  have hf : (stdNatF (var 1)).len ≤ 1520 := by
    have := stdNatF_len_le (var 1); rw [var_len 1] at this; omega
  omega

theorem origCodeRelShapeF_len_le (useTheta : Bool) (argsCode code : ChoraTerm)
    (ha : (encodeChoraTerm argsCode).length ≤ 50)
    (hc : (encodeChoraTerm code).length ≤ 50) :
    (origCodeRelShapeF.{u} useTheta argsCode code).len ≤ 10 ^ 61 := by
  unfold origCodeRelShapeF
  simp only [existsF_len, andF_len]
  have hk := origCodeRelShapeKindF_len_le useTheta (var 0) (liftTerm 1 argsCode) (liftTerm 1 code)
    (by rw [var_len 0]; omega)
    (by have := liftTerm_len_le 1 argsCode; omega)
    (by have := liftTerm_len_le 1 code; omega)
  have hc1 := constNatF_len_le 1 (var 0)
  have hc1' : (constNatF 1 (var 0)).len ≤ 600 := by
    have := constNatF_len_le 1 (var 0); rw [var_len 0] at this; omega
  omega

theorem origCodePre2F_len_le {R₁ R₂ : ℕ → Prop}
    (r₁ : ChoraRel1.{u} R₁) (r₂ : ChoraRel1.{u} R₂) (pre : ChoraTerm)
    (h1C : r₁.C ≤ 10 ^ 50) (h1K : r₁.K ≤ 10 ^ 50)
    (h2C : r₂.C ≤ 10 ^ 50) (h2K : r₂.K ≤ 10 ^ 50)
    (hpre : (encodeChoraTerm pre).length ≤ 60) :
    (origCodePre2F.{u} r₁ r₂ pre).len ≤ 10 ^ 53 := by
  unfold origCodePre2F
  simp only [existsF_len, andF_len]
  have hs1 := stdNatF_len_le (var 1)
  have hs0 := stdNatF_len_le (var 0)
  have lv1 := var_len 1
  have lv0 := var_len 0
  have ha := origSyntaxSymAtF_len_le_num r₁ (var 1) h1C h1K (by rw [var_len 1]; omega)
  have hb := origSyntaxSymAtF_len_le_num r₂ (var 0) h2C h2K (by rw [var_len 0]; omega)
  have hc := origSeqConcatF_len_le_num (var 1) (var 0) (liftTerm 2 pre)
    (by have := liftTerm_len_le 2 pre; rw [var_len 1, var_len 0]; omega)
  omega

theorem origCodeWrapSymF_len_le {R₁ R₂ R₃ : ℕ → Prop}
    (r₁ : ChoraRel1.{u} R₁) (r₂ : ChoraRel1.{u} R₂) (r₃ : ChoraRel1.{u} R₃)
    (t code : ChoraTerm)
    (h1C : r₁.C ≤ 10 ^ 50) (h1K : r₁.K ≤ 10 ^ 50)
    (h2C : r₂.C ≤ 10 ^ 50) (h2K : r₂.K ≤ 10 ^ 50)
    (h3C : r₃.C ≤ 10 ^ 50) (h3K : r₃.K ≤ 10 ^ 50)
    (ht : (encodeChoraTerm t).length ≤ 60)
    (hc : (encodeChoraTerm code).length ≤ 60) :
    (origCodeWrapSymF.{u} r₁ r₂ r₃ t code).len ≤ 10 ^ 54 := by
  unfold origCodeWrapSymF
  simp only [existsF_len, andF_len]
  have hs1 := stdNatF_len_le (var 1)
  have hs0 := stdNatF_len_le (var 0)
  have lv1 := var_len 1
  have lv0 := var_len 0
  have hp := origCodePre2F_len_le r₁ r₂ (var 1) h1C h1K h2C h2K (by rw [var_len 1]; omega)
  have hs := origSyntaxSymAtF_len_le_num r₃ (var 0) h3C h3K (by rw [var_len 0]; omega)
  have hcat := origSeqConcat3F_len_le_num (var 1) (liftTerm 2 t) (var 0) (liftTerm 2 code)
    (by rw [var_len 1]; omega)
    (by have := liftTerm_len_le 2 t; omega)
    (by rw [var_len 0]; omega)
    (by have := liftTerm_len_le 2 code; omega)
  omega

theorem origCodeUnivF_len_le (t code : ChoraTerm)
    (ht : (encodeChoraTerm t).length ≤ 60)
    (hc : (encodeChoraTerm code).length ≤ 60) :
    (origCodeUnivF.{u} t code).len ≤ 10 ^ 54 := by
  have a : origSymUnivR.{u}.C ≤ 10 ^ 50 ∧ origSymUnivR.{u}.K ≤ 10 ^ 50 := origSymUnivR_CK
  have b : origSymLpR.{u}.C ≤ 10 ^ 50 ∧ origSymLpR.{u}.K ≤ 10 ^ 50 := origSymLpR_CK
  have c : origSymRpR.{u}.C ≤ 10 ^ 50 ∧ origSymRpR.{u}.K ≤ 10 ^ 50 := origSymRpR_CK
  exact origCodeWrapSymF_len_le origSymUnivR origSymLpR origSymRpR t code
    a.1 a.2 b.1 b.2 c.1 c.2 ht hc

theorem origCodeThetaF_len_le (t code : ChoraTerm)
    (ht : (encodeChoraTerm t).length ≤ 60)
    (hc : (encodeChoraTerm code).length ≤ 60) :
    (origCodeThetaF.{u} t code).len ≤ 10 ^ 54 := by
  have a : origSymThetaR.{u}.C ≤ 10 ^ 50 ∧ origSymThetaR.{u}.K ≤ 10 ^ 50 := origSymThetaR_CK
  have b : origSymLpR.{u}.C ≤ 10 ^ 50 ∧ origSymLpR.{u}.K ≤ 10 ^ 50 := origSymLpR_CK
  have c : origSymRpR.{u}.C ≤ 10 ^ 50 ∧ origSymRpR.{u}.K ≤ 10 ^ 50 := origSymRpR_CK
  exact origCodeWrapSymF_len_le origSymThetaR origSymLpR origSymRpR t code
    a.1 a.2 b.1 b.2 c.1 c.2 ht hc

theorem origSyntaxChildF_len_le (kc : ℕ) (useTheta : Bool) (c : ChoraTerm)
    (hkc : kc ≤ 2) (hc : (encodeChoraTerm c).length ≤ 60) :
    (origSyntaxChildF.{u} kc useTheta c).len ≤ 10 ^ 60 := by
  unfold origSyntaxChildF
  simp only [existsF_len, andF_len]
  have hgen := origSyntaxGenF_len_le_num useTheta (var 1) (liftTerm 2 c) (var 0)
    (by rw [var_len 1]; omega)
    (by have := liftTerm_len_le 2 c; omega)
    (by rw [var_len 0]; omega)
  have hc1 := constNatF_len_le kc (var 1)
  have hc0 := constNatF_len_le 0 (var 0)
  have l1 := var_len 1
  have l0 := var_len 0
  omega
