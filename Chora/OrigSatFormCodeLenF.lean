/-
Copyright (c) 2026 Project Chora. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Project Chora
-/
module
public import Chora.OrigSatFormClauses
public import Chora.OrigStepLenBody
public import Chora.OrigSatTermCodeLenF
/-!
# Coarse length bounds for the formula code-shape helpers

Constant `10 ^ k` bounds for the formula clause code-shape helpers over
Worker 1's public numeric bounds, using only linear natural-number `omega`.
-/
set_option linter.style.longLine false
set_option linter.unusedSimpArgs false
set_option linter.style.multiGoal false
set_option linter.style.numericProjections false
set_option linter.longDeclaration false
set_option linter.unusedVariables false
@[expose] public section

universe u

theorem origCodeBotF_len_le (code : ChoraTerm)
    (hc : (encodeChoraTerm code).length ≤ 50) :
    (origCodeBotF.{u} code).len ≤ 10 ^ 52 := by
  have h : origSymBotR.{u}.C ≤ 10 ^ 50 ∧ origSymBotR.{u}.K ≤ 10 ^ 50 := origSymBotR_CK
  exact origSyntaxSymAtF_len_le_num origSymBotR code h.1 h.2 hc

theorem origCodeBinTailF_len_le {Rpost : ℕ → Prop} (rpost : ChoraRel1.{u} Rpost)
    (pre mid p q code : ChoraTerm)
    (hC : rpost.C ≤ 10 ^ 50) (hK : rpost.K ≤ 10 ^ 50)
    (hpre : (encodeChoraTerm pre).length ≤ 55)
    (hmid : (encodeChoraTerm mid).length ≤ 55)
    (hp : (encodeChoraTerm p).length ≤ 55)
    (hq : (encodeChoraTerm q).length ≤ 55)
    (hc : (encodeChoraTerm code).length ≤ 55) :
    (origCodeBinTailF.{u} rpost pre mid p q code).len ≤ 10 ^ 53 := by
  unfold origCodeBinTailF
  simp only [existsF_len, andF_len]
  have hs := origSyntaxSymAtF_len_le_num rpost (var 0) hC hK (by rw [var_len 0]; omega)
  have hcat := origSyntaxCat5F_len_le_num (liftTerm 1 pre) (liftTerm 1 p)
    (liftTerm 1 mid) (liftTerm 1 q) (var 0) (liftTerm 1 code)
    (by have := liftTerm_len_le 1 pre; omega)
    (by have := liftTerm_len_le 1 p; omega)
    (by have := liftTerm_len_le 1 mid; omega)
    (by have := liftTerm_len_le 1 q; omega)
    (by rw [var_len 0]; omega)
    (by have := liftTerm_len_le 1 code; omega)
  have hstd := stdNatF_len_le (var 0)
  rw [var_len 0] at hstd
  omega

theorem origCodeBinF_len_le {Rpre Rmid Rpost : ℕ → Prop}
    (rpre : ChoraRel1.{u} Rpre) (rmid : ChoraRel1.{u} Rmid) (rpost : ChoraRel1.{u} Rpost)
    (p q code : ChoraTerm)
    (hpreC : rpre.C ≤ 10 ^ 50) (hpreK : rpre.K ≤ 10 ^ 50)
    (hmidC : rmid.C ≤ 10 ^ 50) (hmidK : rmid.K ≤ 10 ^ 50)
    (hpostC : rpost.C ≤ 10 ^ 50) (hpostK : rpost.K ≤ 10 ^ 50)
    (hp : (encodeChoraTerm p).length ≤ 50)
    (hq : (encodeChoraTerm q).length ≤ 50)
    (hc : (encodeChoraTerm code).length ≤ 50) :
    (origCodeBinF.{u} rpre rmid rpost p q code).len ≤ 10 ^ 54 := by
  unfold origCodeBinF
  simp only [existsF_len, andF_len]
  have h1 := origSyntaxSymAtF_len_le_num rpre (var 1) hpreC hpreK (by rw [var_len 1]; omega)
  have h2 := origSyntaxSymAtF_len_le_num rmid (var 0) hmidC hmidK (by rw [var_len 0]; omega)
  have h3 := origCodeBinTailF_len_le rpost (var 1) (var 0) (liftTerm 2 p) (liftTerm 2 q)
    (liftTerm 2 code) hpostC hpostK
    (by rw [var_len 1]; omega)
    (by rw [var_len 0]; omega)
    (by have := liftTerm_len_le 2 p; omega)
    (by have := liftTerm_len_le 2 q; omega)
    (by have := liftTerm_len_le 2 code; omega)
  have hs1 := stdNatF_len_le (var 1)
  rw [var_len 1] at hs1
  have hs0 := stdNatF_len_le (var 0)
  rw [var_len 0] at hs0
  omega

theorem origCodeInfixF_len_le {Rmid : ℕ → Prop} (rmid : ChoraRel1.{u} Rmid)
    (p q code : ChoraTerm)
    (hmidC : rmid.C ≤ 10 ^ 50) (hmidK : rmid.K ≤ 10 ^ 50)
    (hp : (encodeChoraTerm p).length ≤ 50)
    (hq : (encodeChoraTerm q).length ≤ 50)
    (hc : (encodeChoraTerm code).length ≤ 50) :
    (origCodeInfixF.{u} rmid p q code).len ≤ 10 ^ 54 := by
  unfold origCodeInfixF
  simp only [existsF_len, andF_len]
  have hs := origSyntaxSymAtF_len_le_num rmid (var 0) hmidC hmidK (by rw [var_len 0]; omega)
  have hcat := origSeqConcat3F_len_le_num (liftTerm 1 p) (var 0) (liftTerm 1 q)
    (liftTerm 1 code)
    (by have := liftTerm_len_le 1 p; omega)
    (by rw [var_len 0]; omega)
    (by have := liftTerm_len_le 1 q; omega)
    (by have := liftTerm_len_le 1 code; omega)
  have hstd := stdNatF_len_le (var 0)
  rw [var_len 0] at hstd
  omega

theorem origCodeMemF_len_le (p q code : ChoraTerm)
    (hp : (encodeChoraTerm p).length ≤ 50)
    (hq : (encodeChoraTerm q).length ≤ 50)
    (hc : (encodeChoraTerm code).length ≤ 50) :
    (origCodeMemF.{u} p q code).len ≤ 10 ^ 54 := by
  have b : origSymMemR.{u}.C ≤ 10 ^ 50 ∧ origSymMemR.{u}.K ≤ 10 ^ 50 := origSymMemR_CK
  exact origCodeInfixF_len_le origSymMemR p q code b.1 b.2 hp hq hc

theorem origCodeImpF_len_le (p q code : ChoraTerm)
    (hp : (encodeChoraTerm p).length ≤ 50)
    (hq : (encodeChoraTerm q).length ≤ 50)
    (hc : (encodeChoraTerm code).length ≤ 50) :
    (origCodeImpF.{u} p q code).len ≤ 10 ^ 54 := by
  have a : origSymLpR.{u}.C ≤ 10 ^ 50 ∧ origSymLpR.{u}.K ≤ 10 ^ 50 := origSymLpR_CK
  have b : origSymImpR.{u}.C ≤ 10 ^ 50 ∧ origSymImpR.{u}.K ≤ 10 ^ 50 := origSymImpR_CK
  have c : origSymRpR.{u}.C ≤ 10 ^ 50 ∧ origSymRpR.{u}.K ≤ 10 ^ 50 := origSymRpR_CK
  exact origCodeBinF_len_le origSymLpR origSymImpR origSymRpR p q code
    a.1 a.2 b.1 b.2 c.1 c.2 hp hq hc

theorem origCodeNegF_len_le (p code : ChoraTerm)
    (hp : (encodeChoraTerm p).length ≤ 50)
    (hc : (encodeChoraTerm code).length ≤ 50) :
    (origCodeNegF.{u} p code).len ≤ 10 ^ 54 := by
  have a : origSymNegR.{u}.C ≤ 10 ^ 50 ∧ origSymNegR.{u}.K ≤ 10 ^ 50 := origSymNegR_CK
  have b : origSymLpR.{u}.C ≤ 10 ^ 50 ∧ origSymLpR.{u}.K ≤ 10 ^ 50 := origSymLpR_CK
  have c : origSymRpR.{u}.C ≤ 10 ^ 50 ∧ origSymRpR.{u}.K ≤ 10 ^ 50 := origSymRpR_CK
  exact origCodeWrapSymF_len_le origSymNegR origSymLpR origSymRpR p code
    a.1 a.2 b.1 b.2 c.1 c.2 (by omega) (by omega)

theorem origCodeExHeadVarF_len_le (varC head : ChoraTerm)
    (hv : (encodeChoraTerm varC).length ≤ 50)
    (hh : (encodeChoraTerm head).length ≤ 50) :
    (origCodeExHeadVarF.{u} varC head).len ≤ 10 ^ 53 := by
  unfold origCodeExHeadVarF
  simp only [existsF_len, andF_len]
  have a : origSymExR.{u}.C ≤ 10 ^ 50 ∧ origSymExR.{u}.K ≤ 10 ^ 50 := origSymExR_CK
  have b : origSymLpR.{u}.C ≤ 10 ^ 50 ∧ origSymLpR.{u}.K ≤ 10 ^ 50 := origSymLpR_CK
  have hs := origSyntaxSymAtF_len_le_num origSymExR (var 1) a.1 a.2 (by rw [var_len 1]; omega)
  have hl := origSyntaxSymAtF_len_le_num origSymLpR (var 0) b.1 b.2 (by rw [var_len 0]; omega)
  have hcat := origSeqConcat3F_len_le_num (var 1) (liftTerm 2 varC) (var 0) (liftTerm 2 head)
    (by rw [var_len 1]; omega)
    (by have := liftTerm_len_le 2 varC; omega)
    (by rw [var_len 0]; omega)
    (by have := liftTerm_len_le 2 head; omega)
  have hs1 := stdNatF_len_le (var 1)
  rw [var_len 1] at hs1
  have hs0 := stdNatF_len_le (var 0)
  rw [var_len 0] at hs0
  omega

theorem origCodeExHeadF_len_le (i head : ChoraTerm)
    (hi : (encodeChoraTerm i).length ≤ 48)
    (hh : (encodeChoraTerm head).length ≤ 48) :
    (origCodeExHeadF.{u} i head).len ≤ 10 ^ 54 := by
  unfold origCodeExHeadF
  simp only [existsF_len, andF_len]
  have hv : origSymVarR.{u}.C ≤ 10 ^ 50 ∧ origSymVarR.{u}.K ≤ 10 ^ 50 := origSymVarR_CK
  have hs := origSyntaxSymIdxF_len_le_num origSymVarR (liftTerm 1 i) (var 0) hv.1 hv.2
    (by have := liftTerm_len_le 1 i; omega) (by rw [var_len 0]; omega)
  have hh' := origCodeExHeadVarF_len_le (var 0) (liftTerm 1 head)
    (by rw [var_len 0]; omega) (by have := liftTerm_len_le 1 head; omega)
  have hs0 := stdNatF_len_le (var 0)
  rw [var_len 0] at hs0
  omega

theorem origCodeExF_len_le (i pCode code : ChoraTerm)
    (hi : (encodeChoraTerm i).length ≤ 46)
    (hp : (encodeChoraTerm pCode).length ≤ 46)
    (hc : (encodeChoraTerm code).length ≤ 46) :
    (origCodeExF.{u} i pCode code).len ≤ 10 ^ 55 := by
  unfold origCodeExF
  simp only [existsF_len, andF_len]
  have a : origSymRpR.{u}.C ≤ 10 ^ 50 ∧ origSymRpR.{u}.K ≤ 10 ^ 50 := origSymRpR_CK
  have h1 := origCodeExHeadF_len_le (liftTerm 2 i) (var 1)
    (by have := liftTerm_len_le 2 i; omega) (by rw [var_len 1]; omega)
  have h2 := origSyntaxSymAtF_len_le_num origSymRpR (var 0) a.1 a.2 (by rw [var_len 0]; omega)
  have h3 := origSeqConcat3F_len_le_num (var 1) (liftTerm 2 pCode) (var 0) (liftTerm 2 code)
    (by rw [var_len 1]; omega)
    (by have := liftTerm_len_le 2 pCode; omega)
    (by rw [var_len 0]; omega)
    (by have := liftTerm_len_le 2 code; omega)
  have hs1 := stdNatF_len_le (var 1)
  rw [var_len 1] at hs1
  have hs0 := stdNatF_len_le (var 0)
  rw [var_len 0] at hs0
  omega
