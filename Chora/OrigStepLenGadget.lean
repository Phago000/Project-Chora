/-
Copyright (c) 2026 Project Chora. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Project Chora
-/
module
public import Chora.OrigStepLenSyntax
/-!
# Numeric bounds for the syntax symbol gadgets and rule tails

The singleton-symbol gadgets, child-validity gadgets and the tails of the
thirteen syntax constructor rules are bounded numerically from the relation
and concatenation bounds of `OrigStepLenSyntax`.
-/
set_option linter.style.longLine false
set_option linter.unusedSimpArgs false
set_option linter.style.multiGoal false
set_option linter.style.numericProjections false
set_option linter.longDeclaration false
@[expose] public section

/-! ## Symbol gadgets -/

theorem origSyntaxSymAtF_len_le_num.{u} {R : ℕ → Prop} (r : ChoraRel1.{u} R)
    (c : ChoraTerm) (hC : r.C ≤ 10 ^ 50) (hK : r.K ≤ 10 ^ 50)
    (hc : (encodeChoraTerm c).length ≤ 50) :
    (origSyntaxSymAtF.{u} r c).len ≤ 10 ^ 52 := by
  have h := origSyntaxSymAtF_len_le r c
  have hs1 : origSeq1F.{u}.C ≤ 10 ^ 34 := origSeq1R_CK.1
  have hs2 : origSeq1F.{u}.K ≤ 10 ^ 34 := origSeq1R_CK.2
  have hstd : (stdNatF (var 0)).len ≤ 1480 := by
    have h0 := stdNatF_len_le (var 0)
    rw [var_len 0] at h0
    omega
  have hm1 : r.C * 2 ≤ 10 ^ 50 * 2 := Nat.mul_le_mul hC (Nat.le_refl 2)
  have hm2 : origSeq1F.{u}.C * ((encodeChoraTerm c).length + 3) ≤ 10 ^ 34 * 53 :=
    Nat.mul_le_mul hs1 (by omega)
  refine le_trans h ?_
  omega

theorem origSyntaxSymIdxF_len_le_num.{u} {R : ℕ → ℕ → Prop} (r : ChoraRel2.{u} R)
    (i c : ChoraTerm) (hC : r.C ≤ 10 ^ 50) (hK : r.K ≤ 10 ^ 50)
    (hi : (encodeChoraTerm i).length ≤ 50) (hc : (encodeChoraTerm c).length ≤ 50) :
    (origSyntaxSymIdxF.{u} r i c).len ≤ 10 ^ 52 := by
  have h := origSyntaxSymIdxF_len_le r i c
  have hs1 : origSeq1F.{u}.C ≤ 10 ^ 34 := origSeq1R_CK.1
  have hs2 : origSeq1F.{u}.K ≤ 10 ^ 34 := origSeq1R_CK.2
  have hli := liftTerm_len_le 1 i
  have hstdI : (stdNatF (liftTerm 1 i)).len ≤ 3440 := by
    have h0 := stdNatF_len_le (liftTerm 1 i)
    omega
  have hstdV : (stdNatF (var 0)).len ≤ 1480 := by
    have h0 := stdNatF_len_le (var 0)
    rw [var_len 0] at h0
    omega
  have hm1 : r.C * ((encodeChoraTerm i).length + 3) ≤ 10 ^ 50 * 53 :=
    Nat.mul_le_mul hC (by omega)
  have hm2 : origSeq1F.{u}.C * ((encodeChoraTerm c).length + 3) ≤ 10 ^ 34 * 53 :=
    Nat.mul_le_mul hs1 (by omega)
  refine le_trans h ?_
  omega

theorem origSyntaxSymIdx2F_len_le_num.{u} {R : ℕ → ℕ → ℕ → Prop}
    (r : ChoraRel3.{u} R) (i a c : ChoraTerm) (hC : r.C ≤ 10 ^ 50) (hK : r.K ≤ 10 ^ 50)
    (hi : (encodeChoraTerm i).length ≤ 50) (ha : (encodeChoraTerm a).length ≤ 50)
    (hc : (encodeChoraTerm c).length ≤ 50) :
    (origSyntaxSymIdx2F.{u} r i a c).len ≤ 10 ^ 53 := by
  have h := origSyntaxSymIdx2F_len_le r i a c
  have hs1 : origSeq1F.{u}.C ≤ 10 ^ 34 := origSeq1R_CK.1
  have hs2 : origSeq1F.{u}.K ≤ 10 ^ 34 := origSeq1R_CK.2
  have hli := liftTerm_len_le 1 i
  have hla := liftTerm_len_le 1 a
  have hstdI : (stdNatF (liftTerm 1 i)).len ≤ 3440 := by
    have h0 := stdNatF_len_le (liftTerm 1 i)
    omega
  have hstdA : (stdNatF (liftTerm 1 a)).len ≤ 3440 := by
    have h0 := stdNatF_len_le (liftTerm 1 a)
    omega
  have hstdV : (stdNatF (var 0)).len ≤ 1480 := by
    have h0 := stdNatF_len_le (var 0)
    rw [var_len 0] at h0
    omega
  have hm1 : r.C * ((encodeChoraTerm i).length + (encodeChoraTerm a).length + 7) ≤
      10 ^ 50 * 107 := Nat.mul_le_mul hC (by omega)
  have hm2 : origSeq1F.{u}.C * ((encodeChoraTerm c).length + 5) ≤ 10 ^ 34 * 55 :=
    Nat.mul_le_mul hs1 (by omega)
  refine le_trans h ?_
  omega

theorem origSyntaxAnyVarF_len_le_num.{u} (c : ChoraTerm)
    (hc : (encodeChoraTerm c).length ≤ 50) :
    (origSyntaxAnyVarF.{u} c).len ≤ 10 ^ 52 := by
  have h := origSyntaxAnyVarF_len_le c
  have hs1 : origSeq1F.{u}.C ≤ 10 ^ 34 := origSeq1R_CK.1
  have hs2 : origSeq1F.{u}.K ≤ 10 ^ 34 := origSeq1R_CK.2
  have hC : origSymVarR.{u}.C ≤ 10 ^ 50 := origSymVarR_C_le
  have hK : origSymVarR.{u}.K ≤ 10 ^ 50 := origSymVarR_K_le
  have h0 := var_len 0
  have hli := liftTerm_len_le 1 (var 0)
  have hstdI : (stdNatF (liftTerm 1 (var 0))).len ≤ 1520 := by
    have h1 := stdNatF_len_le (liftTerm 1 (var 0))
    omega
  have hstdV : (stdNatF (var 0)).len ≤ 1480 := by
    have h1 := stdNatF_len_le (var 0)
    rw [h0] at h1
    omega
  have hm1 : origSymVarR.{u}.C * 5 ≤ 10 ^ 50 * 5 := Nat.mul_le_mul hC (Nat.le_refl 5)
  have hm2 : origSeq1F.{u}.C * ((encodeChoraTerm c).length + 4) ≤ 10 ^ 34 * 54 :=
    Nat.mul_le_mul hs1 (by omega)
  refine le_trans h ?_
  omega

theorem origSyntaxTermChildF_len_le_num (c G : ChoraTerm)
    (hc : (encodeChoraTerm c).length ≤ 60) (hG : (encodeChoraTerm G).length ≤ 60) :
    (origSyntaxTermChildF c G).len ≤ 10 ^ 8 := by
  have h := origSyntaxTermChildF_len_le c G
  refine le_trans h ?_
  omega

theorem origSyntaxFormChildF_len_le_num (c G : ChoraTerm)
    (hc : (encodeChoraTerm c).length ≤ 60) (hG : (encodeChoraTerm G).length ≤ 60) :
    (origSyntaxFormChildF c G).len ≤ 10 ^ 8 := by
  have h := origSyntaxFormChildF_len_le c G
  refine le_trans h ?_
  omega

theorem origSyntaxListChildF_len_le_num (c len G : ChoraTerm)
    (hc : (encodeChoraTerm c).length ≤ 60) (hlen : (encodeChoraTerm len).length ≤ 60)
    (hG : (encodeChoraTerm G).length ≤ 60) :
    (origSyntaxListChildF c len G).len ≤ 10 ^ 8 := by
  have h := origSyntaxListChildF_len_le c len G
  refine le_trans h ?_
  omega

/-! ## Rule tails -/

theorem origSyntaxWrapTailF_len_le_num.{u}
    (child : ChoraTerm → ChoraTerm → ChoraFormula) (u l c G : ChoraTerm)
    (hchild : (child (var 1) (liftTerm 2 G)).len ≤ 10 ^ 8)
    (hu : (encodeChoraTerm u).length ≤ 40) (hl : (encodeChoraTerm l).length ≤ 40)
    (hc : (encodeChoraTerm c).length ≤ 40) (_hG : (encodeChoraTerm G).length ≤ 40) :
    (origSyntaxWrapTailF.{u} child u l c G).len ≤ 10 ^ 54 := by
  have h := origSyntaxWrapTailF_len_le child u l c G
  have hlu := liftTerm_len_le 2 u
  have hll := liftTerm_len_le 2 l
  have hlc := liftTerm_len_le 2 c
  have hlg := liftTerm_len_le 2 G
  have h0 := var_len 0
  have h1 := var_len 1
  have hstd1 : (stdNatF (var 1)).len ≤ 1520 := by
    have h' := stdNatF_len_le (var 1)
    rw [h1] at h'
    omega
  have hstd0 : (stdNatF (var 0)).len ≤ 1480 := by
    have h' := stdNatF_len_le (var 0)
    rw [h0] at h'
    omega
  have hSA : (origSyntaxSymAtF.{u} origSymRpR (var 0)).len ≤ 10 ^ 52 :=
    origSyntaxSymAtF_len_le_num origSymRpR (var 0) origSymRpR_C_le origSymRpR_K_le (by omega)
  have hC4 : (origSeqConcat4F.{u} (liftTerm 2 u) (liftTerm 2 l) (var 1) (var 0)
      (liftTerm 2 c)).len ≤ 10 ^ 45 :=
    origSeqConcat4F_len_le_num (liftTerm 2 u) (liftTerm 2 l) (var 1) (var 0) (liftTerm 2 c)
      (by omega) (by omega) (by omega) (by omega) (by omega)
  refine le_trans h ?_
  omega

theorem origSyntaxIdx3TailF_len_le_num.{u} {R : ℕ → ℕ → ℕ → Prop}
    (r : ChoraRel3.{u} R) (i l code G : ChoraTerm)
    (hC : r.C ≤ 10 ^ 50) (hK : r.K ≤ 10 ^ 50)
    (hi : (encodeChoraTerm i).length ≤ 40) (hl : (encodeChoraTerm l).length ≤ 40)
    (hc : (encodeChoraTerm code).length ≤ 40) (hG : (encodeChoraTerm G).length ≤ 40) :
    (origSyntaxIdx3TailF.{u} r i l code G).len ≤ 10 ^ 54 := by
  have h := origSyntaxIdx3TailF_len_le r i l code G
  have hli := liftTerm_len_le 2 i
  have hll := liftTerm_len_le 2 l
  have hlc := liftTerm_len_le 2 code
  have hlg := liftTerm_len_le 2 G
  have h0 := var_len 0
  have h1 := var_len 1
  have hstd1 : (stdNatF (var 1)).len ≤ 1520 := by
    have h' := stdNatF_len_le (var 1)
    rw [h1] at h'
    omega
  have hstd0 : (stdNatF (var 0)).len ≤ 1480 := by
    have h' := stdNatF_len_le (var 0)
    rw [h0] at h'
    omega
  have hS2 : (origSyntaxSymIdx2F.{u} r (liftTerm 2 i) (liftTerm 2 l) (var 1)).len ≤ 10 ^ 53 :=
    origSyntaxSymIdx2F_len_le_num r (liftTerm 2 i) (liftTerm 2 l) (var 1) hC hK
      (by omega) (by omega) (by omega)
  have hLC : (origSyntaxListChildF (var 0) (liftTerm 2 l) (liftTerm 2 G)).len ≤ 10 ^ 8 :=
    origSyntaxListChildF_len_le_num (var 0) (liftTerm 2 l) (liftTerm 2 G)
      (by omega) (by omega) (by omega)
  have hCf : (origSeqConcatF.{u} (var 1) (var 0) (liftTerm 2 code)).len ≤ 10 ^ 43 :=
    origSeqConcatF_len_le_num (var 1) (var 0) (liftTerm 2 code) (by omega)
  refine le_trans h ?_
  omega

theorem origSyntaxBinTail2F_len_le_num.{u} (l t1 m t2 code : ChoraTerm)
    (hl : (encodeChoraTerm l).length ≤ 50) (ht1 : (encodeChoraTerm t1).length ≤ 50)
    (hm : (encodeChoraTerm m).length ≤ 50) (ht2 : (encodeChoraTerm t2).length ≤ 50)
    (hc : (encodeChoraTerm code).length ≤ 50) :
    (origSyntaxBinTail2F.{u} l t1 m t2 code).len ≤ 10 ^ 54 := by
  have h := origSyntaxBinTail2F_len_le l t1 m t2 code
  have hll := liftTerm_len_le 1 l
  have ht1l := liftTerm_len_le 1 t1
  have hml := liftTerm_len_le 1 m
  have ht2l := liftTerm_len_le 1 t2
  have hcl := liftTerm_len_le 1 code
  have h0 := var_len 0
  have hstd0 : (stdNatF (var 0)).len ≤ 1480 := by
    have h' := stdNatF_len_le (var 0)
    rw [h0] at h'
    omega
  have hSA : (origSyntaxSymAtF.{u} origSymRpR (var 0)).len ≤ 10 ^ 52 :=
    origSyntaxSymAtF_len_le_num origSymRpR (var 0) origSymRpR_C_le origSymRpR_K_le (by omega)
  have hCat : (origSyntaxCat5F.{u} (liftTerm 1 l) (liftTerm 1 t1) (liftTerm 1 m)
      (liftTerm 1 t2) (var 0) (liftTerm 1 code)).len ≤ 10 ^ 46 :=
    origSyntaxCat5F_len_le_num (liftTerm 1 l) (liftTerm 1 t1) (liftTerm 1 m)
      (liftTerm 1 t2) (var 0) (liftTerm 1 code)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  refine le_trans h ?_
  omega

theorem origSyntaxBinTailF_len_le_num.{u} {R : ℕ → Prop} (mid : ChoraRel1.{u} R)
    (child : ChoraTerm → ChoraTerm → ChoraFormula) (l t1 code G : ChoraTerm)
    (hmidC : mid.C ≤ 10 ^ 50) (hmidK : mid.K ≤ 10 ^ 50)
    (hchild : (child (var 0) (liftTerm 2 G)).len ≤ 10 ^ 8)
    (hl : (encodeChoraTerm l).length ≤ 40) (ht1 : (encodeChoraTerm t1).length ≤ 40)
    (hc : (encodeChoraTerm code).length ≤ 40) (_hG : (encodeChoraTerm G).length ≤ 40) :
    (origSyntaxBinTailF.{u} mid child l t1 code G).len ≤ 10 ^ 55 := by
  have h := origSyntaxBinTailF_len_le mid child l t1 code G
  have hll := liftTerm_len_le 2 l
  have ht1l := liftTerm_len_le 2 t1
  have hcl := liftTerm_len_le 2 code
  have h0 := var_len 0
  have h1 := var_len 1
  have hstd1 : (stdNatF (var 1)).len ≤ 1520 := by
    have h' := stdNatF_len_le (var 1)
    rw [h1] at h'
    omega
  have hstd0 : (stdNatF (var 0)).len ≤ 1480 := by
    have h' := stdNatF_len_le (var 0)
    rw [h0] at h'
    omega
  have hSA : (origSyntaxSymAtF.{u} mid (var 1)).len ≤ 10 ^ 52 :=
    origSyntaxSymAtF_len_le_num mid (var 1) hmidC hmidK (by omega)
  have hBT2 : (origSyntaxBinTail2F.{u} (liftTerm 2 l) (liftTerm 2 t1) (var 1) (var 0)
      (liftTerm 2 code)).len ≤ 10 ^ 54 :=
    origSyntaxBinTail2F_len_le_num (liftTerm 2 l) (liftTerm 2 t1) (var 1) (var 0)
      (liftTerm 2 code) (by omega) (by omega) (by omega) (by omega) (by omega)
  refine le_trans h ?_
  omega

theorem origSyntaxInfixTailF_len_le_num.{u} {R : ℕ → Prop} (mid : ChoraRel1.{u} R)
    (child : ChoraTerm → ChoraTerm → ChoraFormula) (t1 code G : ChoraTerm)
    (hmidC : mid.C ≤ 10 ^ 50) (hmidK : mid.K ≤ 10 ^ 50)
    (hchild : (child (var 0) (liftTerm 2 G)).len ≤ 10 ^ 8)
    (ht1 : (encodeChoraTerm t1).length ≤ 40)
    (hc : (encodeChoraTerm code).length ≤ 40) (_hG : (encodeChoraTerm G).length ≤ 40) :
    (origSyntaxInfixTailF.{u} mid child t1 code G).len ≤ 10 ^ 54 := by
  have h := origSyntaxInfixTailF_len_le mid child t1 code G
  have ht1l := liftTerm_len_le 2 t1
  have hcl := liftTerm_len_le 2 code
  have h0 := var_len 0
  have h1 := var_len 1
  have hstd1 : (stdNatF (var 1)).len ≤ 1520 := by
    have h' := stdNatF_len_le (var 1)
    rw [h1] at h'
    omega
  have hstd0 : (stdNatF (var 0)).len ≤ 1480 := by
    have h' := stdNatF_len_le (var 0)
    rw [h0] at h'
    omega
  have hSA : (origSyntaxSymAtF.{u} mid (var 1)).len ≤ 10 ^ 52 :=
    origSyntaxSymAtF_len_le_num mid (var 1) hmidC hmidK (by omega)
  have hC3 : (origSeqConcat3F.{u} (liftTerm 2 t1) (var 1) (var 0)
      (liftTerm 2 code)).len ≤ 10 ^ 44 :=
    origSeqConcat3F_len_le_num (liftTerm 2 t1) (var 1) (var 0) (liftTerm 2 code)
      (by omega) (by omega) (by omega) (by omega)
  refine le_trans h ?_
  omega

theorem origSyntaxConsPreF_len_le_num (ts arity G : ChoraTerm)
    (hts : (encodeChoraTerm ts).length ≤ 50) (ha : (encodeChoraTerm arity).length ≤ 50)
    (hG : (encodeChoraTerm G).length ≤ 50) :
    (origSyntaxConsPreF ts arity G).len ≤ 10 ^ 9 := by
  have h := origSyntaxConsPreF_len_le ts arity G
  have htsl := liftTerm_len_le 1 ts
  have hal := liftTerm_len_le 1 arity
  have hgl := liftTerm_len_le 1 G
  have h0 := var_len 0
  have hstd0 : (stdNatF (var 0)).len ≤ 1480 := by
    have h' := stdNatF_len_le (var 0)
    rw [h0] at h'
    omega
  have hLC : (origSyntaxListChildF (liftTerm 1 ts) (var 0) (liftTerm 1 G)).len ≤ 10 ^ 8 :=
    origSyntaxListChildF_len_le_num (liftTerm 1 ts) (var 0) (liftTerm 1 G)
      (by omega) (by omega) (by omega)
  have hSucc : (succF (var 0) (liftTerm 1 arity)).len ≤ 1000 := by
    have h' := succF_len_le (var 0) (liftTerm 1 arity)
    rw [h0] at h'
    omega
  refine le_trans h ?_
  omega

theorem origSyntaxConsTailF_len_le_num.{u} (l t code arity G : ChoraTerm)
    (hl : (encodeChoraTerm l).length ≤ 40) (ht : (encodeChoraTerm t).length ≤ 40)
    (hc : (encodeChoraTerm code).length ≤ 40) (ha : (encodeChoraTerm arity).length ≤ 40)
    (hG : (encodeChoraTerm G).length ≤ 40) :
    (origSyntaxConsTailF.{u} l t code arity G).len ≤ 10 ^ 54 := by
  have h := origSyntaxConsTailF_len_le l t code arity G
  have hll := liftTerm_len_le 2 l
  have htl := liftTerm_len_le 2 t
  have hcl := liftTerm_len_le 2 code
  have hal := liftTerm_len_le 2 arity
  have hgl := liftTerm_len_le 2 G
  have h0 := var_len 0
  have h1 := var_len 1
  have hstd1 : (stdNatF (var 1)).len ≤ 1520 := by
    have h' := stdNatF_len_le (var 1)
    rw [h1] at h'
    omega
  have hstd0 : (stdNatF (var 0)).len ≤ 1480 := by
    have h' := stdNatF_len_le (var 0)
    rw [h0] at h'
    omega
  have hSA : (origSyntaxSymAtF.{u} origSymRpR (var 1)).len ≤ 10 ^ 52 :=
    origSyntaxSymAtF_len_le_num origSymRpR (var 1) origSymRpR_C_le origSymRpR_K_le (by omega)
  have hC4 : (origSeqConcat4F.{u} (liftTerm 2 l) (liftTerm 2 t) (var 1) (var 0)
      (liftTerm 2 code)).len ≤ 10 ^ 45 :=
    origSeqConcat4F_len_le_num (liftTerm 2 l) (liftTerm 2 t) (var 1) (var 0) (liftTerm 2 code)
      (by omega) (by omega) (by omega) (by omega) (by omega)
  have hPre : (origSyntaxConsPreF (var 0) (liftTerm 2 arity) (liftTerm 2 G)).len ≤ 10 ^ 9 :=
    origSyntaxConsPreF_len_le_num (var 0) (liftTerm 2 arity) (liftTerm 2 G)
      (by omega) (by omega) (by omega)
  refine le_trans h ?_
  omega

theorem origSyntaxExTail2F_len_le_num.{u} (exC varC lpC P code : ChoraTerm)
    (hex : (encodeChoraTerm exC).length ≤ 50) (hvar : (encodeChoraTerm varC).length ≤ 50)
    (hlp : (encodeChoraTerm lpC).length ≤ 50) (hP : (encodeChoraTerm P).length ≤ 50)
    (hc : (encodeChoraTerm code).length ≤ 50) :
    (origSyntaxExTail2F.{u} exC varC lpC P code).len ≤ 10 ^ 54 := by
  have h := origSyntaxExTail2F_len_le exC varC lpC P code
  have hexl := liftTerm_len_le 1 exC
  have hvarl := liftTerm_len_le 1 varC
  have hlpl := liftTerm_len_le 1 lpC
  have hPl := liftTerm_len_le 1 P
  have hcl := liftTerm_len_le 1 code
  have h0 := var_len 0
  have hstd0 : (stdNatF (var 0)).len ≤ 1480 := by
    have h' := stdNatF_len_le (var 0)
    rw [h0] at h'
    omega
  have hSA : (origSyntaxSymAtF.{u} origSymRpR (var 0)).len ≤ 10 ^ 52 :=
    origSyntaxSymAtF_len_le_num origSymRpR (var 0) origSymRpR_C_le origSymRpR_K_le (by omega)
  have hCat : (origSyntaxCat5F.{u} (liftTerm 1 exC) (liftTerm 1 varC) (liftTerm 1 lpC)
      (liftTerm 1 P) (var 0) (liftTerm 1 code)).len ≤ 10 ^ 46 :=
    origSyntaxCat5F_len_le_num (liftTerm 1 exC) (liftTerm 1 varC) (liftTerm 1 lpC)
      (liftTerm 1 P) (var 0) (liftTerm 1 code)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  refine le_trans h ?_
  omega

theorem origSyntaxExTailF_len_le_num.{u} (exC varC code G : ChoraTerm)
    (hex : (encodeChoraTerm exC).length ≤ 40) (hvar : (encodeChoraTerm varC).length ≤ 40)
    (hc : (encodeChoraTerm code).length ≤ 40) (hG : (encodeChoraTerm G).length ≤ 40) :
    (origSyntaxExTailF.{u} exC varC code G).len ≤ 10 ^ 55 := by
  have h := origSyntaxExTailF_len_le exC varC code G
  have hexl := liftTerm_len_le 2 exC
  have hvarl := liftTerm_len_le 2 varC
  have hcl := liftTerm_len_le 2 code
  have hgl := liftTerm_len_le 2 G
  have h0 := var_len 0
  have h1 := var_len 1
  have hstd1 : (stdNatF (var 1)).len ≤ 1520 := by
    have h' := stdNatF_len_le (var 1)
    rw [h1] at h'
    omega
  have hstd0 : (stdNatF (var 0)).len ≤ 1480 := by
    have h' := stdNatF_len_le (var 0)
    rw [h0] at h'
    omega
  have hSA : (origSyntaxSymAtF.{u} origSymLpR (var 1)).len ≤ 10 ^ 52 :=
    origSyntaxSymAtF_len_le_num origSymLpR (var 1) origSymLpR_C_le origSymLpR_K_le (by omega)
  have hFC : (origSyntaxFormChildF (var 0) (liftTerm 2 G)).len ≤ 10 ^ 8 :=
    origSyntaxFormChildF_len_le_num (var 0) (liftTerm 2 G) (by omega) (by omega)
  have hET2 : (origSyntaxExTail2F.{u} (liftTerm 2 exC) (liftTerm 2 varC) (var 1) (var 0)
      (liftTerm 2 code)).len ≤ 10 ^ 54 :=
    origSyntaxExTail2F_len_le_num (liftTerm 2 exC) (liftTerm 2 varC) (var 1) (var 0)
      (liftTerm 2 code) (by omega) (by omega) (by omega) (by omega) (by omega)
  refine le_trans h ?_
  omega

