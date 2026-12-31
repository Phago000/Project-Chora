/-
Copyright (c) 2026 Project Chora. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Project Chora
-/
module
public import Chora.OrigStepLenBody
public import Chora.OrigFreeInDefsF
/-!
# Numeric length bounds for the free-in closure

The free-in rules reuse the symbol gadgets and relations of the syntax closure,
so the numeric bounds of `OrigStepLenBody` give coarse numeric bounds for the
free-in bodies, tails, rules and, finally, for `origFreeInClosedF (var 0)`.
-/
set_option linter.style.longLine false
set_option linter.unusedSimpArgs false
set_option linter.style.multiGoal false
set_option linter.style.numericProjections false
set_option linter.longDeclaration false
@[expose] public section

private theorem origFreeInMemNatF_num (ck : ℕ) (code k G : ChoraTerm)
    (hck : ck ≤ 2) (hc : (encodeChoraTerm code).length ≤ 60)
    (hk : (encodeChoraTerm k).length ≤ 60) (hG : (encodeChoraTerm G).length ≤ 60) :
    (origFreeInMemNatF ck code k G).len ≤ 10 ^ 9 := by
  have h := origFreeInMemNatF_len_le ck code k G
  have h0 := var_len 0
  have hc1 := constNatF_len_le ck (var 0)
  have hc2 := stdNatF_len_le (liftTerm 1 code)
  have hc3 := stdNatF_len_le (liftTerm 1 k)
  have hlc := liftTerm_len_le 1 code
  have hlk := liftTerm_len_le 1 k
  have hlG := liftTerm_len_le 1 G
  have hm := origSyntaxMemF_len_le_num (var 0) (liftTerm 1 code) (liftTerm 1 k) (liftTerm 1 G)
    (by omega) (by omega) (by omega) (by omega)
  refine le_trans h ?_
  omega

private theorem origSyntaxListGuardF_num.{u} (code arity : ChoraTerm)
    (hc : (encodeChoraTerm code).length ≤ 60) (ha : (encodeChoraTerm arity).length ≤ 60) :
    (origSyntaxListGuardF.{u} code arity).len ≤ 10 ^ 60 := by
  have h := origSyntaxListGuardF_len_le code arity
  have h0 := var_len 0
  have hlc := liftTerm_len_le 1 code
  have hla := liftTerm_len_le 1 arity
  have hc1 := constNatF_len_le 1 (var 0)
  have hF : (origSyntaxF.{u} (var 0) (liftTerm 1 code) (liftTerm 1 arity)).len ≤ 2 * 10 ^ 59 :=
    origSyntaxGenF_len_le_num.{u} true (var 0) (liftTerm 1 code) (liftTerm 1 arity)
      (by omega) (by omega) (by omega)
  refine le_trans h ?_
  omega

private theorem origFreeInUnaryTailF_num.{u}
    (child : ChoraTerm → ChoraTerm → ChoraTerm → ChoraFormula)
    (u l code k G : ChoraTerm)
    (hchild : (child (var 1) (liftTerm 2 k) (liftTerm 2 G)).len ≤ 10 ^ 9)
    (hu : (encodeChoraTerm u).length ≤ 40) (hl : (encodeChoraTerm l).length ≤ 40)
    (hc : (encodeChoraTerm code).length ≤ 40) (_hk : (encodeChoraTerm k).length ≤ 40)
    (_hG : (encodeChoraTerm G).length ≤ 40) :
    (origFreeInUnaryTailF.{u} child u l code k G).len ≤ 10 ^ 54 := by
  have h := origFreeInUnaryTailF_len_le child u l code k G
  have h0 := var_len 0
  have h1 := var_len 1
  have hlu := liftTerm_len_le 2 u
  have hll := liftTerm_len_le 2 l
  have hlc := liftTerm_len_le 2 code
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
      (liftTerm 2 code)).len ≤ 10 ^ 45 :=
    origSeqConcat4F_len_le_num (liftTerm 2 u) (liftTerm 2 l) (var 1) (var 0) (liftTerm 2 code)
      (by omega) (by omega) (by omega) (by omega) (by omega)
  refine le_trans h ?_
  omega

private theorem origFreeInIdx3TailF_num.{u} {R : ℕ → ℕ → ℕ → Prop}
    (r : ChoraRel3.{u} R) (ck : ℕ) (i arity code k G : ChoraTerm)
    (hC : r.C ≤ 10 ^ 50) (hK : r.K ≤ 10 ^ 50) (hck : ck ≤ 2)
    (hi : (encodeChoraTerm i).length ≤ 40) (ha : (encodeChoraTerm arity).length ≤ 40)
    (hc : (encodeChoraTerm code).length ≤ 40) (hk : (encodeChoraTerm k).length ≤ 40)
    (hG : (encodeChoraTerm G).length ≤ 40) :
    (origFreeInIdx3TailF.{u} r ck i arity code k G).len ≤ 10 ^ 62 := by
  have h := origFreeInIdx3TailF_len_le r ck i arity code k G
  have h0 := var_len 0
  have h1 := var_len 1
  have hli := liftTerm_len_le 2 i
  have hla := liftTerm_len_le 2 arity
  have hlc := liftTerm_len_le 2 code
  have hlk := liftTerm_len_le 2 k
  have hlG := liftTerm_len_le 2 G
  have hstd1 : (stdNatF (var 1)).len ≤ 1520 := by
    have h' := stdNatF_len_le (var 1)
    rw [h1] at h'
    omega
  have hstd0 : (stdNatF (var 0)).len ≤ 1480 := by
    have h' := stdNatF_len_le (var 0)
    rw [h0] at h'
    omega
  have hS2 : (origSyntaxSymIdx2F.{u} r (liftTerm 2 i) (liftTerm 2 arity) (var 1)).len ≤ 10 ^ 53 :=
    origSyntaxSymIdx2F_len_le_num r (liftTerm 2 i) (liftTerm 2 arity) (var 1) hC hK
      (by omega) (by omega) (by omega)
  have hLG : (origSyntaxListGuardF.{u} (var 0) (liftTerm 2 arity)).len ≤ 10 ^ 60 :=
    origSyntaxListGuardF_num (var 0) (liftTerm 2 arity) (by omega) (by omega)
  have hMN : (origFreeInMemNatF ck (var 0) (liftTerm 2 k) (liftTerm 2 G)).len ≤ 10 ^ 9 :=
    origFreeInMemNatF_num ck (var 0) (liftTerm 2 k) (liftTerm 2 G) hck
      (by omega) (by omega) (by omega)
  have hCf : (origSeqConcatF.{u} (var 1) (var 0) (liftTerm 2 code)).len ≤ 10 ^ 43 :=
    origSeqConcatF_len_le_num (var 1) (var 0) (liftTerm 2 code) (by omega)
  refine le_trans h ?_
  omega

private theorem origFreeInBinTail2F_num.{u}
    (child : ChoraTerm → ChoraTerm → ChoraTerm → ChoraFormula)
    (guard : ChoraTerm → ChoraFormula) (l t1 m t2 code k G : ChoraTerm)
    (hc1 : (child (liftTerm 1 t1) (liftTerm 1 k) (liftTerm 1 G)).len ≤ 10 ^ 9)
    (hc2 : (child (liftTerm 1 t2) (liftTerm 1 k) (liftTerm 1 G)).len ≤ 10 ^ 9)
    (hg1 : (guard (liftTerm 1 t2)).len ≤ 10 ^ 60)
    (hg2 : (guard (liftTerm 1 t1)).len ≤ 10 ^ 60)
    (hl : (encodeChoraTerm l).length ≤ 50) (ht1 : (encodeChoraTerm t1).length ≤ 50)
    (hm : (encodeChoraTerm m).length ≤ 50) (ht2 : (encodeChoraTerm t2).length ≤ 50)
    (hc : (encodeChoraTerm code).length ≤ 50) (_hk : (encodeChoraTerm k).length ≤ 50)
    (_hG : (encodeChoraTerm G).length ≤ 50) :
    (origFreeInBinTail2F.{u} child guard l t1 m t2 code k G).len ≤ 10 ^ 61 := by
  have h := origFreeInBinTail2F_len_le child guard l t1 m t2 code k G
  have h0 := var_len 0
  have hll := liftTerm_len_le 1 l
  have ht1l := liftTerm_len_le 1 t1
  have hml := liftTerm_len_le 1 m
  have ht2l := liftTerm_len_le 1 t2
  have hcl := liftTerm_len_le 1 code
  have hkl := liftTerm_len_le 1 k
  have hlG := liftTerm_len_le 1 G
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
  rw [orF_len, andF_len, andF_len]
  omega

private theorem origFreeInBinTailF_num.{u} {R : ℕ → Prop} (mid : ChoraRel1.{u} R)
    (child : ChoraTerm → ChoraTerm → ChoraTerm → ChoraFormula)
    (guard : ChoraTerm → ChoraFormula) (l t1 code k G : ChoraTerm)
    (hmidC : mid.C ≤ 10 ^ 50) (hmidK : mid.K ≤ 10 ^ 50)
    (hc1 : (child (liftTerm 1 (liftTerm 2 t1)) (liftTerm 1 (liftTerm 2 k))
      (liftTerm 1 (liftTerm 2 G))).len ≤ 10 ^ 9)
    (hc2 : (child (liftTerm 1 (var 0)) (liftTerm 1 (liftTerm 2 k))
      (liftTerm 1 (liftTerm 2 G))).len ≤ 10 ^ 9)
    (hg1 : (guard (liftTerm 1 (var 0))).len ≤ 10 ^ 60)
    (hg2 : (guard (liftTerm 1 (liftTerm 2 t1))).len ≤ 10 ^ 60)
    (hl : (encodeChoraTerm l).length ≤ 40) (ht1 : (encodeChoraTerm t1).length ≤ 40)
    (hc : (encodeChoraTerm code).length ≤ 40) (hk : (encodeChoraTerm k).length ≤ 40)
    (hG : (encodeChoraTerm G).length ≤ 40) :
    (origFreeInBinTailF.{u} mid child guard l t1 code k G).len ≤ 10 ^ 63 := by
  have h := origFreeInBinTailF_len_le mid child guard l t1 code k G
  have h0 := var_len 0
  have h1 := var_len 1
  have hll := liftTerm_len_le 2 l
  have ht1l := liftTerm_len_le 2 t1
  have hcl := liftTerm_len_le 2 code
  have hkl := liftTerm_len_le 2 k
  have hlG := liftTerm_len_le 2 G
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
  have hBT2 : (origFreeInBinTail2F.{u} child guard (liftTerm 2 l) (liftTerm 2 t1) (var 1)
      (var 0) (liftTerm 2 code) (liftTerm 2 k) (liftTerm 2 G)).len ≤ 10 ^ 61 :=
    origFreeInBinTail2F_num child guard (liftTerm 2 l) (liftTerm 2 t1) (var 1) (var 0)
      (liftTerm 2 code) (liftTerm 2 k) (liftTerm 2 G) hc1 hc2 hg1 hg2
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  refine le_trans h ?_
  omega

theorem origFreeInInfixTailF_num.{u} {R : ℕ → Prop} (mid : ChoraRel1.{u} R)
    (child : ChoraTerm → ChoraTerm → ChoraTerm → ChoraFormula)
    (guard : ChoraTerm → ChoraFormula) (t1 code k G : ChoraTerm)
    (hmidC : mid.C ≤ 10 ^ 50) (hmidK : mid.K ≤ 10 ^ 50)
    (hc1 : (child (liftTerm 2 t1) (liftTerm 2 k) (liftTerm 2 G)).len ≤ 10 ^ 9)
    (hc2 : (child (var 0) (liftTerm 2 k) (liftTerm 2 G)).len ≤ 10 ^ 9)
    (hg1 : (guard (var 0)).len ≤ 10 ^ 60)
    (hg2 : (guard (liftTerm 2 t1)).len ≤ 10 ^ 60)
    (ht1 : (encodeChoraTerm t1).length ≤ 40)
    (hc : (encodeChoraTerm code).length ≤ 40) (_hk : (encodeChoraTerm k).length ≤ 40)
    (_hG : (encodeChoraTerm G).length ≤ 40) :
    (origFreeInInfixTailF.{u} mid child guard t1 code k G).len ≤ 10 ^ 61 := by
  have h := origFreeInInfixTailF_len_le mid child guard t1 code k G
  have h0 := var_len 0
  have h1 := var_len 1
  have ht1l := liftTerm_len_le 2 t1
  have hcl := liftTerm_len_le 2 code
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
  rw [orF_len, andF_len, andF_len]
  omega

private theorem origFreeInExTail2F_num.{u} (exSeq varSeq lpSeq i code k G : ChoraTerm)
    (he : (encodeChoraTerm exSeq).length ≤ 50) (hv : (encodeChoraTerm varSeq).length ≤ 50)
    (hl : (encodeChoraTerm lpSeq).length ≤ 50) (hi : (encodeChoraTerm i).length ≤ 50)
    (hc : (encodeChoraTerm code).length ≤ 50) (hk : (encodeChoraTerm k).length ≤ 50)
    (hG : (encodeChoraTerm G).length ≤ 50) :
    (origFreeInExTail2F.{u} exSeq varSeq lpSeq i code k G).len ≤ 10 ^ 54 := by
  have h := origFreeInExTail2F_len_le exSeq varSeq lpSeq i code k G
  have h0 := var_len 0
  have h1 := var_len 1
  have hel := liftTerm_len_le 2 exSeq
  have hvl := liftTerm_len_le 2 varSeq
  have hll := liftTerm_len_le 2 lpSeq
  have hil := liftTerm_len_le 2 i
  have hcl := liftTerm_len_le 2 code
  have hkl := liftTerm_len_le 2 k
  have hlG := liftTerm_len_le 2 G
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
  have hMN : (origFreeInMemNatF 2 (var 1) (liftTerm 2 k) (liftTerm 2 G)).len ≤ 10 ^ 9 :=
    origFreeInMemNatF_num 2 (var 1) (liftTerm 2 k) (liftTerm 2 G) (by norm_num)
      (by omega) (by omega) (by omega)
  have hNot : (notF (.e (liftTerm 2 k) (liftTerm 2 i))).len ≤ 200 := by
    rw [notF_len, eqF_len]
    omega
  have hCat : (origSyntaxCat5F.{u} (liftTerm 2 exSeq) (liftTerm 2 varSeq)
      (liftTerm 2 lpSeq) (var 1) (var 0) (liftTerm 2 code)).len ≤ 10 ^ 46 :=
    origSyntaxCat5F_len_le_num (liftTerm 2 exSeq) (liftTerm 2 varSeq) (liftTerm 2 lpSeq)
      (var 1) (var 0) (liftTerm 2 code)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  refine le_trans h ?_
  omega

private theorem origFreeInExTailF_num.{u} (exSeq i code k G : ChoraTerm)
    (he : (encodeChoraTerm exSeq).length ≤ 40) (hi : (encodeChoraTerm i).length ≤ 40)
    (hc : (encodeChoraTerm code).length ≤ 40) (hk : (encodeChoraTerm k).length ≤ 40)
    (hG : (encodeChoraTerm G).length ≤ 40) :
    (origFreeInExTailF.{u} exSeq i code k G).len ≤ 10 ^ 55 := by
  have h := origFreeInExTailF_len_le exSeq i code k G
  have h0 := var_len 0
  have h1 := var_len 1
  have hil := liftTerm_len_le 2 i
  have hcl := liftTerm_len_le 2 code
  have hkl := liftTerm_len_le 2 k
  have hlG := liftTerm_len_le 2 G
  have he1 := liftTerm_len_le 2 exSeq
  have hstd1 : (stdNatF (var 1)).len ≤ 1520 := by
    have h' := stdNatF_len_le (var 1)
    rw [h1] at h'
    omega
  have hstd0 : (stdNatF (var 0)).len ≤ 1480 := by
    have h' := stdNatF_len_le (var 0)
    rw [h0] at h'
    omega
  have hSI : (origSyntaxSymIdxF.{u} origSymVarR (liftTerm 2 i) (var 1)).len ≤ 10 ^ 52 :=
    origSyntaxSymIdxF_len_le_num origSymVarR (liftTerm 2 i) (var 1)
      origSymVarR_C_le origSymVarR_K_le (by omega) (by omega)
  have hSA : (origSyntaxSymAtF.{u} origSymLpR (var 0)).len ≤ 10 ^ 52 :=
    origSyntaxSymAtF_len_le_num origSymLpR (var 0) origSymLpR_C_le origSymLpR_K_le (by omega)
  have hET2 : (origFreeInExTail2F.{u} (liftTerm 2 exSeq) (var 1) (var 0) (liftTerm 2 i)
      (liftTerm 2 code) (liftTerm 2 k) (liftTerm 2 G)).len ≤ 10 ^ 54 :=
    origFreeInExTail2F_num (liftTerm 2 exSeq) (var 1) (var 0) (liftTerm 2 i)
      (liftTerm 2 code) (liftTerm 2 k) (liftTerm 2 G)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  refine le_trans h ?_
  omega

private theorem origFreeInConsTail2F_num.{u} (lpSeq tCode tsArity tsCode code k G : ChoraTerm)
    (hlp : (encodeChoraTerm lpSeq).length ≤ 50) (htc : (encodeChoraTerm tCode).length ≤ 50)
    (_hta : (encodeChoraTerm tsArity).length ≤ 50) (hts : (encodeChoraTerm tsCode).length ≤ 50)
    (hc : (encodeChoraTerm code).length ≤ 50) (_hk : (encodeChoraTerm k).length ≤ 50)
    (_hG : (encodeChoraTerm G).length ≤ 50) :
    (origFreeInConsTail2F.{u} lpSeq tCode tsArity tsCode code k G).len ≤ 10 ^ 54 := by
  have h := origFreeInConsTail2F_len_le lpSeq tCode tsArity tsCode code k G
  have h0 := var_len 0
  have hlpl := liftTerm_len_le 1 lpSeq
  have htcl := liftTerm_len_le 1 tCode
  have htsl := liftTerm_len_le 1 tsCode
  have hcl := liftTerm_len_le 1 code
  have hstd0 : (stdNatF (var 0)).len ≤ 1480 := by
    have h' := stdNatF_len_le (var 0)
    rw [h0] at h'
    omega
  have hSA : (origSyntaxSymAtF.{u} origSymRpR (var 0)).len ≤ 10 ^ 52 :=
    origSyntaxSymAtF_len_le_num origSymRpR (var 0) origSymRpR_C_le origSymRpR_K_le (by omega)
  have hC4 : (origSeqConcat4F.{u} (liftTerm 1 lpSeq) (liftTerm 1 tCode) (var 0)
      (liftTerm 1 tsCode) (liftTerm 1 code)).len ≤ 10 ^ 45 :=
    origSeqConcat4F_len_le_num (liftTerm 1 lpSeq) (liftTerm 1 tCode) (var 0)
      (liftTerm 1 tsCode) (liftTerm 1 code) (by omega) (by omega) (by omega) (by omega) (by omega)
  refine le_trans h ?_
  omega

private theorem origFreeInConsTailF_num.{u} (lpSeq tCode code k G : ChoraTerm)
    (hlp : (encodeChoraTerm lpSeq).length ≤ 40) (htc : (encodeChoraTerm tCode).length ≤ 28)
    (hc : (encodeChoraTerm code).length ≤ 40) (hk : (encodeChoraTerm k).length ≤ 40)
    (hG : (encodeChoraTerm G).length ≤ 40) :
    (origFreeInConsTailF.{u} lpSeq tCode code k G).len ≤ 10 ^ 63 := by
  have h := origFreeInConsTailF_len_le lpSeq tCode code k G
  have h0 := var_len 0
  have h1 := var_len 1
  have hlpl := liftTerm_len_le 2 lpSeq
  have htcl := liftTerm_len_le 2 tCode
  have hcl := liftTerm_len_le 2 code
  have hkl := liftTerm_len_le 2 k
  have hlG := liftTerm_len_le 2 G
  have hstd1 : (stdNatF (var 1)).len ≤ 1520 := by
    have h' := stdNatF_len_le (var 1)
    rw [h1] at h'
    omega
  have hstd0 : (stdNatF (var 0)).len ≤ 1480 := by
    have h' := stdNatF_len_le (var 0)
    rw [h0] at h'
    omega
  have hMN0 : (origFreeInMemNatF 0 (liftTerm 2 tCode) (liftTerm 2 k) (liftTerm 2 G)).len ≤ 10 ^ 9 :=
    origFreeInMemNatF_num 0 (liftTerm 2 tCode) (liftTerm 2 k) (liftTerm 2 G) (by norm_num)
      (by omega) (by omega) (by omega)
  have hLG : (origSyntaxListGuardF.{u} (var 0) (var 1)).len ≤ 10 ^ 60 :=
    origSyntaxListGuardF_num (var 0) (var 1) (by omega) (by omega)
  have hMN1 : (origFreeInMemNatF 1 (var 0) (liftTerm 2 k) (liftTerm 2 G)).len ≤ 10 ^ 9 :=
    origFreeInMemNatF_num 1 (var 0) (liftTerm 2 k) (liftTerm 2 G) (by norm_num)
      (by omega) (by omega) (by omega)
  have hGZ : (origSyntaxGuardZeroF.{u} 0 (liftTerm 2 tCode)).len ≤ 10 ^ 60 :=
    origSyntaxGuardZeroF_len_le_num 0 (liftTerm 2 tCode) (by norm_num) (by omega)
  have hCT2 : (origFreeInConsTail2F.{u} (liftTerm 2 lpSeq) (liftTerm 2 tCode) (var 1) (var 0)
      (liftTerm 2 code) (liftTerm 2 k) (liftTerm 2 G)).len ≤ 10 ^ 54 :=
    origFreeInConsTail2F_num (liftTerm 2 lpSeq) (liftTerm 2 tCode) (var 1) (var 0)
      (liftTerm 2 code) (liftTerm 2 k) (liftTerm 2 G)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  refine le_trans h ?_
  rw [orF_len, andF_len, andF_len]
  omega

/-! ## Free-in constructor bodies -/

theorem origFreeInVarBodyF_num.{u} (kind code k G : ChoraTerm)
    (hk : (encodeChoraTerm kind).length ≤ 30) (hc : (encodeChoraTerm code).length ≤ 30)
    (hk2 : (encodeChoraTerm k).length ≤ 30) :
    (origFreeInVarBodyF.{u} kind code k G).len ≤ 10 ^ 54 := by
  have h := origFreeInVarBodyF_len_le kind code k G
  have h1 := constNatF_len_le 0 kind
  have h2 := stdNatF_len_le code
  have h3 := stdNatF_len_le k
  have hSI : (origSyntaxSymIdxF.{u} origSymVarR k code).len ≤ 10 ^ 52 :=
    origSyntaxSymIdxF_len_le_num origSymVarR k code origSymVarR_C_le origSymVarR_K_le
      (by omega) (by omega)
  refine le_trans h ?_
  omega

theorem origFreeInUnaryBodyF_num.{u} {R : ℕ → Prop} (head : ChoraRel1.{u} R)
    (kc ck : ℕ) (kind code k G : ChoraTerm)
    (hheadC : head.C ≤ 10 ^ 50) (hheadK : head.K ≤ 10 ^ 50)
    (hkc : kc ≤ 2) (hck : ck ≤ 2)
    (hk : (encodeChoraTerm kind).length ≤ 30) (hc : (encodeChoraTerm code).length ≤ 30)
    (hk2 : (encodeChoraTerm k).length ≤ 30) (hG : (encodeChoraTerm G).length ≤ 30) :
    (origFreeInUnaryBodyF.{u} head kc (fun t kk gg => origFreeInMemNatF ck t kk gg)
      kind code k G).len ≤ 10 ^ 55 := by
  have h := origFreeInUnaryBodyF_len_le head kc (fun t kk gg => origFreeInMemNatF ck t kk gg)
    kind code k G
  have h0 := var_len 0
  have h1 := var_len 1
  have hlc := liftTerm_len_le 2 code
  have hlk := liftTerm_len_le 2 k
  have hlG := liftTerm_len_le 2 G
  have hl2k := liftTerm_len_le 2 (liftTerm 2 k)
  have hl2G := liftTerm_len_le 2 (liftTerm 2 G)
  have hstd1 : (stdNatF (var 1)).len ≤ 1520 := by
    have h' := stdNatF_len_le (var 1)
    rw [h1] at h'
    omega
  have hstd0 : (stdNatF (var 0)).len ≤ 1480 := by
    have h' := stdNatF_len_le (var 0)
    rw [h0] at h'
    omega
  have hk1 := constNatF_len_le kc kind
  have hc1 := stdNatF_len_le code
  have hk2a := stdNatF_len_le k
  have hSA1 : (origSyntaxSymAtF.{u} head (var 1)).len ≤ 10 ^ 52 :=
    origSyntaxSymAtF_len_le_num head (var 1) hheadC hheadK (by omega)
  have hSA2 : (origSyntaxSymAtF.{u} origSymLpR (var 0)).len ≤ 10 ^ 52 :=
    origSyntaxSymAtF_len_le_num origSymLpR (var 0) origSymLpR_C_le origSymLpR_K_le (by omega)
  have hUT : (origFreeInUnaryTailF.{u} (fun t kk gg => origFreeInMemNatF ck t kk gg)
      (var 1) (var 0) (liftTerm 2 code) (liftTerm 2 k) (liftTerm 2 G)).len ≤ 10 ^ 54 :=
    origFreeInUnaryTailF_num (fun t kk gg => origFreeInMemNatF ck t kk gg)
      (var 1) (var 0) (liftTerm 2 code) (liftTerm 2 k) (liftTerm 2 G)
      (origFreeInMemNatF_num ck (var 1) (liftTerm 2 (liftTerm 2 k))
        (liftTerm 2 (liftTerm 2 G)) hck (by omega) (by omega) (by omega))
      (by omega) (by omega) (by omega) (by omega) (by omega)
  refine le_trans h ?_
  omega

theorem origFreeInIdx3BodyF_num.{u} {R : ℕ → ℕ → ℕ → Prop} (r : ChoraRel3.{u} R)
    (kc ck : ℕ) (kind code k G : ChoraTerm)
    (hC : r.C ≤ 10 ^ 50) (hK : r.K ≤ 10 ^ 50) (hkc : kc ≤ 2) (hck : ck ≤ 2)
    (hk : (encodeChoraTerm kind).length ≤ 30) (hc : (encodeChoraTerm code).length ≤ 30)
    (hk2 : (encodeChoraTerm k).length ≤ 30) (hG : (encodeChoraTerm G).length ≤ 30) :
    (origFreeInIdx3BodyF.{u} r kc ck kind code k G).len ≤ 10 ^ 63 := by
  have h := origFreeInIdx3BodyF_len_le r kc ck kind code k G
  have h0 := var_len 0
  have h1 := var_len 1
  have hlc := liftTerm_len_le 2 code
  have hlk := liftTerm_len_le 2 k
  have hlG := liftTerm_len_le 2 G
  have hstd1 : (stdNatF (var 1)).len ≤ 1520 := by
    have h' := stdNatF_len_le (var 1)
    rw [h1] at h'
    omega
  have hstd0 : (stdNatF (var 0)).len ≤ 1480 := by
    have h' := stdNatF_len_le (var 0)
    rw [h0] at h'
    omega
  have hk1 := constNatF_len_le kc kind
  have hc1 := stdNatF_len_le code
  have hk2a := stdNatF_len_le k
  have hIT : (origFreeInIdx3TailF.{u} r ck (var 1) (var 0) (liftTerm 2 code)
      (liftTerm 2 k) (liftTerm 2 G)).len ≤ 10 ^ 62 :=
    origFreeInIdx3TailF_num r ck (var 1) (var 0) (liftTerm 2 code) (liftTerm 2 k)
      (liftTerm 2 G) hC hK hck (by omega) (by omega) (by omega) (by omega) (by omega)
  refine le_trans h ?_
  omega

theorem origFreeInBinBodyF_num.{u} {R : ℕ → Prop} (mid : ChoraRel1.{u} R)
    (kc ck ck2 : ℕ) (kind code k G : ChoraTerm)
    (hC : mid.C ≤ 10 ^ 50) (hK : mid.K ≤ 10 ^ 50)
    (hkc : kc ≤ 2) (hck : ck ≤ 2) (hck2 : ck2 ≤ 2)
    (hk : (encodeChoraTerm kind).length ≤ 30) (hc : (encodeChoraTerm code).length ≤ 30)
    (hk2 : (encodeChoraTerm k).length ≤ 30) (hG : (encodeChoraTerm G).length ≤ 30) :
    (origFreeInBinBodyF.{u} mid kc (fun t kk gg => origFreeInMemNatF ck t kk gg)
      (fun t => origSyntaxGuardZeroF.{u} ck2 t) kind code k G).len ≤ 10 ^ 64 := by
  have h := origFreeInBinBodyF_len_le mid kc (fun t kk gg => origFreeInMemNatF ck t kk gg)
    (fun t => origSyntaxGuardZeroF.{u} ck2 t) kind code k G
  have h0 := var_len 0
  have h1 := var_len 1
  have hlc := liftTerm_len_le 2 code
  have hlk := liftTerm_len_le 2 k
  have hlG := liftTerm_len_le 2 G
  have hlv1 := liftTerm_len_le 1 (var 0)
  have hlv2 := liftTerm_len_le 2 (var 0)
  have hlv := liftTerm_len_le 1 (liftTerm 2 (var 0))
  have hl1k := liftTerm_len_le 1 (liftTerm 2 k)
  have hl1G := liftTerm_len_le 1 (liftTerm 2 G)
  have hl2k := liftTerm_len_le 2 (liftTerm 2 k)
  have hl2G := liftTerm_len_le 2 (liftTerm 2 G)
  have hl1k2 := liftTerm_len_le 1 (liftTerm 2 (liftTerm 2 k))
  have hl1G2 := liftTerm_len_le 1 (liftTerm 2 (liftTerm 2 G))
  have hstd1 : (stdNatF (var 1)).len ≤ 1520 := by
    have h' := stdNatF_len_le (var 1)
    rw [h1] at h'
    omega
  have hstd0 : (stdNatF (var 0)).len ≤ 1480 := by
    have h' := stdNatF_len_le (var 0)
    rw [h0] at h'
    omega
  have hk1 := constNatF_len_le kc kind
  have hc1 := stdNatF_len_le code
  have hk2a := stdNatF_len_le k
  have hSA : (origSyntaxSymAtF.{u} origSymLpR (var 1)).len ≤ 10 ^ 52 :=
    origSyntaxSymAtF_len_le_num origSymLpR (var 1) origSymLpR_C_le origSymLpR_K_le (by omega)
  have hc1' : (origFreeInMemNatF ck (liftTerm 1 (liftTerm 2 (var 0)))
      (liftTerm 1 (liftTerm 2 (liftTerm 2 k)))
      (liftTerm 1 (liftTerm 2 (liftTerm 2 G)))).len ≤ 10 ^ 9 :=
    origFreeInMemNatF_num ck (liftTerm 1 (liftTerm 2 (var 0)))
      (liftTerm 1 (liftTerm 2 (liftTerm 2 k)))
      (liftTerm 1 (liftTerm 2 (liftTerm 2 G))) hck (by omega) (by omega) (by omega)
  have hc2' : (origFreeInMemNatF ck (liftTerm 1 (var 0))
      (liftTerm 1 (liftTerm 2 (liftTerm 2 k)))
      (liftTerm 1 (liftTerm 2 (liftTerm 2 G)))).len ≤ 10 ^ 9 :=
    origFreeInMemNatF_num ck (liftTerm 1 (var 0))
      (liftTerm 1 (liftTerm 2 (liftTerm 2 k)))
      (liftTerm 1 (liftTerm 2 (liftTerm 2 G))) hck (by omega) (by omega) (by omega)
  have hg1' : (origSyntaxGuardZeroF.{u} ck2 (liftTerm 1 (var 0))).len ≤ 10 ^ 60 :=
    origSyntaxGuardZeroF_len_le_num ck2 (liftTerm 1 (var 0)) hck2 (by omega)
  have hg2' : (origSyntaxGuardZeroF.{u} ck2 (liftTerm 1 (liftTerm 2 (var 0)))).len ≤ 10 ^ 60 :=
    origSyntaxGuardZeroF_len_le_num ck2 (liftTerm 1 (liftTerm 2 (var 0))) hck2 (by omega)
  have hBT : (origFreeInBinTailF.{u} mid (fun t kk gg => origFreeInMemNatF ck t kk gg)
      (fun t => origSyntaxGuardZeroF.{u} ck2 t) (var 1) (var 0) (liftTerm 2 code)
      (liftTerm 2 k) (liftTerm 2 G)).len ≤ 10 ^ 63 := by
    exact origFreeInBinTailF_num (mid := mid)
      (child := fun t kk gg => origFreeInMemNatF ck t kk gg)
      (guard := fun t => origSyntaxGuardZeroF.{u} ck2 t)
      (l := var 1) (t1 := var 0) (code := liftTerm 2 code) (k := liftTerm 2 k)
      (G := liftTerm 2 G)
      (hmidC := hC) (hmidK := hK) (hc1 := hc1') (hc2 := hc2') (hg1 := hg1') (hg2 := hg2')
      (hl := by omega) (ht1 := by omega) (hc := by omega) (hk := by omega) (hG := by omega)
  refine le_trans h ?_
  omega

theorem origFreeInInfixBodyF_num.{u} {R : ℕ → Prop} (mid : ChoraRel1.{u} R)
    (kc ck ck2 : ℕ) (kind code k G : ChoraTerm)
    (hC : mid.C ≤ 10 ^ 50) (hK : mid.K ≤ 10 ^ 50)
    (hkc : kc ≤ 2) (hck : ck ≤ 2) (hck2 : ck2 ≤ 2)
    (hk : (encodeChoraTerm kind).length ≤ 30) (hc : (encodeChoraTerm code).length ≤ 30)
    (hk2 : (encodeChoraTerm k).length ≤ 30) (hG : (encodeChoraTerm G).length ≤ 30) :
    (origFreeInInfixBodyF.{u} mid kc (fun t kk gg => origFreeInMemNatF ck t kk gg)
      (fun t => origSyntaxGuardZeroF.{u} ck2 t) kind code k G).len ≤ 10 ^ 64 := by
  have h := origFreeInInfixBodyF_len_le mid kc (fun t kk gg => origFreeInMemNatF ck t kk gg)
    (fun t => origSyntaxGuardZeroF.{u} ck2 t) kind code k G
  have h0 := var_len 0
  have hlc := liftTerm_len_le 1 code
  have hlk := liftTerm_len_le 1 k
  have hlG := liftTerm_len_le 1 G
  have hl2v := liftTerm_len_le 2 (var 0)
  have hl2k := liftTerm_len_le 2 (liftTerm 1 k)
  have hl2G := liftTerm_len_le 2 (liftTerm 1 G)
  have hstd0 : (stdNatF (var 0)).len ≤ 1480 := by
    have h' := stdNatF_len_le (var 0)
    rw [h0] at h'
    omega
  have hk1 := constNatF_len_le kc kind
  have hc1 := stdNatF_len_le code
  have hk2a := stdNatF_len_le k
  have hc1' : (origFreeInMemNatF ck (liftTerm 2 (var 0))
      (liftTerm 2 (liftTerm 1 k)) (liftTerm 2 (liftTerm 1 G))).len ≤ 10 ^ 9 :=
    origFreeInMemNatF_num ck (liftTerm 2 (var 0))
      (liftTerm 2 (liftTerm 1 k)) (liftTerm 2 (liftTerm 1 G)) hck
      (by omega) (by omega) (by omega)
  have hc2' : (origFreeInMemNatF ck (var 0)
      (liftTerm 2 (liftTerm 1 k)) (liftTerm 2 (liftTerm 1 G))).len ≤ 10 ^ 9 :=
    origFreeInMemNatF_num ck (var 0)
      (liftTerm 2 (liftTerm 1 k)) (liftTerm 2 (liftTerm 1 G)) hck
      (by omega) (by omega) (by omega)
  have hg1' : (origSyntaxGuardZeroF.{u} ck2 (var 0)).len ≤ 10 ^ 60 :=
    origSyntaxGuardZeroF_len_le_num ck2 (var 0) hck2 (by omega)
  have hg2' : (origSyntaxGuardZeroF.{u} ck2 (liftTerm 2 (var 0))).len ≤ 10 ^ 60 :=
    origSyntaxGuardZeroF_len_le_num ck2 (liftTerm 2 (var 0)) hck2 (by omega)
  have hIT : (origFreeInInfixTailF.{u} mid (fun t kk gg => origFreeInMemNatF ck t kk gg)
      (fun t => origSyntaxGuardZeroF.{u} ck2 t) (var 0) (liftTerm 1 code)
      (liftTerm 1 k) (liftTerm 1 G)).len ≤ 10 ^ 61 :=
    origFreeInInfixTailF_num (mid := mid)
      (child := fun t kk gg => origFreeInMemNatF ck t kk gg)
      (guard := fun t => origSyntaxGuardZeroF.{u} ck2 t)
      (t1 := var 0) (code := liftTerm 1 code) (k := liftTerm 1 k) (G := liftTerm 1 G)
      (hmidC := hC) (hmidK := hK) (hc1 := hc1') (hc2 := hc2') (hg1 := hg1') (hg2 := hg2')
      (ht1 := by omega) (hc := by omega) (_hk := by omega) (_hG := by omega)
  refine le_trans h ?_
  omega

theorem origFreeInExBodyF_num.{u} (kind code k G : ChoraTerm)
    (hk : (encodeChoraTerm kind).length ≤ 30) (hc : (encodeChoraTerm code).length ≤ 30)
    (hk2 : (encodeChoraTerm k).length ≤ 30) (hG : (encodeChoraTerm G).length ≤ 30) :
    (origFreeInExBodyF.{u} kind code k G).len ≤ 10 ^ 57 := by
  have h := origFreeInExBodyF_len_le kind code k G
  have h0 := var_len 0
  have h1 := var_len 1
  have hlc := liftTerm_len_le 2 code
  have hlk := liftTerm_len_le 2 k
  have hlG := liftTerm_len_le 2 G
  have hstd1 : (stdNatF (var 1)).len ≤ 1520 := by
    have h' := stdNatF_len_le (var 1)
    rw [h1] at h'
    omega
  have hstd0 : (stdNatF (var 0)).len ≤ 1480 := by
    have h' := stdNatF_len_le (var 0)
    rw [h0] at h'
    omega
  have hk1 := constNatF_len_le 2 kind
  have hc1 := stdNatF_len_le code
  have hk2a := stdNatF_len_le k
  have hSA : (origSyntaxSymAtF.{u} origSymExR (var 1)).len ≤ 10 ^ 52 :=
    origSyntaxSymAtF_len_le_num origSymExR (var 1) origSymExR_C_le origSymExR_K_le (by omega)
  have hET : (origFreeInExTailF.{u} (var 1) (var 0) (liftTerm 2 code) (liftTerm 2 k)
      (liftTerm 2 G)).len ≤ 10 ^ 55 :=
    origFreeInExTailF_num (var 1) (var 0) (liftTerm 2 code) (liftTerm 2 k) (liftTerm 2 G)
      (by omega) (by omega) (by omega) (by omega) (by omega)
  refine le_trans h ?_
  omega

theorem origFreeInConsBodyF_num.{u} (kind code k G : ChoraTerm)
    (hk : (encodeChoraTerm kind).length ≤ 30) (hc : (encodeChoraTerm code).length ≤ 30)
    (hk2 : (encodeChoraTerm k).length ≤ 30) (hG : (encodeChoraTerm G).length ≤ 30) :
    (origFreeInConsBodyF.{u} kind code k G).len ≤ 10 ^ 64 := by
  have h := origFreeInConsBodyF_len_le kind code k G
  have h0 := var_len 0
  have h1 := var_len 1
  have hlc := liftTerm_len_le 2 code
  have hlk := liftTerm_len_le 2 k
  have hlG := liftTerm_len_le 2 G
  have hstd1 : (stdNatF (var 1)).len ≤ 1520 := by
    have h' := stdNatF_len_le (var 1)
    rw [h1] at h'
    omega
  have hstd0 : (stdNatF (var 0)).len ≤ 1480 := by
    have h' := stdNatF_len_le (var 0)
    rw [h0] at h'
    omega
  have hk1 := constNatF_len_le 1 kind
  have hc1 := stdNatF_len_le code
  have hk2a := stdNatF_len_le k
  have hSA : (origSyntaxSymAtF.{u} origSymLpR (var 1)).len ≤ 10 ^ 52 :=
    origSyntaxSymAtF_len_le_num origSymLpR (var 1) origSymLpR_C_le origSymLpR_K_le (by omega)
  have hCT : (origFreeInConsTailF.{u} (var 1) (var 0) (liftTerm 2 code) (liftTerm 2 k)
      (liftTerm 2 G)).len ≤ 10 ^ 63 :=
    origFreeInConsTailF_num (var 1) (var 0) (liftTerm 2 code) (liftTerm 2 k) (liftTerm 2 G)
      (by omega) (by omega) (by omega) (by omega) (by omega)
  refine le_trans h ?_
  omega

