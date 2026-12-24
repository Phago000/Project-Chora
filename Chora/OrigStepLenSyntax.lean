/-
Copyright (c) 2026 Project Chora. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Project Chora
-/
module
public import Chora.OrigStepDefLen
/-!
# Numeric length bounds for the original-syntax guard, relations and concatenations

The symbol-code relations of Wave 1 are bounded in `.C` and `.K` by coarse
monomorphic numeric lemmas, and the sequence-concatenation gadgets are bounded
numerically from the Wave 1 bounds in `OrigStepDefLen`.  These feed the
length bounds of the thirteen syntax constructor rules, the closed syntax graph
and finally `origSyntaxGuardZeroF_len_le_num`.
-/
set_option linter.style.longLine false
set_option linter.unusedSimpArgs false
set_option linter.style.multiGoal false
set_option linter.style.numericProjections false
set_option linter.longDeclaration false
@[expose] public section

/-! ## Symbol-code relations -/

theorem origSymVarR_C_le : origSymVarR.{u}.C ≤ 10 ^ 50 := by
  have ht := origSymTuple4R_CK
  have h0 := seqElemConstR_CK 0 7 (by omega) (by omega)
  have h1 := seqElemConstR_CK 1 1 (by omega) (by omega)
  have h2 := elemAtIdxR_CK 2 (by omega)
  have h3 := seqElemConstR_CK 3 0 (by omega) (by omega)
  have hC : origSymVarR.{u}.C = origSymTuple4R.{u}.C +
      ((seqElemConstR.{u} 0 7).C + ((seqElemConstR.{u} 1 1).C +
        ((elemAtIdxR.{u} 2).C + (seqElemConstR.{u} 3 0).C + 1000) + 1000) + 1000) + 1000 := rfl
  rw [hC]
  omega

theorem origSymVarR_K_le : origSymVarR.{u}.K ≤ 10 ^ 50 := by
  have ht := origSymTuple4R_CK
  have h0 := seqElemConstR_CK 0 7 (by omega) (by omega)
  have h1 := seqElemConstR_CK 1 1 (by omega) (by omega)
  have h2 := elemAtIdxR_CK 2 (by omega)
  have h3 := seqElemConstR_CK 3 0 (by omega) (by omega)
  have hK : origSymVarR.{u}.K = origSymTuple4R.{u}.K +
      ((seqElemConstR.{u} 0 7).K + ((seqElemConstR.{u} 1 1).K +
        ((elemAtIdxR.{u} 2).K + (seqElemConstR.{u} 3 0).K + 100000) + 100000) + 100000) + 100000 := by
    unfold origSymVarR
    rw [rel2And_K, rel2And_K, rel2And_K, rel2And_K,
      rel1Of2Right_K, rel1Of2Right_K, rel1Of2Right_K, rel1Of2Right_K]
  rw [hK]
  omega

theorem origSymConstR_C_le : origSymConstR.{u}.C ≤ 10 ^ 50 := by
  have ht := origSymTuple4R_CK
  have h0 := seqElemConstR_CK 0 6 (by omega) (by omega)
  have h1 := seqElemConstR_CK 1 0 (by omega) (by omega)
  have h2 := elemAtIdxR_CK 2 (by omega)
  have h3 := seqElemConstR_CK 3 0 (by omega) (by omega)
  have hC : origSymConstR.{u}.C = origSymTuple4R.{u}.C +
      ((seqElemConstR.{u} 0 6).C + ((seqElemConstR.{u} 1 0).C +
        ((elemAtIdxR.{u} 2).C + (seqElemConstR.{u} 3 0).C + 1000) + 1000) + 1000) + 1000 := rfl
  rw [hC]
  omega

theorem origSymConstR_K_le : origSymConstR.{u}.K ≤ 10 ^ 50 := by
  have ht := origSymTuple4R_CK
  have h0 := seqElemConstR_CK 0 6 (by omega) (by omega)
  have h1 := seqElemConstR_CK 1 0 (by omega) (by omega)
  have h2 := elemAtIdxR_CK 2 (by omega)
  have h3 := seqElemConstR_CK 3 0 (by omega) (by omega)
  have hK : origSymConstR.{u}.K = origSymTuple4R.{u}.K +
      ((seqElemConstR.{u} 0 6).K + ((seqElemConstR.{u} 1 0).K +
        ((elemAtIdxR.{u} 2).K + (seqElemConstR.{u} 3 0).K + 100000) + 100000) + 100000) + 100000 := by
    unfold origSymConstR
    rw [rel2And_K, rel2And_K, rel2And_K, rel2And_K,
      rel1Of2Right_K, rel1Of2Right_K, rel1Of2Right_K, rel1Of2Right_K]
  rw [hK]
  omega

theorem origSymUnivR_C_le : origSymUnivR.{u}.C ≤ 10 ^ 50 := by
  have ht := origSymTuple4R_CK
  have h0 := seqElemConstR_CK 0 8 (by omega) (by omega)
  have h1 := seqElemConstR_CK 1 2 (by omega) (by omega)
  have h2 := seqElemConstR_CK 2 0 (by omega) (by omega)
  have h3 := seqElemConstR_CK 3 1 (by omega) (by omega)
  have hC : origSymUnivR.{u}.C = origSymTuple4R.{u}.C +
      ((seqElemConstR.{u} 0 8).C + ((seqElemConstR.{u} 1 2).C +
        ((seqElemConstR.{u} 2 0).C + (seqElemConstR.{u} 3 1).C + 1000) + 1000) + 1000) + 1000 := rfl
  rw [hC]
  omega

theorem origSymUnivR_K_le : origSymUnivR.{u}.K ≤ 10 ^ 50 := by
  have ht := origSymTuple4R_CK
  have h0 := seqElemConstR_CK 0 8 (by omega) (by omega)
  have h1 := seqElemConstR_CK 1 2 (by omega) (by omega)
  have h2 := seqElemConstR_CK 2 0 (by omega) (by omega)
  have h3 := seqElemConstR_CK 3 1 (by omega) (by omega)
  have hK : origSymUnivR.{u}.K = origSymTuple4R.{u}.K +
      ((seqElemConstR.{u} 0 8).K + ((seqElemConstR.{u} 1 2).K +
        ((seqElemConstR.{u} 2 0).K + (seqElemConstR.{u} 3 1).K + 100000) + 100000) + 100000) + 100000 := by
    unfold origSymUnivR
    rw [rel1And_K, rel1And_K, rel1And_K, rel1And_K]
  rw [hK]
  omega

theorem origSymThetaR_C_le : origSymThetaR.{u}.C ≤ 10 ^ 50 := by
  have ht := origSymTuple4R_CK
  have h0 := seqElemConstR_CK 0 8 (by omega) (by omega)
  have h1 := seqElemConstR_CK 1 3 (by omega) (by omega)
  have h2 := seqElemConstR_CK 2 0 (by omega) (by omega)
  have h3 := seqElemConstR_CK 3 1 (by omega) (by omega)
  have hC : origSymThetaR.{u}.C = origSymTuple4R.{u}.C +
      ((seqElemConstR.{u} 0 8).C + ((seqElemConstR.{u} 1 3).C +
        ((seqElemConstR.{u} 2 0).C + (seqElemConstR.{u} 3 1).C + 1000) + 1000) + 1000) + 1000 := rfl
  rw [hC]
  omega

theorem origSymThetaR_K_le : origSymThetaR.{u}.K ≤ 10 ^ 50 := by
  have ht := origSymTuple4R_CK
  have h0 := seqElemConstR_CK 0 8 (by omega) (by omega)
  have h1 := seqElemConstR_CK 1 3 (by omega) (by omega)
  have h2 := seqElemConstR_CK 2 0 (by omega) (by omega)
  have h3 := seqElemConstR_CK 3 1 (by omega) (by omega)
  have hK : origSymThetaR.{u}.K = origSymTuple4R.{u}.K +
      ((seqElemConstR.{u} 0 8).K + ((seqElemConstR.{u} 1 3).K +
        ((seqElemConstR.{u} 2 0).K + (seqElemConstR.{u} 3 1).K + 100000) + 100000) + 100000) + 100000 := by
    unfold origSymThetaR
    rw [rel1And_K, rel1And_K, rel1And_K, rel1And_K]
  rw [hK]
  omega

theorem origSymMemR_C_le : origSymMemR.{u}.C ≤ 10 ^ 50 := by
  have ht := origSymTuple4R_CK
  have h0 := seqElemConstR_CK 0 9 (by omega) (by omega)
  have h1 := seqElemConstR_CK 1 5 (by omega) (by omega)
  have h2 := seqElemConstR_CK 2 0 (by omega) (by omega)
  have h3 := seqElemConstR_CK 3 2 (by omega) (by omega)
  have hC : origSymMemR.{u}.C = origSymTuple4R.{u}.C +
      ((seqElemConstR.{u} 0 9).C + ((seqElemConstR.{u} 1 5).C +
        ((seqElemConstR.{u} 2 0).C + (seqElemConstR.{u} 3 2).C + 1000) + 1000) + 1000) + 1000 := rfl
  rw [hC]
  omega

theorem origSymMemR_K_le : origSymMemR.{u}.K ≤ 10 ^ 50 := by
  have ht := origSymTuple4R_CK
  have h0 := seqElemConstR_CK 0 9 (by omega) (by omega)
  have h1 := seqElemConstR_CK 1 5 (by omega) (by omega)
  have h2 := seqElemConstR_CK 2 0 (by omega) (by omega)
  have h3 := seqElemConstR_CK 3 2 (by omega) (by omega)
  have hK : origSymMemR.{u}.K = origSymTuple4R.{u}.K +
      ((seqElemConstR.{u} 0 9).K + ((seqElemConstR.{u} 1 5).K +
        ((seqElemConstR.{u} 2 0).K + (seqElemConstR.{u} 3 2).K + 100000) + 100000) + 100000) + 100000 := by
    unfold origSymMemR
    rw [rel1And_K, rel1And_K, rel1And_K, rel1And_K]
  rw [hK]
  omega

theorem origSymFuncR_C_le : origSymFuncR.{u}.C ≤ 10 ^ 50 := by
  have ht := origSymTuple4R_CK
  have h0 := seqElemConstR_CK 0 8 (by omega) (by omega)
  have h1 := seqElemConstR_CK 1 4 (by omega) (by omega)
  have h2 := elemAtIdxR_CK 2 (by omega)
  have h3 := elemAtIdxR_CK 3 (by omega)
  have hC : origSymFuncR.{u}.C = origSymTuple4R.{u}.C +
      ((seqElemConstR.{u} 0 8).C + ((seqElemConstR.{u} 1 4).C +
        ((elemAtIdxR.{u} 2).C + (elemAtIdxR.{u} 3).C + 1000) + 1000) + 1000) + 1000 := rfl
  rw [hC]
  omega

theorem origSymFuncR_K_le : origSymFuncR.{u}.K ≤ 10 ^ 50 := by
  have ht := origSymTuple4R_CK
  have h0 := seqElemConstR_CK 0 8 (by omega) (by omega)
  have h1 := seqElemConstR_CK 1 4 (by omega) (by omega)
  have h2 := elemAtIdxR_CK 2 (by omega)
  have h3 := elemAtIdxR_CK 3 (by omega)
  have hK : origSymFuncR.{u}.K = origSymTuple4R.{u}.K +
      ((seqElemConstR.{u} 0 8).K + ((seqElemConstR.{u} 1 4).K +
        ((elemAtIdxR.{u} 2).K + (elemAtIdxR.{u} 3).K + 100000) + 100000) + 100000) + 100000 := by
    unfold origSymFuncR
    rw [rel3And_K, rel3And_K, rel3And_K, rel3And_K, rel1Of3Right_K, rel1Of3Right_K,
      rel1Of3Right_K, rel2Of3ConstMid_K, rel2Of3ConstLeft_K]
  rw [hK]
  omega

theorem origSymRelR_C_le : origSymRelR.{u}.C ≤ 10 ^ 50 := by
  have ht := origSymTuple4R_CK
  have h0 := seqElemConstR_CK 0 9 (by omega) (by omega)
  have h1 := seqElemConstR_CK 1 6 (by omega) (by omega)
  have h2 := elemAtIdxR_CK 2 (by omega)
  have h3 := elemAtIdxR_CK 3 (by omega)
  have hC : origSymRelR.{u}.C = origSymTuple4R.{u}.C +
      ((seqElemConstR.{u} 0 9).C + ((seqElemConstR.{u} 1 6).C +
        ((elemAtIdxR.{u} 2).C + (elemAtIdxR.{u} 3).C + 1000) + 1000) + 1000) + 1000 := rfl
  rw [hC]
  omega

theorem origSymRelR_K_le : origSymRelR.{u}.K ≤ 10 ^ 50 := by
  have ht := origSymTuple4R_CK
  have h0 := seqElemConstR_CK 0 9 (by omega) (by omega)
  have h1 := seqElemConstR_CK 1 6 (by omega) (by omega)
  have h2 := elemAtIdxR_CK 2 (by omega)
  have h3 := elemAtIdxR_CK 3 (by omega)
  have hK : origSymRelR.{u}.K = origSymTuple4R.{u}.K +
      ((seqElemConstR.{u} 0 9).K + ((seqElemConstR.{u} 1 6).K +
        ((elemAtIdxR.{u} 2).K + (elemAtIdxR.{u} 3).K + 100000) + 100000) + 100000) + 100000 := by
    unfold origSymRelR
    rw [rel3And_K, rel3And_K, rel3And_K, rel3And_K, rel1Of3Right_K, rel1Of3Right_K,
      rel1Of3Right_K, rel2Of3ConstMid_K, rel2Of3ConstLeft_K]
  rw [hK]
  omega

theorem origSymBotR_C_le : origSymBotR.{u}.C ≤ 10 ^ 50 :=
  le_trans (origSymConstTagR_CK 0 (by norm_num)).1 (by norm_num)

theorem origSymBotR_K_le : origSymBotR.{u}.K ≤ 10 ^ 50 :=
  le_trans (origSymConstTagR_CK 0 (by norm_num)).2 (by norm_num)

theorem origSymImpR_C_le : origSymImpR.{u}.C ≤ 10 ^ 50 :=
  le_trans (origSymConstTagR_CK 1 (by norm_num)).1 (by norm_num)

theorem origSymImpR_K_le : origSymImpR.{u}.K ≤ 10 ^ 50 :=
  le_trans (origSymConstTagR_CK 1 (by norm_num)).2 (by norm_num)

theorem origSymNegR_C_le : origSymNegR.{u}.C ≤ 10 ^ 50 :=
  le_trans (origSymConstTagR_CK 2 (by norm_num)).1 (by norm_num)

theorem origSymNegR_K_le : origSymNegR.{u}.K ≤ 10 ^ 50 :=
  le_trans (origSymConstTagR_CK 2 (by norm_num)).2 (by norm_num)

theorem origSymExR_C_le : origSymExR.{u}.C ≤ 10 ^ 50 :=
  le_trans (origSymConstTagR_CK 3 (by norm_num)).1 (by norm_num)

theorem origSymExR_K_le : origSymExR.{u}.K ≤ 10 ^ 50 :=
  le_trans (origSymConstTagR_CK 3 (by norm_num)).2 (by norm_num)

theorem origSymLpR_C_le : origSymLpR.{u}.C ≤ 10 ^ 50 :=
  le_trans (origSymConstTagR_CK 4 (by norm_num)).1 (by norm_num)

theorem origSymLpR_K_le : origSymLpR.{u}.K ≤ 10 ^ 50 :=
  le_trans (origSymConstTagR_CK 4 (by norm_num)).2 (by norm_num)

theorem origSymRpR_C_le : origSymRpR.{u}.C ≤ 10 ^ 50 :=
  le_trans (origSymConstTagR_CK 5 (by norm_num)).1 (by norm_num)

theorem origSymRpR_K_le : origSymRpR.{u}.K ≤ 10 ^ 50 :=
  le_trans (origSymConstTagR_CK 5 (by norm_num)).2 (by norm_num)

theorem origSymVarR_CK : origSymVarR.{u}.C ≤ 10 ^ 50 ∧ origSymVarR.{u}.K ≤ 10 ^ 50 :=
  ⟨origSymVarR_C_le, origSymVarR_K_le⟩

theorem origSymConstR_CK : origSymConstR.{u}.C ≤ 10 ^ 50 ∧ origSymConstR.{u}.K ≤ 10 ^ 50 :=
  ⟨origSymConstR_C_le, origSymConstR_K_le⟩

theorem origSymUnivR_CK : origSymUnivR.{u}.C ≤ 10 ^ 50 ∧ origSymUnivR.{u}.K ≤ 10 ^ 50 :=
  ⟨origSymUnivR_C_le, origSymUnivR_K_le⟩

theorem origSymThetaR_CK : origSymThetaR.{u}.C ≤ 10 ^ 50 ∧ origSymThetaR.{u}.K ≤ 10 ^ 50 :=
  ⟨origSymThetaR_C_le, origSymThetaR_K_le⟩

theorem origSymMemR_CK : origSymMemR.{u}.C ≤ 10 ^ 50 ∧ origSymMemR.{u}.K ≤ 10 ^ 50 :=
  ⟨origSymMemR_C_le, origSymMemR_K_le⟩

theorem origSymFuncR_CK : origSymFuncR.{u}.C ≤ 10 ^ 50 ∧ origSymFuncR.{u}.K ≤ 10 ^ 50 :=
  ⟨origSymFuncR_C_le, origSymFuncR_K_le⟩

theorem origSymRelR_CK : origSymRelR.{u}.C ≤ 10 ^ 50 ∧ origSymRelR.{u}.K ≤ 10 ^ 50 :=
  ⟨origSymRelR_C_le, origSymRelR_K_le⟩

theorem origSymBotR_CK : origSymBotR.{u}.C ≤ 10 ^ 50 ∧ origSymBotR.{u}.K ≤ 10 ^ 50 :=
  ⟨origSymBotR_C_le, origSymBotR_K_le⟩

theorem origSymImpR_CK : origSymImpR.{u}.C ≤ 10 ^ 50 ∧ origSymImpR.{u}.K ≤ 10 ^ 50 :=
  ⟨origSymImpR_C_le, origSymImpR_K_le⟩

theorem origSymNegR_CK : origSymNegR.{u}.C ≤ 10 ^ 50 ∧ origSymNegR.{u}.K ≤ 10 ^ 50 :=
  ⟨origSymNegR_C_le, origSymNegR_K_le⟩

theorem origSymExR_CK : origSymExR.{u}.C ≤ 10 ^ 50 ∧ origSymExR.{u}.K ≤ 10 ^ 50 :=
  ⟨origSymExR_C_le, origSymExR_K_le⟩

theorem origSymLpR_CK : origSymLpR.{u}.C ≤ 10 ^ 50 ∧ origSymLpR.{u}.K ≤ 10 ^ 50 :=
  ⟨origSymLpR_C_le, origSymLpR_K_le⟩

theorem origSymRpR_CK : origSymRpR.{u}.C ≤ 10 ^ 50 ∧ origSymRpR.{u}.K ≤ 10 ^ 50 :=
  ⟨origSymRpR_C_le, origSymRpR_K_le⟩

/-! ## Sequence concatenations -/

theorem origSeqConcatF_len_le_num (a b c : ChoraTerm)
    (hS : (encodeChoraTerm a).length + (encodeChoraTerm b).length +
      (encodeChoraTerm c).length ≤ 200) :
    (origSeqConcatF.{u} a b c).len ≤ 10 ^ 43 := by
  have h := origSeqConcatF_len_le a b c
  have hE := origSeqElemR_CK
  have hV := origSeqValidR_CK
  set S : ℕ := (encodeChoraTerm a).length + (encodeChoraTerm b).length +
    (encodeChoraTerm c).length
  have hS1 : S + 128 + 32 ≤ 360 := by omega
  have hS2 : S + 128 + 64 ≤ 400 := by omega
  have hS3 : S + 128 ≤ 340 := by omega
  have hm1 : origSeqElemR.{u}.C * (S + 128 + 32) ≤ 10 ^ 37 * 360 := Nat.mul_le_mul hE.1 hS1
  have hm2 : origSeqValidR.{u}.C * (S + 128 + 64) ≤ 10 ^ 38 * 400 := Nat.mul_le_mul hV.1 hS2
  refine le_trans h ?_
  omega

theorem origSeqConcat3F_len_le_num (a b c res : ChoraTerm)
    (ha : (encodeChoraTerm a).length ≤ 80) (hb : (encodeChoraTerm b).length ≤ 80)
    (hc : (encodeChoraTerm c).length ≤ 80) (hr : (encodeChoraTerm res).length ≤ 80) :
    (origSeqConcat3F.{u} a b c res).len ≤ 10 ^ 44 := by
  have h := origSeqConcat3F_len_le a b c res
  have ha1 := liftTerm_len_le 1 a
  have hb1 := liftTerm_len_le 1 b
  have hc1 := liftTerm_len_le 1 c
  have hr1 := liftTerm_len_le 1 res
  have h0 := var_len 0
  have hA : (origSeqConcatF.{u} (liftTerm 1 a) (liftTerm 1 b) (var 0)).len ≤ 10 ^ 43 :=
    origSeqConcatF_len_le_num (liftTerm 1 a) (liftTerm 1 b) (var 0) (by omega)
  have hB : (origSeqConcatF.{u} (var 0) (liftTerm 1 c) (liftTerm 1 res)).len ≤ 10 ^ 43 :=
    origSeqConcatF_len_le_num (var 0) (liftTerm 1 c) (liftTerm 1 res) (by omega)
  refine le_trans h ?_
  omega

theorem origSeqConcat4F_len_le_num (a b c d res : ChoraTerm)
    (ha : (encodeChoraTerm a).length ≤ 70) (hb : (encodeChoraTerm b).length ≤ 70)
    (hc : (encodeChoraTerm c).length ≤ 70) (hd : (encodeChoraTerm d).length ≤ 70)
    (hr : (encodeChoraTerm res).length ≤ 70) :
    (origSeqConcat4F.{u} a b c d res).len ≤ 10 ^ 45 := by
  have h := origSeqConcat4F_len_le a b c d res
  have ha1 := liftTerm_len_le 1 a
  have hb1 := liftTerm_len_le 1 b
  have hc1 := liftTerm_len_le 1 c
  have hd1 := liftTerm_len_le 1 d
  have hr1 := liftTerm_len_le 1 res
  have h0 := var_len 0
  have hA : (origSeqConcat3F.{u} (liftTerm 1 a) (liftTerm 1 b) (liftTerm 1 c)
      (var 0)).len ≤ 10 ^ 44 :=
    origSeqConcat3F_len_le_num (liftTerm 1 a) (liftTerm 1 b) (liftTerm 1 c) (var 0)
      (by omega) (by omega) (by omega) (by omega)
  have hB : (origSeqConcatF.{u} (var 0) (liftTerm 1 d) (liftTerm 1 res)).len ≤ 10 ^ 43 :=
    origSeqConcatF_len_le_num (var 0) (liftTerm 1 d) (liftTerm 1 res) (by omega)
  refine le_trans h ?_
  omega

theorem origSyntaxCat5F_len_le_num (a b c d e res : ChoraTerm)
    (ha : (encodeChoraTerm a).length ≤ 60) (hb : (encodeChoraTerm b).length ≤ 60)
    (hc : (encodeChoraTerm c).length ≤ 60) (hd : (encodeChoraTerm d).length ≤ 60)
    (he : (encodeChoraTerm e).length ≤ 60) (hr : (encodeChoraTerm res).length ≤ 60) :
    (origSyntaxCat5F.{u} a b c d e res).len ≤ 10 ^ 46 := by
  have h := origSyntaxCat5F_len_le a b c d e res
  have ha1 := liftTerm_len_le 1 a
  have hb1 := liftTerm_len_le 1 b
  have hc1 := liftTerm_len_le 1 c
  have hd1 := liftTerm_len_le 1 d
  have he1 := liftTerm_len_le 1 e
  have hr1 := liftTerm_len_le 1 res
  have h0 := var_len 0
  have hA : (origSeqConcat4F.{u} (liftTerm 1 a) (liftTerm 1 b) (liftTerm 1 c)
      (liftTerm 1 d) (var 0)).len ≤ 10 ^ 45 :=
    origSeqConcat4F_len_le_num (liftTerm 1 a) (liftTerm 1 b) (liftTerm 1 c)
      (liftTerm 1 d) (var 0) (by omega) (by omega) (by omega) (by omega) (by omega)
  have hB : (origSeqConcatF.{u} (var 0) (liftTerm 1 e) (liftTerm 1 res)).len ≤ 10 ^ 43 :=
    origSeqConcatF_len_le_num (var 0) (liftTerm 1 e) (liftTerm 1 res) (by omega)
  refine le_trans h ?_
  omega
