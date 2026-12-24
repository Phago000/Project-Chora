/-
Copyright (c) 2026 Project Chora. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Project Chora
-/
module
public import Chora.OrigStepDef
public import Chora.OrigStepLenBody
public import Chora.OrigStepDefLen
/-!
# Numeric length bounds for the `DefIn` layers, candidates and step

These bounds instantiate the numeric syntax-guard bound from
`OrigStepLenBody` together with the symbolic Wave 1 bounds.
-/
set_option linter.style.longLine false
set_option linter.unusedSimpArgs false
set_option linter.style.multiGoal false
set_option linter.style.numericProjections false
set_option linter.longDeclaration false
@[expose] public section

private theorem origDefAtSF_len_le_gen.{u} (i c m : ChoraTerm)
    (si sc sm uu ef : ℕ)
    (hsi : (stdNatF i).len ≤ si) (hsc : (stdNatF c).len ≤ sc)
    (hsm : (stdNatF m).len ≤ sm)
    (huu : (origUnivAtIF.{u} (liftTerm 1 i) (var 0)).len ≤ uu)
    (hef : (origDefAllEF (liftTerm 1 i) (var 0) (liftTerm 1 c)
      (liftTerm 1 m)).len ≤ ef) :
    (origDefAtSF.{u} i c m).len ≤ si + sc + sm + uu + ef + 20 := by
  unfold origDefAtSF
  simp only [andF_len, existsF_len]
  omega

theorem origDefAtSF_len_le.{u} (i c m : ChoraTerm) :
    (origDefAtSF.{u} i c m).len ≤
      10 ^ 65 * ((encodeChoraTerm i).length + (encodeChoraTerm c).length +
        (encodeChoraTerm m).length + 10) + 10 ^ 65 := by
  have hi1 := one_le_encodeChoraTerm_len i
  have hc1 := one_le_encodeChoraTerm_len c
  have hm1 := one_le_encodeChoraTerm_len m
  have hli := liftTerm_len_le 1 i
  have hlc := liftTerm_len_le 1 c
  have hlm := liftTerm_len_le 1 m
  have h0 := var_len 0
  have hsi := stdNatF_len_le i
  have hsc := stdNatF_len_le c
  have hsm := stdNatF_len_le m
  have huu := origUnivAtIF_len_le (liftTerm 1 i) (var 0)
  have hef := origDefAllEF_len_le (liftTerm 1 i) (var 0) (liftTerm 1 c) (liftTerm 1 m)
  have hgen := origDefAtSF_len_le_gen i c m
    (40 * (encodeChoraTerm i).length + 1400)
    (40 * (encodeChoraTerm c).length + 1400)
    (40 * (encodeChoraTerm m).length + 1400)
    (2000000000000000000000000 * ((encodeChoraTerm (liftTerm 1 i)).length +
      (encodeChoraTerm (var 0)).length) + 10000000000000000000000000)
    (100000000000000000 * ((encodeChoraTerm (liftTerm 1 i)).length +
      (encodeChoraTerm (var 0)).length + (encodeChoraTerm (liftTerm 1 c)).length +
      (encodeChoraTerm (liftTerm 1 m)).length + 10))
    hsi hsc hsm huu hef
  refine le_trans hgen ?_
  omega

private theorem origCandAtSF_len_le_gen.{u} (n m : ChoraTerm)
    (sn sm si lt1 lt2 sc gd df : ℕ)
    (hsn : (stdNatF n).len ≤ sn) (hsm : (stdNatF m).len ≤ sm)
    (hsi : (stdNatF (var 1)).len ≤ si)
    (hlt1 : (natLtF (var 1) (liftTerm 2 n)).len ≤ lt1)
    (hlt2 : (natLtF (var 0) (liftTerm 2 n)).len ≤ lt2)
    (hsc : (stdNatF (var 0)).len ≤ sc)
    (hgd : (origSyntaxGuardZeroF.{u} 2 (var 0)).len ≤ gd)
    (hdf : (origDefAtSF.{u} (var 1) (var 0) (liftTerm 2 m)).len ≤ df) :
    (origCandAtSF.{u} n m).len ≤ sn + sm + si + lt1 + lt2 + sc + gd + df + 20 := by
  unfold origCandAtSF
  simp only [andF_len, existsF_len]
  omega

theorem origCandAtSF_len_le.{u} (n m : ChoraTerm) :
    (origCandAtSF.{u} n m).len ≤
      10 ^ 70 * ((encodeChoraTerm n).length + (encodeChoraTerm m).length + 10) +
        10 ^ 70 := by
  have hn1 := one_le_encodeChoraTerm_len n
  have hm1 := one_le_encodeChoraTerm_len m
  have hln := liftTerm_len_le 2 n
  have hlm := liftTerm_len_le 2 m
  have hsn := stdNatF_len_le n
  have hsm := stdNatF_len_le m
  have hsi := stdNatF_len_le (var 1)
  have hsc := stdNatF_len_le (var 0)
  have h0 := var_len 0
  have h1 := var_len 1
  have hlt1 : (natLtF (var 1) (liftTerm 2 n)).len ≤
      (encodeChoraTerm (var 1)).length + (encodeChoraTerm (liftTerm 2 n)).length + 2 :=
    natLtF_len (var 1) (liftTerm 2 n)
  have hlt2 : (natLtF (var 0) (liftTerm 2 n)).len ≤
      (encodeChoraTerm (var 0)).length + (encodeChoraTerm (liftTerm 2 n)).length + 2 :=
    natLtF_len (var 0) (liftTerm 2 n)
  have hgd : (origSyntaxGuardZeroF.{u} 2 (var 0)).len ≤ 10 ^ 60 :=
    origSyntaxGuardZeroF_len_le_num 2 (var 0) (by norm_num) (by omega)
  have hdf := origDefAtSF_len_le (var 1) (var 0) (liftTerm 2 m)
  have hgen := origCandAtSF_len_le_gen n m
    (40 * (encodeChoraTerm n).length + 1400)
    (40 * (encodeChoraTerm m).length + 1400)
    (40 * (encodeChoraTerm (var 1)).length + 1400)
    ((encodeChoraTerm (var 1)).length + (encodeChoraTerm (liftTerm 2 n)).length + 2)
    ((encodeChoraTerm (var 0)).length + (encodeChoraTerm (liftTerm 2 n)).length + 2)
    (40 * (encodeChoraTerm (var 0)).length + 1400)
    (10 ^ 60)
    (10 ^ 65 * ((encodeChoraTerm (var 1)).length + (encodeChoraTerm (var 0)).length +
      (encodeChoraTerm (liftTerm 2 m)).length + 10) + 10 ^ 65)
    hsn hsm hsi hlt1 hlt2 hsc hgd hdf
  refine le_trans hgen ?_
  omega

private theorem origCandMemBodyF_len_le_gen.{u} (n A k : ChoraTerm)
    (sk hm cd : ℕ)
    (hsk : (stdNatF k).len ≤ sk)
    (hhm : (ChoraFormula.m k A).len ≤ hm)
    (hcd : (origCandAtSF.{u} n k).len ≤ cd) :
    (origCandMemBodyF.{u} n A k).len ≤ sk + hm + hm + cd + cd + 20 := by
  unfold origCandMemBodyF
  simp only [impF_len, iffF_len]
  omega

theorem origCandMemBodyF_len_le.{u} (n A k : ChoraTerm) :
    (origCandMemBodyF.{u} n A k).len ≤
      10 ^ 71 * ((encodeChoraTerm n).length + (encodeChoraTerm A).length +
        (encodeChoraTerm k).length + 10) + 10 ^ 71 := by
  have hn1 := one_le_encodeChoraTerm_len n
  have hA1 := one_le_encodeChoraTerm_len A
  have hk1 := one_le_encodeChoraTerm_len k
  have hsk := stdNatF_len_le k
  have hm : (ChoraFormula.m k A).len = (encodeChoraTerm k).length +
      (encodeChoraTerm A).length + 1 := memF_len k A
  have hcd := origCandAtSF_len_le n k
  have hgen := origCandMemBodyF_len_le_gen n A k
    (40 * (encodeChoraTerm k).length + 1400)
    ((encodeChoraTerm k).length + (encodeChoraTerm A).length + 1)
    (10 ^ 70 * ((encodeChoraTerm n).length + (encodeChoraTerm k).length + 10) + 10 ^ 70)
    hsk (le_of_eq hm) hcd
  refine le_trans hgen ?_
  omega

private theorem origCandSetMatchF_len_le_gen.{u} (n A : ChoraTerm)
    (mb : ℕ)
    (hmb : (origCandMemBodyF.{u} (liftTerm 1 n) (liftTerm 1 A) (var 0)).len ≤ mb) :
    (origCandSetMatchF.{u} n A).len ≤ mb + 10 := by
  unfold origCandSetMatchF
  simp only [forallF_len]
  omega

theorem origCandSetMatchF_len_le.{u} (n A : ChoraTerm) :
    (origCandSetMatchF.{u} n A).len ≤
      10 ^ 72 * ((encodeChoraTerm n).length + (encodeChoraTerm A).length + 10) +
        10 ^ 72 := by
  have hn1 := one_le_encodeChoraTerm_len n
  have hA1 := one_le_encodeChoraTerm_len A
  have hln := liftTerm_len_le 1 n
  have hlA := liftTerm_len_le 1 A
  have h0 := var_len 0
  have hm := origCandMemBodyF_len_le (liftTerm 1 n) (liftTerm 1 A) (var 0)
  have hgen := origCandSetMatchF_len_le_gen n A
    (10 ^ 71 * ((encodeChoraTerm (liftTerm 1 n)).length +
      (encodeChoraTerm (liftTerm 1 A)).length + (encodeChoraTerm (var 0)).length + 10) +
        10 ^ 71)
    hm
  refine le_trans hgen ?_
  omega

private theorem origStepAtSF_len_le_gen.{u} (n s : ChoraTerm)
    (sn ss setm sum : ℕ)
    (hsn : (stdNatF n).len ≤ sn) (hss : (stdNatF s).len ≤ ss)
    (hsetm : (origCandSetMatchF.{u} (liftTerm 1 n) (var 0)).len ≤ setm)
    (hsum : (finiteSumF (var 0) (liftTerm 1 s)).len ≤ sum) :
    (origStepAtSF.{u} n s).len ≤ sn + ss + setm + sum + 20 := by
  unfold origStepAtSF
  simp only [andF_len, existsF_len]
  omega

theorem origStepAtSF_len_le.{u} (n s : ChoraTerm) :
    (origStepAtSF.{u} n s).len ≤
      10 ^ 75 * ((encodeChoraTerm n).length + (encodeChoraTerm s).length + 10) +
        10 ^ 75 := by
  have hn1 := one_le_encodeChoraTerm_len n
  have hs1 := one_le_encodeChoraTerm_len s
  have hln := liftTerm_len_le 1 n
  have hls := liftTerm_len_le 1 s
  have h0 := var_len 0
  have hsn := stdNatF_len_le n
  have hss := stdNatF_len_le s
  have hsetm := origCandSetMatchF_len_le (liftTerm 1 n) (var 0)
  have hsum := finiteSumF_len_le (var 0) (liftTerm 1 s)
  have hgen := origStepAtSF_len_le_gen n s
    (40 * (encodeChoraTerm n).length + 1400)
    (40 * (encodeChoraTerm s).length + 1400)
    (10 ^ 72 * ((encodeChoraTerm (liftTerm 1 n)).length +
      (encodeChoraTerm (var 0)).length + 10) + 10 ^ 72)
    (200000000 * ((encodeChoraTerm (var 0)).length +
      (encodeChoraTerm (liftTerm 1 s)).length) + 200000000)
    hsn hss hsetm hsum
  refine le_trans hgen ?_
  omega
