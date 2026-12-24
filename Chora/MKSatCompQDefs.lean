/-
Copyright (c) 2026 Project Chora. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Project Chora
-/
module
public import Chora.MKSatCompN
/-! Object-language Tarski clauses for MK set and class quantification. -/
set_option linter.style.longLine false
set_option linter.unusedSimpArgs false
set_option linter.style.multiGoal false
set_option linter.longDeclaration false
@[expose] public section
universe u
theorem jointPushObjF_wellScoped {dep : ℕ} {EC y EC' : ChoraTerm}
    (hEC : WellScopedChoraTerm dep EC = true)
    (hy : WellScopedChoraTerm dep y = true)
    (hEC' : WellScopedChoraTerm dep EC' = true) :
    WellScopedChora dep 0 (jointPushObjF EC y EC') = true := by
  have hAt : WellScopedChora dep 0 (jointPushObjAtZeroF EC' y) = true := by
    unfold jointPushObjAtZeroF
    apply forallF_wellScoped
    apply impF_wellScoped
    · exact baseF_wellScoped (wellScoped_var (d := dep + 1) (by omega))
    apply iffF_wellScoped
    · apply existsF_wellScoped
      apply andF_wellScoped
      · exact zeroF_wellScoped (wellScoped_var (d := dep + 2) (by omega))
      · exact objLookupF_wellScoped (wellScoped_liftTerm 2 hEC')
          (wellScoped_var (d := dep + 2) (by omega))
          (wellScoped_var (d := dep + 2) (k := 1) (by omega))
    · exact eqF_wellScoped (wellScoped_var (d := dep + 1) (by omega))
        (wellScoped_liftTerm 1 hy)
  have hShift : WellScopedChora dep 0 (jointPushObjShiftF EC EC') = true := by
    unfold jointPushObjShiftF
    apply forallF_wellScoped
    apply forallF_wellScoped
    apply forallF_wellScoped
    apply impF_wellScoped
    · apply andF_wellScoped
      · exact stdNatF_wellScoped (wellScoped_var (d := dep + 3) (k := 2) (by omega))
      apply andF_wellScoped
      · exact succF_wellScoped (wellScoped_var (d := dep + 3) (k := 2) (by omega))
          (wellScoped_var (d := dep + 3) (k := 1) (by omega))
      · exact baseF_wellScoped (wellScoped_var (d := dep + 3) (by omega))
    apply iffF_wellScoped
    · exact objLookupF_wellScoped (wellScoped_liftTerm 3 hEC')
        (wellScoped_var (d := dep + 3) (k := 1) (by omega))
        (wellScoped_var (d := dep + 3) (by omega))
    · exact objLookupF_wellScoped (wellScoped_liftTerm 3 hEC)
        (wellScoped_var (d := dep + 3) (k := 2) (by omega))
        (wellScoped_var (d := dep + 3) (by omega))
  have hInv : WellScopedChora dep 0 (jointPushObjClsInvF EC EC') = true := by
    unfold jointPushObjClsInvF
    apply forallF_wellScoped
    apply forallF_wellScoped
    apply iffF_wellScoped
    · exact clsLookupF_wellScoped (wellScoped_liftTerm 2 hEC')
        (wellScoped_var (d := dep + 2) (k := 1) (by omega))
        (wellScoped_var (d := dep + 2) (by omega))
    · exact clsLookupF_wellScoped (wellScoped_liftTerm 2 hEC)
        (wellScoped_var (d := dep + 2) (k := 1) (by omega))
        (wellScoped_var (d := dep + 2) (by omega))
  unfold jointPushObjF
  exact andF_wellScoped (baseF_wellScoped hy)
    (andF_wellScoped hAt (andF_wellScoped hShift hInv))
theorem jointPushClsF_wellScoped {dep : ℕ} {EC C EC' : ChoraTerm}
    (hEC : WellScopedChoraTerm dep EC = true)
    (hC : WellScopedChoraTerm dep C = true)
    (hEC' : WellScopedChoraTerm dep EC' = true) :
    WellScopedChora dep 0 (jointPushClsF EC C EC') = true := by
  have hInv : WellScopedChora dep 0 (jointPushClsObjInvF EC EC') = true := by
    unfold jointPushClsObjInvF
    apply forallF_wellScoped
    apply forallF_wellScoped
    apply iffF_wellScoped
    · exact objLookupF_wellScoped (wellScoped_liftTerm 2 hEC')
        (wellScoped_var (d := dep + 2) (k := 1) (by omega))
        (wellScoped_var (d := dep + 2) (by omega))
    · exact objLookupF_wellScoped (wellScoped_liftTerm 2 hEC)
        (wellScoped_var (d := dep + 2) (k := 1) (by omega))
        (wellScoped_var (d := dep + 2) (by omega))
  have hAt : WellScopedChora dep 0 (jointPushClsAtZeroF EC' C) = true := by
    unfold jointPushClsAtZeroF
    apply forallF_wellScoped
    apply forallF_wellScoped
    apply impF_wellScoped
    · apply andF_wellScoped
      · exact zeroF_wellScoped (wellScoped_var (d := dep + 2) (k := 1) (by omega))
      · exact baseF_wellScoped (wellScoped_var (d := dep + 2) (by omega))
    apply iffF_wellScoped
    · exact clsLookupF_wellScoped (wellScoped_liftTerm 2 hEC')
        (wellScoped_var (d := dep + 2) (k := 1) (by omega))
        (wellScoped_var (d := dep + 2) (by omega))
    · simp only [WellScopedChora, Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨wellScoped_var (d := dep + 2) (k := 0) (by omega),
        wellScoped_liftTerm 2 hC⟩
  have hShift : WellScopedChora dep 0 (jointPushClsShiftF EC EC') = true := by
    unfold jointPushClsShiftF
    apply forallF_wellScoped
    apply forallF_wellScoped
    apply forallF_wellScoped
    apply impF_wellScoped
    · apply andF_wellScoped
      · exact stdNatF_wellScoped (wellScoped_var (d := dep + 3) (k := 2) (by omega))
      apply andF_wellScoped
      · exact succF_wellScoped (wellScoped_var (d := dep + 3) (k := 2) (by omega))
          (wellScoped_var (d := dep + 3) (k := 1) (by omega))
      · exact baseF_wellScoped (wellScoped_var (d := dep + 3) (by omega))
    apply iffF_wellScoped
    · exact clsLookupF_wellScoped (wellScoped_liftTerm 3 hEC')
        (wellScoped_var (d := dep + 3) (k := 1) (by omega))
        (wellScoped_var (d := dep + 3) (by omega))
    · exact clsLookupF_wellScoped (wellScoped_liftTerm 3 hEC)
        (wellScoped_var (d := dep + 3) (k := 2) (by omega))
        (wellScoped_var (d := dep + 3) (by omega))
  unfold jointPushClsF
  exact andF_wellScoped hInv (andF_wellScoped hAt hShift)
theorem jointPushObjF_noTr (EC y EC' : ChoraTerm) :
    noTr (jointPushObjF EC y EC') = true := by
  simp [jointPushObjF, jointPushObjAtZeroF, jointPushObjShiftF,
    jointPushObjClsInvF, forallF, impF, iffF, andF, existsF, noTr,
    baseF_noTr, objLookupF_noTr, clsLookupF_noTr, zeroF_noTr, stdNatF_noTr,
    succF_noTr]
theorem jointPushClsF_noTr (EC C EC' : ChoraTerm) :
    noTr (jointPushClsF EC C EC') = true := by
  simp [jointPushClsF, jointPushClsObjInvF, jointPushClsAtZeroF,
    jointPushClsShiftF, forallF, impF, iffF, andF, noTr,
    baseF_noTr, objLookupF_noTr, clsLookupF_noTr, zeroF_noTr, stdNatF_noTr,
    succF_noTr]
/-- Guard for the `.q` Tarski clause at eight bound variables. -/
def mkClauseQGuardF : ChoraFormula :=
  andF (stdNatF (var 7))
    (andF (baseF (var 5))
      (andF (stdNatF (var 6))
        (andF (stdNatF (var 3))
          (andF (stdNatF (var 2))
            (andF (stdNatF (var 1))
              (andF (stdNatF (var 0))
                (andF (isJointEnvOfDepthF (var 4) (var 3))
                  (andF (wMkFormAtF true (var 6) (var 3) (var 2))
                    (andF (wMkFormAtF true (var 1) (var 0) (var 2))
                      (andF (succF (var 3) (var 0))
                        (mkAstNatUnaryF 8 (var 1) (var 6))))))))))))
/-- Right-hand side of the `.q` clause. -/
def mkClauseQRhsF (lvl φc a E : ChoraTerm) : ChoraFormula :=
  existsF (existsF
    (andF (baseF (var 0))
      (andF (isBlock1F (var 1))
        (andF (isLayer12LikeF (var 1))
          (andF (jointPushObjF (liftTerm 2 E) (var 0) (var 1))
            (mkFormSatF (liftTerm 2 lvl) (liftTerm 2 φc) (liftTerm 2 a) (var 1)))))))
/-- Body of the `.q` rule, before its eight outer quantifiers. -/
def mkClauseQBodyF : ChoraFormula :=
  impF mkClauseQGuardF
    (iffF (mkFormSatF (var 7) (var 6) (var 5) (var 4))
      (mkClauseQRhsF (var 7) (var 1) (var 5) (var 4)))
/-- Object-language Tarski clause for `.q`. -/
def mkClauseQRuleF : ChoraFormula :=
  wrap2F (wrap2F (wrap2F (wrap2F mkClauseQBodyF)))
/-- Guard for the `.qc` Tarski clause at eight bound variables. -/
def mkClauseQCGuardF : ChoraFormula :=
  andF (stdNatF (var 7))
    (andF (baseF (var 5))
      (andF (stdNatF (var 6))
        (andF (stdNatF (var 3))
          (andF (stdNatF (var 2))
            (andF (stdNatF (var 1))
              (andF (stdNatF (var 0))
                (andF (isJointEnvOfDepthF (var 4) (var 3))
                  (andF (wMkFormAtF true (var 6) (var 3) (var 2))
                    (andF (wMkFormAtF true (var 1) (var 3) (var 0))
                      (andF (succF (var 2) (var 0))
                        (mkAstNatUnaryF 9 (var 1) (var 6))))))))))))
/-- Right-hand side of the `.qc` clause. -/
def mkClauseQCRhsF (lvl φc a E : ChoraTerm) : ChoraFormula :=
  existsF (existsF
    (andF (isBlock1F (var 0))
      (andF (isBlock1F (var 1))
        (andF (isLayer12LikeF (var 1))
          (andF (jointPushClsF (liftTerm 2 E) (var 0) (var 1))
            (mkFormSatF (liftTerm 2 lvl) (liftTerm 2 φc) (liftTerm 2 a) (var 1)))))))
/-- Body of the `.qc` rule, before its eight outer quantifiers. -/
def mkClauseQCBodyF : ChoraFormula :=
  impF mkClauseQCGuardF
    (iffF (mkFormSatF (var 7) (var 6) (var 5) (var 4))
      (mkClauseQCRhsF (var 7) (var 1) (var 5) (var 4)))
/-- Object-language Tarski clause for `.qc`. -/
def mkClauseQCRuleF : ChoraFormula :=
  wrap2F (wrap2F (wrap2F (wrap2F mkClauseQCBodyF)))
theorem mkClauseQGuardF_wellScoped :
    WellScopedChora 8 0 mkClauseQGuardF = true := by decide
theorem mkClauseQRhsF_wellScoped {d : ℕ} {lvl φc a E : ChoraTerm}
    (hl : WellScopedChoraTerm d lvl = true)
    (hc : WellScopedChoraTerm d φc = true)
    (ha : WellScopedChoraTerm d a = true)
    (hE : WellScopedChoraTerm d E = true) :
    WellScopedChora d 1 (mkClauseQRhsF lvl φc a E) = true := by
  unfold mkClauseQRhsF
  apply existsF_wellScoped
  apply existsF_wellScoped
  apply andF_wellScoped
  · exact wellScopedChora_mono_cd (Nat.zero_le 1)
      (baseF_wellScoped (wellScoped_var (d := d + 2) (by omega)))
  apply andF_wellScoped
  · exact wellScopedChora_mono_cd (Nat.zero_le 1)
      (isBlock1F_wellScoped (wellScoped_var (d := d + 2) (k := 1) (by omega)))
  apply andF_wellScoped
  · exact wellScopedChora_mono_cd (Nat.zero_le 1)
      (isLayer12LikeF_wellScoped (wellScoped_var (d := d + 2) (k := 1) (by omega)))
  apply andF_wellScoped
  · exact wellScopedChora_mono_cd (Nat.zero_le 1)
      (jointPushObjF_wellScoped (wellScoped_liftTerm 2 hE)
        (wellScoped_var (d := d + 2) (by omega))
        (wellScoped_var (d := d + 2) (k := 1) (by omega)))
  · exact mkFormSatF_wellScoped (wellScoped_liftTerm 2 hl)
      (wellScoped_liftTerm 2 hc) (wellScoped_liftTerm 2 ha)
      (wellScoped_var (d := d + 2) (k := 1) (by omega))
theorem mkClauseQBodyF_wellScoped :
    WellScopedChora 8 1 mkClauseQBodyF = true := by
  unfold mkClauseQBodyF
  apply impF_wellScoped
  · exact wellScopedChora_mono_cd (Nat.zero_le 1) mkClauseQGuardF_wellScoped
  apply iffF_wellScoped
  · exact mkFormSatF_wellScoped (wellScoped_var (d := 8) (k := 7) (by omega))
      (wellScoped_var (d := 8) (k := 6) (by omega))
      (wellScoped_var (d := 8) (k := 5) (by omega))
      (wellScoped_var (d := 8) (k := 4) (by omega))
  · exact mkClauseQRhsF_wellScoped (wellScoped_var (d := 8) (k := 7) (by omega))
      (wellScoped_var (d := 8) (k := 1) (by omega))
      (wellScoped_var (d := 8) (k := 5) (by omega))
      (wellScoped_var (d := 8) (k := 4) (by omega))
theorem mkClauseQRuleF_wellScoped :
    WellScopedChora 0 1 mkClauseQRuleF = true := by
  unfold mkClauseQRuleF
  exact wrap2F4_wellScoped (by simpa only [Nat.zero_add] using mkClauseQBodyF_wellScoped)
theorem mkClauseQCGuardF_wellScoped :
    WellScopedChora 8 0 mkClauseQCGuardF = true := by decide
theorem mkClauseQCRhsF_wellScoped {d : ℕ} {lvl φc a E : ChoraTerm}
    (hl : WellScopedChoraTerm d lvl = true)
    (hc : WellScopedChoraTerm d φc = true)
    (ha : WellScopedChoraTerm d a = true)
    (hE : WellScopedChoraTerm d E = true) :
    WellScopedChora d 1 (mkClauseQCRhsF lvl φc a E) = true := by
  unfold mkClauseQCRhsF
  apply existsF_wellScoped
  apply existsF_wellScoped
  apply andF_wellScoped
  · exact wellScopedChora_mono_cd (Nat.zero_le 1)
      (isBlock1F_wellScoped (wellScoped_var (d := d + 2) (by omega)))
  apply andF_wellScoped
  · exact wellScopedChora_mono_cd (Nat.zero_le 1)
      (isBlock1F_wellScoped (wellScoped_var (d := d + 2) (k := 1) (by omega)))
  apply andF_wellScoped
  · exact wellScopedChora_mono_cd (Nat.zero_le 1)
      (isLayer12LikeF_wellScoped (wellScoped_var (d := d + 2) (k := 1) (by omega)))
  apply andF_wellScoped
  · exact wellScopedChora_mono_cd (Nat.zero_le 1)
      (jointPushClsF_wellScoped (wellScoped_liftTerm 2 hE)
        (wellScoped_var (d := d + 2) (by omega))
        (wellScoped_var (d := d + 2) (k := 1) (by omega)))
  · exact mkFormSatF_wellScoped (wellScoped_liftTerm 2 hl)
      (wellScoped_liftTerm 2 hc) (wellScoped_liftTerm 2 ha)
      (wellScoped_var (d := d + 2) (k := 1) (by omega))
theorem mkClauseQCBodyF_wellScoped :
    WellScopedChora 8 1 mkClauseQCBodyF = true := by
  unfold mkClauseQCBodyF
  apply impF_wellScoped
  · exact wellScopedChora_mono_cd (Nat.zero_le 1) mkClauseQCGuardF_wellScoped
  apply iffF_wellScoped
  · exact mkFormSatF_wellScoped (wellScoped_var (d := 8) (k := 7) (by omega))
      (wellScoped_var (d := 8) (k := 6) (by omega))
      (wellScoped_var (d := 8) (k := 5) (by omega))
      (wellScoped_var (d := 8) (k := 4) (by omega))
  · exact mkClauseQCRhsF_wellScoped (wellScoped_var (d := 8) (k := 7) (by omega))
      (wellScoped_var (d := 8) (k := 1) (by omega))
      (wellScoped_var (d := 8) (k := 5) (by omega))
      (wellScoped_var (d := 8) (k := 4) (by omega))
theorem mkClauseQCRuleF_wellScoped :
    WellScopedChora 0 1 mkClauseQCRuleF = true := by
  unfold mkClauseQCRuleF
  exact wrap2F4_wellScoped (by simpa only [Nat.zero_add] using mkClauseQCBodyF_wellScoped)
theorem mkClauseQGuardF_noTr : noTr mkClauseQGuardF = true := by decide
theorem mkClauseQRhsF_noTr (lvl φc a E : ChoraTerm) :
    noTr (mkClauseQRhsF lvl φc a E) = true := by
  simp [mkClauseQRhsF, existsF, andF, noTr, baseF_noTr, isBlock1F_noTr,
    isLayer12LikeF_noTr, jointPushObjF_noTr, mkFormSatF_noTr]
theorem mkClauseQBodyF_noTr : noTr mkClauseQBodyF = true := by
  unfold mkClauseQBodyF
  apply impF_noTr
  · exact mkClauseQGuardF_noTr
  · apply iffF_noTr
    · exact mkFormSatF_noTr _ _ _ _
    · exact mkClauseQRhsF_noTr _ _ _ _
theorem mkClauseQRuleF_noTr : noTr mkClauseQRuleF = true := by
  unfold mkClauseQRuleF
  exact forallF_noTr (forallF_noTr (forallF_noTr (forallF_noTr
    (forallF_noTr (forallF_noTr (forallF_noTr (forallF_noTr
      mkClauseQBodyF_noTr)))))))
theorem mkClauseQCGuardF_noTr : noTr mkClauseQCGuardF = true := by decide
theorem mkClauseQCRhsF_noTr (lvl φc a E : ChoraTerm) :
    noTr (mkClauseQCRhsF lvl φc a E) = true := by
  simp [mkClauseQCRhsF, existsF, andF, noTr, isBlock1F_noTr, isLayer12LikeF_noTr,
    jointPushClsF_noTr, mkFormSatF_noTr]
theorem mkClauseQCBodyF_noTr : noTr mkClauseQCBodyF = true := by
  unfold mkClauseQCBodyF
  apply impF_noTr
  · exact mkClauseQCGuardF_noTr
  · apply iffF_noTr
    · exact mkFormSatF_noTr _ _ _ _
    · exact mkClauseQCRhsF_noTr _ _ _ _
theorem mkClauseQCRuleF_noTr : noTr mkClauseQCRuleF = true := by
  unfold mkClauseQCRuleF
  exact forallF_noTr (forallF_noTr (forallF_noTr (forallF_noTr
    (forallF_noTr (forallF_noTr (forallF_noTr (forallF_noTr
      mkClauseQCBodyF_noTr)))))))
theorem sdMkEval_cd_lift {trPred : HigherObj ZFSetModel.Carrier →
      HigherObj ZFSetModel.Carrier → Prop} {d cd : ℕ} (φ : ChoraFormula)
    (h0 : WellScopedChora d 0 φ = true)
    {h : WellScopedChora d cd φ = true} {x : HigherObj ZFSetModel.Carrier}
    {env : Fin d → HigherObj ZFSetModel.Carrier}
    {cEnv : Fin cd → MetaClass ZFSetModel.Carrier}
    (H : ChoraEvalWith ZFSetModel trPred φ h0 x env Fin.elim0) :
    ChoraEvalWith ZFSetModel trPred φ h x env cEnv :=
  (choraEvalWith_cd_drop ZFSetModel trPred φ h0 h x env cEnv).2 H
