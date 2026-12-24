/-
Copyright (c) 2026 Project Chora. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Project Chora
-/
module
public import Chora.MKSatCompQGuardEval
public import Chora.MKSatCompQCRhsEval
/-! Exact evaluation of the object-language class-quantifier clause. -/
set_option linter.style.longLine false
set_option linter.unusedSimpArgs false
set_option linter.style.multiGoal false
set_option linter.longDeclaration false
@[expose] public section
universe u
theorem jointPushClsSem_mkClassObj_iff {E C E' : HigherObj ZFSetModel.Carrier} :
    JointPushClsSem ZFSetModel E C E' ↔
      JointPushClsSem ZFSetModel E
        (mkClassObj ZFSetModel
          (fun z => higherMem ZFSetModel (baseObj ZFSetModel z) C)) E' := by
  unfold JointPushClsSem
  constructor
  · rintro ⟨h1, h2, h3⟩
    refine ⟨h1, ?_, h3⟩
    intro z
    rw [mem_baseObj_mkClassObj]
    exact h2 z
  · rintro ⟨h1, h2, h3⟩
    refine ⟨h1, ?_, h3⟩
    intro z
    rw [h2 z]
    exact mem_baseObj_mkClassObj ZFSetModel _ z
theorem mkClauseQCRhsSem_iff (S : MetaClass ZFSetModel.Carrier) (lvl child : ℕ)
    (a : ZFSet.{0}) (E : HigherObj ZFSetModel.Carrier) :
    (∃ (C E' : HigherObj ZFSetModel.Carrier),
        C.1 = 1 ∧ E'.1 = 1 ∧ IsLayer12Like ZFSetModel E' ∧
        JointPushClsSem ZFSetModel E C E' ∧
        MKFormSatSem ZFSetModel S lvl child a E') ↔
      ∃ (X : ZFSet.{0} → Prop) (E' : HigherObj ZFSetModel.Carrier),
        E'.1 = 1 ∧ IsLayer12Like ZFSetModel E' ∧
        JointPushClsSem ZFSetModel E (mkClassObj ZFSetModel X) E' ∧
        MKFormSatSem ZFSetModel S lvl child a E' := by
  constructor
  · rintro ⟨C, E', hC, hE, hLay, hPush, hSat⟩
    exact ⟨fun z => higherMem ZFSetModel (baseObj ZFSetModel z) C, E', hE, hLay,
      (jointPushClsSem_mkClassObj_iff (E := E) (C := C) (E' := E')).1 hPush, hSat⟩
  · rintro ⟨X, E', hE, hLay, hPush, hSat⟩
    exact ⟨mkClassObj ZFSetModel X, E', rfl, hE, hLay, hPush, hSat⟩
theorem mkClauseQCRuleF_eval
    (trPred : HigherObj ZFSetModel.Carrier → HigherObj ZFSetModel.Carrier → Prop)
    (h : WellScopedChora 0 1 mkClauseQCRuleF = true)
    (x : HigherObj ZFSetModel.Carrier) (cEnv : Fin 1 → MetaClass ZFSetModel.Carrier) :
    ChoraEvalWith ZFSetModel trPred mkClauseQCRuleF h x Fin.elim0 cEnv ↔
      SDMKClauseQC (cEnv ⟨0, by omega⟩) := by
  let hB : WellScopedChora (0 + 8) 1 mkClauseQCBodyF = true := mkClauseQCBodyF_wellScoped
  unfold mkClauseQCRuleF at h ⊢
  rw [wrap2F4_eval ZFSetModel trPred mkClauseQCBodyF h hB x Fin.elim0 cEnv]
  constructor
  · intro H
    unfold SDMKClauseQC
    intro lvl ds dc φ hws a senv cenv E hE1 hL hObj hCls
    let fc := sdMkAstNat (.qc φ)
    let env8 := mkClauseBinEnv8 lvl fc a E ds dc (sdMkAstNat φ) (dc + 1)
    let y1 : HigherObj ZFSetModel.Carrier := baseObj ZFSetModel (ZFSetModel.natEmbed lvl)
    let y2 : HigherObj ZFSetModel.Carrier := baseObj ZFSetModel (ZFSetModel.natEmbed fc)
    let y3 : HigherObj ZFSetModel.Carrier := baseObj ZFSetModel a
    let y4 : HigherObj ZFSetModel.Carrier := E
    let y5 : HigherObj ZFSetModel.Carrier := baseObj ZFSetModel (ZFSetModel.natEmbed ds)
    let y6 : HigherObj ZFSetModel.Carrier := baseObj ZFSetModel (ZFSetModel.natEmbed dc)
    let y7 : HigherObj ZFSetModel.Carrier :=
      baseObj ZFSetModel (ZFSetModel.natEmbed (sdMkAstNat φ))
    let y8 : HigherObj ZFSetModel.Carrier :=
      baseObj ZFSetModel (ZFSetModel.natEmbed (dc + 1))
    have hBody := H y1 y2 y3 y4 y5 y6 y7 y8
    change ChoraEvalWith ZFSetModel trPred mkClauseQCBodyF hB x env8 cEnv at hBody
    have hG := mkClauseQCGuardF_eval_canon trPred lvl fc ds dc φ a E senv hws rfl
      hE1 hL hObj x Fin.elim0 mkClauseQCGuardF_wellScoped
    have hG1 : WellScopedChora (0 + 8) 1 mkClauseQCGuardF = true :=
      wellScopedChora_mono_cd (Nat.zero_le 1) mkClauseQCGuardF_wellScoped
    have hGuard1 : ChoraEvalWith ZFSetModel trPred mkClauseQCGuardF hG1 x env8 cEnv :=
      (choraEvalWith_cEnv_agree ZFSetModel trPred (Nat.zero_le 1) mkClauseQCGuardF
        mkClauseQCGuardF_wellScoped hG1 x env8 Fin.elim0 cEnv
        (fun i => Fin.elim0 i)).1 hG
    have hBodyW : WellScopedChora (0 + 8) 1
        (impF mkClauseQCGuardF
          (iffF (mkFormSatF (var 7) (var 6) (var 5) (var 4))
            (mkClauseQCRhsF (var 7) (var 1) (var 5) (var 4)))) = true := by
      simpa only [mkClauseQCBodyF] using hB
    have hIffW := wf_impF_right hB
    have hBody' := hBody
    unfold mkClauseQCBodyF at hBody'
    rw [impF_eval_canon ZFSetModel trPred mkClauseQCGuardF
      (iffF (mkFormSatF (var 7) (var 6) (var 5) (var 4))
        (mkClauseQCRhsF (var 7) (var 1) (var 5) (var 4)))
      hBodyW hG1 hIffW x env8 cEnv] at hBody'
    have hIffE := hBody' hGuard1
    rcases mkClauseBinEnv8_evalVars lvl fc a E ds dc (sdMkAstNat φ) (dc + 1) x with
      ⟨hV7, hV6, hV5, hV4, hV3, hV2, hV1, hV0⟩
    have hSatW := mkFormSatF_wellScoped
      (wellScoped_var (d := 8) (k := 7) (by omega))
      (wellScoped_var (d := 8) (k := 6) (by omega))
      (wellScoped_var (d := 8) (k := 5) (by omega))
      (wellScoped_var (d := 8) (k := 4) (by omega))
    have hRhsW : WellScopedChora 8 1
        (mkClauseQCRhsF (var 7) (var 1) (var 5) (var 4)) = true :=
      mkClauseQCRhsF_wellScoped (wellScoped_var (d := 8) (k := 7) (by omega))
        (wellScoped_var (d := 8) (k := 1) (by omega))
        (wellScoped_var (d := 8) (k := 5) (by omega))
        (wellScoped_var (d := 8) (k := 4) (by omega))
    rw [iffF_eval ZFSetModel trPred _ _ hIffW x env8 cEnv] at hIffE
    have hSatEq := mkFormSatF_eval ZFSetModel trPred (var 7) (var 6) (var 5) (var 4)
      (wellScoped_var (d := 8) (k := 7) (by omega))
      (wellScoped_var (d := 8) (k := 6) (by omega))
      (wellScoped_var (d := 8) (k := 5) (by omega))
      (wellScoped_var (d := 8) (k := 4) (by omega))
      hSatW x env8 cEnv lvl fc a hV7 hV6 hV5
    rw [hV4] at hSatEq
    have hRhsEq := mkClauseQCRhsF_eval trPred (var 7) (var 1) (var 5) (var 4)
      (wellScoped_var (d := 8) (k := 7) (by omega))
      (wellScoped_var (d := 8) (k := 1) (by omega))
      (wellScoped_var (d := 8) (k := 5) (by omega))
      (wellScoped_var (d := 8) (k := 4) (by omega)) hRhsW x env8 cEnv
      lvl (sdMkAstNat φ) a E hV7 hV1 hV5 hV4
    rw [hSatEq, hRhsEq, mkClauseQCRhsSem_iff] at hIffE
    exact hIffE
  · intro HS y1 y2 y3 y4 y5 y6 y7 y8
    let envA : Fin 8 → HigherObj ZFSetModel.Carrier :=
      choraPushEnv y8 (choraPushEnv y7 (choraPushEnv y6 (choraPushEnv y5
        (choraPushEnv y4 (choraPushEnv y3 (choraPushEnv y2
          (choraPushEnv y1 Fin.elim0)))))))
    have hBV := hB
    unfold mkClauseQCBodyF at hBV ⊢
    have hG1u : WellScopedChora (0 + 8) 1 mkClauseQCGuardF = true :=
      wellScopedChora_mono_cd (Nat.zero_le 1) mkClauseQCGuardF_wellScoped
    rw [impF_eval_canon ZFSetModel trPred mkClauseQCGuardF
      (iffF (mkFormSatF (var 7) (var 6) (var 5) (var 4))
        (mkClauseQCRhsF (var 7) (var 1) (var 5) (var 4)))
      hBV hG1u (wf_impF_right hB) x envA cEnv]
    intro hGuard
    have hV7 : ChoraEvalTerm ZFSetModel (var 7)
        (wellScoped_var (d := 8) (k := 7) (by omega)) x envA = y1 := by
      simp only [envA, choraEvalTerm_var_zero, choraEvalTerm_var_succ_auto]
    have hV6 : ChoraEvalTerm ZFSetModel (var 6)
        (wellScoped_var (d := 8) (k := 6) (by omega)) x envA = y2 := by
      simp only [envA, choraEvalTerm_var_zero, choraEvalTerm_var_succ_auto]
    have hV5 : ChoraEvalTerm ZFSetModel (var 5)
        (wellScoped_var (d := 8) (k := 5) (by omega)) x envA = y3 := by
      simp only [envA, choraEvalTerm_var_zero, choraEvalTerm_var_succ_auto]
    have hV4 : ChoraEvalTerm ZFSetModel (var 4)
        (wellScoped_var (d := 8) (k := 4) (by omega)) x envA = y4 := by
      simp only [envA, choraEvalTerm_var_zero, choraEvalTerm_var_succ_auto]
    have hV3 : ChoraEvalTerm ZFSetModel (var 3)
        (wellScoped_var (d := 8) (k := 3) (by omega)) x envA = y5 := by
      simp only [envA, choraEvalTerm_var_zero, choraEvalTerm_var_succ_auto]
    have hV2 : ChoraEvalTerm ZFSetModel (var 2)
        (wellScoped_var (d := 8) (k := 2) (by omega)) x envA = y6 := by
      simp only [envA, choraEvalTerm_var_zero, choraEvalTerm_var_succ_auto]
    have hV1 : ChoraEvalTerm ZFSetModel (var 1)
        (wellScoped_var (d := 8) (k := 1) (by omega)) x envA = y7 := by
      simp only [envA, choraEvalTerm_var_zero, choraEvalTerm_var_succ_auto]
    have hV0 : ChoraEvalTerm ZFSetModel (var 0)
        (wellScoped_var (d := 8) (k := 0) (by omega)) x envA = y8 := by
      simp only [envA, choraEvalTerm_var_zero, choraEvalTerm_var_succ_auto]
    have hGuard' := hGuard
    unfold mkClauseQCGuardF at hGuard' hG1u
    simp only [andF_eval ZFSetModel trPred] at hGuard'
    rcases hGuard' with ⟨hLvl, hBase, hFc, hDs, hDc, hChild, hZero, hJoint,
      hWFc, hWChild, hSucc, hCode⟩
    have h7_0 : WellScopedChora 8 0 (stdNatF (var 7)) = true :=
      stdNatF_wellScoped (wellScoped_var (d := 8) (k := 7) (by omega))
    have h5_0 : WellScopedChora 8 0 (baseF (var 5)) = true :=
      baseF_wellScoped (wellScoped_var (d := 8) (k := 5) (by omega))
    have h6_0 : WellScopedChora 8 0 (stdNatF (var 6)) = true :=
      stdNatF_wellScoped (wellScoped_var (d := 8) (k := 6) (by omega))
    have h3_0 : WellScopedChora 8 0 (stdNatF (var 3)) = true :=
      stdNatF_wellScoped (wellScoped_var (d := 8) (k := 3) (by omega))
    have h2_0 : WellScopedChora 8 0 (stdNatF (var 2)) = true :=
      stdNatF_wellScoped (wellScoped_var (d := 8) (k := 2) (by omega))
    have h1_0 : WellScopedChora 8 0 (stdNatF (var 1)) = true :=
      stdNatF_wellScoped (wellScoped_var (d := 8) (k := 1) (by omega))
    have h0_0 : WellScopedChora 8 0 (stdNatF (var 0)) = true :=
      stdNatF_wellScoped (wellScoped_var (d := 8) (k := 0) (by omega))
    have hJ_0 : WellScopedChora 8 0 (isJointEnvOfDepthF (var 4) (var 3)) = true :=
      isJointEnvOfDepthF_wellScoped
        (wellScoped_var (d := 8) (k := 4) (by omega))
        (wellScoped_var (d := 8) (k := 3) (by omega))
    have hW6_0 : WellScopedChora 8 0
        (wMkFormAtF true (var 6) (var 3) (var 2)) = true :=
      wMkFormAtF_wellScoped true
        (wellScoped_var (d := 8) (k := 6) (by omega))
        (wellScoped_var (d := 8) (k := 3) (by omega))
        (wellScoped_var (d := 8) (k := 2) (by omega))
    have hW1_0 : WellScopedChora 8 0
        (wMkFormAtF true (var 1) (var 3) (var 0)) = true :=
      wMkFormAtF_wellScoped true
        (wellScoped_var (d := 8) (k := 1) (by omega))
        (wellScoped_var (d := 8) (k := 3) (by omega))
        (wellScoped_var (d := 8) (k := 0) (by omega))
    have hSucc_0 : WellScopedChora 8 0 (succF (var 2) (var 0)) = true :=
      succF_wellScoped (wellScoped_var (d := 8) (k := 2) (by omega))
        (wellScoped_var (d := 8) (k := 0) (by omega))
    have hC_0 : WellScopedChora 8 0
        (mkAstNatUnaryF 9 (var 1) (var 6)) = true := by decide
    have hLvl0 := sdMkEval_cd_drop (stdNatF (var 7)) h7_0 hLvl
    have hBase0 := sdMkEval_cd_drop (baseF (var 5)) h5_0 hBase
    have hFc0 := sdMkEval_cd_drop (stdNatF (var 6)) h6_0 hFc
    have hDs0 := sdMkEval_cd_drop (stdNatF (var 3)) h3_0 hDs
    have hDc0 := sdMkEval_cd_drop (stdNatF (var 2)) h2_0 hDc
    have hChild0 := sdMkEval_cd_drop (stdNatF (var 1)) h1_0 hChild
    have hZero0 := sdMkEval_cd_drop (stdNatF (var 0)) h0_0 hZero
    have hJoint0 := sdMkEval_cd_drop (isJointEnvOfDepthF (var 4) (var 3)) hJ_0 hJoint
    have hWFc0 := sdMkEval_cd_drop (wMkFormAtF true (var 6) (var 3) (var 2)) hW6_0 hWFc
    have hWCh0 := sdMkEval_cd_drop (wMkFormAtF true (var 1) (var 3) (var 0)) hW1_0 hWChild
    have hSucc0 := sdMkEval_cd_drop (succF (var 2) (var 0)) hSucc_0 hSucc
    have hCode0 := sdMkEval_cd_drop (mkAstNatUnaryF 9 (var 1) (var 6)) hC_0 hCode
    rcases (stdNatF_eval ZFSetModel trPred (var 7) h7_0
      (wellScoped_var (d := 8) (k := 7) (by omega)) x envA Fin.elim0).1 hLvl0 with
      ⟨lv, hlvE⟩
    have hy1 : y1 = baseObj ZFSetModel (ZFSetModel.natEmbed lv) := by
      rw [← hV7]; exact hlvE
    have hbase5 : y3.1 = 0 := by
      have hb := (baseF_eval ZFSetModel trPred (var 5) h5_0
        (wellScoped_var (d := 8) (k := 5) (by omega)) x envA Fin.elim0).1 hBase0
      simpa only [hV5] using hb
    rcases exists_baseObj_eq_of_block0 hbase5 with ⟨av, rfl⟩
    rcases (stdNatF_eval ZFSetModel trPred (var 6) h6_0
      (wellScoped_var (d := 8) (k := 6) (by omega)) x envA Fin.elim0).1 hFc0 with
      ⟨fcv, hfcvE⟩
    have hy2 : y2 = baseObj ZFSetModel (ZFSetModel.natEmbed fcv) := by
      rw [← hV6]; exact hfcvE
    rcases (stdNatF_eval ZFSetModel trPred (var 3) h3_0
      (wellScoped_var (d := 8) (k := 3) (by omega)) x envA Fin.elim0).1 hDs0 with
      ⟨dsv, hdsvE⟩
    have hy5 : y5 = baseObj ZFSetModel (ZFSetModel.natEmbed dsv) := by
      rw [← hV3]; exact hdsvE
    rcases (stdNatF_eval ZFSetModel trPred (var 2) h2_0
      (wellScoped_var (d := 8) (k := 2) (by omega)) x envA Fin.elim0).1 hDc0 with
      ⟨dcv, hdcvE⟩
    have hy6 : y6 = baseObj ZFSetModel (ZFSetModel.natEmbed dcv) := by
      rw [← hV2]; exact hdcvE
    rcases (stdNatF_eval ZFSetModel trPred (var 1) h1_0
      (wellScoped_var (d := 8) (k := 1) (by omega)) x envA Fin.elim0).1 hChild0 with
      ⟨chv, hchvE⟩
    have hy7 : y7 = baseObj ZFSetModel (ZFSetModel.natEmbed chv) := by
      rw [← hV1]; exact hchvE
    rcases (stdNatF_eval ZFSetModel trPred (var 0) h0_0
      (wellScoped_var (d := 8) (k := 0) (by omega)) x envA Fin.elim0).1 hZero0 with
      ⟨zv, hzvE⟩
    have hy8 : y8 = baseObj ZFSetModel (ZFSetModel.natEmbed zv) := by
      rw [← hV0]; exact hzvE
    have hsuccEval := (succF_eval_nat_left ZFSetModel trPred (var 2) (var 0) hSucc_0
      (wellScoped_var (d := 8) (k := 2) (by omega))
      (wellScoped_var (d := 8) (k := 0) (by omega)) x envA Fin.elim0 dcv
      (hV2.trans hdcvE)).1 hSucc0
    have hzc : zv = dcv + 1 :=
      ZFSetModel.natEmbed_inj (baseObj_injective ZFSetModel
        (hzvE.symm.trans ((hV0.symm.trans hsuccEval))))
    rcases (isJointEnvOfDepthF_eval ZFSetModel trPred (var 4) (var 3)
      (wellScoped_var (d := 8) (k := 4) (by omega))
      (wellScoped_var (d := 8) (k := 3) (by omega)) hJ_0 x envA Fin.elim0).1 hJoint0 with
      ⟨d'', hd''E, hEnvSem⟩
    have hd''ds : d'' = dsv := by
      rw [hV3] at hd''E
      exact ZFSetModel.natEmbed_inj (baseObj_injective ZFSetModel (hd''E.symm.trans hdsvE))
    cases hd''ds
    rw [hV4] at hEnvSem
    rcases (isJointEnvOfDepthSem_iff ZFSetModel y4 dsv).1 hEnvSem with
      ⟨hE1, hL, senv0, hObj0⟩
    rcases (wMkFormAtF_eval_nat ZFSetModel trPred true (var 6) (var 3) (var 2)
      (wellScoped_var (d := 8) (k := 6) (by omega))
      (wellScoped_var (d := 8) (k := 3) (by omega))
      (wellScoped_var (d := 8) (k := 2) (by omega)) hW6_0 x envA Fin.elim0
      fcv dsv dcv (hV6.trans hy2) (hV3.trans hdsvE) (hV2.trans hdcvE)).1 hWFc0 with
      ⟨ψ0, hws0, _hno0, hfc0⟩
    rcases (wMkFormAtF_eval_nat ZFSetModel trPred true (var 1) (var 3) (var 0)
      (wellScoped_var (d := 8) (k := 1) (by omega))
      (wellScoped_var (d := 8) (k := 3) (by omega))
      (wellScoped_var (d := 8) (k := 0) (by omega)) hW1_0 x envA Fin.elim0
      chv dsv zv (hV1.trans hy7) (hV3.trans hdsvE) (hV0.trans hy8)).1 hWCh0 with
      ⟨φ1, hwsφ1, _hno1, hφ1⟩
    rw [hzc] at hwsφ1
    have hCodeArith : fcv = 1 + Nat.pair 9 chv :=
      (mkAstNatUnaryF_eval trPred 9 (var 1) (var 6)
        (wellScoped_var (d := 8) (k := 1) (by omega))
        (wellScoped_var (d := 8) (k := 6) (by omega)) hC_0 x envA Fin.elim0
        chv fcv (hV1.trans hy7) (hV6.trans hy2)).1 hCode0
    have hψeq : ψ0 = SDMKFormula.qc φ1 := by
      apply sdMkAstNat_injective
      rw [← hfc0, hCodeArith, sdMkAstNat_qc, hφ1]
    have hSatW := mkFormSatF_wellScoped
      (wellScoped_var (d := 8) (k := 7) (by omega))
      (wellScoped_var (d := 8) (k := 6) (by omega))
      (wellScoped_var (d := 8) (k := 5) (by omega))
      (wellScoped_var (d := 8) (k := 4) (by omega))
    have hSat1W := mkFormSatF_wellScoped
      (wellScoped_var (d := 8) (k := 7) (by omega))
      (wellScoped_var (d := 8) (k := 1) (by omega))
      (wellScoped_var (d := 8) (k := 5) (by omega))
      (wellScoped_var (d := 8) (k := 4) (by omega))
    have hRhsW : WellScopedChora 8 1
        (mkClauseQCRhsF (var 7) (var 1) (var 5) (var 4)) = true :=
      mkClauseQCRhsF_wellScoped (wellScoped_var (d := 8) (k := 7) (by omega))
        (wellScoped_var (d := 8) (k := 1) (by omega))
        (wellScoped_var (d := 8) (k := 5) (by omega))
        (wellScoped_var (d := 8) (k := 4) (by omega))
    rw [iffF_eval ZFSetModel trPred _ _ (wf_impF_right hB) x envA cEnv]
    have hSatEq := mkFormSatF_eval ZFSetModel trPred (var 7) (var 6) (var 5) (var 4)
      (wellScoped_var (d := 8) (k := 7) (by omega))
      (wellScoped_var (d := 8) (k := 6) (by omega))
      (wellScoped_var (d := 8) (k := 5) (by omega))
      (wellScoped_var (d := 8) (k := 4) (by omega))
      hSatW x envA cEnv lv fcv av (hV7.trans hy1) (hV6.trans hy2) hV5
    rw [hV4] at hSatEq
    have hRhsEq := mkClauseQCRhsF_eval trPred (var 7) (var 1) (var 5) (var 4)
      (wellScoped_var (d := 8) (k := 7) (by omega))
      (wellScoped_var (d := 8) (k := 1) (by omega))
      (wellScoped_var (d := 8) (k := 5) (by omega))
      (wellScoped_var (d := 8) (k := 4) (by omega)) hRhsW x envA cEnv
      lv chv av y4 (hV7.trans hy1) (hV1.trans hy7) hV5 hV4
    rw [hSatEq, hRhsEq]
    change (MKFormSatSem ZFSetModel (cEnv ⟨0, by omega⟩) lv fcv av y4 ↔
      ∃ (C E' : HigherObj ZFSetModel.Carrier),
        C.1 = 1 ∧ E'.1 = 1 ∧ IsLayer12Like ZFSetModel E' ∧
        JointPushClsSem ZFSetModel y4 C E' ∧
        MKFormSatSem ZFSetModel (cEnv ⟨0, by omega⟩) lv chv av E')
    rw [mkClauseQCRhsSem_iff (cEnv ⟨0, by omega⟩) lv chv av y4]
    have hSem := HS lv dsv dcv φ1 hwsφ1 av senv0 (clsEnvOf ZFSetModel y4 dcv) y4
      hE1 hL hObj0 (jointClsMatchesExact_clsEnvOf ZFSetModel y4 dcv)
    simpa only [hfc0, hψeq, hφ1] using hSem
