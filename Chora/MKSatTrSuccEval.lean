/-
Copyright (c) 2026 Project Chora. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Project Chora
-/
module
public import Chora.MKSatTrEval
/-! Exact evaluation of the successor truth-atom clause. -/
set_option linter.style.longLine false
set_option linter.unusedSimpArgs false
set_option linter.style.multiGoal false
set_option linter.longDeclaration false
@[expose] public section
universe u
theorem mkClauseTrSuccBodyF_wellScoped :
    WellScopedChora 8 1 mkClauseTrSuccBodyF = true := by
  unfold mkClauseTrSuccBodyF
  apply impF_wellScoped
  · exact wellScopedChora_mono_cd (Nat.zero_le 1) mkClauseTrSuccGuardF_wellScoped
  apply iffF_wellScoped
  · exact mkFormSatF_wellScoped (wellScoped_var (d := 8) (k := 7) (by omega))
      (wellScoped_var (d := 8) (k := 6) (by omega))
      (wellScoped_var (d := 8) (k := 5) (by omega))
      (wellScoped_var (d := 8) (k := 4) (by omega))
  · exact mkTrSuccRhsF_wellScoped
theorem mkClauseTrSuccRuleF_eval
    (trPred : HigherObj ZFSetModel.Carrier → HigherObj ZFSetModel.Carrier → Prop)
    (h : WellScopedChora 0 1 mkClauseTrSuccRuleF = true)
    (x : HigherObj ZFSetModel.Carrier) (cEnv : Fin 1 → MetaClass ZFSetModel.Carrier) :
    ChoraEvalWith ZFSetModel trPred mkClauseTrSuccRuleF h x Fin.elim0 cEnv ↔
      SDMKClauseTrSucc (cEnv ⟨0, by omega⟩) := by
  let hB : WellScopedChora (0 + 8) 1 mkClauseTrSuccBodyF = true :=
    mkClauseTrSuccBodyF_wellScoped
  unfold mkClauseTrSuccRuleF at h ⊢
  rw [wrap2F4_eval ZFSetModel trPred mkClauseTrSuccBodyF h hB x Fin.elim0 cEnv]
  constructor
  · intro H
    unfold SDMKClauseTrSucc
    intro lvl ds dc u v a senv cenv E hne hle hlev hE1 hL hObj hCls
    let mm := lvl - 1
    have hsucc_lvl : lvl = mm + 1 := by dsimp only [mm]; omega
    let Φ : SDMKFormula := .tr (sdVarOfNat u) (sdVarOfNat v)
    let fc := sdMkAstNat Φ
    let env8 := mkClauseTrEnv8 lvl fc a E ds mm u v
    let y1 : HigherObj ZFSetModel.Carrier := baseObj ZFSetModel (ZFSetModel.natEmbed lvl)
    let y2 : HigherObj ZFSetModel.Carrier := baseObj ZFSetModel (ZFSetModel.natEmbed fc)
    let y3 : HigherObj ZFSetModel.Carrier := baseObj ZFSetModel a
    let y4 : HigherObj ZFSetModel.Carrier := E
    let y5 : HigherObj ZFSetModel.Carrier := baseObj ZFSetModel (ZFSetModel.natEmbed ds)
    let y6 : HigherObj ZFSetModel.Carrier := baseObj ZFSetModel (ZFSetModel.natEmbed mm)
    let y7 : HigherObj ZFSetModel.Carrier := baseObj ZFSetModel (ZFSetModel.natEmbed u)
    let y8 : HigherObj ZFSetModel.Carrier := baseObj ZFSetModel (ZFSetModel.natEmbed v)
    have hBodyE := H y1 y2 y3 y4 y5 y6 y7 y8
    change ChoraEvalWith ZFSetModel trPred mkClauseTrSuccBodyF hB x env8 cEnv at hBodyE
    have hG1 : WellScopedChora (0 + 8) 1 mkClauseTrSuccGuardF = true :=
      wellScopedChora_mono_cd (Nat.zero_le 1) mkClauseTrSuccGuardF_wellScoped
    have hIffW := wf_impF_right hB
    have hBody' := hBodyE
    unfold mkClauseTrSuccBodyF at hBody'
    rw [impF_eval_canon ZFSetModel trPred mkClauseTrSuccGuardF
      (iffF (mkFormSatF (var 7) (var 6) (var 5) (var 4)) mkTrSuccRhsF)
      hB hG1 hIffW x env8 cEnv] at hBody'
    have hGuard := mkClauseTrSuccGuardF_eval_canon trPred lvl fc ds mm u v a E
      senv hsucc_lvl hle hlev rfl hE1 hL hObj x Fin.elim0
      mkClauseTrSuccGuardF_wellScoped
    have hGuard1 : ChoraEvalWith ZFSetModel trPred mkClauseTrSuccGuardF hG1 x env8 cEnv :=
      (choraEvalWith_cEnv_agree ZFSetModel trPred (Nat.zero_le 1)
        mkClauseTrSuccGuardF mkClauseTrSuccGuardF_wellScoped hG1 x env8 Fin.elim0 cEnv
        (fun i => Fin.elim0 i)).1 hGuard
    have hIffE := hBody' hGuard1
    rcases mkClauseTrEnv8_evalVars lvl fc a E ds mm u v x with
      ⟨hV7, hV6, hV5, hV4, hV3, hV2, hV1, hV0⟩
    have hSatW := wf_impF_left (wf_andF_left hIffW)
    have hRhsW := wf_impF_right (wf_andF_left hIffW)
    rw [iffF_eval ZFSetModel trPred _ _ hIffW x env8 cEnv] at hIffE
    have hSatEq := mkFormSatF_eval ZFSetModel trPred (var 7) (var 6) (var 5) (var 4)
      (wellScoped_var (d := 8) (k := 7) (by omega))
      (wellScoped_var (d := 8) (k := 6) (by omega))
      (wellScoped_var (d := 8) (k := 5) (by omega))
      (wellScoped_var (d := 8) (k := 4) (by omega))
      hSatW x env8 cEnv lvl fc a hV7 hV6 hV5
    rw [hV4] at hSatEq
    have hRhsEq := mkTrSuccRhsF_eval trPred (by omega : 6 ≤ 8) hRhsW
      x env8 cEnv u v mm a E hV1 hV0 hV2 hV5 hV4
    rw [hSatEq, hRhsEq] at hIffE
    exact hIffE
  · intro HS y1 y2 y3 y4 y5 y6 y7 y8
    let envA : Fin 8 → HigherObj ZFSetModel.Carrier :=
      choraPushEnv y8 (choraPushEnv y7 (choraPushEnv y6 (choraPushEnv y5
        (choraPushEnv y4 (choraPushEnv y3 (choraPushEnv y2
          (choraPushEnv y1 Fin.elim0)))))))
    have hG1 : WellScopedChora (0 + 8) 1 mkClauseTrSuccGuardF = true :=
      wellScopedChora_mono_cd (Nat.zero_le 1) mkClauseTrSuccGuardF_wellScoped
    have hG1u := hG1
    unfold mkClauseTrSuccGuardF at hG1u
    have hIffW := wf_impF_right hB
    have hSatW := wf_impF_left (wf_andF_left hIffW)
    have hRhsW := wf_impF_right (wf_andF_left hIffW)
    unfold mkClauseTrSuccBodyF
    rw [impF_eval_canon ZFSetModel trPred mkClauseTrSuccGuardF
      (iffF (mkFormSatF (var 7) (var 6) (var 5) (var 4)) mkTrSuccRhsF)
      hB hG1u hIffW x envA cEnv]
    intro hGuard
    let g1 := wf_andF_left hG1u
    have hR1 := wf_andF_right hG1u
    let g2 := wf_andF_left hR1
    have hR2 := wf_andF_right hR1
    let g3 := wf_andF_left hR2
    have hR3 := wf_andF_right hR2
    let g4 := wf_andF_left hR3
    have hR4 := wf_andF_right hR3
    let g5 := wf_andF_left hR4
    have hR5 := wf_andF_right hR4
    let g6 := wf_andF_left hR5
    have hR6 := wf_andF_right hR5
    let g7 := wf_andF_left hR6
    have hR7 := wf_andF_right hR6
    let g8 := wf_andF_left hR7
    have hR8 := wf_andF_right hR7
    let g9 := wf_andF_left hR8
    have hR9 := wf_andF_right hR8
    let g10 := wf_andF_left hR9
    have hR10 := wf_andF_right hR9
    let g11 := wf_andF_left hR10
    let g12 := wf_andF_right hR10
    unfold mkClauseTrSuccGuardF at hGuard
    rw [andF_eval_canon ZFSetModel trPred _ _ hG1u g1 hR1 x envA cEnv] at hGuard
    rw [andF_eval_canon ZFSetModel trPred _ _ hR1 g2 hR2 x envA cEnv] at hGuard
    rw [andF_eval_canon ZFSetModel trPred _ _ hR2 g3 hR3 x envA cEnv] at hGuard
    rw [andF_eval_canon ZFSetModel trPred _ _ hR3 g4 hR4 x envA cEnv] at hGuard
    rw [andF_eval_canon ZFSetModel trPred _ _ hR4 g5 hR5 x envA cEnv] at hGuard
    rw [andF_eval_canon ZFSetModel trPred _ _ hR5 g6 hR6 x envA cEnv] at hGuard
    rw [andF_eval_canon ZFSetModel trPred _ _ hR6 g7 hR7 x envA cEnv] at hGuard
    rw [andF_eval_canon ZFSetModel trPred _ _ hR7 g8 hR8 x envA cEnv] at hGuard
    rw [andF_eval_canon ZFSetModel trPred _ _ hR8 g9 hR9 x envA cEnv] at hGuard
    rw [andF_eval_canon ZFSetModel trPred _ _ hR9 g10 hR10 x envA cEnv] at hGuard
    rw [andF_eval_canon ZFSetModel trPred _ _ hR10 g11 g12 x envA cEnv] at hGuard
    rcases hGuard with ⟨hStd7, hSucc, hBase5, hStd6, hStd3, hStd2, hStd1,
      hStd0, hJoint, hNU, hNV, hCode⟩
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
      simp only [envA, choraEvalTerm_var_zero]
    rcases (stdNatF_eval ZFSetModel trPred (var 7) g1
      (wellScoped_var (d := 8) (k := 7) (by omega)) x envA Fin.elim0).1 hStd7 with
      ⟨lvl, hLvlE⟩
    have hy1 : y1 = baseObj ZFSetModel (ZFSetModel.natEmbed lvl) := by
      rw [← hV7]; exact hLvlE
    rcases (stdNatF_eval ZFSetModel trPred (var 6) g4
      (wellScoped_var (d := 8) (k := 6) (by omega)) x envA Fin.elim0).1 hStd6 with
      ⟨fc, hfcE⟩
    have hy2 : y2 = baseObj ZFSetModel (ZFSetModel.natEmbed fc) := by
      rw [← hV6]; exact hfcE
    rcases (stdNatF_eval ZFSetModel trPred (var 3) g5
      (wellScoped_var (d := 8) (k := 3) (by omega)) x envA Fin.elim0).1 hStd3 with
      ⟨ds, hdsE⟩
    have hdsEq : y5 = baseObj ZFSetModel (ZFSetModel.natEmbed ds) := by
      rw [← hV3]; exact hdsE
    rcases (stdNatF_eval ZFSetModel trPred (var 2) g6
      (wellScoped_var (d := 8) (k := 2) (by omega)) x envA Fin.elim0).1 hStd2 with
      ⟨mm, hmmE⟩
    have hmmEq : y6 = baseObj ZFSetModel (ZFSetModel.natEmbed mm) := by
      rw [← hV2]; exact hmmE
    rcases (stdNatF_eval ZFSetModel trPred (var 1) g7
      (wellScoped_var (d := 8) (k := 1) (by omega)) x envA Fin.elim0).1 hStd1 with
      ⟨u, huE⟩
    have huEq : y7 = baseObj ZFSetModel (ZFSetModel.natEmbed u) := by
      rw [← hV1]; exact huE
    rcases (stdNatF_eval ZFSetModel trPred (var 0) g8
      (wellScoped_var (d := 8) (k := 0) (by omega)) x envA Fin.elim0).1 hStd0 with
      ⟨v, hvE⟩
    have hvEq : y8 = baseObj ZFSetModel (ZFSetModel.natEmbed v) := by
      rw [← hV0]; exact hvE
    have hSuccE := (succF_eval_nat_left ZFSetModel trPred (var 2) (var 7) g2
      (wellScoped_var (d := 8) (k := 2) (by omega))
      (wellScoped_var (d := 8) (k := 7) (by omega)) x envA Fin.elim0 mm hmmE).1 hSucc
    have hlvlSucc : lvl = mm + 1 :=
      ZFSetModel.natEmbed_inj (baseObj_injective ZFSetModel
        (hLvlE.symm.trans hSuccE))
    have hne : lvl ≠ 0 := by omega
    have hBaseE := (baseF_eval ZFSetModel trPred (var 5) g3
      (wellScoped_var (d := 8) (k := 5) (by omega)) x envA Fin.elim0).1 hBase5
    have hy3base : y3.1 = 0 := by
      rw [← hV5]; exact hBaseE
    rcases exists_baseObj_eq_of_block0 hy3base with ⟨a, rfl⟩
    have hJ0W := isJointEnvOfDepthF_wellScoped
      (wellScoped_var (d := 8) (k := 4) (by omega))
      (wellScoped_var (d := 8) (k := 3) (by omega))
    have hJoint0 := (choraEvalWith_cd_drop ZFSetModel trPred
      (isJointEnvOfDepthF (var 4) (var 3)) hJ0W g9 x envA cEnv).1 hJoint
    rcases (isJointEnvOfDepthF_eval ZFSetModel trPred (var 4) (var 3)
      (wellScoped_var (d := 8) (k := 4) (by omega))
      (wellScoped_var (d := 8) (k := 3) (by omega))
      hJ0W x envA Fin.elim0).1 hJoint0 with
      ⟨d'', hd''E, hEnvSem⟩
    have hdds : d'' = ds := by
      rw [hV3] at hd''E
      exact ZFSetModel.natEmbed_inj (baseObj_injective ZFSetModel (hd''E.symm.trans hdsE))
    cases hdds
    rw [hV4] at hEnvSem
    rcases (isJointEnvOfDepthSem_iff ZFSetModel y4 ds).1 hEnvSem with
      ⟨hE1, hL, senv0, hObj0⟩
    have hle : u ≤ ds :=
      (natLeF_eval_nat ZFSetModel trPred (var 1) (var 3) g10
        (wellScoped_var (d := 8) (k := 1) (by omega))
        (wellScoped_var (d := 8) (k := 3) (by omega)) x envA Fin.elim0 u ds
        (hV1.trans huEq) (hV3.trans hdsEq)).1 hNU
    have hlev : v ≤ ds :=
      (natLeF_eval_nat ZFSetModel trPred (var 0) (var 3) g11
        (wellScoped_var (d := 8) (k := 0) (by omega))
        (wellScoped_var (d := 8) (k := 3) (by omega)) x envA Fin.elim0 v ds
        (hV0.trans hvEq) (hV3.trans hdsEq)).1 hNV
    have hCode0W : WellScopedChora 8 0
        (mkAstNatBinF 5 (var 1) (var 0) (var 6)) = true := by decide
    have hCode0 := (choraEvalWith_cd_drop ZFSetModel trPred
      (mkAstNatBinF 5 (var 1) (var 0) (var 6)) hCode0W g12 x envA cEnv).1 hCode
    have hCodeArith : fc = 1 + Nat.pair 5 (Nat.pair u v) :=
      (mkAstNatBinF_eval trPred 5 (var 1) (var 0) (var 6)
        (wellScoped_var (d := 8) (k := 1) (by omega))
        (wellScoped_var (d := 8) (k := 0) (by omega))
        (wellScoped_var (d := 8) (k := 6) (by omega)) hCode0W
        x envA Fin.elim0 u v fc (hV1.trans huEq) (hV0.trans hvEq)
        (hV6.trans hy2)).1 hCode0
    let Φ : SDMKFormula := .tr (sdVarOfNat u) (sdVarOfNat v)
    have hfcΦ : fc = sdMkAstNat Φ := by
      rw [hCodeArith]
      dsimp only [Φ]
      simp [sdMkAstNat_tr, sdVarNat_sdVarOfNat]
    have hS := HS lvl ds ds u v a senv0 (clsEnvOf ZFSetModel y4 ds) y4
      hne hle hlev hE1 hL hObj0 (jointClsMatchesExact_clsEnvOf ZFSetModel y4 ds)
    rw [iffF_eval ZFSetModel trPred _ _ hIffW x envA cEnv]
    have hSatEq := mkFormSatF_eval ZFSetModel trPred (var 7) (var 6) (var 5) (var 4)
      (wellScoped_var (d := 8) (k := 7) (by omega))
      (wellScoped_var (d := 8) (k := 6) (by omega))
      (wellScoped_var (d := 8) (k := 5) (by omega))
      (wellScoped_var (d := 8) (k := 4) (by omega))
      hSatW x envA cEnv lvl fc a (hV7.trans hy1) (hV6.trans hy2) hV5
    rw [hV4] at hSatEq
    rw [hfcΦ] at hSatEq
    have hRhsEq := mkTrSuccRhsF_eval trPred (by omega : 6 ≤ 8) hRhsW
      x envA cEnv u v mm a y4 (hV1.trans huEq) (hV0.trans hvEq)
      (hV2.trans hmmEq) hV5 hV4
    have hpred : lvl - 1 = mm := by omega
    rw [hSatEq, hRhsEq]
    have hS' := hS
    rw [hpred] at hS'
    exact hS'
