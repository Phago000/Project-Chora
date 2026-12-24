/-
Copyright (c) 2026 Project Chora. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Project Chora
-/
module
public import Chora.MKSatAtomMC
/-! Exact evaluation of the object-language class-membership clause. -/
set_option linter.style.longLine false
set_option linter.unusedSimpArgs false
set_option linter.style.multiGoal false
set_option linter.longDeclaration false
@[expose] public section
universe u
theorem mkClauseMCGuardF_eval_canon
    (trPred : HigherObj ZFSetModel.Carrier → HigherObj ZFSetModel.Carrier → Prop)
    (lvl fc ds dc u cidx : ℕ) (a : ZFSet.{0})
    (E : HigherObj ZFSetModel.Carrier) (senv : Fin ds → ZFSet.{0})
    (hle : u ≤ ds) (hlt : cidx < dc)
    (hfc : fc = sdMkAstNat (SDMKFormula.mc (sdVarOfNat u) (SDIdx.ofNat cidx)))
    (hE1 : E.1 = 1) (hLayer : IsLayer12Like ZFSetModel E)
    (hObj : JointObjMatchesExact ZFSetModel E senv)
    (x : HigherObj ZFSetModel.Carrier) (cEnv : Fin 0 → MetaClass ZFSetModel.Carrier)
    (hG : WellScopedChora 8 0 mkClauseMCGuardF = true) :
    ChoraEvalWith ZFSetModel trPred mkClauseMCGuardF hG x
      (mkClauseMCEnv8 lvl fc a E ds dc u cidx) cEnv := by
  let env8 := mkClauseMCEnv8 lvl fc a E ds dc u cidx
  rcases mkClauseMCEnv8_evalVars lvl fc a E ds dc u cidx x with
    ⟨hv7, hv6, hv5, hv4, hv3, hv2, hv1, hv0⟩
  have h7 := (stdNatF_eval ZFSetModel trPred (var 7)
    (stdNatF_wellScoped (wellScoped_var (d := 8) (k := 7) (by omega)))
    (wellScoped_var (d := 8) (k := 7) (by omega)) x env8 cEnv).2 ⟨lvl, hv7⟩
  have h5 := (baseF_eval ZFSetModel trPred (var 5)
    (baseF_wellScoped (wellScoped_var (d := 8) (k := 5) (by omega)))
    (wellScoped_var (d := 8) (k := 5) (by omega)) x env8 cEnv).2
    (by rw [hv5]; rfl)
  have h6 := (stdNatF_eval ZFSetModel trPred (var 6)
    (stdNatF_wellScoped (wellScoped_var (d := 8) (k := 6) (by omega)))
    (wellScoped_var (d := 8) (k := 6) (by omega)) x env8 cEnv).2 ⟨fc, hv6⟩
  have h3 := (stdNatF_eval ZFSetModel trPred (var 3)
    (stdNatF_wellScoped (wellScoped_var (d := 8) (k := 3) (by omega)))
    (wellScoped_var (d := 8) (k := 3) (by omega)) x env8 cEnv).2 ⟨ds, hv3⟩
  have h2 := (stdNatF_eval ZFSetModel trPred (var 2)
    (stdNatF_wellScoped (wellScoped_var (d := 8) (k := 2) (by omega)))
    (wellScoped_var (d := 8) (k := 2) (by omega)) x env8 cEnv).2 ⟨dc, hv2⟩
  have h1 := (stdNatF_eval ZFSetModel trPred (var 1)
    (stdNatF_wellScoped (wellScoped_var (d := 8) (k := 1) (by omega)))
    (wellScoped_var (d := 8) (k := 1) (by omega)) x env8 cEnv).2 ⟨u, hv1⟩
  have h0 := (stdNatF_eval ZFSetModel trPred (var 0)
    (stdNatF_wellScoped (wellScoped_var (d := 8) (k := 0) (by omega)))
    (wellScoped_var (d := 8) (k := 0) (by omega)) x env8 cEnv).2 ⟨cidx, hv0⟩
  have hEnvSem : IsJointEnvOfDepthSem ZFSetModel E ds :=
    (isJointEnvOfDepthSem_iff ZFSetModel E ds).2 ⟨hE1, hLayer, senv, hObj⟩
  have hJ := (isJointEnvOfDepthF_eval ZFSetModel trPred (var 4) (var 3)
    (wellScoped_var (d := 8) (k := 4) (by omega))
    (wellScoped_var (d := 8) (k := 3) (by omega))
    (isJointEnvOfDepthF_wellScoped
      (wellScoped_var (d := 8) (k := 4) (by omega))
      (wellScoped_var (d := 8) (k := 3) (by omega)))
    x env8 cEnv).2 ⟨ds, hv3, by simpa only [env8, hv4] using hEnvSem⟩
  let Φ : SDMKFormula := .mc (sdVarOfNat u) (SDIdx.ofNat cidx)
  have hws : SDMKFormula.WellScoped ds dc Φ = true := by
    dsimp only [Φ]
    simp only [SDMKFormula.WellScoped, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨sdVarOfNat_wellScoped hle, by simpa [SDIdx.toNat_ofNat] using hlt⟩
  have hW := (wMkFormAtF_eval_nat ZFSetModel trPred true (var 6) (var 3) (var 2)
    (wellScoped_var (d := 8) (k := 6) (by omega))
    (wellScoped_var (d := 8) (k := 3) (by omega))
    (wellScoped_var (d := 8) (k := 2) (by omega))
    (wMkFormAtF_wellScoped true
      (wellScoped_var (d := 8) (k := 6) (by omega))
      (wellScoped_var (d := 8) (k := 3) (by omega))
      (wellScoped_var (d := 8) (k := 2) (by omega)))
    x env8 cEnv fc ds dc hv6 hv3 hv2).2 ⟨Φ, hws, Or.inl rfl, hfc⟩
  have hNU := (natLeF_eval_nat ZFSetModel trPred (var 1) (var 3)
    (natLeF_wellScoped (wellScoped_var (d := 8) (k := 1) (by omega))
      (wellScoped_var (d := 8) (k := 3) (by omega)))
    (wellScoped_var (d := 8) (k := 1) (by omega))
    (wellScoped_var (d := 8) (k := 3) (by omega))
    x env8 cEnv u ds hv1 hv3).2 hle
  have hNL := (natLtF_eval_nat ZFSetModel trPred (var 0) (var 2)
    (natLtF_wellScoped (wellScoped_var (d := 8) (k := 0) (by omega))
      (wellScoped_var (d := 8) (k := 2) (by omega)))
    (wellScoped_var (d := 8) (k := 0) (by omega))
    (wellScoped_var (d := 8) (k := 2) (by omega))
    x env8 cEnv cidx dc hv0 hv2).2 hlt
  have hCodeW : WellScopedChora 8 0
      (mkAstNatBinF 4 (var 0) (var 1) (var 6)) = true := by decide
  have hCodeArith : fc = 1 + Nat.pair 4 (Nat.pair cidx u) := by
    rw [hfc]
    simp [sdMkAstNat_mc, sdVarNat_sdVarOfNat, SDIdx.toNat_ofNat]
  have hCode := (mkAstNatBinF_eval trPred 4 (var 0) (var 1) (var 6)
    (wellScoped_var (d := 8) (k := 0) (by omega))
    (wellScoped_var (d := 8) (k := 1) (by omega))
    (wellScoped_var (d := 8) (k := 6) (by omega))
    hCodeW x env8 cEnv cidx u fc hv0 hv1 hv6).2 hCodeArith
  unfold mkClauseMCGuardF at hG ⊢
  simp only [andF_eval ZFSetModel trPred]
  exact ⟨h7, h5, h6, h3, h2, h1, h0, hJ, hW, hNU, hNL, hCode⟩
theorem mkClauseMCObjRuleF_eval
    (trPred : HigherObj ZFSetModel.Carrier → HigherObj ZFSetModel.Carrier → Prop)
    (h : WellScopedChora 0 1 mkClauseMCObjRuleF = true)
    (x : HigherObj ZFSetModel.Carrier) (cEnv : Fin 1 → MetaClass ZFSetModel.Carrier) :
    ChoraEvalWith ZFSetModel trPred mkClauseMCObjRuleF h x Fin.elim0 cEnv ↔
      SDMKClauseMC (cEnv ⟨0, by omega⟩) := by
  let hB : WellScopedChora (0 + 8) 1 mkClauseMCBodyF = true :=
    mkClauseMCBodyF_wellScoped
  unfold mkClauseMCObjRuleF at h ⊢
  rw [wrap2F4_eval ZFSetModel trPred mkClauseMCBodyF h hB x Fin.elim0 cEnv]
  constructor
  · intro H
    unfold SDMKClauseMC
    intro lvl ds dc cidx u a senv cenv E hle hlt hE1 hL hObj hCls
    let Φ : SDMKFormula := .mc (sdVarOfNat u) (SDIdx.ofNat cidx)
    let fc := sdMkAstNat Φ
    let env8 := mkClauseMCEnv8 lvl fc a E ds dc u cidx
    let y1 : HigherObj ZFSetModel.Carrier :=
      baseObj ZFSetModel (ZFSetModel.natEmbed lvl)
    let y2 : HigherObj ZFSetModel.Carrier :=
      baseObj ZFSetModel (ZFSetModel.natEmbed fc)
    let y3 : HigherObj ZFSetModel.Carrier := baseObj ZFSetModel a
    let y4 : HigherObj ZFSetModel.Carrier := E
    let y5 : HigherObj ZFSetModel.Carrier :=
      baseObj ZFSetModel (ZFSetModel.natEmbed ds)
    let y6 : HigherObj ZFSetModel.Carrier :=
      baseObj ZFSetModel (ZFSetModel.natEmbed dc)
    let y7 : HigherObj ZFSetModel.Carrier :=
      baseObj ZFSetModel (ZFSetModel.natEmbed u)
    let y8 : HigherObj ZFSetModel.Carrier :=
      baseObj ZFSetModel (ZFSetModel.natEmbed cidx)
    have hBody := H y1 y2 y3 y4 y5 y6 y7 y8
    change ChoraEvalWith ZFSetModel trPred mkClauseMCBodyF hB x env8 cEnv at hBody
    have hG := mkClauseMCGuardF_eval_canon trPred lvl fc ds dc u cidx a E senv
      hle hlt rfl hE1 hL hObj x Fin.elim0 mkClauseMCGuardF_wellScoped
    have hG1 : WellScopedChora (0 + 8) 1 mkClauseMCGuardF = true :=
      wellScopedChora_mono_cd (Nat.zero_le 1) mkClauseMCGuardF_wellScoped
    have hBodyW : WellScopedChora (0 + 8) 1
        (impF mkClauseMCGuardF
          (iffF (mkFormSatF (var 7) (var 6) (var 5) (var 4))
            (mkClauseMCRhsF (var 1) (var 0) (var 5) (var 4)))) = true := by
      simpa only [mkClauseMCBodyF] using hB
    have hIffW := wf_impF_right hB
    have hBody' := hBody
    unfold mkClauseMCBodyF at hBody'
    rw [impF_eval_canon ZFSetModel trPred mkClauseMCGuardF
      (iffF (mkFormSatF (var 7) (var 6) (var 5) (var 4))
        (mkClauseMCRhsF (var 1) (var 0) (var 5) (var 4)))
      hBodyW hG1 hIffW x env8 cEnv] at hBody'
    have hGuard1 : ChoraEvalWith ZFSetModel trPred mkClauseMCGuardF hG1 x env8 cEnv :=
      (choraEvalWith_cEnv_agree ZFSetModel trPred (Nat.zero_le 1) mkClauseMCGuardF
        mkClauseMCGuardF_wellScoped hG1 x env8 Fin.elim0 cEnv
        (fun i => Fin.elim0 i)).1 hG
    have hIffE := hBody' hGuard1
    rcases mkClauseMCEnv8_evalVars lvl fc a E ds dc u cidx x with
      ⟨hV7, hV6, hV5, hV4, hV3, hV2, hV1, hV0⟩
    have hSatW := mkFormSatF_wellScoped
      (wellScoped_var (d := 8) (k := 7) (by omega))
      (wellScoped_var (d := 8) (k := 6) (by omega))
      (wellScoped_var (d := 8) (k := 5) (by omega))
      (wellScoped_var (d := 8) (k := 4) (by omega))
    have hRhsW := wellScopedChora_mono_cd (Nat.zero_le 1)
      (mkClauseMCRhsF_wellScoped
        (wellScoped_var (d := 8) (k := 1) (by omega))
        (wellScoped_var (d := 8) (k := 0) (by omega))
        (wellScoped_var (d := 8) (k := 5) (by omega))
        (wellScoped_var (d := 8) (k := 4) (by omega)))
    rw [iffF_eval ZFSetModel trPred _ _ hIffW x env8 cEnv] at hIffE
    have hSatEq := mkFormSatF_eval ZFSetModel trPred (var 7) (var 6) (var 5) (var 4)
      (wellScoped_var (d := 8) (k := 7) (by omega))
      (wellScoped_var (d := 8) (k := 6) (by omega))
      (wellScoped_var (d := 8) (k := 5) (by omega))
      (wellScoped_var (d := 8) (k := 4) (by omega))
      hSatW x env8 cEnv lvl fc a hV7 hV6 hV5
    rw [hV4] at hSatEq
    have hRhsEq := mkClauseMCRhsF_eval ZFSetModel trPred
      (var 1) (var 0) (var 5) (var 4)
      (wellScoped_var (d := 8) (k := 1) (by omega))
      (wellScoped_var (d := 8) (k := 0) (by omega))
      (wellScoped_var (d := 8) (k := 5) (by omega))
      (wellScoped_var (d := 8) (k := 4) (by omega))
      (mkClauseMCRhsF_wellScoped
        (wellScoped_var (d := 8) (k := 1) (by omega))
        (wellScoped_var (d := 8) (k := 0) (by omega))
        (wellScoped_var (d := 8) (k := 5) (by omega))
        (wellScoped_var (d := 8) (k := 4) (by omega)))
      x env8 Fin.elim0 u cidx a E hV1 hV0 hV5 hV4
    have hRhsDrop := choraEvalWith_cd_drop ZFSetModel trPred
      (mkClauseMCRhsF (var 1) (var 0) (var 5) (var 4))
      (mkClauseMCRhsF_wellScoped
        (wellScoped_var (d := 8) (k := 1) (by omega))
        (wellScoped_var (d := 8) (k := 0) (by omega))
        (wellScoped_var (d := 8) (k := 5) (by omega))
        (wellScoped_var (d := 8) (k := 4) (by omega)))
      hRhsW x env8 cEnv
    rw [hSatEq, hRhsDrop, hRhsEq] at hIffE
    exact hIffE
  · intro HS y1 y2 y3 y4 y5 y6 y7 y8
    let envA : Fin 8 → HigherObj ZFSetModel.Carrier :=
      choraPushEnv y8 (choraPushEnv y7 (choraPushEnv y6 (choraPushEnv y5
        (choraPushEnv y4 (choraPushEnv y3 (choraPushEnv y2
          (choraPushEnv y1 Fin.elim0)))))))
    have hBV := hB
    unfold mkClauseMCBodyF at hBV ⊢
    have hG1u : WellScopedChora (0 + 8) 1 mkClauseMCGuardF = true :=
      wellScopedChora_mono_cd (Nat.zero_le 1) mkClauseMCGuardF_wellScoped
    rw [impF_eval_canon ZFSetModel trPred mkClauseMCGuardF
      (iffF (mkFormSatF (var 7) (var 6) (var 5) (var 4))
        (mkClauseMCRhsF (var 1) (var 0) (var 5) (var 4)))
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
    have hG1u' := hG1u
    unfold mkClauseMCGuardF at hG1u'
    have g1 := wf_andF_left hG1u'
    have hR1 := wf_andF_right hG1u'
    have g2 := wf_andF_left hR1
    have hR2 := wf_andF_right hR1
    have g3 := wf_andF_left hR2
    have hR3 := wf_andF_right hR2
    have g4 := wf_andF_left hR3
    have hR4 := wf_andF_right hR3
    have g5 := wf_andF_left hR4
    have hR5 := wf_andF_right hR4
    have g6 := wf_andF_left hR5
    have hR6 := wf_andF_right hR5
    have g7 := wf_andF_left hR6
    have hR7 := wf_andF_right hR6
    have g8 := wf_andF_left hR7
    have hR8 := wf_andF_right hR7
    have g9 := wf_andF_left hR8
    have hR9 := wf_andF_right hR8
    have g10 := wf_andF_left hR9
    have hR10 := wf_andF_right hR9
    have g11 := wf_andF_left hR10
    have g12 := wf_andF_right hR10
    unfold mkClauseMCGuardF at hGuard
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
    rcases hGuard with ⟨hStd7, hBase5, hStd6, hStd3, hStd2, hStd1, hStd0,
      hJoint, hW, hNU, hNL, hCode⟩
    rcases (stdNatF_eval ZFSetModel trPred (var 7) g1
      (wellScoped_var (d := 8) (k := 7) (by omega)) x envA Fin.elim0).1 hStd7 with
      ⟨lv, hlvE⟩
    have hy1 : y1 = baseObj ZFSetModel (ZFSetModel.natEmbed lv) := by
      rw [← hV7]; exact hlvE
    rcases (stdNatF_eval ZFSetModel trPred (var 6) g3
      (wellScoped_var (d := 8) (k := 6) (by omega)) x envA Fin.elim0).1 hStd6 with
      ⟨fc, hfcE⟩
    have hy2 : y2 = baseObj ZFSetModel (ZFSetModel.natEmbed fc) := by
      rw [← hV6]; exact hfcE
    rcases (stdNatF_eval ZFSetModel trPred (var 3) g4
      (wellScoped_var (d := 8) (k := 3) (by omega)) x envA Fin.elim0).1 hStd3 with
      ⟨ds, hdsE⟩
    have hy5 : y5 = baseObj ZFSetModel (ZFSetModel.natEmbed ds) := by
      rw [← hV3]; exact hdsE
    rcases (stdNatF_eval ZFSetModel trPred (var 2) g5
      (wellScoped_var (d := 8) (k := 2) (by omega)) x envA Fin.elim0).1 hStd2 with
      ⟨dc, hdcE⟩
    have hy6 : y6 = baseObj ZFSetModel (ZFSetModel.natEmbed dc) := by
      rw [← hV2]; exact hdcE
    rcases (stdNatF_eval ZFSetModel trPred (var 1) g6
      (wellScoped_var (d := 8) (k := 1) (by omega)) x envA Fin.elim0).1 hStd1 with
      ⟨u, huE⟩
    have hy7 : y7 = baseObj ZFSetModel (ZFSetModel.natEmbed u) := by
      rw [← hV1]; exact huE
    rcases (stdNatF_eval ZFSetModel trPred (var 0) g7
      (wellScoped_var (d := 8) (k := 0) (by omega)) x envA Fin.elim0).1 hStd0 with
      ⟨cidx, hcE⟩
    have hy8 : y8 = baseObj ZFSetModel (ZFSetModel.natEmbed cidx) := by
      rw [← hV0]; exact hcE
    have hy3base : y3.1 = 0 := by
      have hb := (baseF_eval ZFSetModel trPred (var 5) g2
        (wellScoped_var (d := 8) (k := 5) (by omega)) x envA Fin.elim0).1 hBase5
      simpa only [hV5] using hb
    rcases exists_baseObj_eq_of_block0 hy3base with ⟨a, rfl⟩
    have hJ0W : WellScopedChora 8 0
        (isJointEnvOfDepthF (var 4) (var 3)) = true :=
      isJointEnvOfDepthF_wellScoped
        (wellScoped_var (d := 8) (k := 4) (by omega))
        (wellScoped_var (d := 8) (k := 3) (by omega))
    have hJoint0 := (choraEvalWith_cd_drop ZFSetModel trPred
      (isJointEnvOfDepthF (var 4) (var 3)) hJ0W g8 x envA cEnv).1 hJoint
    rcases (isJointEnvOfDepthF_eval ZFSetModel trPred (var 4) (var 3)
      (wellScoped_var (d := 8) (k := 4) (by omega))
      (wellScoped_var (d := 8) (k := 3) (by omega))
      hJ0W x envA Fin.elim0).1 hJoint0 with
      ⟨d'', hd''E, hEnvSem⟩
    have hd''ds : d'' = ds := by
      rw [hV3] at hd''E
      exact ZFSetModel.natEmbed_inj (baseObj_injective ZFSetModel (hd''E.symm.trans hdsE))
    cases hd''ds
    rw [hV4] at hEnvSem
    rcases (isJointEnvOfDepthSem_iff ZFSetModel y4 ds).1 hEnvSem with
      ⟨hE1, hL, senv0, hObj0⟩
    have hW0W : WellScopedChora 8 0
        (wMkFormAtF true (var 6) (var 3) (var 2)) = true :=
      wMkFormAtF_wellScoped true
        (wellScoped_var (d := 8) (k := 6) (by omega))
        (wellScoped_var (d := 8) (k := 3) (by omega))
        (wellScoped_var (d := 8) (k := 2) (by omega))
    have hW0 := (choraEvalWith_cd_drop ZFSetModel trPred
      (wMkFormAtF true (var 6) (var 3) (var 2)) hW0W g9 x envA cEnv).1 hW
    rcases (wMkFormAtF_eval_nat ZFSetModel trPred true (var 6) (var 3) (var 2)
      (wellScoped_var (d := 8) (k := 6) (by omega))
      (wellScoped_var (d := 8) (k := 3) (by omega))
      (wellScoped_var (d := 8) (k := 2) (by omega))
      hW0W x envA Fin.elim0 fc ds dc (hV6.trans hy2) (hV3.trans hy5)
      (hV2.trans hy6)).1 hW0 with
      ⟨φ, hwsφ, _hno, hfcφ⟩
    have hU0W : WellScopedChora 8 0 (natLeF (var 1) (var 3)) = true :=
      natLeF_wellScoped (wellScoped_var (d := 8) (k := 1) (by omega))
        (wellScoped_var (d := 8) (k := 3) (by omega))
    have hNU0 := (choraEvalWith_cd_drop ZFSetModel trPred
      (natLeF (var 1) (var 3)) hU0W g10 x envA cEnv).1 hNU
    have hleu : u ≤ ds :=
      (natLeF_eval_nat ZFSetModel trPred (var 1) (var 3) hU0W
        (wellScoped_var (d := 8) (k := 1) (by omega))
        (wellScoped_var (d := 8) (k := 3) (by omega)) x envA Fin.elim0 u ds
        (hV1.trans hy7) (hV3.trans hy5)).1 hNU0
    have hV0W : WellScopedChora 8 0 (natLtF (var 0) (var 2)) = true :=
      natLtF_wellScoped (wellScoped_var (d := 8) (k := 0) (by omega))
        (wellScoped_var (d := 8) (k := 2) (by omega))
    have hNL0 := (choraEvalWith_cd_drop ZFSetModel trPred
      (natLtF (var 0) (var 2)) hV0W g11 x envA cEnv).1 hNL
    have hlt : cidx < dc :=
      (natLtF_eval_nat ZFSetModel trPred (var 0) (var 2) hV0W
        (wellScoped_var (d := 8) (k := 0) (by omega))
        (wellScoped_var (d := 8) (k := 2) (by omega)) x envA Fin.elim0 cidx dc
        (hV0.trans hy8) (hV2.trans hy6)).1 hNL0
    have hCode0W : WellScopedChora 8 0
        (mkAstNatBinF 4 (var 0) (var 1) (var 6)) = true := by decide
    have hCode0 := (choraEvalWith_cd_drop ZFSetModel trPred
      (mkAstNatBinF 4 (var 0) (var 1) (var 6)) hCode0W g12 x envA cEnv).1 hCode
    have hcodeArith : fc = 1 + Nat.pair 4 (Nat.pair cidx u) :=
      (mkAstNatBinF_eval trPred 4 (var 0) (var 1) (var 6)
        (wellScoped_var (d := 8) (k := 0) (by omega))
        (wellScoped_var (d := 8) (k := 1) (by omega))
        (wellScoped_var (d := 8) (k := 6) (by omega)) hCode0W
        x envA Fin.elim0 cidx u fc (hV0.trans hy8) (hV1.trans hy7)
        (hV6.trans hy2)).1 hCode0
    let Φ : SDMKFormula := .mc (sdVarOfNat u) (SDIdx.ofNat cidx)
    have hcode_eq : sdMkAstNat φ = 1 + Nat.pair 4 (Nat.pair cidx u) := by
      rw [← hfcφ]; exact hcodeArith
    have hΦ_eq : sdMkAstNat Φ = 1 + Nat.pair 4 (Nat.pair cidx u) := by
      dsimp only [Φ]
      simp [sdMkAstNat_mc, sdVarNat_sdVarOfNat, SDIdx.toNat_ofNat]
    have hφeq : φ = Φ := sdMkAstNat_injective (hcode_eq.trans hΦ_eq.symm)
    have hΦcode : fc = sdMkAstNat Φ := by rw [hfcφ, hφeq]
    let hIffW : WellScopedChora (0 + 8) 1
        (iffF (mkFormSatF (var 7) (var 6) (var 5) (var 4))
          (mkClauseMCRhsF (var 1) (var 0) (var 5) (var 4))) = true :=
      wf_impF_right hB
    rw [iffF_eval ZFSetModel trPred _ _ hIffW x envA cEnv]
    have hSatEq := mkFormSatF_eval ZFSetModel trPred (var 7) (var 6) (var 5) (var 4)
      (wellScoped_var (d := 8) (k := 7) (by omega))
      (wellScoped_var (d := 8) (k := 6) (by omega))
      (wellScoped_var (d := 8) (k := 5) (by omega))
      (wellScoped_var (d := 8) (k := 4) (by omega))
      (mkFormSatF_wellScoped
        (wellScoped_var (d := 8) (k := 7) (by omega))
        (wellScoped_var (d := 8) (k := 6) (by omega))
        (wellScoped_var (d := 8) (k := 5) (by omega))
        (wellScoped_var (d := 8) (k := 4) (by omega)))
      x envA cEnv lv fc a (hV7.trans hy1) (hV6.trans hy2) hV5
    rw [hV4] at hSatEq
    have hRhsEq := mkClauseMCRhsF_eval ZFSetModel trPred
      (var 1) (var 0) (var 5) (var 4)
      (wellScoped_var (d := 8) (k := 1) (by omega))
      (wellScoped_var (d := 8) (k := 0) (by omega))
      (wellScoped_var (d := 8) (k := 5) (by omega))
      (wellScoped_var (d := 8) (k := 4) (by omega))
      (mkClauseMCRhsF_wellScoped
        (wellScoped_var (d := 8) (k := 1) (by omega))
        (wellScoped_var (d := 8) (k := 0) (by omega))
        (wellScoped_var (d := 8) (k := 5) (by omega))
        (wellScoped_var (d := 8) (k := 4) (by omega)))
      x envA Fin.elim0 u cidx a y4 (hV1.trans hy7) (hV0.trans hy8) hV5 hV4
    have hRhsW : WellScopedChora (0 + 8) 1
        (mkClauseMCRhsF (var 1) (var 0) (var 5) (var 4)) = true := by
      simpa only [Nat.zero_add] using wellScopedChora_mono_cd (Nat.zero_le 1)
        (mkClauseMCRhsF_wellScoped
          (wellScoped_var (d := 8) (k := 1) (by omega))
          (wellScoped_var (d := 8) (k := 0) (by omega))
          (wellScoped_var (d := 8) (k := 5) (by omega))
          (wellScoped_var (d := 8) (k := 4) (by omega)))
    have hRhsDrop := choraEvalWith_cd_drop ZFSetModel trPred
      (mkClauseMCRhsF (var 1) (var 0) (var 5) (var 4))
      (mkClauseMCRhsF_wellScoped
        (wellScoped_var (d := 8) (k := 1) (by omega))
        (wellScoped_var (d := 8) (k := 0) (by omega))
        (wellScoped_var (d := 8) (k := 5) (by omega))
        (wellScoped_var (d := 8) (k := 4) (by omega)))
      hRhsW x envA cEnv
    have hSem := HS lv ds dc cidx u a senv0
      (clsEnvOf ZFSetModel y4 dc) y4 hleu hlt hE1 hL hObj0
      (jointClsMatchesExact_clsEnvOf ZFSetModel y4 dc)
    have hSatEq' := hSatEq
    rw [hΦcode] at hSatEq'
    rw [hSatEq', hRhsDrop, hRhsEq]
    exact hSem
