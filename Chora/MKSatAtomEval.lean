/-
Copyright (c) 2026 Project Chora. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Project Chora
-/
module
public import Chora.MKSatAtomClauses
/-! Exact evaluation of the object-language binary set-variable clauses. -/
set_option linter.style.longLine false
set_option linter.unusedSimpArgs false
set_option linter.style.multiGoal false
set_option linter.longDeclaration false
@[expose] public section
universe u
/-- The object-level `.e` and `.m` clauses have exactly the semantic Tarski meaning. -/
theorem mkClauseBinObjRuleF_eval
    (trPred : HigherObj ZFSetModel.Carrier → HigherObj ZFSetModel.Carrier → Prop)
    (isMem : Bool)
    (h : WellScopedChora 0 1 (mkClauseBinObjRuleF isMem) = true)
    (x : HigherObj ZFSetModel.Carrier) (cEnv : Fin 1 → MetaClass ZFSetModel.Carrier) :
    ChoraEvalWith ZFSetModel trPred (mkClauseBinObjRuleF isMem) h x Fin.elim0 cEnv ↔
      SDMKClauseBin (cEnv ⟨0, by omega⟩)
        (fun u v => if isMem then
          SDMKFormula.m (sdVarOfNat u) (sdVarOfNat v)
          else SDMKFormula.e (sdVarOfNat u) (sdVarOfNat v))
        (fun x y => if isMem then x ∈ y else x = y) := by
  let hB : WellScopedChora (0 + 8) 1 (mkClauseBinBodyF isMem) = true :=
    mkClauseBinBodyF_wellScoped isMem
  unfold mkClauseBinObjRuleF at h ⊢
  rw [wrap2F4_eval ZFSetModel trPred (mkClauseBinBodyF isMem) h hB x Fin.elim0 cEnv]
  constructor
  · intro H
    unfold SDMKClauseBin
    intro lvl ds dc u v a senv cenv E hleu hlev hE1 hL hObj hCls
    let Φ : SDMKFormula := if isMem then
      SDMKFormula.m (sdVarOfNat u) (sdVarOfNat v)
      else SDMKFormula.e (sdVarOfNat u) (sdVarOfNat v)
    let fc := sdMkAstNat Φ
    let env8 := mkClauseBinEnv8 lvl fc a E ds dc u v
    have hwsu := sdVarOfNat_wellScoped hleu
    have hwsv := sdVarOfNat_wellScoped hlev
    have hws : SDMKFormula.WellScoped ds dc Φ = true := by
      dsimp only [Φ]
      cases isMem <;>
        simpa [SDMKFormula.WellScoped] using And.intro hwsu hwsv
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
      baseObj ZFSetModel (ZFSetModel.natEmbed v)
    have hBody := H y1 y2 y3 y4 y5 y6 y7 y8
    change ChoraEvalWith ZFSetModel trPred (mkClauseBinBodyF isMem) hB x env8 cEnv at hBody
    let hG := mkClauseBinGuardF_wellScoped isMem
    have hGuard := mkClauseBinGuardF_eval_canon trPred isMem lvl fc ds dc u v a E
      senv hleu hlev rfl hE1 hL hObj x Fin.elim0 hG
    have hG1 : WellScopedChora (0 + 8) 1 (mkClauseBinGuardF isMem) = true :=
      wellScopedChora_mono_cd (Nat.zero_le 1) hG
    have hIffW := wf_impF_right hB
    have hBody' := hBody
    have hBodyW : WellScopedChora (0 + 8) 1
        (impF (mkClauseBinGuardF isMem)
          (iffF (mkFormSatF (var 7) (var 6) (var 5) (var 4))
            (mkVarBinRhsF isMem (var 1) (var 0) (var 5) (var 4)))) = true := by
      simpa only [mkClauseBinBodyF] using hB
    unfold mkClauseBinBodyF at hBody'
    rw [impF_eval_canon ZFSetModel trPred (mkClauseBinGuardF isMem)
      (iffF (mkFormSatF (var 7) (var 6) (var 5) (var 4))
        (mkVarBinRhsF isMem (var 1) (var 0) (var 5) (var 4)))
      hBodyW hG1 hIffW x env8 cEnv] at hBody'
    have hGuard1 : ChoraEvalWith ZFSetModel trPred
        (mkClauseBinGuardF isMem) hG1 x env8 cEnv :=
      (choraEvalWith_cEnv_agree ZFSetModel trPred (Nat.zero_le 1)
        (mkClauseBinGuardF isMem) hG hG1 x env8 Fin.elim0 cEnv
        (fun i => Fin.elim0 i)).1 hGuard
    have hIffE := hBody' hGuard1
    have hVars := mkClauseBinEnv8_evalVars lvl fc a E ds dc u v x
    rcases hVars with ⟨hV7, hV6, hV5, hV4, hV3, hV2, hV1, hV0⟩
    have hSatW := mkFormSatF_wellScoped
      (wellScoped_var (d := 8) (k := 7) (by omega))
      (wellScoped_var (d := 8) (k := 6) (by omega))
      (wellScoped_var (d := 8) (k := 5) (by omega))
      (wellScoped_var (d := 8) (k := 4) (by omega))
    have hRhsW := wellScopedChora_mono_cd (Nat.zero_le 1)
      (mkVarBinRhsF_wellScoped isMem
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
    have hRhsEq := mkVarBinRhsF_eval ZFSetModel trPred isMem
      (var 1) (var 0) (var 5) (var 4)
      (wellScoped_var (d := 8) (k := 1) (by omega))
      (wellScoped_var (d := 8) (by omega))
      (wellScoped_var (d := 8) (k := 5) (by omega))
      (wellScoped_var (d := 8) (k := 4) (by omega))
      (mkVarBinRhsF_wellScoped isMem
        (wellScoped_var (d := 8) (k := 1) (by omega))
        (wellScoped_var (d := 8) (k := 0) (by omega))
        (wellScoped_var (d := 8) (k := 5) (by omega))
        (wellScoped_var (d := 8) (k := 4) (by omega)))
      x env8 Fin.elim0 u v a E hV1 hV0 hV5 hV4
    have hRhsDrop := choraEvalWith_cd_drop ZFSetModel trPred
      (mkVarBinRhsF isMem (var 1) (var 0) (var 5) (var 4))
      (mkVarBinRhsF_wellScoped isMem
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
    unfold mkClauseBinBodyF at hBV ⊢
    have hG1u : WellScopedChora (0 + 8) 1 (mkClauseBinGuardF isMem) = true :=
      wellScopedChora_mono_cd (Nat.zero_le 1) (mkClauseBinGuardF_wellScoped isMem)
    rw [impF_eval_canon ZFSetModel trPred (mkClauseBinGuardF isMem)
      (iffF (mkFormSatF (var 7) (var 6) (var 5) (var 4))
        (mkVarBinRhsF isMem (var 1) (var 0) (var 5) (var 4)))
      hBV hG1u (wf_impF_right hB)
      x envA cEnv]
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
        (wellScoped_var (d := 8) (by omega)) x envA = y8 := by
      simp only [envA, choraEvalTerm_var_zero, choraEvalTerm_var_succ_auto]
    unfold mkClauseBinGuardF at hG1u
    have g1 := wf_andF_left hG1u
    have hR1 := wf_andF_right hG1u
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
    unfold mkClauseBinGuardF at hGuard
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
      hJoint, hW, hNU, hNV, hCode⟩
    have hJ0W : WellScopedChora 8 0
        (isJointEnvOfDepthF (var 4) (var 3)) = true :=
      isJointEnvOfDepthF_wellScoped
        (wellScoped_var (d := 8) (k := 4) (by omega))
        (wellScoped_var (d := 8) (k := 3) (by omega))
    have hJoint0 : ChoraEvalWith ZFSetModel trPred
        (isJointEnvOfDepthF (var 4) (var 3)) hJ0W x envA Fin.elim0 :=
      (choraEvalWith_cd_drop ZFSetModel trPred
        (isJointEnvOfDepthF (var 4) (var 3)) hJ0W g8 x envA cEnv).1 hJoint
    have hW0W : WellScopedChora 8 0
        (wMkFormAtF true (var 6) (var 3) (var 2)) = true :=
      wMkFormAtF_wellScoped true
        (wellScoped_var (d := 8) (k := 6) (by omega))
        (wellScoped_var (d := 8) (k := 3) (by omega))
        (wellScoped_var (d := 8) (k := 2) (by omega))
    have hW0 : ChoraEvalWith ZFSetModel trPred
        (wMkFormAtF true (var 6) (var 3) (var 2)) hW0W x envA Fin.elim0 :=
      (choraEvalWith_cd_drop ZFSetModel trPred
        (wMkFormAtF true (var 6) (var 3) (var 2)) hW0W g9 x envA cEnv).1 hW
    have hU0W : WellScopedChora 8 0
        (natLeF (var 1) (var 3)) = true :=
      natLeF_wellScoped (wellScoped_var (d := 8) (k := 1) (by omega))
        (wellScoped_var (d := 8) (k := 3) (by omega))
    have hNU0 : ChoraEvalWith ZFSetModel trPred
        (natLeF (var 1) (var 3)) hU0W x envA Fin.elim0 :=
      (choraEvalWith_cd_drop ZFSetModel trPred (natLeF (var 1) (var 3))
        hU0W g10 x envA cEnv).1 hNU
    have hV0W : WellScopedChora 8 0
        (natLeF (var 0) (var 3)) = true :=
      natLeF_wellScoped (wellScoped_var (d := 8) (by omega))
        (wellScoped_var (d := 8) (k := 3) (by omega))
    have hNV0 : ChoraEvalWith ZFSetModel trPred
        (natLeF (var 0) (var 3)) hV0W x envA Fin.elim0 :=
      (choraEvalWith_cd_drop ZFSetModel trPred (natLeF (var 0) (var 3))
        hV0W g11 x envA cEnv).1 hNV
    have hCode0W : WellScopedChora 8 0
        (mkAstNatBinF (if isMem then 1 else 0) (var 1) (var 0) (var 6)) = true := by
      cases isMem <;> decide
    have hCode0 : ChoraEvalWith ZFSetModel trPred
        (mkAstNatBinF (if isMem then 1 else 0) (var 1) (var 0) (var 6))
        hCode0W x envA Fin.elim0 :=
      (choraEvalWith_cd_drop ZFSetModel trPred
        (mkAstNatBinF (if isMem then 1 else 0) (var 1) (var 0) (var 6))
        hCode0W g12 x envA cEnv).1 hCode
    rcases (stdNatF_eval ZFSetModel trPred (var 7)
      g1
      (wellScoped_var (d := 8) (k := 7) (by omega)) x envA Fin.elim0).1 hStd7 with
      ⟨lv, hlvE⟩
    have hy1 : y1 = baseObj ZFSetModel (ZFSetModel.natEmbed lv) := by
      rw [← hV7]; exact hlvE
    rcases (stdNatF_eval ZFSetModel trPred (var 6)
      g3
      (wellScoped_var (d := 8) (k := 6) (by omega)) x envA Fin.elim0).1 hStd6 with
      ⟨fc, hfcE⟩
    have hy2 : y2 = baseObj ZFSetModel (ZFSetModel.natEmbed fc) := by
      rw [← hV6]; exact hfcE
    rcases (stdNatF_eval ZFSetModel trPred (var 3)
      g4
      (wellScoped_var (d := 8) (k := 3) (by omega)) x envA Fin.elim0).1 hStd3 with
      ⟨ds, hdsE⟩
    have hy5 : y5 = baseObj ZFSetModel (ZFSetModel.natEmbed ds) := by
      rw [← hV3]; exact hdsE
    rcases (stdNatF_eval ZFSetModel trPred (var 2)
      g5
      (wellScoped_var (d := 8) (k := 2) (by omega)) x envA Fin.elim0).1 hStd2 with
      ⟨dc, hdcE⟩
    have hy6 : y6 = baseObj ZFSetModel (ZFSetModel.natEmbed dc) := by
      rw [← hV2]; exact hdcE
    rcases (stdNatF_eval ZFSetModel trPred (var 1)
      g6
      (wellScoped_var (d := 8) (k := 1) (by omega)) x envA Fin.elim0).1 hStd1 with
      ⟨u, huE⟩
    have hy7 : y7 = baseObj ZFSetModel (ZFSetModel.natEmbed u) := by
      rw [← hV1]; exact huE
    rcases (stdNatF_eval ZFSetModel trPred (var 0)
      g7
      (wellScoped_var (d := 8) (by omega)) x envA Fin.elim0).1 hStd0 with
      ⟨v, hvE⟩
    have hy8 : y8 = baseObj ZFSetModel (ZFSetModel.natEmbed v) := by
      rw [← hV0]; exact hvE
    have hbase5 : y3.1 = 0 := by
      have hb := (baseF_eval ZFSetModel trPred (var 5)
        g2
        (wellScoped_var (d := 8) (k := 5) (by omega)) x envA Fin.elim0).1 hBase5
      simpa only [hV5] using hb
    rcases exists_baseObj_eq_of_block0 hbase5 with ⟨a, rfl⟩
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
    rcases (wMkFormAtF_eval_nat ZFSetModel trPred true (var 6) (var 3) (var 2)
      (wellScoped_var (d := 8) (k := 6) (by omega))
      (wellScoped_var (d := 8) (k := 3) (by omega))
      (wellScoped_var (d := 8) (k := 2) (by omega))
      hW0W x envA Fin.elim0 fc ds dc (hV6.trans hy2) (hV3.trans hy5)
      (hV2.trans hy6)).1 hW0 with
      ⟨φ, hwsφ, _hno, hfcφ⟩
    have hleu : u ≤ ds :=
      (natLeF_eval_nat ZFSetModel trPred (var 1) (var 3)
        hU0W
        (wellScoped_var (d := 8) (k := 1) (by omega))
        (wellScoped_var (d := 8) (k := 3) (by omega)) x envA Fin.elim0 u ds
        (hV1.trans hy7) (hV3.trans hy5)).1 hNU0
    have hlev : v ≤ ds :=
      (natLeF_eval_nat ZFSetModel trPred (var 0) (var 3)
        hV0W
        (wellScoped_var (d := 8) (by omega))
        (wellScoped_var (d := 8) (k := 3) (by omega)) x envA Fin.elim0 v ds
        (hV0.trans hy8) (hV3.trans hy5)).1 hNV0
    have hcodeArith : fc = 1 + Nat.pair (if isMem then 1 else 0) (Nat.pair u v) :=
      (mkAstNatBinF_eval trPred (if isMem then 1 else 0) (var 1) (var 0) (var 6)
        (wellScoped_var (d := 8) (k := 1) (by omega))
        (wellScoped_var (d := 8) (by omega))
        (wellScoped_var (d := 8) (k := 6) (by omega)) hCode0W
        x envA Fin.elim0 u v fc (hV1.trans hy7) (hV0.trans hy8)
        (hV6.trans hy2)).1 hCode0
    let Φ : SDMKFormula := if isMem then
      SDMKFormula.m (sdVarOfNat u) (sdVarOfNat v)
      else SDMKFormula.e (sdVarOfNat u) (sdVarOfNat v)
    have hcode_eq : sdMkAstNat φ =
        1 + Nat.pair (if isMem then 1 else 0) (Nat.pair u v) := by
      rw [← hfcφ]
      exact hcodeArith
    have hΦ_eq : sdMkAstNat Φ =
        1 + Nat.pair (if isMem then 1 else 0) (Nat.pair u v) := by
      dsimp only [Φ]
      cases isMem <;>
        simp [sdMkAstNat_m, sdMkAstNat_e, sdVarNat_sdVarOfNat]
    have hφeq : φ = Φ := sdMkAstNat_injective (hcode_eq.trans hΦ_eq.symm)
    have hΦcode : fc = sdMkAstNat Φ := by
      rw [hfcφ, hφeq]
    let hIffW : WellScopedChora (0 + 8) 1
        (iffF (mkFormSatF (var 7) (var 6) (var 5) (var 4))
          (mkVarBinRhsF isMem (var 1) (var 0) (var 5) (var 4))) = true :=
      wf_impF_right hB
    rw [iffF_eval ZFSetModel trPred _ _ hIffW x envA cEnv]
    have hSatEq := mkFormSatF_eval ZFSetModel trPred (var 7) (var 6) (var 5) (var 4)
      (wellScoped_var (d := 8) (k := 7) (by omega))
      (wellScoped_var (d := 8) (k := 6) (by omega))
      (wellScoped_var (d := 8) (k := 5) (by omega))
      (wellScoped_var (d := 8) (k := 4) (by omega))
      (mkFormSatF_wellScoped (wellScoped_var (d := 8) (k := 7) (by omega))
        (wellScoped_var (d := 8) (k := 6) (by omega))
        (wellScoped_var (d := 8) (k := 5) (by omega))
        (wellScoped_var (d := 8) (k := 4) (by omega)))
      x envA cEnv lv fc a (hV7.trans hy1) (hV6.trans hy2) hV5
    rw [hV4] at hSatEq
    have hRhsEq := mkVarBinRhsF_eval ZFSetModel trPred isMem
      (var 1) (var 0) (var 5) (var 4)
      (wellScoped_var (d := 8) (k := 1) (by omega))
      (wellScoped_var (d := 8) (by omega))
      (wellScoped_var (d := 8) (k := 5) (by omega))
      (wellScoped_var (d := 8) (k := 4) (by omega))
      (mkVarBinRhsF_wellScoped isMem
        (wellScoped_var (d := 8) (k := 1) (by omega))
        (wellScoped_var (d := 8) (by omega))
        (wellScoped_var (d := 8) (k := 5) (by omega))
        (wellScoped_var (d := 8) (k := 4) (by omega)))
      x envA Fin.elim0 u v a y4 (hV1.trans hy7) (hV0.trans hy8) hV5 hV4
    have hRhsW : WellScopedChora (0 + 8) 1
        (mkVarBinRhsF isMem (var 1) (var 0) (var 5) (var 4)) = true := by
      simpa only [Nat.zero_add] using wellScopedChora_mono_cd (Nat.zero_le 1)
        (mkVarBinRhsF_wellScoped isMem
          (wellScoped_var (d := 8) (k := 1) (by omega))
          (wellScoped_var (d := 8) (by omega))
          (wellScoped_var (d := 8) (k := 5) (by omega))
          (wellScoped_var (d := 8) (k := 4) (by omega)))
    have hRhsDrop := choraEvalWith_cd_drop ZFSetModel trPred
      (mkVarBinRhsF isMem (var 1) (var 0) (var 5) (var 4))
      (mkVarBinRhsF_wellScoped isMem
        (wellScoped_var (d := 8) (k := 1) (by omega))
        (wellScoped_var (d := 8) (by omega))
        (wellScoped_var (d := 8) (k := 5) (by omega))
        (wellScoped_var (d := 8) (k := 4) (by omega)))
      hRhsW x envA cEnv
    have hSem := HS lv ds dc u v a senv0
      (clsEnvOf ZFSetModel y4 dc) y4 hleu hlev hE1 hL hObj0
      (jointClsMatchesExact_clsEnvOf ZFSetModel y4 dc)
    have hSatEq' := hSatEq
    rw [hΦcode] at hSatEq'
    rw [hSatEq', hRhsDrop, hRhsEq]
    exact hSem
