/-
Copyright (c) 2026 Project Chora. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Project Chora
-/
module
public import Chora.MKSatTrDefs
/-! Evaluation of the closed-code witness of the successor truth atom. -/
set_option linter.style.longLine false
set_option linter.unusedSimpArgs false
set_option linter.style.multiGoal false
set_option linter.longDeclaration false
@[expose] public section
universe u
private def hasCMem : ChoraFormula → Bool
  | .e _ _ | .m _ _ | .u _ _ | .h _ _ | .tr _ _ => false
  | .cMem _ _ => true
  | .n φ | .q φ | .qClass φ => hasCMem φ
  | .c φ ψ => hasCMem φ || hasCMem ψ
private theorem wellScopedChora_lower_cd {d cd : ℕ} {φ : ChoraFormula}
    (hno : hasCMem φ = false) :
    WellScopedChora d (cd + 1) φ = true → WellScopedChora d cd φ = true := by
  induction φ generalizing d cd with
  | e t₁ t₂ | m t₁ t₂ | u t₁ t₂ | h t₁ t₂ | tr t₁ t₂ => intro h; exact h
  | cMem i t => simp [hasCMem] at hno
  | n φ ih => exact ih hno
  | c φ ψ ihφ ihψ =>
      intro h
      simp only [hasCMem, Bool.or_eq_false_iff] at hno
      simp only [WellScopedChora, Bool.and_eq_true] at h ⊢
      exact ⟨ihφ hno.1 h.1, ihψ hno.2 h.2⟩
  | q φ ih => exact ih hno
  | qClass φ ih => exact ih hno (cd := cd + 1)
theorem mkTrSuccWitnessF_eval
    (trPred : HigherObj ZFSetModel.Carrier → HigherObj ZFSetModel.Carrier → Prop)
    {D : ℕ} (hD : 5 ≤ D) (h : WellScopedChora D 1 mkTrSuccWitnessF = true)
    (x : HigherObj ZFSetModel.Carrier) (env : Fin D → HigherObj ZFSetModel.Carrier)
    (cEnv : Fin 1 → MetaClass ZFSetModel.Carrier)
    (vVal uVal : ZFSet.{0}) (mm : ℕ)
    (hV : ChoraEvalTerm ZFSetModel (var 0)
      (wellScoped_var (d := D) (k := 0) (by omega)) x env =
        baseObj ZFSetModel vVal)
    (hU : ChoraEvalTerm ZFSetModel (var 1)
      (wellScoped_var (d := D) (k := 1) (by omega)) x env =
        baseObj ZFSetModel uVal)
    (hM : ChoraEvalTerm ZFSetModel (var 4)
      (wellScoped_var (d := D) (k := 4) (by omega)) x env =
        baseObj ZFSetModel (ZFSetModel.natEmbed mm)) :
    ChoraEvalWith ZFSetModel trPred mkTrSuccWitnessF h x env cEnv ↔
      ∃ (ψ : SDMKFormula) (_hvalid : sdMkValidAtLevel mm ψ = true)
        (E0 : HigherObj ZFSetModel.Carrier),
        E0.1 = 1 ∧ IsLayer12Like ZFSetModel E0 ∧
        JointEnvEmptySem ZFSetModel E0 ∧
        uVal = sdMkAstZF ψ ∧
        MKFormSatSem ZFSetModel (cEnv ⟨0, by omega⟩) mm
          (sdMkAstNat ψ) vVal E0 := by
  unfold mkTrSuccWitnessF at h ⊢
  have hEx1 := wf_existsF_body h
  have hBody := wf_existsF_body hEx1
  rw [existsF_eval_canon ZFSetModel trPred _ h hEx1 x env cEnv]
  constructor
  · rintro ⟨ψObj, hψE⟩
    rw [existsF_eval_canon ZFSetModel trPred _ hEx1 hBody x
      (choraPushEnv ψObj env) cEnv] at hψE
    rcases hψE with ⟨E0Obj, hBodyE⟩
    let envW : Fin (D + 2) → HigherObj ZFSetModel.Carrier :=
      choraPushEnv E0Obj (choraPushEnv ψObj env)
    have hb0 := wf_andF_left hBody
    have hr1 := wf_andF_right hBody
    have hb1 := wf_andF_left hr1
    have hr2 := wf_andF_right hr1
    have hb2 := wf_andF_left hr2
    have hr3 := wf_andF_right hr2
    have hb3 := wf_andF_left hr3
    have hr4 := wf_andF_right hr3
    have hb4 := wf_andF_left hr4
    have hr5 := wf_andF_right hr4
    have hb5 := wf_andF_left hr5
    have hb6 := wf_andF_right hr5
    have hParts := (andF_eval_canon ZFSetModel trPred _ _ hBody hb0 hr1
      x envW cEnv).1 hBodyE
    rw [andF_eval_canon ZFSetModel trPred _ _ hr1 hb1 hr2 x envW cEnv] at hParts
    rw [andF_eval_canon ZFSetModel trPred _ _ hr2 hb2 hr3 x envW cEnv] at hParts
    rw [andF_eval_canon ZFSetModel trPred _ _ hr3 hb3 hr4 x envW cEnv] at hParts
    rw [andF_eval_canon ZFSetModel trPred _ _ hr4 hb4 hr5 x envW cEnv] at hParts
    rw [andF_eval_canon ZFSetModel trPred _ _ hr5 hb5 hb6 x envW cEnv] at hParts
    rcases hParts with ⟨hStdE, hBlockE, hLayerE, hEmptyE, hValidE, hAstE, hSatE⟩
    have hwv0 : WellScopedChoraTerm (D + 2) (var 0) = true :=
      wellScoped_var (d := D + 2) (by omega)
    have hwv1 : WellScopedChoraTerm (D + 2) (var 1) = true :=
      wellScoped_var (d := D + 2) (k := 1) (by omega)
    have hwv2 : WellScopedChoraTerm (D + 2) (var 2) = true :=
      wellScoped_var (d := D + 2) (k := 2) (by omega)
    have hwv3 : WellScopedChoraTerm (D + 2) (var 3) = true :=
      wellScoped_var (d := D + 2) (k := 3) (by omega)
    have hwv6 : WellScopedChoraTerm (D + 2) (var 6) = true :=
      wellScoped_var (d := D + 2) (k := 6) (by omega)
    have hv0 : ChoraEvalTerm ZFSetModel (var 0) hwv0 x envW = E0Obj := by
      simp only [envW, choraEvalTerm_var_zero]
    have hv1 : ChoraEvalTerm ZFSetModel (var 1) hwv1 x envW = ψObj := by
      simp only [envW, choraEvalTerm_var_zero, choraEvalTerm_var_succ_auto]
    have hv2 : ChoraEvalTerm ZFSetModel (var 2) hwv2 x envW = baseObj ZFSetModel vVal := by
      simpa only [envW, choraEvalTerm_var_zero, choraEvalTerm_var_succ_auto] using hV
    have hv3 : ChoraEvalTerm ZFSetModel (var 3) hwv3 x envW = baseObj ZFSetModel uVal := by
      simpa only [envW, choraEvalTerm_var_zero, choraEvalTerm_var_succ_auto] using hU
    have hv6 : ChoraEvalTerm ZFSetModel (var 6) hwv6 x envW =
        baseObj ZFSetModel (ZFSetModel.natEmbed mm) := by
      simpa only [envW, choraEvalTerm_var_zero, choraEvalTerm_var_succ_auto] using hM
    have hStd0 : WellScopedChora (D + 2) 0 (stdNatF (var 1)) = true :=
      stdNatF_wellScoped hwv1
    have hStdE0 : ChoraEvalWith ZFSetModel trPred (stdNatF (var 1))
        hStd0 x envW Fin.elim0 :=
      (choraEvalWith_cd_drop ZFSetModel trPred _ hStd0 hb0 x envW cEnv).1 hStdE
    rcases (stdNatF_eval ZFSetModel trPred (var 1) hStd0 hwv1
      x envW Fin.elim0).1 hStdE0 with ⟨ψCode, hψCodeE⟩
    have hψObj : ψObj = baseObj ZFSetModel (ZFSetModel.natEmbed ψCode) := by
      rw [← hv1]; exact hψCodeE
    have hBlock0 : WellScopedChora (D + 2) 0 (isBlock1F (var 0)) = true :=
      isBlock1F_wellScoped hwv0
    have hBlockE0 : ChoraEvalWith ZFSetModel trPred (isBlock1F (var 0))
        hBlock0 x envW Fin.elim0 :=
      (choraEvalWith_cd_drop ZFSetModel trPred _ hBlock0 hb1 x envW cEnv).1 hBlockE
    have hE1 : E0Obj.1 = 1 := by
      have hb := (isBlock1F_eval ZFSetModel trPred (var 0) hwv0 hBlock0
        x envW Fin.elim0).1 hBlockE0
      simpa only [hv0] using hb
    have hLayer0 : WellScopedChora (D + 2) 0 (isLayer12LikeF (var 0)) = true :=
      isLayer12LikeF_wellScoped hwv0
    have hLayerE0 : ChoraEvalWith ZFSetModel trPred (isLayer12LikeF (var 0))
        hLayer0 x envW Fin.elim0 :=
      (choraEvalWith_cd_drop ZFSetModel trPred _ hLayer0 hb2 x envW cEnv).1 hLayerE
    have hL : IsLayer12Like ZFSetModel E0Obj := by
      have hb := (isLayer12LikeF_eval ZFSetModel trPred (var 0) hwv0 hLayer0
        x envW Fin.elim0).1 hLayerE0
      simpa only [hv0] using hb
    have hEmptyF : WellScopedChora (D + 2) 0 (jointEnvEmptyF (var 0)) = true :=
      jointEnvEmptyF_wellScoped hwv0
    have hEmptyE0 : ChoraEvalWith ZFSetModel trPred (jointEnvEmptyF (var 0))
        hEmptyF x envW Fin.elim0 :=
      (choraEvalWith_cd_drop ZFSetModel trPred _ hEmptyF hb3 x envW cEnv).1 hEmptyE
    have hEmpty0 : JointEnvEmptySem ZFSetModel E0Obj := by
      have hb := (jointEnvEmptyF_eval ZFSetModel trPred (var 0) hwv0 hEmptyF
        x envW Fin.elim0).1 hEmptyE0
      simpa only [hv0] using hb
    have hValid0 : WellScopedChora (D + 2) 0 (mkValidClosedF (var 6) (var 1)) = true :=
      mkValidClosedF_wellScoped hwv6 hwv1
    have hValidE0 : ChoraEvalWith ZFSetModel trPred
        (mkValidClosedF (var 6) (var 1)) hValid0 x envW Fin.elim0 :=
      (choraEvalWith_cd_drop ZFSetModel trPred _ hValid0 hb4 x envW cEnv).1 hValidE
    rcases (mkValidClosedF_eval_nat ZFSetModel trPred (var 6) (var 1)
      hwv6 hwv1 hValid0 x envW Fin.elim0 mm ψCode hv6 (hv1.trans hψObj)).1
      hValidE0 with ⟨φ, hvalidφ, hwsφ, hcastφ⟩
    have hAst0 : WellScopedChora (D + 2) 0 (mkAstZFF (var 1) (var 3)) = true := by
      apply wellScopedChora_lower_cd (cd := 0) (φ := mkAstZFF (var 1) (var 3))
      · decide
      · exact hb5
    have hAstE0 : ChoraEvalWith ZFSetModel trPred
        (mkAstZFF (var 1) (var 3)) hAst0 x envW Fin.elim0 :=
      (choraEvalWith_cd_drop ZFSetModel trPred _ hAst0 hb5 x envW cEnv).1 hAstE
    rcases (mkAstZFF_eval trPred (var 1) (var 3) hwv1 hwv3 hAst0
      x envW Fin.elim0).1 hAstE0 with ⟨φ', hcodeφ', hzfφ'⟩
    have hcodeφz : ChoraEvalTerm ZFSetModel (var 1) hwv1 x envW =
        baseObj ZFSetModel (ZFSetModel.natEmbed (sdMkAstNat φ')) := hcodeφ'
    have hφeq : φ' = φ := by
      apply sdMkAstNat_injective
      exact (ZFSetModel.natEmbed_inj
        (baseObj_injective ZFSetModel (hcodeφz.symm.trans (hv1.trans hψObj)))).trans hcastφ
    subst φ'
    have hzfφz : ChoraEvalTerm ZFSetModel (var 3) hwv3 x envW =
        baseObj ZFSetModel (sdMkAstZF φ) := hzfφ'
    have huEq : uVal = sdMkAstZF φ := by
      exact (baseObj_injective ZFSetModel (hzfφz.symm.trans hv3)).symm
    have hSatSem : MKFormSatSem ZFSetModel (cEnv ⟨0, by omega⟩) mm
        (sdMkAstNat φ) vVal E0Obj := by
      have hs := (mkFormSatF_eval ZFSetModel trPred (var 6) (var 1) (var 2) (var 0)
        hwv6 hwv1 hwv2 hwv0 hb6 x envW cEnv mm ψCode vVal
        hv6 (hv1.trans hψObj) hv2).1 hSatE
      rw [hv0] at hs
      rw [← hcastφ]
      exact hs
    refine ⟨φ, hvalidφ, E0Obj, hE1, hL, hEmpty0, huEq, hSatSem⟩
  · rintro ⟨ψ, hvalid, E0, hE1, hL, hEmpty, huEq, hSatSem⟩
    have hwsψ : SDMKFormula.WellScoped 0 0 ψ = true := sdMkValidAtLevel_wellScoped hvalid
    let code : HigherObj ZFSetModel.Carrier :=
      baseObj ZFSetModel (ZFSetModel.natEmbed (sdMkAstNat ψ))
    refine ⟨code, ?_⟩
    refine (existsF_eval_canon ZFSetModel trPred _ hEx1 hBody x
      (choraPushEnv code env) cEnv).2 ⟨E0, ?_⟩
    let envW : Fin (D + 2) → HigherObj ZFSetModel.Carrier :=
      choraPushEnv E0 (choraPushEnv code env)
    have hb0 := wf_andF_left hBody
    have hr1 := wf_andF_right hBody
    have hb1 := wf_andF_left hr1
    have hr2 := wf_andF_right hr1
    have hb2 := wf_andF_left hr2
    have hr3 := wf_andF_right hr2
    have hb3 := wf_andF_left hr3
    have hr4 := wf_andF_right hr3
    have hb4 := wf_andF_left hr4
    have hr5 := wf_andF_right hr4
    have hb5 := wf_andF_left hr5
    have hb6 := wf_andF_right hr5
    have hwv0 : WellScopedChoraTerm (D + 2) (var 0) = true :=
      wellScoped_var (d := D + 2) (by omega)
    have hwv1 : WellScopedChoraTerm (D + 2) (var 1) = true :=
      wellScoped_var (d := D + 2) (k := 1) (by omega)
    have hwv2 : WellScopedChoraTerm (D + 2) (var 2) = true :=
      wellScoped_var (d := D + 2) (k := 2) (by omega)
    have hwv3 : WellScopedChoraTerm (D + 2) (var 3) = true :=
      wellScoped_var (d := D + 2) (k := 3) (by omega)
    have hwv6 : WellScopedChoraTerm (D + 2) (var 6) = true :=
      wellScoped_var (d := D + 2) (k := 6) (by omega)
    have hv0 : ChoraEvalTerm ZFSetModel (var 0) hwv0 x envW = E0 := by
      simp only [envW, choraEvalTerm_var_zero]
    have hv1 : ChoraEvalTerm ZFSetModel (var 1) hwv1 x envW = code := by
      simp only [envW, choraEvalTerm_var_zero, choraEvalTerm_var_succ_auto]
    have hv2 : ChoraEvalTerm ZFSetModel (var 2) hwv2 x envW = baseObj ZFSetModel vVal := by
      simpa only [envW, choraEvalTerm_var_zero, choraEvalTerm_var_succ_auto] using hV
    have hv3 : ChoraEvalTerm ZFSetModel (var 3) hwv3 x envW = baseObj ZFSetModel uVal := by
      simpa only [envW, choraEvalTerm_var_zero, choraEvalTerm_var_succ_auto] using hU
    have hv6 : ChoraEvalTerm ZFSetModel (var 6) hwv6 x envW =
        baseObj ZFSetModel (ZFSetModel.natEmbed mm) := by
      simpa only [envW, choraEvalTerm_var_zero, choraEvalTerm_var_succ_auto] using hM
    have hStd0 : WellScopedChora (D + 2) 0 (stdNatF (var 1)) = true :=
      stdNatF_wellScoped hwv1
    have hStdE0 : ChoraEvalWith ZFSetModel trPred (stdNatF (var 1))
        hStd0 x envW Fin.elim0 :=
      (stdNatF_eval ZFSetModel trPred (var 1) hStd0 hwv1 x envW Fin.elim0).2
        ⟨sdMkAstNat ψ, hv1⟩
    have hStdE : ChoraEvalWith ZFSetModel trPred (stdNatF (var 1))
        hb0 x envW cEnv :=
      (choraEvalWith_cd_drop ZFSetModel trPred _ hStd0 hb0 x envW cEnv).2 hStdE0
    have hBlock0 : WellScopedChora (D + 2) 0 (isBlock1F (var 0)) = true :=
      isBlock1F_wellScoped hwv0
    have hBlockE0 : ChoraEvalWith ZFSetModel trPred (isBlock1F (var 0))
        hBlock0 x envW Fin.elim0 := by
      apply (isBlock1F_eval ZFSetModel trPred (var 0) hwv0 hBlock0 x envW Fin.elim0).2
      rw [hv0]; exact hE1
    have hBlockE : ChoraEvalWith ZFSetModel trPred (isBlock1F (var 0))
        hb1 x envW cEnv :=
      (choraEvalWith_cd_drop ZFSetModel trPred _ hBlock0 hb1 x envW cEnv).2 hBlockE0
    have hLayer0 : WellScopedChora (D + 2) 0 (isLayer12LikeF (var 0)) = true :=
      isLayer12LikeF_wellScoped hwv0
    have hLayerE0 : ChoraEvalWith ZFSetModel trPred (isLayer12LikeF (var 0))
        hLayer0 x envW Fin.elim0 := by
      apply (isLayer12LikeF_eval ZFSetModel trPred (var 0) hwv0 hLayer0 x envW Fin.elim0).2
      rw [hv0]; exact hL
    have hLayerE : ChoraEvalWith ZFSetModel trPred (isLayer12LikeF (var 0))
        hb2 x envW cEnv :=
      (choraEvalWith_cd_drop ZFSetModel trPred _ hLayer0 hb2 x envW cEnv).2 hLayerE0
    have hEmptyF : WellScopedChora (D + 2) 0 (jointEnvEmptyF (var 0)) = true :=
      jointEnvEmptyF_wellScoped hwv0
    have hEmptyE0 : ChoraEvalWith ZFSetModel trPred (jointEnvEmptyF (var 0))
        hEmptyF x envW Fin.elim0 := by
      apply (jointEnvEmptyF_eval ZFSetModel trPred (var 0) hwv0 hEmptyF x envW Fin.elim0).2
      rw [hv0]; exact hEmpty
    have hEmptyE : ChoraEvalWith ZFSetModel trPred (jointEnvEmptyF (var 0))
        hb3 x envW cEnv :=
      (choraEvalWith_cd_drop ZFSetModel trPred _ hEmptyF hb3 x envW cEnv).2 hEmptyE0
    have hValid0 : WellScopedChora (D + 2) 0 (mkValidClosedF (var 6) (var 1)) = true :=
      mkValidClosedF_wellScoped hwv6 hwv1
    have hValidE0 : ChoraEvalWith ZFSetModel trPred
        (mkValidClosedF (var 6) (var 1)) hValid0 x envW Fin.elim0 :=
      (mkValidClosedF_eval_nat ZFSetModel trPred (var 6) (var 1)
        hwv6 hwv1 hValid0 x envW Fin.elim0 mm (sdMkAstNat ψ)
        hv6 hv1).2 ⟨ψ, hvalid, hwsψ, rfl⟩
    have hValidE : ChoraEvalWith ZFSetModel trPred
        (mkValidClosedF (var 6) (var 1)) hb4 x envW cEnv :=
      (choraEvalWith_cd_drop ZFSetModel trPred _ hValid0 hb4 x envW cEnv).2 hValidE0
    have hAst0 : WellScopedChora (D + 2) 0 (mkAstZFF (var 1) (var 3)) = true := by
      apply wellScopedChora_lower_cd (cd := 0) (φ := mkAstZFF (var 1) (var 3))
      · decide
      · exact hb5
    have hAstE0 : ChoraEvalWith ZFSetModel trPred
        (mkAstZFF (var 1) (var 3)) hAst0 x envW Fin.elim0 := by
      refine (mkAstZFF_eval trPred (var 1) (var 3) hwv1 hwv3 hAst0
        x envW Fin.elim0).2 ⟨ψ, ?_, ?_⟩
      · exact hv1
      · rw [huEq] at hv3
        exact hv3
    have hAstE : ChoraEvalWith ZFSetModel trPred
        (mkAstZFF (var 1) (var 3)) hb5 x envW cEnv :=
      (choraEvalWith_cd_drop ZFSetModel trPred _ hAst0 hb5 x envW cEnv).2 hAstE0
    have hSatE : ChoraEvalWith ZFSetModel trPred
        (mkFormSatF (var 6) (var 1) (var 2) (var 0)) hb6 x envW cEnv := by
      apply (mkFormSatF_eval ZFSetModel trPred (var 6) (var 1) (var 2) (var 0)
        hwv6 hwv1 hwv2 hwv0 hb6 x envW cEnv mm (sdMkAstNat ψ) vVal
        hv6 hv1 hv2).2
      rw [hv0]
      exact hSatSem
    have hRest5 :=
      (andF_eval_canon ZFSetModel trPred _ _ hr5 hb5 hb6 x envW cEnv).2
        ⟨hAstE, hSatE⟩
    have hRest4 :=
      (andF_eval_canon ZFSetModel trPred _ _ hr4 hb4 hr5 x envW cEnv).2
        ⟨hValidE, hRest5⟩
    have hRest3 :=
      (andF_eval_canon ZFSetModel trPred _ _ hr3 hb3 hr4 x envW cEnv).2
        ⟨hEmptyE, hRest4⟩
    have hRest2 :=
      (andF_eval_canon ZFSetModel trPred _ _ hr2 hb2 hr3 x envW cEnv).2
        ⟨hLayerE, hRest3⟩
    have hRest1 :=
      (andF_eval_canon ZFSetModel trPred _ _ hr1 hb1 hr2 x envW cEnv).2
        ⟨hBlockE, hRest2⟩
    exact (andF_eval_canon ZFSetModel trPred _ _ hBody hb0 hr1 x envW cEnv).2
      ⟨hStdE, hRest1⟩
