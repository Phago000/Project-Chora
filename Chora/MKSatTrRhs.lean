/-
Copyright (c) 2026 Project Chora. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Project Chora
-/
module
public import Chora.MKSatTrWitness
/-! Exact evaluation of the successor truth-atom right-hand side. -/
set_option linter.style.longLine false
set_option linter.unusedSimpArgs false
set_option linter.style.multiGoal false
set_option linter.longDeclaration false
@[expose] public section
universe u
noncomputable def mkClauseTrEnv8 (lvl fc : ℕ) (a : ZFSet.{0})
    (E : HigherObj ZFSetModel.Carrier) (ds m u v : ℕ) :
    Fin 8 → HigherObj ZFSetModel.Carrier :=
  choraPushEnv (baseObj ZFSetModel (ZFSetModel.natEmbed v))
    (choraPushEnv (baseObj ZFSetModel (ZFSetModel.natEmbed u))
      (choraPushEnv (baseObj ZFSetModel (ZFSetModel.natEmbed m))
        (choraPushEnv (baseObj ZFSetModel (ZFSetModel.natEmbed ds))
          (choraPushEnv E
            (choraPushEnv (baseObj ZFSetModel a)
              (choraPushEnv (baseObj ZFSetModel (ZFSetModel.natEmbed fc))
                (choraPushEnv (baseObj ZFSetModel (ZFSetModel.natEmbed lvl))
                  Fin.elim0)))))))
theorem mkClauseTrEnv8_evalVars (lvl fc : ℕ) (a : ZFSet.{0})
    (E : HigherObj ZFSetModel.Carrier) (ds m u v : ℕ)
    (x : HigherObj ZFSetModel.Carrier) :
    ChoraEvalTerm ZFSetModel (var 7)
        (wellScoped_var (d := 8) (k := 7) (by omega)) x
        (mkClauseTrEnv8 lvl fc a E ds m u v) =
      baseObj ZFSetModel (ZFSetModel.natEmbed lvl) ∧
    ChoraEvalTerm ZFSetModel (var 6)
        (wellScoped_var (d := 8) (k := 6) (by omega)) x
        (mkClauseTrEnv8 lvl fc a E ds m u v) =
      baseObj ZFSetModel (ZFSetModel.natEmbed fc) ∧
    ChoraEvalTerm ZFSetModel (var 5)
        (wellScoped_var (d := 8) (k := 5) (by omega)) x
        (mkClauseTrEnv8 lvl fc a E ds m u v) = baseObj ZFSetModel a ∧
    ChoraEvalTerm ZFSetModel (var 4)
        (wellScoped_var (d := 8) (k := 4) (by omega)) x
        (mkClauseTrEnv8 lvl fc a E ds m u v) = E ∧
    ChoraEvalTerm ZFSetModel (var 3)
        (wellScoped_var (d := 8) (k := 3) (by omega)) x
        (mkClauseTrEnv8 lvl fc a E ds m u v) =
      baseObj ZFSetModel (ZFSetModel.natEmbed ds) ∧
    ChoraEvalTerm ZFSetModel (var 2)
        (wellScoped_var (d := 8) (k := 2) (by omega)) x
        (mkClauseTrEnv8 lvl fc a E ds m u v) =
      baseObj ZFSetModel (ZFSetModel.natEmbed m) ∧
    ChoraEvalTerm ZFSetModel (var 1)
        (wellScoped_var (d := 8) (k := 1) (by omega)) x
        (mkClauseTrEnv8 lvl fc a E ds m u v) =
      baseObj ZFSetModel (ZFSetModel.natEmbed u) ∧
    ChoraEvalTerm ZFSetModel (var 0)
        (wellScoped_var (d := 8) (k := 0) (by omega)) x
        (mkClauseTrEnv8 lvl fc a E ds m u v) =
      baseObj ZFSetModel (ZFSetModel.natEmbed v) := by
  simp [mkClauseTrEnv8, choraEvalTerm_var_zero, choraEvalTerm_var_succ_auto]
theorem mkTrSuccRhsF_eval
    (trPred : HigherObj ZFSetModel.Carrier → HigherObj ZFSetModel.Carrier → Prop)
    {d : ℕ} (hd : 6 ≤ d) (h : WellScopedChora d 1 mkTrSuccRhsF = true)
    (x : HigherObj ZFSetModel.Carrier) (env : Fin d → HigherObj ZFSetModel.Carrier)
    (cEnv : Fin 1 → MetaClass ZFSetModel.Carrier)
    (uv vv mm : ℕ) (av : ZFSet.{0}) (Ev : HigherObj ZFSetModel.Carrier)
    (hU : ChoraEvalTerm ZFSetModel (var 1)
      (wellScoped_var (d := d) (k := 1) (by omega)) x env =
        baseObj ZFSetModel (ZFSetModel.natEmbed uv))
    (hV : ChoraEvalTerm ZFSetModel (var 0)
      (wellScoped_var (d := d) (k := 0) (by omega)) x env =
        baseObj ZFSetModel (ZFSetModel.natEmbed vv))
    (hM : ChoraEvalTerm ZFSetModel (var 2)
      (wellScoped_var (d := d) (k := 2) (by omega)) x env =
        baseObj ZFSetModel (ZFSetModel.natEmbed mm))
    (hA : ChoraEvalTerm ZFSetModel (var 5)
      (wellScoped_var (d := d) (k := 5) (by omega)) x env =
        baseObj ZFSetModel av)
    (hE : ChoraEvalTerm ZFSetModel (var 4)
      (wellScoped_var (d := d) (k := 4) (by omega)) x env = Ev) :
    ChoraEvalWith ZFSetModel trPred mkTrSuccRhsF h x env cEnv ↔
      ∃ (uVal vVal : ZFSet.{0}),
        MkVarEvalSem ZFSetModel uv av Ev uVal ∧
        MkVarEvalSem ZFSetModel vv av Ev vVal ∧
        ∃ (ψ : SDMKFormula) (_hvalid : sdMkValidAtLevel mm ψ = true)
          (E0 : HigherObj ZFSetModel.Carrier),
          E0.1 = 1 ∧ IsLayer12Like ZFSetModel E0 ∧
          JointEnvEmptySem ZFSetModel E0 ∧
          uVal = sdMkAstZF ψ ∧
          MKFormSatSem ZFSetModel (cEnv ⟨0, by omega⟩) mm
            (sdMkAstNat ψ) vVal E0 := by
  unfold mkTrSuccRhsF at h ⊢
  have hEx1 := wf_existsF_body h
  have hBody := wf_existsF_body hEx1
  rw [existsF_eval_canon ZFSetModel trPred _ h hEx1 x env cEnv]
  constructor
  · rintro ⟨y1, hy1⟩
    rw [existsF_eval_canon ZFSetModel trPred _ hEx1 hBody x
      (choraPushEnv y1 env) cEnv] at hy1
    rcases hy1 with ⟨y2, hy2⟩
    let env2 : Fin (d + 2) → HigherObj ZFSetModel.Carrier :=
      choraPushEnv y2 (choraPushEnv y1 env)
    have hLhsW := wf_andF_left hBody
    have hRestW := wf_andF_right hBody
    have hSecondW := wf_andF_left hRestW
    have hWitW := wf_andF_right hRestW
    have hA1 := (andF_eval_canon ZFSetModel trPred _ _ hBody hLhsW hRestW
      x env2 cEnv).1 hy2
    rw [andF_eval_canon ZFSetModel trPred _ _ hRestW hSecondW hWitW
      x env2 cEnv] at hA1
    have hVarU := hA1.1
    have hVarV := hA1.2.1
    have hWitE := hA1.2.2
    have hULift : ChoraEvalTerm ZFSetModel (var 3)
        (wellScoped_var (d := d + 2) (k := 3) (by omega)) x env2 =
          baseObj ZFSetModel (ZFSetModel.natEmbed uv) := by
      simpa only [env2, choraEvalTerm_var_zero,
        choraEvalTerm_var_succ_auto] using hU
    have hVLift : ChoraEvalTerm ZFSetModel (var 2)
        (wellScoped_var (d := d + 2) (k := 2) (by omega)) x env2 =
          baseObj ZFSetModel (ZFSetModel.natEmbed vv) := by
      simpa only [env2, choraEvalTerm_var_zero,
        choraEvalTerm_var_succ_auto] using hV
    have hALift : ChoraEvalTerm ZFSetModel (var 7)
        (wellScoped_var (d := d + 2) (k := 7) (by omega)) x env2 =
          baseObj ZFSetModel av := by
      simpa only [env2, choraEvalTerm_var_zero,
        choraEvalTerm_var_succ_auto] using hA
    have hELift : ChoraEvalTerm ZFSetModel (var 6)
        (wellScoped_var (d := d + 2) (k := 6) (by omega)) x env2 = Ev := by
      simpa only [env2, choraEvalTerm_var_zero,
        choraEvalTerm_var_succ_auto] using hE
    have hY1 : ChoraEvalTerm ZFSetModel (var 1)
        (wellScoped_var (d := d + 2) (k := 1) (by omega)) x env2 = y1 := by
      simp only [env2, choraEvalTerm_var_zero, choraEvalTerm_var_succ_auto]
    have hY2 : ChoraEvalTerm ZFSetModel (var 0)
        (wellScoped_var (d := d + 2) (k := 0) (by omega)) x env2 = y2 := by
      simp only [env2, choraEvalTerm_var_zero]
    have hVarUW0 := mkVarEvalF_wellScoped
      (wellScoped_var (d := d + 2) (k := 3) (by omega))
      (wellScoped_var (d := d + 2) (k := 7) (by omega))
      (wellScoped_var (d := d + 2) (k := 6) (by omega))
      (wellScoped_var (d := d + 2) (k := 1) (by omega))
    have hVarU0 := (choraEvalWith_cd_drop ZFSetModel trPred
      (mkVarEvalF (var 3) (var 7) (var 6) (var 1)) hVarUW0 hLhsW
      x env2 cEnv).1 hVarU
    rcases (mkVarEvalF_eval_exists ZFSetModel trPred (var 3) (var 7)
      (var 6) (var 1) (wellScoped_var (d := d + 2) (k := 3) (by omega))
      (wellScoped_var (d := d + 2) (k := 7) (by omega))
      (wellScoped_var (d := d + 2) (k := 6) (by omega))
      (wellScoped_var (d := d + 2) (k := 1) (by omega)) hVarUW0 x env2 Fin.elim0
      uv av Ev hULift hALift hELift).1 hVarU0 with
      ⟨uVal, huValE, huSem⟩
    have hy1base : y1 = baseObj ZFSetModel uVal := hY1.symm.trans huValE
    have hVarVW0 := mkVarEvalF_wellScoped
      (wellScoped_var (d := d + 2) (k := 2) (by omega))
      (wellScoped_var (d := d + 2) (k := 7) (by omega))
      (wellScoped_var (d := d + 2) (k := 6) (by omega))
      (wellScoped_var (d := d + 2) (k := 0) (by omega))
    have hVarV0 := (choraEvalWith_cd_drop ZFSetModel trPred
      (mkVarEvalF (var 2) (var 7) (var 6) (var 0)) hVarVW0 hSecondW
      x env2 cEnv).1 hVarV
    rcases (mkVarEvalF_eval_exists ZFSetModel trPred (var 2) (var 7)
      (var 6) (var 0) (wellScoped_var (d := d + 2) (k := 2) (by omega))
      (wellScoped_var (d := d + 2) (k := 7) (by omega))
      (wellScoped_var (d := d + 2) (k := 6) (by omega))
      (wellScoped_var (d := d + 2) (k := 0) (by omega)) hVarVW0 x env2 Fin.elim0
      vv av Ev hVLift hALift hELift).1 hVarV0 with
      ⟨vVal, hvValE, hvSem⟩
    have hy2base : y2 = baseObj ZFSetModel vVal := hY2.symm.trans hvValE
    have hWv : ChoraEvalTerm ZFSetModel (var 0)
        (wellScoped_var (d := d + 2) (k := 0) (by omega)) x env2 =
          baseObj ZFSetModel vVal := hY2.trans hy2base
    have hWu : ChoraEvalTerm ZFSetModel (var 1)
        (wellScoped_var (d := d + 2) (k := 1) (by omega)) x env2 =
          baseObj ZFSetModel uVal := hY1.trans hy1base
    have hWm : ChoraEvalTerm ZFSetModel (var 4)
        (wellScoped_var (d := d + 2) (k := 4) (by omega)) x env2 =
          baseObj ZFSetModel (ZFSetModel.natEmbed mm) := by
      simpa only [env2, choraEvalTerm_var_zero,
        choraEvalTerm_var_succ_auto] using hM
    rcases (mkTrSuccWitnessF_eval trPred (D := d + 2) (by omega) hWitW
      x env2 cEnv vVal uVal mm hWv hWu hWm).1 hWitE
      with ⟨ψ, hvalid, E0, hE1, hL, hEmpty, huEq, hSatSem⟩
    exact ⟨uVal, vVal, huSem, hvSem, ψ, hvalid, E0, hE1, hL, hEmpty,
      huEq, hSatSem⟩
  · rintro ⟨uVal, vVal, huSem, hvSem, ψ, hvalid, E0, hE1, hL, hEmpty,
      huEq, hSatSem⟩
    let y1 : HigherObj ZFSetModel.Carrier := baseObj ZFSetModel uVal
    let y2 : HigherObj ZFSetModel.Carrier := baseObj ZFSetModel vVal
    let env2 : Fin (d + 2) → HigherObj ZFSetModel.Carrier :=
      choraPushEnv y2 (choraPushEnv y1 env)
    have hLhsW := wf_andF_left hBody
    have hRestW := wf_andF_right hBody
    have hSecondW := wf_andF_left hRestW
    have hWitW := wf_andF_right hRestW
    have hULift : ChoraEvalTerm ZFSetModel (var 3)
        (wellScoped_var (d := d + 2) (k := 3) (by omega)) x env2 =
          baseObj ZFSetModel (ZFSetModel.natEmbed uv) := by
      simpa only [env2, choraEvalTerm_var_zero,
        choraEvalTerm_var_succ_auto] using hU
    have hVLift : ChoraEvalTerm ZFSetModel (var 2)
        (wellScoped_var (d := d + 2) (k := 2) (by omega)) x env2 =
          baseObj ZFSetModel (ZFSetModel.natEmbed vv) := by
      simpa only [env2, choraEvalTerm_var_zero,
        choraEvalTerm_var_succ_auto] using hV
    have hALift : ChoraEvalTerm ZFSetModel (var 7)
        (wellScoped_var (d := d + 2) (k := 7) (by omega)) x env2 =
          baseObj ZFSetModel av := by
      simpa only [env2, choraEvalTerm_var_zero,
        choraEvalTerm_var_succ_auto] using hA
    have hELift : ChoraEvalTerm ZFSetModel (var 6)
        (wellScoped_var (d := d + 2) (k := 6) (by omega)) x env2 = Ev := by
      simpa only [env2, choraEvalTerm_var_zero,
        choraEvalTerm_var_succ_auto] using hE
    have hWv : ChoraEvalTerm ZFSetModel (var 0)
        (wellScoped_var (d := d + 2) (k := 0) (by omega)) x env2 =
          baseObj ZFSetModel vVal := by
      simp only [env2, y2, choraEvalTerm_var_zero]
    have hWu : ChoraEvalTerm ZFSetModel (var 1)
        (wellScoped_var (d := d + 2) (k := 1) (by omega)) x env2 =
          baseObj ZFSetModel uVal := by
      simp only [env2, y1, choraEvalTerm_var_zero,
        choraEvalTerm_var_succ_auto]
    have hVarUW0 := mkVarEvalF_wellScoped
      (wellScoped_var (d := d + 2) (k := 3) (by omega))
      (wellScoped_var (d := d + 2) (k := 7) (by omega))
      (wellScoped_var (d := d + 2) (k := 6) (by omega))
      (wellScoped_var (d := d + 2) (k := 1) (by omega))
    have hVarU0 : ChoraEvalWith ZFSetModel trPred
        (mkVarEvalF (var 3) (var 7) (var 6) (var 1)) hVarUW0 x env2 Fin.elim0 :=
      (mkVarEvalF_eval_exists ZFSetModel trPred (var 3) (var 7)
        (var 6) (var 1) (wellScoped_var (d := d + 2) (k := 3) (by omega))
        (wellScoped_var (d := d + 2) (k := 7) (by omega))
        (wellScoped_var (d := d + 2) (k := 6) (by omega))
        (wellScoped_var (d := d + 2) (k := 1) (by omega)) hVarUW0 x env2 Fin.elim0
        uv av Ev hULift hALift hELift).2 ⟨uVal, hWu, huSem⟩
    have hVarU := (choraEvalWith_cd_drop ZFSetModel trPred
      (mkVarEvalF (var 3) (var 7) (var 6) (var 1)) hVarUW0 hLhsW
      x env2 cEnv).2 hVarU0
    have hVarVW0 := mkVarEvalF_wellScoped
      (wellScoped_var (d := d + 2) (k := 2) (by omega))
      (wellScoped_var (d := d + 2) (k := 7) (by omega))
      (wellScoped_var (d := d + 2) (k := 6) (by omega))
      (wellScoped_var (d := d + 2) (k := 0) (by omega))
    have hVarV0 : ChoraEvalWith ZFSetModel trPred
        (mkVarEvalF (var 2) (var 7) (var 6) (var 0)) hVarVW0 x env2 Fin.elim0 :=
      (mkVarEvalF_eval_exists ZFSetModel trPred (var 2) (var 7)
        (var 6) (var 0) (wellScoped_var (d := d + 2) (k := 2) (by omega))
        (wellScoped_var (d := d + 2) (k := 7) (by omega))
        (wellScoped_var (d := d + 2) (k := 6) (by omega))
        (wellScoped_var (d := d + 2) (k := 0) (by omega)) hVarVW0 x env2 Fin.elim0
        vv av Ev hVLift hALift hELift).2 ⟨vVal, hWv, hvSem⟩
    have hVarV := (choraEvalWith_cd_drop ZFSetModel trPred
      (mkVarEvalF (var 2) (var 7) (var 6) (var 0)) hVarVW0 hSecondW
      x env2 cEnv).2 hVarV0
    have hWm : ChoraEvalTerm ZFSetModel (var 4)
        (wellScoped_var (d := d + 2) (k := 4) (by omega)) x env2 =
          baseObj ZFSetModel (ZFSetModel.natEmbed mm) := by
      simpa only [env2, choraEvalTerm_var_zero,
        choraEvalTerm_var_succ_auto] using hM
    have hWitE : ChoraEvalWith ZFSetModel trPred mkTrSuccWitnessF
        hWitW x env2 cEnv :=
      (mkTrSuccWitnessF_eval trPred (D := d + 2) (by omega) hWitW
        x env2 cEnv vVal uVal mm hWv hWu hWm).2
        ⟨ψ, hvalid, E0, hE1, hL, hEmpty, huEq, hSatSem⟩
    have hRestE : ChoraEvalWith ZFSetModel trPred
        (andF (mkVarEvalF (var 2) (var 7) (var 6) (var 0)) mkTrSuccWitnessF)
        hRestW x env2 cEnv :=
      (andF_eval_canon ZFSetModel trPred _ _ hRestW hSecondW hWitW
        x env2 cEnv).2 ⟨hVarV, hWitE⟩
    have hBodyE : ChoraEvalWith ZFSetModel trPred
        (andF (mkVarEvalF (var 3) (var 7) (var 6) (var 1))
          (andF (mkVarEvalF (var 2) (var 7) (var 6) (var 0)) mkTrSuccWitnessF))
        hBody x env2 cEnv :=
      (andF_eval_canon ZFSetModel trPred _ _ hBody hLhsW hRestW
        x env2 cEnv).2 ⟨hVarU, hRestE⟩
    refine ⟨y1, ?_⟩
    exact (existsF_eval_canon ZFSetModel trPred _ hEx1 hBody x
      (choraPushEnv y1 env) cEnv).2 ⟨y2, hBodyE⟩
