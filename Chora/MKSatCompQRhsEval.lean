/-
Copyright (c) 2026 Project Chora. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Project Chora
-/
module
public import Chora.MKSatCompQDefs
/-! Exact evaluation of the `.q` clause right-hand side. -/
set_option linter.style.longLine false
set_option linter.unusedSimpArgs false
set_option linter.style.multiGoal false
set_option linter.longDeclaration false
@[expose] public section
universe u
theorem mkClauseQRhsF_eval
    (trPred : HigherObj ZFSetModel.Carrier → HigherObj ZFSetModel.Carrier → Prop)
    {d : ℕ} (lvl φc a E : ChoraTerm)
    (hl : WellScopedChoraTerm d lvl = true)
    (hc : WellScopedChoraTerm d φc = true)
    (ha : WellScopedChoraTerm d a = true)
    (hE : WellScopedChoraTerm d E = true)
    (h : WellScopedChora d 1 (mkClauseQRhsF lvl φc a E) = true)
    (x : HigherObj ZFSetModel.Carrier) (env : Fin d → HigherObj ZFSetModel.Carrier)
    (cEnv : Fin 1 → MetaClass ZFSetModel.Carrier)
    (lv fv : ℕ) (av : ZFSet.{0}) (Ev : HigherObj ZFSetModel.Carrier)
    (hL : ChoraEvalTerm ZFSetModel lvl hl x env = baseObj ZFSetModel (ZFSetModel.natEmbed lv))
    (hF : ChoraEvalTerm ZFSetModel φc hc x env = baseObj ZFSetModel (ZFSetModel.natEmbed fv))
    (hA : ChoraEvalTerm ZFSetModel a ha x env = baseObj ZFSetModel av)
    (hEv : ChoraEvalTerm ZFSetModel E hE x env = Ev) :
    ChoraEvalWith ZFSetModel trPred (mkClauseQRhsF lvl φc a E) h x env cEnv ↔
      ∃ (y : ZFSet.{0}) (E' : HigherObj ZFSetModel.Carrier),
        E'.1 = 1 ∧ IsLayer12Like ZFSetModel E' ∧
        JointPushObjSem ZFSetModel Ev y E' ∧
        MKFormSatSem ZFSetModel (cEnv ⟨0, by omega⟩) lv fv av E' := by
  unfold mkClauseQRhsF at h ⊢
  have hEx1 := wf_existsF_body h
  have hEx2 := wf_existsF_body hEx1
  rw [existsF_eval_canon ZFSetModel trPred _ h hEx1 x env cEnv]
  constructor
  · rintro ⟨eObj, he⟩
    rw [existsF_eval_canon ZFSetModel trPred _ hEx1 hEx2 x
      (choraPushEnv eObj env) cEnv] at he
    rcases he with ⟨yObj, hy⟩
    let env2 : Fin (d + 2) → HigherObj ZFSetModel.Carrier :=
      choraPushEnv yObj (choraPushEnv eObj env)
    have hy' : ChoraEvalWith ZFSetModel trPred
        (andF (baseF (var 0))
          (andF (isBlock1F (var 1))
            (andF (isLayer12LikeF (var 1))
              (andF (jointPushObjF (liftTerm 2 E) (var 0) (var 1))
                (mkFormSatF (liftTerm 2 lvl) (liftTerm 2 φc) (liftTerm 2 a) (var 1))))))
        hEx2 x env2 cEnv := hy
    simp only [andF_eval ZFSetModel trPred] at hy'
    rcases hy' with ⟨hBase, hBlock, hLayer, hJoint, hSat⟩
    have hV0 : ChoraEvalTerm ZFSetModel (var 0)
        (wellScoped_var (d := d + 2) (k := 0) (by omega)) x env2 = yObj := by
      simp only [env2, choraEvalTerm_var_zero]
    have hV1 : ChoraEvalTerm ZFSetModel (var 1)
        (wellScoped_var (d := d + 2) (k := 1) (by omega)) x env2 = eObj := by
      simp only [env2, choraEvalTerm_var_zero, choraEvalTerm_var_succ_auto]
    have hb0 := sdMkEval_cd_drop (baseF (var 0))
      (baseF_wellScoped (wellScoped_var (d := d + 2) (k := 0) (by omega))) hBase
    have hy0 : yObj.1 = 0 := by
      have hb := (baseF_eval ZFSetModel trPred (var 0)
        (baseF_wellScoped (wellScoped_var (d := d + 2) (k := 0) (by omega)))
        (wellScoped_var (d := d + 2) (k := 0) (by omega)) x env2 Fin.elim0).1 hb0
      simpa only [hV0] using hb
    rcases exists_baseObj_eq_of_block0 hy0 with ⟨yv, rfl⟩
    have hb1 := sdMkEval_cd_drop (isBlock1F (var 1))
      (isBlock1F_wellScoped (wellScoped_var (d := d + 2) (k := 1) (by omega))) hBlock
    have hE1 : eObj.1 = 1 := by
      have hb := (isBlock1F_eval ZFSetModel trPred (var 1)
        (wellScoped_var (d := d + 2) (k := 1) (by omega))
        (isBlock1F_wellScoped (wellScoped_var (d := d + 2) (k := 1) (by omega)))
        x env2 Fin.elim0).1 hb1
      simpa only [hV1] using hb
    have hl0 := sdMkEval_cd_drop (isLayer12LikeF (var 1))
      (isLayer12LikeF_wellScoped (wellScoped_var (d := d + 2) (k := 1) (by omega))) hLayer
    have hLay : IsLayer12Like ZFSetModel eObj := by
      have hb := (isLayer12LikeF_eval ZFSetModel trPred (var 1)
        (wellScoped_var (d := d + 2) (k := 1) (by omega))
        (isLayer12LikeF_wellScoped (wellScoped_var (d := d + 2) (k := 1) (by omega)))
        x env2 Fin.elim0).1 hl0
      simpa only [hV1] using hb
    have hJw := jointPushObjF_wellScoped (wellScoped_liftTerm 2 hE)
      (wellScoped_var (d := d + 2) (k := 0) (by omega))
      (wellScoped_var (d := d + 2) (k := 1) (by omega))
    have hj0 := sdMkEval_cd_drop (jointPushObjF (liftTerm 2 E) (var 0) (var 1)) hJw hJoint
    rcases (jointPushObjF_eval ZFSetModel trPred (liftTerm 2 E) (var 0) (var 1)
      (wellScoped_liftTerm 2 hE) (wellScoped_var (d := d + 2) (k := 0) (by omega))
      (wellScoped_var (d := d + 2) (k := 1) (by omega)) hJw x env2 Fin.elim0).1 hj0 with
      ⟨yv', hyv', hPush⟩
    have hLiftE : ChoraEvalTerm ZFSetModel (liftTerm 2 E)
        (wellScoped_liftTerm 2 hE) x env2 = Ev := by
      rw [choraEvalTerm_liftTerm_two ZFSetModel E hE eObj (baseObj ZFSetModel yv) x env
        (wellScoped_liftTerm 2 hE)]
      exact hEv
    rw [hLiftE, hV1] at hPush
    have hyv_eq : yv' = yv := baseObj_injective ZFSetModel (hyv'.symm.trans hV0)
    rw [hyv_eq] at hPush
    have hLlift : ChoraEvalTerm ZFSetModel (liftTerm 2 lvl)
        (wellScoped_liftTerm 2 hl) x env2 = baseObj ZFSetModel (ZFSetModel.natEmbed lv) := by
      rw [choraEvalTerm_liftTerm_two ZFSetModel lvl hl eObj (baseObj ZFSetModel yv) x env
        (wellScoped_liftTerm 2 hl)]
      exact hL
    have hFlift : ChoraEvalTerm ZFSetModel (liftTerm 2 φc)
        (wellScoped_liftTerm 2 hc) x env2 = baseObj ZFSetModel (ZFSetModel.natEmbed fv) := by
      rw [choraEvalTerm_liftTerm_two ZFSetModel φc hc eObj (baseObj ZFSetModel yv) x env
        (wellScoped_liftTerm 2 hc)]
      exact hF
    have hAlift : ChoraEvalTerm ZFSetModel (liftTerm 2 a)
        (wellScoped_liftTerm 2 ha) x env2 = baseObj ZFSetModel av := by
      rw [choraEvalTerm_liftTerm_two ZFSetModel a ha eObj (baseObj ZFSetModel yv) x env
        (wellScoped_liftTerm 2 ha)]
      exact hA
    have hSatW := mkFormSatF_wellScoped (wellScoped_liftTerm 2 hl)
      (wellScoped_liftTerm 2 hc) (wellScoped_liftTerm 2 ha)
      (wellScoped_var (d := d + 2) (k := 1) (by omega))
    have hSatEq := mkFormSatF_eval ZFSetModel trPred (liftTerm 2 lvl) (liftTerm 2 φc)
      (liftTerm 2 a) (var 1) (wellScoped_liftTerm 2 hl) (wellScoped_liftTerm 2 hc)
      (wellScoped_liftTerm 2 ha) (wellScoped_var (d := d + 2) (k := 1) (by omega))
      hSatW x env2 cEnv lv fv av hLlift hFlift hAlift
    rw [hV1] at hSatEq
    exact ⟨yv, eObj, hE1, hLay, hPush, hSatEq.1 hSat⟩
  · rintro ⟨yv, eObj, hE1, hLay, hPush, hSat⟩
    refine ⟨eObj, ?_⟩
    rw [existsF_eval_canon ZFSetModel trPred _ hEx1 hEx2 x
      (choraPushEnv eObj env) cEnv]
    refine ⟨baseObj ZFSetModel yv, ?_⟩
    let env2 : Fin (d + 2) → HigherObj ZFSetModel.Carrier :=
      choraPushEnv (baseObj ZFSetModel yv) (choraPushEnv eObj env)
    simp only [andF_eval ZFSetModel trPred]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · have hV0 : ChoraEvalTerm ZFSetModel (var 0)
          (wellScoped_var (d := d + 2) (k := 0) (by omega)) x env2 = baseObj ZFSetModel yv := by
        simp only [env2, choraEvalTerm_var_zero]
      exact sdMkEval_cd_lift (baseF (var 0))
        (baseF_wellScoped (wellScoped_var (d := d + 2) (k := 0) (by omega)))
        ((baseF_eval ZFSetModel trPred (var 0)
          (baseF_wellScoped (wellScoped_var (d := d + 2) (k := 0) (by omega)))
          (wellScoped_var (d := d + 2) (k := 0) (by omega)) x env2 Fin.elim0).2
          (by rw [hV0]; rfl))
    · have hV1 : ChoraEvalTerm ZFSetModel (var 1)
          (wellScoped_var (d := d + 2) (k := 1) (by omega)) x env2 = eObj := by
        simp only [env2, choraEvalTerm_var_zero, choraEvalTerm_var_succ_auto]
      exact sdMkEval_cd_lift (isBlock1F (var 1))
        (isBlock1F_wellScoped (wellScoped_var (d := d + 2) (k := 1) (by omega)))
        ((isBlock1F_eval ZFSetModel trPred (var 1)
          (wellScoped_var (d := d + 2) (k := 1) (by omega))
          (isBlock1F_wellScoped (wellScoped_var (d := d + 2) (k := 1) (by omega)))
          x env2 Fin.elim0).2 (by rw [hV1]; exact hE1))
    · have hV1 : ChoraEvalTerm ZFSetModel (var 1)
          (wellScoped_var (d := d + 2) (k := 1) (by omega)) x env2 = eObj := by
        simp only [env2, choraEvalTerm_var_zero, choraEvalTerm_var_succ_auto]
      exact sdMkEval_cd_lift (isLayer12LikeF (var 1))
        (isLayer12LikeF_wellScoped (wellScoped_var (d := d + 2) (k := 1) (by omega)))
        ((isLayer12LikeF_eval ZFSetModel trPred (var 1)
          (wellScoped_var (d := d + 2) (k := 1) (by omega))
          (isLayer12LikeF_wellScoped (wellScoped_var (d := d + 2) (k := 1) (by omega)))
          x env2 Fin.elim0).2 (by rw [hV1]; exact hLay))
    · have hV0 : ChoraEvalTerm ZFSetModel (var 0)
          (wellScoped_var (d := d + 2) (k := 0) (by omega)) x env2 = baseObj ZFSetModel yv := by
        simp only [env2, choraEvalTerm_var_zero]
      have hV1 : ChoraEvalTerm ZFSetModel (var 1)
          (wellScoped_var (d := d + 2) (k := 1) (by omega)) x env2 = eObj := by
        simp only [env2, choraEvalTerm_var_zero, choraEvalTerm_var_succ_auto]
      have hJw := jointPushObjF_wellScoped (wellScoped_liftTerm 2 hE)
        (wellScoped_var (d := d + 2) (k := 0) (by omega))
        (wellScoped_var (d := d + 2) (k := 1) (by omega))
      have hLiftE : ChoraEvalTerm ZFSetModel (liftTerm 2 E)
          (wellScoped_liftTerm 2 hE) x env2 = Ev := by
        rw [choraEvalTerm_liftTerm_two ZFSetModel E hE eObj (baseObj ZFSetModel yv) x env
          (wellScoped_liftTerm 2 hE)]
        exact hEv
      exact sdMkEval_cd_lift (jointPushObjF (liftTerm 2 E) (var 0) (var 1)) hJw
        ((jointPushObjF_eval ZFSetModel trPred (liftTerm 2 E) (var 0) (var 1)
          (wellScoped_liftTerm 2 hE) (wellScoped_var (d := d + 2) (k := 0) (by omega))
          (wellScoped_var (d := d + 2) (k := 1) (by omega)) hJw x env2 Fin.elim0).2
          ⟨yv, by rw [hV0], by simpa only [hLiftE, hV1] using hPush⟩)
    · have hV1 : ChoraEvalTerm ZFSetModel (var 1)
          (wellScoped_var (d := d + 2) (k := 1) (by omega)) x env2 = eObj := by
        simp only [env2, choraEvalTerm_var_zero, choraEvalTerm_var_succ_auto]
      have hLlift : ChoraEvalTerm ZFSetModel (liftTerm 2 lvl)
          (wellScoped_liftTerm 2 hl) x env2 = baseObj ZFSetModel (ZFSetModel.natEmbed lv) := by
        rw [choraEvalTerm_liftTerm_two ZFSetModel lvl hl eObj (baseObj ZFSetModel yv) x env
          (wellScoped_liftTerm 2 hl)]
        exact hL
      have hFlift : ChoraEvalTerm ZFSetModel (liftTerm 2 φc)
          (wellScoped_liftTerm 2 hc) x env2 = baseObj ZFSetModel (ZFSetModel.natEmbed fv) := by
        rw [choraEvalTerm_liftTerm_two ZFSetModel φc hc eObj (baseObj ZFSetModel yv) x env
          (wellScoped_liftTerm 2 hc)]
        exact hF
      have hAlift : ChoraEvalTerm ZFSetModel (liftTerm 2 a)
          (wellScoped_liftTerm 2 ha) x env2 = baseObj ZFSetModel av := by
        rw [choraEvalTerm_liftTerm_two ZFSetModel a ha eObj (baseObj ZFSetModel yv) x env
          (wellScoped_liftTerm 2 ha)]
        exact hA
      exact (mkFormSatF_eval ZFSetModel trPred (liftTerm 2 lvl) (liftTerm 2 φc)
        (liftTerm 2 a) (var 1) (wellScoped_liftTerm 2 hl) (wellScoped_liftTerm 2 hc)
        (wellScoped_liftTerm 2 ha) (wellScoped_var (d := d + 2) (k := 1) (by omega))
        (mkFormSatF_wellScoped (wellScoped_liftTerm 2 hl) (wellScoped_liftTerm 2 hc)
          (wellScoped_liftTerm 2 ha) (wellScoped_var (d := d + 2) (k := 1) (by omega)))
        x env2 cEnv lv fv av hLlift hFlift hAlift).2 (by simpa only [hV1] using hSat)
