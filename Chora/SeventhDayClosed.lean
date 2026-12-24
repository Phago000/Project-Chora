/-
Copyright (c) 2026 Project Chora. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Project Chora
-/
module
public import Chora.SeventhDayFormula
public import Chora.MKStepEval3
/-! Closed-class evaluation of the finite hierarchy iteration. -/
set_option linter.style.longLine false
set_option linter.unusedSimpArgs false
set_option linter.style.multiGoal false
set_option linter.longDeclaration false
@[expose] public section
universe u
noncomputable def SDStepNatRel (a b : ℕ) : Prop :=
  b = SDMKHier.{0} a a
theorem sdStepAtSF_eval_of_left
    (trPred : HigherObj ZFSetModel.Carrier → HigherObj ZFSetModel.Carrier → Prop)
    {dep : ℕ} (n y : ChoraTerm)
    (hn : WellScopedChoraTerm dep n = true)
    (hy : WellScopedChoraTerm dep y = true)
    (h : WellScopedChora dep 1 (sdStepAtSF n y) = true)
    (x : HigherObj ZFSetModel.Carrier)
    (env : Fin dep → HigherObj ZFSetModel.Carrier)
    (cEnv : Fin 1 → MetaClass ZFSetModel.Carrier)
    (nv : ℕ)
    (hnv : ChoraEvalTerm ZFSetModel n hn x env =
      baseObj ZFSetModel (ZFSetModel.natEmbed nv))
    (hS : SDMKClosed (cEnv ⟨0, by omega⟩)) :
    ChoraEvalWith ZFSetModel trPred (sdStepAtSF n y) h x env cEnv ↔
      ∃ yv : ℕ, ChoraEvalTerm ZFSetModel y hy x env =
        baseObj ZFSetModel (ZFSetModel.natEmbed yv) ∧
        SDStepNatRel nv yv := by
  constructor
  · intro hE
    have hE' := hE
    unfold sdStepAtSF mkHierAtSF at hE'
    have hU := h
    unfold sdStepAtSF mkHierAtSF at hU
    have hStd := wf_andF_left hU
    have hRest := wf_andF_right hU
    have hParts := (andF_eval_canon ZFSetModel trPred _ _ hU hStd hRest
      x env cEnv).1 hE'
    have hStd0W := stdNatF_wellScoped hy
    have hStd0 := (choraEvalWith_cd_drop ZFSetModel trPred (stdNatF y)
      hStd0W hStd x env cEnv).1 hParts.1
    rcases (stdNatF_eval ZFSetModel trPred y hStd0W hy x env Fin.elim0).1 hStd0 with
      ⟨yv, hyvE⟩
    exact ⟨yv, hyvE,
      (sdStepAtSF_eval trPred n y hn hy h x env cEnv nv yv hnv hyvE hS).1 hE⟩
  · rintro ⟨yv, hyvE, hrel⟩
    exact (sdStepAtSF_eval trPred n y hn hy h x env cEnv nv yv hnv hyvE hS).2 hrel
theorem sdIter2AtSF_eval_closed (trPred : HigherObj ZFSetModel.Carrier →
      HigherObj ZFSetModel.Carrier → Prop)
    {d : ℕ} (a b : ChoraTerm)
    (ha : WellScopedChoraTerm d a = true)
    (hb : WellScopedChoraTerm d b = true)
    (h : WellScopedChora d 1 (sdIter2AtSF a b) = true)
    (x : HigherObj ZFSetModel.Carrier) (env : Fin d → HigherObj ZFSetModel.Carrier)
    (cEnv : Fin 1 → MetaClass ZFSetModel.Carrier)
    (hS : SDMKClosed (cEnv ⟨0, by omega⟩))
    (av : ℕ) (hav : ChoraEvalTerm ZFSetModel a ha x env =
      baseObj ZFSetModel (ZFSetModel.natEmbed av)) :
    ChoraEvalWith ZFSetModel trPred (sdIter2AtSF a b) h x env cEnv ↔
      ∃ bv : ℕ, ChoraEvalTerm ZFSetModel b hb x env =
        baseObj ZFSetModel (ZFSetModel.natEmbed bv) ∧
        sdIter2Rel SDStepNatRel av bv := by
  unfold sdIter2AtSF at h ⊢
  rw [existsF_eval_canon ZFSetModel trPred _ h (wf_existsF_body h) x env cEnv]
  unfold sdIter2Rel
  constructor
  · rintro ⟨m, hm⟩
    have hpair := (andF_eval_canon ZFSetModel trPred _ _ _
      (wf_andF_left (wf_existsF_body h))
      (wf_andF_right (wf_existsF_body h)) x (choraPushEnv m env) cEnv).1 hm
    have hliftA : ChoraEvalTerm ZFSetModel (liftTerm 1 a)
        (wellScoped_liftTerm 1 ha) x (choraPushEnv m env) =
          baseObj ZFSetModel (ZFSetModel.natEmbed av) := by
      rw [choraEvalTerm_liftTerm_one_push ZFSetModel a ha m x env]
      exact hav
    rcases (sdStepAtSF_eval_of_left trPred (dep := d + 1) (liftTerm 1 a) (var 0)
      (wellScoped_liftTerm 1 ha) (wellScoped_var (d := d + 1) (by omega))
      (wf_andF_left (wf_existsF_body h))
      x (choraPushEnv m env) cEnv av hliftA hS).1 hpair.1 with
      ⟨mv, hmvE, hmvRel⟩
    have hvarM : ChoraEvalTerm ZFSetModel (var 0)
        (wellScoped_var (d := d + 1) (by omega)) x (choraPushEnv m env) =
          baseObj ZFSetModel (ZFSetModel.natEmbed mv) := hmvE
    rcases (sdStepAtSF_eval_of_left trPred (dep := d + 1) (var 0) (liftTerm 1 b)
      (wellScoped_var (d := d + 1) (by omega)) (wellScoped_liftTerm 1 hb)
      (wf_andF_right (wf_existsF_body h))
      x (choraPushEnv m env) cEnv mv hvarM hS).1 hpair.2 with
      ⟨bv, hbvE, hbvRel⟩
    have hbv : ChoraEvalTerm ZFSetModel b hb x env =
        baseObj ZFSetModel (ZFSetModel.natEmbed bv) := by
      rw [← choraEvalTerm_liftTerm_one_push ZFSetModel b hb m x env]
      exact hbvE
    exact ⟨bv, hbv, mv, hmvRel, hbvRel⟩
  · rintro ⟨bv, hbv, mv, hmv1, hmv2⟩
    let m : HigherObj ZFSetModel.Carrier :=
      baseObj ZFSetModel (ZFSetModel.natEmbed mv)
    have hliftA : ChoraEvalTerm ZFSetModel (liftTerm 1 a)
        (wellScoped_liftTerm 1 ha) x (choraPushEnv m env) =
          baseObj ZFSetModel (ZFSetModel.natEmbed av) := by
      rw [choraEvalTerm_liftTerm_one_push ZFSetModel a ha m x env]
      exact hav
    have hvarM : ChoraEvalTerm ZFSetModel (var 0)
        (wellScoped_var (d := d + 1) (by omega)) x (choraPushEnv m env) =
          baseObj ZFSetModel (ZFSetModel.natEmbed mv) := by
      simp [choraEvalTerm_var_zero, m]
    have hliftB : ChoraEvalTerm ZFSetModel (liftTerm 1 b)
        (wellScoped_liftTerm 1 hb) x (choraPushEnv m env) =
          baseObj ZFSetModel (ZFSetModel.natEmbed bv) := by
      rw [choraEvalTerm_liftTerm_one_push ZFSetModel b hb m x env]
      exact hbv
    have he1 : ChoraEvalWith ZFSetModel trPred (sdStepAtSF (liftTerm 1 a) (var 0)) _
        x (choraPushEnv m env) cEnv :=
      (sdStepAtSF_eval_of_left trPred (dep := d + 1) (liftTerm 1 a) (var 0)
        (wellScoped_liftTerm 1 ha) (wellScoped_var (d := d + 1) (by omega))
        (wf_andF_left (wf_existsF_body h))
        x (choraPushEnv m env) cEnv av hliftA hS).2
        ⟨mv, hvarM, hmv1⟩
    have he2 : ChoraEvalWith ZFSetModel trPred (sdStepAtSF (var 0) (liftTerm 1 b)) _
        x (choraPushEnv m env) cEnv :=
      (sdStepAtSF_eval_of_left trPred (dep := d + 1) (var 0) (liftTerm 1 b)
        (wellScoped_var (d := d + 1) (by omega)) (wellScoped_liftTerm 1 hb)
        (wf_andF_right (wf_existsF_body h))
        x (choraPushEnv m env) cEnv mv hvarM hS).2
        ⟨bv, hliftB, hmv2⟩
    refine ⟨m, ?_⟩
    exact (andF_eval_canon ZFSetModel trPred _ _ _
      (wf_andF_left (wf_existsF_body h)) (wf_andF_right (wf_existsF_body h))
      x (choraPushEnv m env) cEnv).2 ⟨he1, he2⟩
theorem sdIter3AtSF_eval_closed (trPred : HigherObj ZFSetModel.Carrier →
      HigherObj ZFSetModel.Carrier → Prop)
    {d : ℕ} (a b : ChoraTerm)
    (ha : WellScopedChoraTerm d a = true)
    (hb : WellScopedChoraTerm d b = true)
    (h : WellScopedChora d 1 (sdIter3AtSF a b) = true)
    (x : HigherObj ZFSetModel.Carrier) (env : Fin d → HigherObj ZFSetModel.Carrier)
    (cEnv : Fin 1 → MetaClass ZFSetModel.Carrier)
    (hS : SDMKClosed (cEnv ⟨0, by omega⟩))
    (av : ℕ) (hav : ChoraEvalTerm ZFSetModel a ha x env =
      baseObj ZFSetModel (ZFSetModel.natEmbed av)) :
    ChoraEvalWith ZFSetModel trPred (sdIter3AtSF a b) h x env cEnv ↔
      ∃ bv : ℕ, ChoraEvalTerm ZFSetModel b hb x env =
        baseObj ZFSetModel (ZFSetModel.natEmbed bv) ∧
        sdIter3Rel SDStepNatRel av bv := by
  unfold sdIter3AtSF at h ⊢
  have hBody := wf_existsF_body h
  have hL := wf_andF_left hBody
  have hR := wf_andF_right hBody
  rw [existsF_eval_canon ZFSetModel trPred _ h hBody x env cEnv]
  unfold sdIter3Rel
  constructor
  · rintro ⟨m, hm⟩
    have hpair := (andF_eval_canon ZFSetModel trPred _ _ hBody hL hR
      x (choraPushEnv m env) cEnv).1 hm
    have hliftA : ChoraEvalTerm ZFSetModel (liftTerm 1 a)
        (wellScoped_liftTerm 1 ha) x (choraPushEnv m env) =
          baseObj ZFSetModel (ZFSetModel.natEmbed av) := by
      rw [choraEvalTerm_liftTerm_one_push ZFSetModel a ha m x env]
      exact hav
    rcases (sdIter2AtSF_eval_closed trPred (d := d + 1) (liftTerm 1 a) (var 0)
      (wellScoped_liftTerm 1 ha) (wellScoped_var (d := d + 1) (by omega))
      hL x (choraPushEnv m env) cEnv hS av hliftA).1 hpair.1 with
      ⟨mv, hmvE, hmvRel⟩
    have hvarM : ChoraEvalTerm ZFSetModel (var 0)
        (wellScoped_var (d := d + 1) (by omega)) x (choraPushEnv m env) =
          baseObj ZFSetModel (ZFSetModel.natEmbed mv) := hmvE
    rcases (sdStepAtSF_eval_of_left trPred (dep := d + 1) (var 0) (liftTerm 1 b)
      (wellScoped_var (d := d + 1) (by omega)) (wellScoped_liftTerm 1 hb)
      hR x (choraPushEnv m env) cEnv mv hvarM hS).1 hpair.2 with
      ⟨bv, hbvE, hbvRel⟩
    have hbv : ChoraEvalTerm ZFSetModel b hb x env =
        baseObj ZFSetModel (ZFSetModel.natEmbed bv) := by
      rw [← choraEvalTerm_liftTerm_one_push ZFSetModel b hb m x env]
      exact hbvE
    exact ⟨bv, hbv, mv, hmvRel, hbvRel⟩
  · rintro ⟨bv, hbv, mv, hmvRel, hbvRel⟩
    let m : HigherObj ZFSetModel.Carrier :=
      baseObj ZFSetModel (ZFSetModel.natEmbed mv)
    have hliftA : ChoraEvalTerm ZFSetModel (liftTerm 1 a)
        (wellScoped_liftTerm 1 ha) x (choraPushEnv m env) =
          baseObj ZFSetModel (ZFSetModel.natEmbed av) := by
      rw [choraEvalTerm_liftTerm_one_push ZFSetModel a ha m x env]
      exact hav
    have hvarM : ChoraEvalTerm ZFSetModel (var 0)
        (wellScoped_var (d := d + 1) (by omega)) x (choraPushEnv m env) =
          baseObj ZFSetModel (ZFSetModel.natEmbed mv) := by
      simp [choraEvalTerm_var_zero, m]
    have hliftB : ChoraEvalTerm ZFSetModel (liftTerm 1 b)
        (wellScoped_liftTerm 1 hb) x (choraPushEnv m env) =
          baseObj ZFSetModel (ZFSetModel.natEmbed bv) := by
      rw [choraEvalTerm_liftTerm_one_push ZFSetModel b hb m x env]
      exact hbv
    have he1 : ChoraEvalWith ZFSetModel trPred (sdIter2AtSF (liftTerm 1 a) (var 0))
        hL x (choraPushEnv m env) cEnv :=
      (sdIter2AtSF_eval_closed trPred (d := d + 1) (liftTerm 1 a) (var 0)
        (wellScoped_liftTerm 1 ha) (wellScoped_var (d := d + 1) (by omega))
        hL x (choraPushEnv m env) cEnv hS av hliftA).2 ⟨mv, hvarM, hmvRel⟩
    have he2 : ChoraEvalWith ZFSetModel trPred (sdStepAtSF (var 0) (liftTerm 1 b))
        hR x (choraPushEnv m env) cEnv :=
      (sdStepAtSF_eval_of_left trPred (dep := d + 1) (var 0) (liftTerm 1 b)
        (wellScoped_var (d := d + 1) (by omega)) (wellScoped_liftTerm 1 hb)
        hR x (choraPushEnv m env) cEnv mv hvarM hS).2 ⟨bv, hliftB, hbvRel⟩
    refine ⟨m, ?_⟩
    exact (andF_eval_canon ZFSetModel trPred _ _ hBody hL hR
      x (choraPushEnv m env) cEnv).2 ⟨he1, he2⟩
theorem sdIter4AtSF_eval_closed (trPred : HigherObj ZFSetModel.Carrier →
      HigherObj ZFSetModel.Carrier → Prop)
    {d : ℕ} (a b : ChoraTerm)
    (ha : WellScopedChoraTerm d a = true)
    (hb : WellScopedChoraTerm d b = true)
    (h : WellScopedChora d 1 (sdIter4AtSF a b) = true)
    (x : HigherObj ZFSetModel.Carrier) (env : Fin d → HigherObj ZFSetModel.Carrier)
    (cEnv : Fin 1 → MetaClass ZFSetModel.Carrier)
    (hS : SDMKClosed (cEnv ⟨0, by omega⟩))
    (av : ℕ) (hav : ChoraEvalTerm ZFSetModel a ha x env =
      baseObj ZFSetModel (ZFSetModel.natEmbed av)) :
    ChoraEvalWith ZFSetModel trPred (sdIter4AtSF a b) h x env cEnv ↔
      ∃ bv : ℕ, ChoraEvalTerm ZFSetModel b hb x env =
        baseObj ZFSetModel (ZFSetModel.natEmbed bv) ∧
        sdIter4Rel SDStepNatRel av bv := by
  unfold sdIter4AtSF at h ⊢
  have hBody := wf_existsF_body h
  have hL := wf_andF_left hBody
  have hR := wf_andF_right hBody
  rw [existsF_eval_canon ZFSetModel trPred _ h hBody x env cEnv]
  unfold sdIter4Rel
  constructor
  · rintro ⟨m, hm⟩
    have hpair := (andF_eval_canon ZFSetModel trPred _ _ hBody hL hR
      x (choraPushEnv m env) cEnv).1 hm
    have hliftA : ChoraEvalTerm ZFSetModel (liftTerm 1 a)
        (wellScoped_liftTerm 1 ha) x (choraPushEnv m env) =
          baseObj ZFSetModel (ZFSetModel.natEmbed av) := by
      rw [choraEvalTerm_liftTerm_one_push ZFSetModel a ha m x env]
      exact hav
    rcases (sdIter2AtSF_eval_closed trPred (d := d + 1) (liftTerm 1 a) (var 0)
      (wellScoped_liftTerm 1 ha) (wellScoped_var (d := d + 1) (by omega))
      hL x (choraPushEnv m env) cEnv hS av hliftA).1 hpair.1 with
      ⟨mv, hmvE, hmvRel⟩
    have hvarM : ChoraEvalTerm ZFSetModel (var 0)
        (wellScoped_var (d := d + 1) (by omega)) x (choraPushEnv m env) =
          baseObj ZFSetModel (ZFSetModel.natEmbed mv) := hmvE
    rcases (sdIter2AtSF_eval_closed trPred (d := d + 1) (var 0) (liftTerm 1 b)
      (wellScoped_var (d := d + 1) (by omega)) (wellScoped_liftTerm 1 hb)
      hR x (choraPushEnv m env) cEnv hS mv hvarM).1 hpair.2 with
      ⟨bv, hbvE, hbvRel⟩
    have hbv : ChoraEvalTerm ZFSetModel b hb x env =
        baseObj ZFSetModel (ZFSetModel.natEmbed bv) := by
      rw [← choraEvalTerm_liftTerm_one_push ZFSetModel b hb m x env]
      exact hbvE
    exact ⟨bv, hbv, mv, hmvRel, hbvRel⟩
  · rintro ⟨bv, hbv, mv, hmvRel, hbvRel⟩
    let m : HigherObj ZFSetModel.Carrier :=
      baseObj ZFSetModel (ZFSetModel.natEmbed mv)
    have hliftA : ChoraEvalTerm ZFSetModel (liftTerm 1 a)
        (wellScoped_liftTerm 1 ha) x (choraPushEnv m env) =
          baseObj ZFSetModel (ZFSetModel.natEmbed av) := by
      rw [choraEvalTerm_liftTerm_one_push ZFSetModel a ha m x env]
      exact hav
    have hvarM : ChoraEvalTerm ZFSetModel (var 0)
        (wellScoped_var (d := d + 1) (by omega)) x (choraPushEnv m env) =
          baseObj ZFSetModel (ZFSetModel.natEmbed mv) := by
      simp [choraEvalTerm_var_zero, m]
    have hliftB : ChoraEvalTerm ZFSetModel (liftTerm 1 b)
        (wellScoped_liftTerm 1 hb) x (choraPushEnv m env) =
          baseObj ZFSetModel (ZFSetModel.natEmbed bv) := by
      rw [choraEvalTerm_liftTerm_one_push ZFSetModel b hb m x env]
      exact hbv
    have he1 : ChoraEvalWith ZFSetModel trPred (sdIter2AtSF (liftTerm 1 a) (var 0))
        hL x (choraPushEnv m env) cEnv :=
      (sdIter2AtSF_eval_closed trPred (d := d + 1) (liftTerm 1 a) (var 0)
        (wellScoped_liftTerm 1 ha) (wellScoped_var (d := d + 1) (by omega))
        hL x (choraPushEnv m env) cEnv hS av hliftA).2 ⟨mv, hvarM, hmvRel⟩
    have he2 : ChoraEvalWith ZFSetModel trPred (sdIter2AtSF (var 0) (liftTerm 1 b))
        hR x (choraPushEnv m env) cEnv :=
      (sdIter2AtSF_eval_closed trPred (d := d + 1) (var 0) (liftTerm 1 b)
        (wellScoped_var (d := d + 1) (by omega)) (wellScoped_liftTerm 1 hb)
        hR x (choraPushEnv m env) cEnv hS mv hvarM).2 ⟨bv, hliftB, hbvRel⟩
    refine ⟨m, ?_⟩
    exact (andF_eval_canon ZFSetModel trPred _ _ hBody hL hR
      x (choraPushEnv m env) cEnv).2 ⟨he1, he2⟩
theorem sdIter7AtSF_eval_closed (trPred : HigherObj ZFSetModel.Carrier →
      HigherObj ZFSetModel.Carrier → Prop)
    {d : ℕ} (a b : ChoraTerm)
    (ha : WellScopedChoraTerm d a = true)
    (hb : WellScopedChoraTerm d b = true)
    (h : WellScopedChora d 1 (sdIter7AtSF a b) = true)
    (x : HigherObj ZFSetModel.Carrier) (env : Fin d → HigherObj ZFSetModel.Carrier)
    (cEnv : Fin 1 → MetaClass ZFSetModel.Carrier)
    (hS : SDMKClosed (cEnv ⟨0, by omega⟩))
    (av : ℕ) (hav : ChoraEvalTerm ZFSetModel a ha x env =
      baseObj ZFSetModel (ZFSetModel.natEmbed av)) :
    ChoraEvalWith ZFSetModel trPred (sdIter7AtSF a b) h x env cEnv ↔
      ∃ bv : ℕ, ChoraEvalTerm ZFSetModel b hb x env =
        baseObj ZFSetModel (ZFSetModel.natEmbed bv) ∧
        sdIter7Rel SDStepNatRel av bv := by
  unfold sdIter7AtSF at h ⊢
  have hBody := wf_existsF_body h
  have hL := wf_andF_left hBody
  have hR := wf_andF_right hBody
  rw [existsF_eval_canon ZFSetModel trPred _ h hBody x env cEnv]
  unfold sdIter7Rel
  constructor
  · rintro ⟨m, hm⟩
    have hpair := (andF_eval_canon ZFSetModel trPred _ _ hBody hL hR
      x (choraPushEnv m env) cEnv).1 hm
    have hliftA : ChoraEvalTerm ZFSetModel (liftTerm 1 a)
        (wellScoped_liftTerm 1 ha) x (choraPushEnv m env) =
          baseObj ZFSetModel (ZFSetModel.natEmbed av) := by
      rw [choraEvalTerm_liftTerm_one_push ZFSetModel a ha m x env]
      exact hav
    rcases (sdIter4AtSF_eval_closed trPred (d := d + 1) (liftTerm 1 a) (var 0)
      (wellScoped_liftTerm 1 ha) (wellScoped_var (d := d + 1) (by omega))
      hL x (choraPushEnv m env) cEnv hS av hliftA).1 hpair.1 with
      ⟨mv, hmvE, hmvRel⟩
    have hvarM : ChoraEvalTerm ZFSetModel (var 0)
        (wellScoped_var (d := d + 1) (by omega)) x (choraPushEnv m env) =
          baseObj ZFSetModel (ZFSetModel.natEmbed mv) := hmvE
    rcases (sdIter3AtSF_eval_closed trPred (d := d + 1) (var 0) (liftTerm 1 b)
      (wellScoped_var (d := d + 1) (by omega)) (wellScoped_liftTerm 1 hb)
      hR x (choraPushEnv m env) cEnv hS mv hvarM).1 hpair.2 with
      ⟨bv, hbvE, hbvRel⟩
    have hbv : ChoraEvalTerm ZFSetModel b hb x env =
        baseObj ZFSetModel (ZFSetModel.natEmbed bv) := by
      rw [← choraEvalTerm_liftTerm_one_push ZFSetModel b hb m x env]
      exact hbvE
    exact ⟨bv, hbv, mv, hmvRel, hbvRel⟩
  · rintro ⟨bv, hbv, mv, hmvRel, hbvRel⟩
    let m : HigherObj ZFSetModel.Carrier :=
      baseObj ZFSetModel (ZFSetModel.natEmbed mv)
    have hliftA : ChoraEvalTerm ZFSetModel (liftTerm 1 a)
        (wellScoped_liftTerm 1 ha) x (choraPushEnv m env) =
          baseObj ZFSetModel (ZFSetModel.natEmbed av) := by
      rw [choraEvalTerm_liftTerm_one_push ZFSetModel a ha m x env]
      exact hav
    have hvarM : ChoraEvalTerm ZFSetModel (var 0)
        (wellScoped_var (d := d + 1) (by omega)) x (choraPushEnv m env) =
          baseObj ZFSetModel (ZFSetModel.natEmbed mv) := by
      simp [choraEvalTerm_var_zero, m]
    have hliftB : ChoraEvalTerm ZFSetModel (liftTerm 1 b)
        (wellScoped_liftTerm 1 hb) x (choraPushEnv m env) =
          baseObj ZFSetModel (ZFSetModel.natEmbed bv) := by
      rw [choraEvalTerm_liftTerm_one_push ZFSetModel b hb m x env]
      exact hbv
    have he1 : ChoraEvalWith ZFSetModel trPred (sdIter4AtSF (liftTerm 1 a) (var 0))
        hL x (choraPushEnv m env) cEnv :=
      (sdIter4AtSF_eval_closed trPred (d := d + 1) (liftTerm 1 a) (var 0)
        (wellScoped_liftTerm 1 ha) (wellScoped_var (d := d + 1) (by omega))
        hL x (choraPushEnv m env) cEnv hS av hliftA).2 ⟨mv, hvarM, hmvRel⟩
    have he2 : ChoraEvalWith ZFSetModel trPred (sdIter3AtSF (var 0) (liftTerm 1 b))
        hR x (choraPushEnv m env) cEnv :=
      (sdIter3AtSF_eval_closed trPred (d := d + 1) (var 0) (liftTerm 1 b)
        (wellScoped_var (d := d + 1) (by omega)) (wellScoped_liftTerm 1 hb)
        hR x (choraPushEnv m env) cEnv hS mv hvarM).2 ⟨bv, hliftB, hbvRel⟩
    refine ⟨m, ?_⟩
    exact (andF_eval_canon ZFSetModel trPred _ _ hBody hL hR
      x (choraPushEnv m env) cEnv).2 ⟨he1, he2⟩
