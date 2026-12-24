/-
Copyright (c) 2026 Project Chora. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Project Chora
-/
module
public import Chora.SeventhDayClosed
/-! Closed-class evaluation of the seven-step iteration from the googol. -/
set_option linter.style.longLine false
set_option linter.unusedSimpArgs false
set_option linter.style.multiGoal false
set_option linter.longDeclaration false
@[expose] public section
universe u
theorem sdIter7FromGoogolSF_eval_closed
    (trPred : HigherObj ZFSetModel.Carrier → HigherObj ZFSetModel.Carrier → Prop)
    {d : ℕ} (y : ChoraTerm) (hy : WellScopedChoraTerm d y = true)
    (h : WellScopedChora d 1 (sdIter7FromGoogolSF y) = true)
    (x : HigherObj ZFSetModel.Carrier)
    (env : Fin d → HigherObj ZFSetModel.Carrier)
    (cEnv : Fin 1 → MetaClass ZFSetModel.Carrier)
    (hS : SDMKClosed (cEnv ⟨0, by omega⟩)) :
    ChoraEvalWith ZFSetModel trPred (sdIter7FromGoogolSF y) h x env cEnv ↔
      ∃ bv : ℕ, ChoraEvalTerm ZFSetModel y hy x env =
        baseObj ZFSetModel (ZFSetModel.natEmbed bv) ∧
        sdIter7Rel SDStepNatRel (10 ^ 100) bv := by
  unfold sdIter7FromGoogolSF at h ⊢
  have hBody := wf_existsF_body h
  have hL := wf_andF_left hBody
  have hR := wf_andF_right hBody
  rw [existsF_eval_canon ZFSetModel trPred _ h hBody x env cEnv]
  constructor
  · rintro ⟨z, hz⟩
    have hpair := (andF_eval_canon ZFSetModel trPred _ _ hBody hL hR
      x (choraPushEnv z env) cEnv).1 hz
    have hg := (googolAtF_eval ZFSetModel trPred (d := d + 1) (cd := 1) (var 0)
      (wellScoped_var (d := d + 1) (by omega)) hL
      x (choraPushEnv z env) cEnv).1 hpair.1
    have hzbase : z = baseObj ZFSetModel (ZFSetModel.natEmbed (10 ^ 100)) := by
      simpa [choraEvalTerm_var_zero] using hg
    have hzEval : ChoraEvalTerm ZFSetModel (var 0)
        (wellScoped_var (d := d + 1) (by omega)) x (choraPushEnv z env) =
          baseObj ZFSetModel (ZFSetModel.natEmbed (10 ^ 100)) := by
      simpa [choraEvalTerm_var_zero] using hzbase
    rcases (sdIter7AtSF_eval_closed trPred (d := d + 1) (var 0) (liftTerm 1 y)
      (wellScoped_var (d := d + 1) (by omega)) (wellScoped_liftTerm 1 hy)
      hR x (choraPushEnv z env) cEnv hS (10 ^ 100) hzEval).1 hpair.2 with
      ⟨bv, hbvE, hrel⟩
    have hbv : ChoraEvalTerm ZFSetModel y hy x env =
        baseObj ZFSetModel (ZFSetModel.natEmbed bv) := by
      rw [← choraEvalTerm_liftTerm_one_push ZFSetModel y hy z x env]
      exact hbvE
    exact ⟨bv, hbv, hrel⟩
  · rintro ⟨bv, hbv, hrel⟩
    let z : HigherObj ZFSetModel.Carrier :=
      baseObj ZFSetModel (ZFSetModel.natEmbed (10 ^ 100))
    have hz : ChoraEvalWith ZFSetModel trPred (googolAtF (var 0)) hL
        x (choraPushEnv z env) cEnv :=
      (googolAtF_eval ZFSetModel trPred (d := d + 1) (cd := 1) (var 0)
        (wellScoped_var (d := d + 1) (by omega)) hL
        x (choraPushEnv z env) cEnv).2 (by
          simp only [choraEvalTerm_var_zero, z])
    have hzEval : ChoraEvalTerm ZFSetModel (var 0)
        (wellScoped_var (d := d + 1) (by omega)) x (choraPushEnv z env) =
          baseObj ZFSetModel (ZFSetModel.natEmbed (10 ^ 100)) := by
      simp only [choraEvalTerm_var_zero, z]
    have hbvL : ChoraEvalTerm ZFSetModel (liftTerm 1 y)
        (wellScoped_liftTerm 1 hy) x (choraPushEnv z env) =
          baseObj ZFSetModel (ZFSetModel.natEmbed bv) := by
      rw [choraEvalTerm_liftTerm_one_push ZFSetModel y hy z x env]
      exact hbv
    have hit : ChoraEvalWith ZFSetModel trPred (sdIter7AtSF (var 0) (liftTerm 1 y))
        hR x (choraPushEnv z env) cEnv :=
      (sdIter7AtSF_eval_closed trPred (d := d + 1) (var 0) (liftTerm 1 y)
        (wellScoped_var (d := d + 1) (by omega)) (wellScoped_liftTerm 1 hy)
        hR x (choraPushEnv z env) cEnv hS (10 ^ 100) hzEval).2
        ⟨bv, hbvL, hrel⟩
    refine ⟨z, ?_⟩
    exact (andF_eval_canon ZFSetModel trPred _ _ hBody hL hR
      x (choraPushEnv z env) cEnv).2 ⟨hz, hit⟩
