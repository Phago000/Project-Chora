/-
Copyright (c) 2026 Project Chora. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Project Chora
-/
module
public import Chora.MKStepEval2
/-! Evaluation of the hierarchy upper bound and final step predicate. -/
set_option linter.style.longLine false
set_option linter.unusedSimpArgs false
set_option linter.style.multiGoal false
set_option linter.longDeclaration false
@[expose] public section
universe u
theorem mkHierUpperF_eval (trPred : HigherObj ZFSetModel.Carrier →
      HigherObj ZFSetModel.Carrier → Prop)
    {dep : ℕ} (lvl n y : ChoraTerm)
    (hl : WellScopedChoraTerm dep lvl = true)
    (hn : WellScopedChoraTerm dep n = true)
    (hy : WellScopedChoraTerm dep y = true)
    (h : WellScopedChora dep 1 (mkHierUpperF lvl n y) = true)
    (x : HigherObj ZFSetModel.Carrier)
    (env : Fin dep → HigherObj ZFSetModel.Carrier)
    (cEnv : Fin 1 → MetaClass ZFSetModel.Carrier)
    (lv nv yv : ℕ)
    (hlv : ChoraEvalTerm ZFSetModel lvl hl x env =
      baseObj ZFSetModel (ZFSetModel.natEmbed lv))
    (hnv : ChoraEvalTerm ZFSetModel n hn x env =
      baseObj ZFSetModel (ZFSetModel.natEmbed nv))
    (hyv : ChoraEvalTerm ZFSetModel y hy x env =
      baseObj ZFSetModel (ZFSetModel.natEmbed yv))
    (hS : SDMKClosed (cEnv ⟨0, by omega⟩)) :
    ChoraEvalWith ZFSetModel trPred (mkHierUpperF lvl n y) h x env cEnv ↔
      ∀ k : ℕ, k ∈ SDMKCandidates.{0} lv nv → k < yv := by
  unfold mkHierUpperF at h ⊢
  have hBody := wf_forallF_body h
  have hImp := wf_impF_left hBody
  have hRHS := wf_impF_right hBody
  have hStd := wf_andF_left hImp
  have hCand := wf_andF_right hImp
  rw [forallF_eval_canon ZFSetModel trPred _ h hBody x env cEnv]
  constructor
  · intro H k hk
    let kObj : HigherObj ZFSetModel.Carrier :=
      baseObj ZFSetModel (ZFSetModel.natEmbed k)
    let env1 : Fin (dep + 1) → HigherObj ZFSetModel.Carrier :=
      choraPushEnv kObj env
    have hv0 : WellScopedChoraTerm (dep + 1) (var 0) = true :=
      wellScoped_var (d := dep + 1) (k := 0) (by omega)
    have hvar0 : ChoraEvalTerm ZFSetModel (var 0) hv0 x env1 = kObj :=
      choraEvalTerm_var_zero ZFSetModel kObj x env _
    have hstdW := stdNatF_wellScoped hv0
    have hstd0 : ChoraEvalWith ZFSetModel trPred (stdNatF (var 0)) hstdW
        x env1 Fin.elim0 :=
      (stdNatF_eval ZFSetModel trPred (var 0) hstdW hv0 x env1 Fin.elim0).2
        ⟨k, hvar0⟩
    have hstd1 := (choraEvalWith_cd_drop ZFSetModel trPred (stdNatF (var 0))
      hstdW hStd x env1 cEnv).2 hstd0
    have hlvL : ChoraEvalTerm ZFSetModel (liftTerm 1 lvl)
        (wellScoped_liftTerm 1 hl) x env1 =
          baseObj ZFSetModel (ZFSetModel.natEmbed lv) := by
      rw [choraEvalTerm_liftTerm_succ ZFSetModel 0 lvl kObj x env _]
      rw [choraEvalTerm_liftTerm_zero_auto ZFSetModel lvl _ x env]
      exact hlv
    have hnvL : ChoraEvalTerm ZFSetModel (liftTerm 1 n)
        (wellScoped_liftTerm 1 hn) x env1 =
          baseObj ZFSetModel (ZFSetModel.natEmbed nv) := by
      rw [choraEvalTerm_liftTerm_succ ZFSetModel 0 n kObj x env _]
      rw [choraEvalTerm_liftTerm_zero_auto ZFSetModel n _ x env]
      exact hnv
    have hcand1 := (mkCandAtSF_mem trPred (liftTerm 1 lvl) (liftTerm 1 n)
      (var 0) (wellScoped_liftTerm 1 hl) (wellScoped_liftTerm 1 hn)
      hv0 hCand x env1 cEnv lv nv k hlvL hnvL hvar0 hS).2 hk
    have hand : ChoraEvalWith ZFSetModel trPred
        (andF (stdNatF (var 0))
          (mkCandAtSF (liftTerm 1 lvl) (liftTerm 1 n) (var 0)))
        hImp x env1 cEnv :=
      (andF_eval_canon ZFSetModel trPred _ _ hImp hStd hCand
        x env1 cEnv).2 ⟨hstd1, hcand1⟩
    have hEv := H kObj
    rw [impF_eval_canon ZFSetModel trPred _ _ hBody hImp hRHS
      x env1 cEnv] at hEv
    have hltEv := hEv hand
    have hylift : ChoraEvalTerm ZFSetModel (liftTerm 1 y)
        (wellScoped_liftTerm 1 hy) x env1 =
          baseObj ZFSetModel (ZFSetModel.natEmbed yv) := by
      rw [choraEvalTerm_liftTerm_succ ZFSetModel 0 y kObj x env _]
      rw [choraEvalTerm_liftTerm_zero_auto ZFSetModel y _ x env]
      exact hyv
    have hltW := natLtF_wellScoped hv0 (wellScoped_liftTerm 1 hy)
    have hlt0 := (choraEvalWith_cd_drop ZFSetModel trPred
      (natLtF (var 0) (liftTerm 1 y)) hltW hRHS x env1 cEnv).1 hltEv
    exact (natLtF_eval_nat ZFSetModel trPred (var 0) (liftTerm 1 y)
      hltW hv0 (wellScoped_liftTerm 1 hy) x env1 Fin.elim0 k yv
      hvar0 hylift).1 hlt0
  · intro H kObj
    let env1 : Fin (dep + 1) → HigherObj ZFSetModel.Carrier :=
      choraPushEnv kObj env
    have hv0 : WellScopedChoraTerm (dep + 1) (var 0) = true :=
      wellScoped_var (d := dep + 1) (k := 0) (by omega)
    have hvar0 : ChoraEvalTerm ZFSetModel (var 0) hv0 x env1 = kObj :=
      choraEvalTerm_var_zero ZFSetModel kObj x env _
    rw [impF_eval_canon ZFSetModel trPred _ _ hBody hImp hRHS x env1 cEnv]
    intro hand
    have hand' := (andF_eval_canon ZFSetModel trPred _ _ hImp hStd hCand
      x env1 cEnv).1 hand
    have hstdW := stdNatF_wellScoped hv0
    have hstd0 := (choraEvalWith_cd_drop ZFSetModel trPred (stdNatF (var 0))
      hstdW hStd x env1 cEnv).1 hand'.1
    rcases (stdNatF_eval ZFSetModel trPred (var 0) hstdW hv0
      x env1 Fin.elim0).1 hstd0 with ⟨k, hkE⟩
    have hkObj : kObj = baseObj ZFSetModel (ZFSetModel.natEmbed k) :=
      hvar0.symm.trans hkE
    have hlvL : ChoraEvalTerm ZFSetModel (liftTerm 1 lvl)
        (wellScoped_liftTerm 1 hl) x env1 =
          baseObj ZFSetModel (ZFSetModel.natEmbed lv) := by
      rw [choraEvalTerm_liftTerm_succ ZFSetModel 0 lvl kObj x env _]
      rw [choraEvalTerm_liftTerm_zero_auto ZFSetModel lvl _ x env]
      exact hlv
    have hnvL : ChoraEvalTerm ZFSetModel (liftTerm 1 n)
        (wellScoped_liftTerm 1 hn) x env1 =
          baseObj ZFSetModel (ZFSetModel.natEmbed nv) := by
      rw [choraEvalTerm_liftTerm_succ ZFSetModel 0 n kObj x env _]
      rw [choraEvalTerm_liftTerm_zero_auto ZFSetModel n _ x env]
      exact hnv
    have hkCand : k ∈ SDMKCandidates.{0} lv nv :=
      (mkCandAtSF_mem trPred (liftTerm 1 lvl) (liftTerm 1 n) (var 0)
        (wellScoped_liftTerm 1 hl) (wellScoped_liftTerm 1 hn) hv0 hCand
        x env1 cEnv lv nv k hlvL hnvL hkE hS).1 hand'.2
    have hlt : k < yv := H k hkCand
    have hylift : ChoraEvalTerm ZFSetModel (liftTerm 1 y)
        (wellScoped_liftTerm 1 hy) x env1 =
          baseObj ZFSetModel (ZFSetModel.natEmbed yv) := by
      rw [choraEvalTerm_liftTerm_succ ZFSetModel 0 y kObj x env _]
      rw [choraEvalTerm_liftTerm_zero_auto ZFSetModel y _ x env]
      exact hyv
    have hltW := natLtF_wellScoped hv0 (wellScoped_liftTerm 1 hy)
    have hk0 : ChoraEvalTerm ZFSetModel (var 0) hv0 x env1 =
        baseObj ZFSetModel (ZFSetModel.natEmbed k) := hkE
    have hlt0 := (natLtF_eval_nat ZFSetModel trPred (var 0) (liftTerm 1 y)
      hltW hv0 (wellScoped_liftTerm 1 hy) x env1 Fin.elim0 k yv
      hk0 hylift).2 hlt
    exact (choraEvalWith_cd_drop ZFSetModel trPred
      (natLtF (var 0) (liftTerm 1 y)) hltW hRHS x env1 cEnv).2 hlt0
theorem mkHierAtSF_eval (trPred : HigherObj ZFSetModel.Carrier →
      HigherObj ZFSetModel.Carrier → Prop)
    {dep : ℕ} (lvl n y : ChoraTerm)
    (hl : WellScopedChoraTerm dep lvl = true)
    (hn : WellScopedChoraTerm dep n = true)
    (hy : WellScopedChoraTerm dep y = true)
    (h : WellScopedChora dep 1 (mkHierAtSF lvl n y) = true)
    (x : HigherObj ZFSetModel.Carrier)
    (env : Fin dep → HigherObj ZFSetModel.Carrier)
    (cEnv : Fin 1 → MetaClass ZFSetModel.Carrier)
    (lv nv yv : ℕ)
    (hlv : ChoraEvalTerm ZFSetModel lvl hl x env =
      baseObj ZFSetModel (ZFSetModel.natEmbed lv))
    (hnv : ChoraEvalTerm ZFSetModel n hn x env =
      baseObj ZFSetModel (ZFSetModel.natEmbed nv))
    (hyv : ChoraEvalTerm ZFSetModel y hy x env =
      baseObj ZFSetModel (ZFSetModel.natEmbed yv))
    (hS : SDMKClosed (cEnv ⟨0, by omega⟩)) :
    ChoraEvalWith ZFSetModel trPred (mkHierAtSF lvl n y) h x env cEnv ↔
      yv = SDMKHier.{0} lv nv := by
  unfold mkHierAtSF at h ⊢
  have hStd := wf_andF_left h
  have hRest := wf_andF_right h
  have hPred := wf_andF_left hRest
  have hUpper := wf_andF_right hRest
  rw [andF_eval_canon ZFSetModel trPred _ _ h hStd hRest x env cEnv]
  constructor
  · rintro ⟨_hStdE, hRestE⟩
    have hparts := (andF_eval_canon ZFSetModel trPred _ _ hRest hPred hUpper
      x env cEnv).1 hRestE
    have hpred := (mkHierPredF_eval trPred lvl n y hl hn hy hPred
      x env cEnv lv nv yv hlv hnv hyv hS).1 hparts.1
    have hup := (mkHierUpperF_eval trPred lvl n y hl hn hy hUpper
      x env cEnv lv nv yv hlv hnv hyv hS).1 hparts.2
    apply le_antisymm
    · rcases hpred with ⟨p, hyp, hp0 | hpc⟩
      · have : yv = 1 := by rw [hyp, hp0]
        have hpos : 1 ≤ SDMKHier.{0} lv nv := by unfold SDMKHier; omega
        exact le_trans (le_of_eq this) hpos
      · have hself := (sdMkHier_le_iff (m := lv) (n := nv)
          (b := SDMKHier.{0} lv nv)).1 (le_refl _)
        have hle := hself.2 p hpc
        omega
    · apply (sdMkHier_le_iff (m := lv) (n := nv) (b := yv)).2
      constructor
      · rcases hpred with ⟨p, hyp, _hp⟩
        omega
      · intro k hk
        have hlt := hup k hk
        omega
  · intro hyEq
    refine ⟨?_, ?_⟩
    · have hstd0 := (stdNatF_eval ZFSetModel trPred y (stdNatF_wellScoped hy)
        hy x env Fin.elim0).2 ⟨yv, hyv⟩
      exact (choraEvalWith_cd_drop ZFSetModel trPred (stdNatF y)
        (stdNatF_wellScoped hy) hStd x env cEnv).2 hstd0
    · apply (andF_eval_canon ZFSetModel trPred _ _ hRest hPred hUpper
        x env cEnv).2
      refine ⟨?_, ?_⟩
      · apply (mkHierPredF_eval trPred lvl n y hl hn hy hPred
          x env cEnv lv nv yv hlv hnv hyv hS).2
        rw [hyEq]
        rcases pred_sdMkHier_eq_zero_or_mem lv nv with h1 | ⟨k, hk, hk1⟩
        · exact ⟨0, by rw [h1], Or.inl rfl⟩
        · exact ⟨k, hk1, Or.inr hk⟩
      · apply (mkHierUpperF_eval trPred lvl n y hl hn hy hUpper
          x env cEnv lv nv yv hlv hnv hyv hS).2
        intro k hk
        have hself := (sdMkHier_le_iff (m := lv) (n := nv)
          (b := SDMKHier.{0} lv nv)).1 (le_refl _)
        have hle := hself.2 k hk
        omega
theorem sdStepAtSF_eval (trPred : HigherObj ZFSetModel.Carrier →
      HigherObj ZFSetModel.Carrier → Prop)
    {dep : ℕ} (n y : ChoraTerm)
    (hn : WellScopedChoraTerm dep n = true)
    (hy : WellScopedChoraTerm dep y = true)
    (h : WellScopedChora dep 1 (sdStepAtSF n y) = true)
    (x : HigherObj ZFSetModel.Carrier)
    (env : Fin dep → HigherObj ZFSetModel.Carrier)
    (cEnv : Fin 1 → MetaClass ZFSetModel.Carrier)
    (nv yv : ℕ)
    (hnv : ChoraEvalTerm ZFSetModel n hn x env =
      baseObj ZFSetModel (ZFSetModel.natEmbed nv))
    (hyv : ChoraEvalTerm ZFSetModel y hy x env =
      baseObj ZFSetModel (ZFSetModel.natEmbed yv))
    (hS : SDMKClosed (cEnv ⟨0, by omega⟩)) :
    ChoraEvalWith ZFSetModel trPred (sdStepAtSF n y) h x env cEnv ↔
      yv = SDMKHier.{0} nv nv := by
  exact mkHierAtSF_eval trPred n n y hn hn hy h x env cEnv nv nv yv
    hnv hnv hyv hS
