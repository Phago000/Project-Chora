/-
Copyright (c) 2026 Project Chora. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Project Chora
-/
module
public import Chora.MKStepEval
/-! Evaluation of the candidate and hierarchy-step predicates. -/
set_option linter.style.longLine false
set_option linter.unusedSimpArgs false
set_option linter.style.multiGoal false
set_option linter.longDeclaration false
@[expose] public section
universe u
theorem mkCandAtSF_eval (trPred : HigherObj ZFSetModel.Carrier →
      HigherObj ZFSetModel.Carrier → Prop)
    {dep : ℕ} (lvl n k : ChoraTerm)
    (hl : WellScopedChoraTerm dep lvl = true)
    (hn : WellScopedChoraTerm dep n = true)
    (hk : WellScopedChoraTerm dep k = true)
    (h : WellScopedChora dep 1 (mkCandAtSF lvl n k) = true)
    (x : HigherObj ZFSetModel.Carrier)
    (env : Fin dep → HigherObj ZFSetModel.Carrier)
    (cEnv : Fin 1 → MetaClass ZFSetModel.Carrier)
    (lv nv kv : ℕ)
    (hlv : ChoraEvalTerm ZFSetModel lvl hl x env =
      baseObj ZFSetModel (ZFSetModel.natEmbed lv))
    (hnv : ChoraEvalTerm ZFSetModel n hn x env =
      baseObj ZFSetModel (ZFSetModel.natEmbed nv))
    (hkv : ChoraEvalTerm ZFSetModel k hk x env =
      baseObj ZFSetModel (ZFSetModel.natEmbed kv))
    (hS : SDMKClosed (cEnv ⟨0, by omega⟩)) :
    ChoraEvalWith ZFSetModel trPred (mkCandAtSF lvl n k) h x env cEnv ↔
      ∃ (φ : SDMKFormula) (hvalid : sdMkValidAtLevel lv φ = true),
        SDMKFormula.WellScoped 0 0 φ = true ∧ φ.len ≤ nv ∧
        (∀ z : ZFSet.{0}, SDMKEval lv φ
          (sdMkValidAtLevel_wellScoped hvalid) z Fin.elim0 Fin.elim0 ↔
            z = vnNat.{0} kv) := by
  unfold mkCandAtSF at h ⊢
  have hEx := wf_existsF_body h
  have hb := wf_andF_left hEx
  have hr := wf_andF_right hEx
  have hbValid := wf_andF_left hr
  have hbDef := wf_andF_right hr
  rw [existsF_eval_canon ZFSetModel trPred _ h hEx x env cEnv]
  constructor
  · rintro ⟨fcObj, hE⟩
    let env1 : Fin (dep + 1) → HigherObj ZFSetModel.Carrier := choraPushEnv fcObj env
    have hv0 : WellScopedChoraTerm (dep + 1) (var 0) = true :=
      wellScoped_var (d := dep + 1) (k := 0) (by omega)
    have hvar0 : ChoraEvalTerm ZFSetModel (var 0) hv0 x env1 = fcObj :=
      choraEvalTerm_var_zero ZFSetModel fcObj x env _
    have hparts := (andF_eval_canon ZFSetModel trPred _ _ hEx hb hr
      x env1 cEnv).1 hE
    rw [andF_eval_canon ZFSetModel trPred _ _ hr hbValid hbDef
      x env1 cEnv] at hparts
    have hb0W := stdNatF_wellScoped hv0
    have hb0 := (choraEvalWith_cd_drop ZFSetModel trPred (stdNatF (var 0))
      hb0W hb x env1 cEnv).1 hparts.1
    rcases (stdNatF_eval ZFSetModel trPred (var 0) hb0W hv0
      x env1 Fin.elim0).1 hb0 with ⟨fv, hfv⟩
    have hfv' : ChoraEvalTerm ZFSetModel (var 0) hv0 x env1 =
        baseObj ZFSetModel (ZFSetModel.natEmbed fv) := hfv
    have hvalid0 := (choraEvalWith_cd_drop ZFSetModel trPred
      (mkValidClosedLenLeF (liftTerm 1 lvl) (var 0) (liftTerm 1 n))
      (mkValidClosedLenLeF_wellScoped (wellScoped_liftTerm 1 hl) hv0
        (wellScoped_liftTerm 1 hn)) hbValid x env1 cEnv).1 hparts.2.1
    have hlv1 : ChoraEvalTerm ZFSetModel (liftTerm 1 lvl)
        (wellScoped_liftTerm 1 hl) x env1 =
          baseObj ZFSetModel (ZFSetModel.natEmbed lv) := by
      rw [choraEvalTerm_liftTerm_succ ZFSetModel 0 lvl fcObj x env _]
      rw [choraEvalTerm_liftTerm_zero_auto ZFSetModel lvl _ x env]
      exact hlv
    have hnv1 : ChoraEvalTerm ZFSetModel (liftTerm 1 n)
        (wellScoped_liftTerm 1 hn) x env1 =
          baseObj ZFSetModel (ZFSetModel.natEmbed nv) := by
      rw [choraEvalTerm_liftTerm_succ ZFSetModel 0 n fcObj x env _]
      rw [choraEvalTerm_liftTerm_zero_auto ZFSetModel n _ x env]
      exact hnv
    rcases (mkValidClosedLenLeF_eval_nat ZFSetModel trPred
      (liftTerm 1 lvl) (var 0) (liftTerm 1 n)
      (wellScoped_liftTerm 1 hl) hv0 (wellScoped_liftTerm 1 hn)
      (mkValidClosedLenLeF_wellScoped (wellScoped_liftTerm 1 hl) hv0
        (wellScoped_liftTerm 1 hn)) x env1 Fin.elim0 lv fv nv
      hlv1 hfv' hnv1).1 hvalid0 with
      ⟨φ, hvalid, hws0, hcode, hlen⟩
    have hkv1 : ChoraEvalTerm ZFSetModel (liftTerm 1 k)
        (wellScoped_liftTerm 1 hk) x env1 =
          baseObj ZFSetModel (ZFSetModel.natEmbed kv) := by
      rw [choraEvalTerm_liftTerm_succ ZFSetModel 0 k fcObj x env _]
      rw [choraEvalTerm_liftTerm_zero_auto ZFSetModel k _ x env]
      exact hkv
    have hname := (mkDefAtSF_eval trPred (liftTerm 1 lvl) (var 0)
      (liftTerm 1 k) (wellScoped_liftTerm 1 hl) hv0
      (wellScoped_liftTerm 1 hk) hbDef x env1 cEnv lv fv kv
      hlv1 hfv' hkv1 φ hvalid hws0 hcode hS).1 hparts.2.2
    exact ⟨φ, hvalid, hws0, hlen, hname⟩
  · rintro ⟨φ, hvalid, hws0, hlen, hname⟩
    let fcObj : HigherObj ZFSetModel.Carrier :=
      baseObj ZFSetModel (ZFSetModel.natEmbed (sdMkAstNat φ))
    let env1 : Fin (dep + 1) → HigherObj ZFSetModel.Carrier := choraPushEnv fcObj env
    have hv0 : WellScopedChoraTerm (dep + 1) (var 0) = true :=
      wellScoped_var (d := dep + 1) (k := 0) (by omega)
    have hvar0 : ChoraEvalTerm ZFSetModel (var 0) hv0 x env1 = fcObj :=
      choraEvalTerm_var_zero ZFSetModel fcObj x env _
    have hfv' : ChoraEvalTerm ZFSetModel (var 0) hv0 x env1 =
        baseObj ZFSetModel (ZFSetModel.natEmbed (sdMkAstNat φ)) := hvar0
    have hlv1 : ChoraEvalTerm ZFSetModel (liftTerm 1 lvl)
        (wellScoped_liftTerm 1 hl) x env1 =
          baseObj ZFSetModel (ZFSetModel.natEmbed lv) := by
      rw [choraEvalTerm_liftTerm_succ ZFSetModel 0 lvl fcObj x env _]
      rw [choraEvalTerm_liftTerm_zero_auto ZFSetModel lvl _ x env]
      exact hlv
    have hnv1 : ChoraEvalTerm ZFSetModel (liftTerm 1 n)
        (wellScoped_liftTerm 1 hn) x env1 =
          baseObj ZFSetModel (ZFSetModel.natEmbed nv) := by
      rw [choraEvalTerm_liftTerm_succ ZFSetModel 0 n fcObj x env _]
      rw [choraEvalTerm_liftTerm_zero_auto ZFSetModel n _ x env]
      exact hnv
    have hkv1 : ChoraEvalTerm ZFSetModel (liftTerm 1 k)
        (wellScoped_liftTerm 1 hk) x env1 =
          baseObj ZFSetModel (ZFSetModel.natEmbed kv) := by
      rw [choraEvalTerm_liftTerm_succ ZFSetModel 0 k fcObj x env _]
      rw [choraEvalTerm_liftTerm_zero_auto ZFSetModel k _ x env]
      exact hkv
    have hb0W := stdNatF_wellScoped hv0
    have hb0 : ChoraEvalWith ZFSetModel trPred (stdNatF (var 0)) hb0W
        x env1 Fin.elim0 :=
      (stdNatF_eval ZFSetModel trPred (var 0) hb0W hv0 x env1 Fin.elim0).2
        ⟨sdMkAstNat φ, hfv'⟩
    have hb1 := (choraEvalWith_cd_drop ZFSetModel trPred (stdNatF (var 0))
      hb0W hb x env1 cEnv).2 hb0
    have hvalid0 : ChoraEvalWith ZFSetModel trPred
        (mkValidClosedLenLeF (liftTerm 1 lvl) (var 0) (liftTerm 1 n))
        (mkValidClosedLenLeF_wellScoped (wellScoped_liftTerm 1 hl) hv0
          (wellScoped_liftTerm 1 hn)) x env1 Fin.elim0 :=
      (mkValidClosedLenLeF_eval_nat ZFSetModel trPred (liftTerm 1 lvl)
        (var 0) (liftTerm 1 n) (wellScoped_liftTerm 1 hl) hv0
        (wellScoped_liftTerm 1 hn)
        (mkValidClosedLenLeF_wellScoped (wellScoped_liftTerm 1 hl) hv0
        (wellScoped_liftTerm 1 hn)) x env1 Fin.elim0 lv (sdMkAstNat φ) nv
        hlv1 hfv' hnv1).2 ⟨φ, hvalid, hws0, rfl, hlen⟩
    have hvalid1 := (choraEvalWith_cd_drop ZFSetModel trPred
      (mkValidClosedLenLeF (liftTerm 1 lvl) (var 0) (liftTerm 1 n))
      (mkValidClosedLenLeF_wellScoped (wellScoped_liftTerm 1 hl) hv0
        (wellScoped_liftTerm 1 hn)) hbValid x env1 cEnv).2 hvalid0
    have hdef1 : ChoraEvalWith ZFSetModel trPred
        (mkDefAtSF (liftTerm 1 lvl) (var 0) (liftTerm 1 k)) hbDef
        x env1 cEnv :=
      (mkDefAtSF_eval trPred (liftTerm 1 lvl) (var 0) (liftTerm 1 k)
        (wellScoped_liftTerm 1 hl) hv0 (wellScoped_liftTerm 1 hk) hbDef
        x env1 cEnv lv (sdMkAstNat φ) kv hlv1 hfv' hkv1 φ hvalid hws0 rfl hS).2 hname
    have hbodyE : ChoraEvalWith ZFSetModel trPred
        (andF (stdNatF (var 0))
          (andF (mkValidClosedLenLeF (liftTerm 1 lvl) (var 0)
            (liftTerm 1 n))
            (mkDefAtSF (liftTerm 1 lvl) (var 0) (liftTerm 1 k))))
        hEx x env1 cEnv :=
      (andF_eval_canon ZFSetModel trPred _ _ hEx hb hr x env1 cEnv).2
        ⟨hb1, (andF_eval_canon ZFSetModel trPred _ _ hr hbValid hbDef
          x env1 cEnv).2 ⟨hvalid1, hdef1⟩⟩
    exact ⟨fcObj, hbodyE⟩
theorem mkCandAtSF_mem (trPred : HigherObj ZFSetModel.Carrier →
      HigherObj ZFSetModel.Carrier → Prop)
    {dep : ℕ} (lvl n k : ChoraTerm)
    (hl : WellScopedChoraTerm dep lvl = true)
    (hn : WellScopedChoraTerm dep n = true)
    (hk : WellScopedChoraTerm dep k = true)
    (h : WellScopedChora dep 1 (mkCandAtSF lvl n k) = true)
    (x : HigherObj ZFSetModel.Carrier)
    (env : Fin dep → HigherObj ZFSetModel.Carrier)
    (cEnv : Fin 1 → MetaClass ZFSetModel.Carrier)
    (lv nv kv : ℕ)
    (hlv : ChoraEvalTerm ZFSetModel lvl hl x env =
      baseObj ZFSetModel (ZFSetModel.natEmbed lv))
    (hnv : ChoraEvalTerm ZFSetModel n hn x env =
      baseObj ZFSetModel (ZFSetModel.natEmbed nv))
    (hkv : ChoraEvalTerm ZFSetModel k hk x env =
      baseObj ZFSetModel (ZFSetModel.natEmbed kv))
    (hS : SDMKClosed (cEnv ⟨0, by omega⟩)) :
    ChoraEvalWith ZFSetModel trPred (mkCandAtSF lvl n k) h x env cEnv ↔
      kv ∈ SDMKCandidates.{0} lv nv := by
  rw [mkCandAtSF_eval trPred lvl n k hl hn hk h x env cEnv lv nv kv
    hlv hnv hkv hS]
  constructor
  · rintro ⟨φ, hvalid, _hws0, hlen, hname⟩
    exact ⟨φ, hlen, hvalid, hname⟩
  · rintro ⟨φ, hlen, hvalid, hname⟩
    exact ⟨φ, hvalid, sdMkValidAtLevel_wellScoped hvalid, hlen, hname⟩
theorem mkHierPredF_eval (trPred : HigherObj ZFSetModel.Carrier →
      HigherObj ZFSetModel.Carrier → Prop)
    {dep : ℕ} (lvl n y : ChoraTerm)
    (hl : WellScopedChoraTerm dep lvl = true)
    (hn : WellScopedChoraTerm dep n = true)
    (hy : WellScopedChoraTerm dep y = true)
    (h : WellScopedChora dep 1 (mkHierPredF lvl n y) = true)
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
    ChoraEvalWith ZFSetModel trPred (mkHierPredF lvl n y) h x env cEnv ↔
      ∃ p : ℕ, yv = p + 1 ∧
        (p = 0 ∨ p ∈ SDMKCandidates.{0} lv nv) := by
  unfold mkHierPredF at h ⊢
  have hEx := wf_existsF_body h
  have hb := wf_andF_left hEx
  have hr := wf_andF_right hEx
  have hsucc := wf_andF_left hr
  have hor := wf_andF_right hr
  rw [existsF_eval_canon ZFSetModel trPred _ h hEx x env cEnv]
  constructor
  · rintro ⟨pObj, hE⟩
    let env1 : Fin (dep + 1) → HigherObj ZFSetModel.Carrier := choraPushEnv pObj env
    have hv0 : WellScopedChoraTerm (dep + 1) (var 0) = true :=
      wellScoped_var (d := dep + 1) (k := 0) (by omega)
    have hvar0 : ChoraEvalTerm ZFSetModel (var 0) hv0 x env1 = pObj :=
      choraEvalTerm_var_zero ZFSetModel pObj x env _
    have hparts := (andF_eval_canon ZFSetModel trPred _ _ hEx hb hr
      x env1 cEnv).1 hE
    rw [andF_eval_canon ZFSetModel trPred _ _ hr hsucc hor x env1 cEnv] at hparts
    have hb0W := stdNatF_wellScoped hv0
    have hb0 := (choraEvalWith_cd_drop ZFSetModel trPred (stdNatF (var 0))
      hb0W hb x env1 cEnv).1 hparts.1
    rcases (stdNatF_eval ZFSetModel trPred (var 0) hb0W hv0 x env1 Fin.elim0).1 hb0 with
      ⟨p, hpE⟩
    have hylift : ChoraEvalTerm ZFSetModel (liftTerm 1 y)
        (wellScoped_liftTerm 1 hy) x env1 =
          baseObj ZFSetModel (ZFSetModel.natEmbed yv) := by
      rw [choraEvalTerm_liftTerm_succ ZFSetModel 0 y pObj x env _]
      rw [choraEvalTerm_liftTerm_zero_auto ZFSetModel y _ x env]
      exact hyv
    have hsuccW := succF_wellScoped hv0 (wellScoped_liftTerm 1 hy)
    have hsucc0 := (choraEvalWith_cd_drop ZFSetModel trPred
      (succF (var 0) (liftTerm 1 y)) hsuccW hsucc x env1 cEnv).1 hparts.2.1
    have hsuccE := (succF_eval_nat_left ZFSetModel trPred (var 0)
      (liftTerm 1 y) hsuccW hv0 (wellScoped_liftTerm 1 hy)
      x env1 Fin.elim0 p hpE).1 hsucc0
    have hyp : yv = p + 1 :=
      ZFSetModel.natEmbed_inj (baseObj_injective ZFSetModel
        (hylift.symm.trans hsuccE))
    have hzW := zeroF_wellScoped hv0
    have hz1W : WellScopedChora (dep + 1) 1 (zeroF (var 0)) = true :=
      wellScopedChora_mono_cd (Nat.zero_le 1) hzW
    have hcW := mkCandAtSF_wellScoped (wellScoped_liftTerm 1 hl)
      (wellScoped_liftTerm 1 hn) hv0
    have horE := (orF_eval_canon ZFSetModel trPred (zeroF (var 0))
      (mkCandAtSF (liftTerm 1 lvl) (liftTerm 1 n) (var 0))
      hor hz1W hcW x env1 cEnv).1 hparts.2.2
    refine ⟨p, hyp, ?_⟩
    rcases horE with hz | hc
    · left
      have hz0 := (choraEvalWith_cd_drop ZFSetModel trPred
        (zeroF (var 0)) hzW hz1W x env1 cEnv).1 hz
      have hzE := (zeroF_eval ZFSetModel trPred (var 0) hzW hv0
        x env1 Fin.elim0).1 hz0
      have hp0 : pObj = baseObj ZFSetModel (ZFSetModel.natEmbed 0) := by
        rw [← hvar0]; exact hzE
      have hpe0 : p = 0 :=
        ZFSetModel.natEmbed_inj (baseObj_injective ZFSetModel
          (hpE.symm.trans (hvar0.trans hp0)))
      exact hpe0
    · right
      have hlvL : ChoraEvalTerm ZFSetModel (liftTerm 1 lvl)
          (wellScoped_liftTerm 1 hl) x env1 =
            baseObj ZFSetModel (ZFSetModel.natEmbed lv) := by
        rw [choraEvalTerm_liftTerm_succ ZFSetModel 0 lvl pObj x env _]
        rw [choraEvalTerm_liftTerm_zero_auto ZFSetModel lvl _ x env]
        exact hlv
      have hnvL : ChoraEvalTerm ZFSetModel (liftTerm 1 n)
          (wellScoped_liftTerm 1 hn) x env1 =
            baseObj ZFSetModel (ZFSetModel.natEmbed nv) := by
        rw [choraEvalTerm_liftTerm_succ ZFSetModel 0 n pObj x env _]
        rw [choraEvalTerm_liftTerm_zero_auto ZFSetModel n _ x env]
        exact hnv
      exact (mkCandAtSF_mem trPred (liftTerm 1 lvl) (liftTerm 1 n)
        (var 0) (wellScoped_liftTerm 1 hl) (wellScoped_liftTerm 1 hn)
        hv0 hcW x env1 cEnv lv nv p hlvL hnvL hpE hS).1 hc
  · rintro ⟨p, hyp, hdisj⟩
    let pObj : HigherObj ZFSetModel.Carrier :=
      baseObj ZFSetModel (ZFSetModel.natEmbed p)
    let env1 : Fin (dep + 1) → HigherObj ZFSetModel.Carrier := choraPushEnv pObj env
    have hv0 : WellScopedChoraTerm (dep + 1) (var 0) = true :=
      wellScoped_var (d := dep + 1) (k := 0) (by omega)
    have hvar0 : ChoraEvalTerm ZFSetModel (var 0) hv0 x env1 = pObj :=
      choraEvalTerm_var_zero ZFSetModel pObj x env _
    have hb0W := stdNatF_wellScoped hv0
    have hb0 : ChoraEvalWith ZFSetModel trPred (stdNatF (var 0)) hb0W
        x env1 Fin.elim0 :=
      (stdNatF_eval ZFSetModel trPred (var 0) hb0W hv0 x env1 Fin.elim0).2
        ⟨p, hvar0⟩
    have hb1 := (choraEvalWith_cd_drop ZFSetModel trPred (stdNatF (var 0))
      hb0W hb x env1 cEnv).2 hb0
    have hsuccW := succF_wellScoped hv0 (wellScoped_liftTerm 1 hy)
    have hylift : ChoraEvalTerm ZFSetModel (liftTerm 1 y)
        (wellScoped_liftTerm 1 hy) x env1 =
          baseObj ZFSetModel (ZFSetModel.natEmbed (p + 1)) := by
      rw [choraEvalTerm_liftTerm_succ ZFSetModel 0 y pObj x env _]
      rw [choraEvalTerm_liftTerm_zero_auto ZFSetModel y _ x env]
      rw [hyv, hyp]
    have hsucc0 := (succF_eval_nat_left ZFSetModel trPred (var 0)
      (liftTerm 1 y) hsuccW hv0 (wellScoped_liftTerm 1 hy)
      x env1 Fin.elim0 p hvar0).2 hylift
    have hsucc1 := (choraEvalWith_cd_drop ZFSetModel trPred
      (succF (var 0) (liftTerm 1 y)) hsuccW hsucc x env1 cEnv).2 hsucc0
    have hzW := zeroF_wellScoped hv0
    have hz1W : WellScopedChora (dep + 1) 1 (zeroF (var 0)) = true :=
      wellScopedChora_mono_cd (Nat.zero_le 1) hzW
    have hcW := mkCandAtSF_wellScoped (wellScoped_liftTerm 1 hl)
      (wellScoped_liftTerm 1 hn) hv0
    have hor1 : ChoraEvalWith ZFSetModel trPred (orF (zeroF (var 0))
        (mkCandAtSF (liftTerm 1 lvl) (liftTerm 1 n) (var 0)))
        hor x env1 cEnv := by
      rcases hdisj with hpzero | hpc
      · have hpe : ChoraEvalTerm ZFSetModel (var 0) hv0 x env1 =
            baseObj ZFSetModel (ZFSetModel.natEmbed 0) := by
          rw [hvar0]
          dsimp only [pObj]
          rw [hpzero]
        have hz0 : ChoraEvalWith ZFSetModel trPred (zeroF (var 0)) hzW
            x env1 Fin.elim0 :=
          (zeroF_eval ZFSetModel trPred (var 0) hzW hv0 x env1 Fin.elim0).2 hpe
        have hz1 := (choraEvalWith_cd_drop ZFSetModel trPred (zeroF (var 0))
          hzW hz1W x env1 cEnv).2 hz0
        exact (orF_eval_canon ZFSetModel trPred _ _ hor hz1W hcW
          x env1 cEnv).2 (Or.inl hz1)
      · have hlvL : ChoraEvalTerm ZFSetModel (liftTerm 1 lvl)
            (wellScoped_liftTerm 1 hl) x env1 =
              baseObj ZFSetModel (ZFSetModel.natEmbed lv) := by
          rw [choraEvalTerm_liftTerm_succ ZFSetModel 0 lvl pObj x env _]
          rw [choraEvalTerm_liftTerm_zero_auto ZFSetModel lvl _ x env]
          exact hlv
        have hnvL : ChoraEvalTerm ZFSetModel (liftTerm 1 n)
            (wellScoped_liftTerm 1 hn) x env1 =
              baseObj ZFSetModel (ZFSetModel.natEmbed nv) := by
          rw [choraEvalTerm_liftTerm_succ ZFSetModel 0 n pObj x env _]
          rw [choraEvalTerm_liftTerm_zero_auto ZFSetModel n _ x env]
          exact hnv
        have hc := (mkCandAtSF_mem trPred (liftTerm 1 lvl) (liftTerm 1 n)
          (var 0) (wellScoped_liftTerm 1 hl) (wellScoped_liftTerm 1 hn)
          hv0 hcW x env1 cEnv lv nv p hlvL hnvL hvar0 hS).2 hpc
        exact (orF_eval_canon ZFSetModel trPred _ _ hor hz1W hcW
          x env1 cEnv).2 (Or.inr hc)
    have hbodyE : ChoraEvalWith ZFSetModel trPred
        (andF (stdNatF (var 0))
          (andF (succF (var 0) (liftTerm 1 y))
            (orF (zeroF (var 0))
              (mkCandAtSF (liftTerm 1 lvl) (liftTerm 1 n) (var 0)))))
        hEx x env1 cEnv := by
      apply (andF_eval_canon ZFSetModel trPred _ _ hEx hb hr x env1 cEnv).2
      refine ⟨hb1, ?_⟩
      exact (andF_eval_canon ZFSetModel trPred _ _ hr hsucc hor
        x env1 cEnv).2 ⟨hsucc1, hor1⟩
    exact ⟨pObj, hbodyE⟩
