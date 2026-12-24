/-
Copyright (c) 2026 Project Chora. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Project Chora
-/
module
public import Chora.MKStepDef
public import Chora.MKSatSoundness
/-! Exact evaluation of the object-language finite-budget MK hierarchy predicates. -/
set_option linter.style.longLine false
set_option linter.unusedSimpArgs false
set_option linter.style.multiGoal false
set_option linter.longDeclaration false
@[expose] public section
universe u
theorem mkDefBodyF_eval (trPred : HigherObj ZFSetModel.Carrier →
      HigherObj ZFSetModel.Carrier → Prop)
    {dep : ℕ} (lvl fc k E0 : ChoraTerm)
    (hl : WellScopedChoraTerm dep lvl = true)
    (hf : WellScopedChoraTerm dep fc = true)
    (hk : WellScopedChoraTerm dep k = true)
    (hE0 : WellScopedChoraTerm dep E0 = true)
    (h : WellScopedChora dep 1 (mkDefBodyF lvl fc k E0) = true)
    (x : HigherObj ZFSetModel.Carrier)
    (env : Fin dep → HigherObj ZFSetModel.Carrier)
    (cEnv : Fin 1 → MetaClass ZFSetModel.Carrier)
    (lv fv kv : ℕ) (Ev : HigherObj ZFSetModel.Carrier)
    (hlv : ChoraEvalTerm ZFSetModel lvl hl x env =
      baseObj ZFSetModel (ZFSetModel.natEmbed lv))
    (hfv : ChoraEvalTerm ZFSetModel fc hf x env =
      baseObj ZFSetModel (ZFSetModel.natEmbed fv))
    (hkv : ChoraEvalTerm ZFSetModel k hk x env =
      baseObj ZFSetModel (ZFSetModel.natEmbed kv))
    (hEval : ChoraEvalTerm ZFSetModel E0 hE0 x env = Ev)
    (φ : SDMKFormula) (hvalid : sdMkValidAtLevel lv φ = true)
    (hws0 : SDMKFormula.WellScoped 0 0 φ = true)
    (hcode : fv = sdMkAstNat φ)
    (hS : SDMKClosed (cEnv ⟨0, by omega⟩))
    (hE1 : Ev.1 = 1) (hL : IsLayer12Like ZFSetModel Ev)
    (hEmpty : JointEnvEmptySem ZFSetModel Ev) :
    ChoraEvalWith ZFSetModel trPred (mkDefBodyF lvl fc k E0) h x env cEnv ↔
      ∀ z : ZFSet.{0}, SDMKEval lv φ (sdMkValidAtLevel_wellScoped hvalid)
        z Fin.elim0 Fin.elim0 ↔ z = vnNat.{0} kv := by
  have hObj : JointObjMatchesExact ZFSetModel Ev Fin.elim0 :=
    (jointEnvEmptySem_iff_matches ZFSetModel Ev).2 hEmpty
  have hCls : JointClsMatchesExact ZFSetModel Ev Fin.elim0 :=
    fun j => Fin.elim0 j
  unfold mkDefBodyF at h ⊢
  have hBody := wf_forallF_body h
  have hImpW := wf_impF_left hBody
  have hIffW := wf_impF_right hBody
  have hBaseW := hImpW
  have hIffL := wf_andF_left hIffW
  have hSatW := wf_impF_left hIffL
  have hEqW := wf_impF_right hIffL
  rw [forallF_eval_canon ZFSetModel trPred _ h hBody x env cEnv]
  constructor
  · intro H z
    let zObj : HigherObj ZFSetModel.Carrier := baseObj ZFSetModel z
    have hz := H zObj
    rw [impF_eval_canon ZFSetModel trPred _ _
      hBody hBaseW hIffW x (choraPushEnv zObj env) cEnv] at hz
    have hbaseE : ChoraEvalWith ZFSetModel trPred (baseF (var 0))
        hBaseW x (choraPushEnv zObj env) cEnv := by
      have hb0W := baseF_wellScoped (wellScoped_var (d := dep + 1) (k := 0) (by omega))
      have hb0 : ChoraEvalWith ZFSetModel trPred (baseF (var 0)) hb0W
          x (choraPushEnv zObj env) Fin.elim0 := by
        apply (baseF_eval ZFSetModel trPred (var 0) hb0W
          (wellScoped_var (d := dep + 1) (k := 0) (by omega))
          x (choraPushEnv zObj env) Fin.elim0).2
        simp only [zObj, choraEvalTerm_var_zero, baseObj]
      exact (choraEvalWith_cd_drop ZFSetModel trPred (baseF (var 0))
        hb0W hBaseW x (choraPushEnv zObj env) cEnv).2 hb0
    have hiffEv := hz hbaseE
    rw [iffF_eval ZFSetModel trPred _ _ hIffW
      x (choraPushEnv zObj env) cEnv] at hiffEv
    have hzEval : ChoraEvalTerm ZFSetModel (var 0)
        (wellScoped_var (d := dep + 1) (k := 0) (by omega)) x
          (choraPushEnv zObj env) = baseObj ZFSetModel z := by
      simpa only [zObj] using
        choraEvalTerm_var_zero ZFSetModel zObj x env
        (wellScoped_var (d := dep + 1) (k := 0) (by omega))
    have hSatEq : ChoraEvalWith ZFSetModel trPred
        (mkFormSatF (liftTerm 1 lvl) (liftTerm 1 fc) (var 0)
          (liftTerm 1 E0)) hSatW x (choraPushEnv zObj env) cEnv ↔
        MKFormSatSem ZFSetModel (cEnv ⟨0, by omega⟩) lv fv z Ev := by
      rw [mkFormSatF_eval ZFSetModel trPred (liftTerm 1 lvl)
        (liftTerm 1 fc) (var 0) (liftTerm 1 E0)
        (wellScoped_liftTerm 1 hl) (wellScoped_liftTerm 1 hf)
        (wellScoped_var (d := dep + 1) (k := 0) (by omega))
        (wellScoped_liftTerm 1 hE0)
        hSatW x (choraPushEnv zObj env) cEnv lv fv z
        (by simpa only [choraEvalTerm_liftTerm_succ, choraEvalTerm_liftTerm_zero_auto,
          choraEvalTerm_proof_irrel ZFSetModel dep lvl _ hl] using hlv)
        (by simpa only [choraEvalTerm_liftTerm_succ, choraEvalTerm_liftTerm_zero_auto,
          choraEvalTerm_proof_irrel ZFSetModel dep fc _ hf] using hfv)
        hzEval]
      simp only [choraEvalTerm_liftTerm_succ, choraEvalTerm_liftTerm_zero_auto,
        choraEvalTerm_proof_irrel ZFSetModel dep E0 _ hE0, hEval,
        choraEvalTerm_var_zero]
    have hEqEval : ChoraEvalWith ZFSetModel trPred
        (ChoraFormula.e (var 0) (liftTerm 1 k)) hEqW
        x (choraPushEnv zObj env) cEnv ↔ z = vnNat.{0} kv := by
      change ChoraEvalTerm ZFSetModel (var 0)
          (wellScoped_var (d := dep + 1) (k := 0) (by omega)) x
          (choraPushEnv zObj env) =
        ChoraEvalTerm ZFSetModel (liftTerm 1 k)
          (wellScoped_liftTerm 1 hk) x (choraPushEnv zObj env) ↔ _
      rw [hzEval]
      have hkE : ChoraEvalTerm ZFSetModel (liftTerm 1 k)
          (wellScoped_liftTerm 1 hk) x (choraPushEnv zObj env) =
            baseObj ZFSetModel (ZFSetModel.natEmbed kv) := by
        rw [choraEvalTerm_liftTerm_succ ZFSetModel 0 k zObj x env _]
        rw [choraEvalTerm_liftTerm_zero_auto ZFSetModel k _ x env]
        exact hkv
      rw [hkE]
      exact ⟨fun h => baseObj_injective ZFSetModel h,
        fun h => by rw [h]; rfl⟩
    rw [hSatEq, hEqEval] at hiffEv
    have hsem := sdMkSat_unique_of_closed (cEnv ⟨0, by omega⟩) hS lv φ hws0
      z Fin.elim0 Fin.elim0 Ev hE1 hL hObj hCls
    rw [← hcode] at hsem
    exact hsem.symm.trans hiffEv
  · intro H
    have hbaseAndIff : (∀ zObj : HigherObj ZFSetModel.Carrier,
        ChoraEvalWith ZFSetModel trPred (impF (baseF (var 0))
          (iffF (mkFormSatF (liftTerm 1 lvl) (liftTerm 1 fc) (var 0)
            (liftTerm 1 E0)) (.e (var 0) (liftTerm 1 k))))
          hBody x (choraPushEnv zObj env) cEnv) := by
      intro zObj'
      rw [impF_eval_canon ZFSetModel trPred _ _ hBody hImpW
        hIffW x (choraPushEnv zObj' env) cEnv]
      intro hbaseE
      have hb0W := baseF_wellScoped (wellScoped_var (d := dep + 1) (k := 0) (by omega))
      have hb0 : ChoraEvalWith ZFSetModel trPred (baseF (var 0)) hb0W x
          (choraPushEnv zObj' env) Fin.elim0 :=
        (choraEvalWith_cd_drop ZFSetModel trPred (baseF (var 0))
          hb0W hBaseW x (choraPushEnv zObj' env) cEnv).1 hbaseE
      have hzbase : zObj'.1 = 0 := by
        have hvar0 : ChoraEvalTerm ZFSetModel (var 0)
            (wellScoped_var (d := dep + 1) (k := 0) (by omega)) x
              (choraPushEnv zObj' env) = zObj' :=
          choraEvalTerm_var_zero ZFSetModel zObj' x env _
        have hb := (baseF_eval ZFSetModel trPred (var 0) hb0W
          (wellScoped_var (d := dep + 1) (k := 0) (by omega))
          x (choraPushEnv zObj' env) Fin.elim0).1 hb0
        simpa only [hvar0] using hb
      rcases exists_baseObj_eq_of_block0 hzbase with ⟨av, hav⟩
      rw [hav]
      rw [iffF_eval ZFSetModel trPred _ _ hIffW
        x (choraPushEnv (baseObj ZFSetModel av) env) cEnv]
      have hzEval : ChoraEvalTerm ZFSetModel (var 0)
          (wellScoped_var (d := dep + 1) (k := 0) (by omega)) x
            (choraPushEnv (baseObj ZFSetModel av) env) = baseObj ZFSetModel av := by
        simpa only using choraEvalTerm_var_zero ZFSetModel (baseObj ZFSetModel av)
          x env (wellScoped_var (d := dep + 1) (k := 0) (by omega))
      have hSatEq : ChoraEvalWith ZFSetModel trPred
          (mkFormSatF (liftTerm 1 lvl) (liftTerm 1 fc) (var 0)
            (liftTerm 1 E0)) hSatW x
            (choraPushEnv (baseObj ZFSetModel av) env) cEnv ↔
          MKFormSatSem ZFSetModel (cEnv ⟨0, by omega⟩) lv fv av Ev := by
        rw [mkFormSatF_eval ZFSetModel trPred (liftTerm 1 lvl)
          (liftTerm 1 fc) (var 0) (liftTerm 1 E0)
          (wellScoped_liftTerm 1 hl) (wellScoped_liftTerm 1 hf)
          (wellScoped_var (d := dep + 1) (k := 0) (by omega))
          (wellScoped_liftTerm 1 hE0) hSatW
          x (choraPushEnv (baseObj ZFSetModel av) env) cEnv lv fv av
          (by simpa only [choraEvalTerm_liftTerm_succ, choraEvalTerm_liftTerm_zero_auto,
            choraEvalTerm_proof_irrel ZFSetModel dep lvl _ hl] using hlv)
          (by simpa only [choraEvalTerm_liftTerm_succ, choraEvalTerm_liftTerm_zero_auto,
            choraEvalTerm_proof_irrel ZFSetModel dep fc _ hf] using hfv)
          hzEval]
        simp only [choraEvalTerm_liftTerm_succ, choraEvalTerm_liftTerm_zero_auto,
          choraEvalTerm_proof_irrel ZFSetModel dep E0 _ hE0, hEval,
          choraEvalTerm_var_zero]
      have hEqEval : ChoraEvalWith ZFSetModel trPred
          (ChoraFormula.e (var 0) (liftTerm 1 k)) hEqW
          x (choraPushEnv (baseObj ZFSetModel av) env) cEnv ↔
            av = vnNat.{0} kv := by
        change ChoraEvalTerm ZFSetModel (var 0)
            (wellScoped_var (d := dep + 1) (k := 0) (by omega)) x
            (choraPushEnv (baseObj ZFSetModel av) env) =
          ChoraEvalTerm ZFSetModel (liftTerm 1 k)
            (wellScoped_liftTerm 1 hk) x
            (choraPushEnv (baseObj ZFSetModel av) env) ↔ _
        rw [hzEval]
        have hkE : ChoraEvalTerm ZFSetModel (liftTerm 1 k)
            (wellScoped_liftTerm 1 hk) x
              (choraPushEnv (baseObj ZFSetModel av) env) =
            baseObj ZFSetModel (ZFSetModel.natEmbed kv) := by
          rw [choraEvalTerm_liftTerm_succ ZFSetModel 0 k
            (baseObj ZFSetModel av) x env _]
          rw [choraEvalTerm_liftTerm_zero_auto ZFSetModel k _ x env]
          exact hkv
        rw [hkE]
        exact ⟨fun h => baseObj_injective ZFSetModel h,
          fun h => by rw [h]; rfl⟩
      rw [hSatEq, hEqEval]
      have hsem := sdMkSat_unique_of_closed (cEnv ⟨0, by omega⟩) hS lv φ hws0
        av Fin.elim0 Fin.elim0 Ev hE1 hL hObj hCls
      rw [← hcode] at hsem
      exact hsem.trans (H av)
    exact hbaseAndIff
theorem mkDefAtSF_eval (trPred : HigherObj ZFSetModel.Carrier →
      HigherObj ZFSetModel.Carrier → Prop)
    {dep : ℕ} (lvl fc k : ChoraTerm)
    (hl : WellScopedChoraTerm dep lvl = true)
    (hf : WellScopedChoraTerm dep fc = true)
    (hk : WellScopedChoraTerm dep k = true)
    (h : WellScopedChora dep 1 (mkDefAtSF lvl fc k) = true)
    (x : HigherObj ZFSetModel.Carrier)
    (env : Fin dep → HigherObj ZFSetModel.Carrier)
    (cEnv : Fin 1 → MetaClass ZFSetModel.Carrier)
    (lv fv kv : ℕ)
    (hlv : ChoraEvalTerm ZFSetModel lvl hl x env =
      baseObj ZFSetModel (ZFSetModel.natEmbed lv))
    (hfv : ChoraEvalTerm ZFSetModel fc hf x env =
      baseObj ZFSetModel (ZFSetModel.natEmbed fv))
    (hkv : ChoraEvalTerm ZFSetModel k hk x env =
      baseObj ZFSetModel (ZFSetModel.natEmbed kv))
    (φ : SDMKFormula) (hvalid : sdMkValidAtLevel lv φ = true)
    (hws0 : SDMKFormula.WellScoped 0 0 φ = true)
    (hcode : fv = sdMkAstNat φ)
    (hS : SDMKClosed (cEnv ⟨0, by omega⟩)) :
    ChoraEvalWith ZFSetModel trPred (mkDefAtSF lvl fc k) h x env cEnv ↔
      ∀ z : ZFSet.{0}, SDMKEval lv φ (sdMkValidAtLevel_wellScoped hvalid)
        z Fin.elim0 Fin.elim0 ↔ z = vnNat.{0} kv := by
  unfold mkDefAtSF at h ⊢
  have hEx := wf_existsF_body h
  have hb := wf_andF_left hEx
  have hr1 := wf_andF_right hEx
  have hb2 := wf_andF_left hr1
  have hr2 := wf_andF_right hr1
  have hb3 := wf_andF_left hr2
  have hbody := wf_andF_right hr2
  rw [existsF_eval_canon ZFSetModel trPred _ h hEx x env cEnv]
  constructor
  · rintro ⟨E0, hE0⟩
    let env1 : Fin (dep + 1) → HigherObj ZFSetModel.Carrier := choraPushEnv E0 env
    have hv0 : WellScopedChoraTerm (dep + 1) (var 0) = true :=
      wellScoped_var (d := dep + 1) (k := 0) (by omega)
    have hvar0 : ChoraEvalTerm ZFSetModel (var 0) hv0 x env1 = E0 :=
      choraEvalTerm_var_zero ZFSetModel E0 x env _
    have hparts := (andF_eval_canon ZFSetModel trPred _ _ hEx hb hr1
      x env1 cEnv).1 hE0
    rw [andF_eval_canon ZFSetModel trPred _ _ hr1 hb2 hr2 x env1 cEnv] at hparts
    rw [andF_eval_canon ZFSetModel trPred _ _ hr2 hb3 hbody x env1 cEnv] at hparts
    have hb0W := isBlock1F_wellScoped hv0
    have hb0 := (choraEvalWith_cd_drop ZFSetModel trPred (isBlock1F (var 0))
      hb0W hb x env1 cEnv).1 hparts.1
    have hE1 : E0.1 = 1 := by
      have h := (isBlock1F_eval ZFSetModel trPred (var 0) hv0 hb0W
        x env1 Fin.elim0).1 hb0
      simpa only [hvar0] using h
    have hb2_0W := isLayer12LikeF_wellScoped hv0
    have hb2_0 := (choraEvalWith_cd_drop ZFSetModel trPred
      (isLayer12LikeF (var 0)) hb2_0W hb2 x env1 cEnv).1 hparts.2.1
    have hL : IsLayer12Like ZFSetModel E0 := by
      have h := (isLayer12LikeF_eval ZFSetModel trPred (var 0) hv0 hb2_0W
        x env1 Fin.elim0).1 hb2_0
      simpa only [hvar0] using h
    have hb3_0W := jointEnvEmptyF_wellScoped hv0
    have hb3_0 := (choraEvalWith_cd_drop ZFSetModel trPred
      (jointEnvEmptyF (var 0)) hb3_0W hb3 x env1 cEnv).1 hparts.2.2.1
    have hEmpty : JointEnvEmptySem ZFSetModel E0 := by
      have h := (jointEnvEmptyF_eval ZFSetModel trPred (var 0) hv0 hb3_0W
        x env1 Fin.elim0).1 hb3_0
      simpa only [hvar0] using h
    have hbodyE : ChoraEvalWith ZFSetModel trPred
        (mkDefBodyF (liftTerm 1 lvl) (liftTerm 1 fc) (liftTerm 1 k) (var 0))
        hbody x env1 cEnv := hparts.2.2.2
    have hlv1 : ChoraEvalTerm ZFSetModel (liftTerm 1 lvl)
        (wellScoped_liftTerm 1 hl) x env1 = baseObj ZFSetModel
          (ZFSetModel.natEmbed lv) := by
      rw [choraEvalTerm_liftTerm_succ ZFSetModel 0 lvl E0 x env _]
      rw [choraEvalTerm_liftTerm_zero_auto ZFSetModel lvl _ x env]
      exact hlv
    have hfv1 : ChoraEvalTerm ZFSetModel (liftTerm 1 fc)
        (wellScoped_liftTerm 1 hf) x env1 = baseObj ZFSetModel
          (ZFSetModel.natEmbed fv) := by
      rw [choraEvalTerm_liftTerm_succ ZFSetModel 0 fc E0 x env _]
      rw [choraEvalTerm_liftTerm_zero_auto ZFSetModel fc _ x env]
      exact hfv
    have hkv1 : ChoraEvalTerm ZFSetModel (liftTerm 1 k)
        (wellScoped_liftTerm 1 hk) x env1 = baseObj ZFSetModel
          (ZFSetModel.natEmbed kv) := by
      rw [choraEvalTerm_liftTerm_succ ZFSetModel 0 k E0 x env _]
      rw [choraEvalTerm_liftTerm_zero_auto ZFSetModel k _ x env]
      exact hkv
    exact (mkDefBodyF_eval trPred (liftTerm 1 lvl) (liftTerm 1 fc)
      (liftTerm 1 k) (var 0) (wellScoped_liftTerm 1 hl)
      (wellScoped_liftTerm 1 hf) (wellScoped_liftTerm 1 hk) hv0 hbody
      x env1 cEnv lv fv kv E0 hlv1 hfv1 hkv1 hvar0 φ hvalid hws0 hcode
      hS hE1 hL hEmpty).1 hbodyE
  · intro H
    let E0 : HigherObj ZFSetModel.Carrier :=
      jointEnvObj ZFSetModel Fin.elim0 Fin.elim0
    have hE1 : E0.1 = 1 := rfl
    have hL : IsLayer12Like ZFSetModel E0 :=
      isLayer12Like_jointEnvObj ZFSetModel Fin.elim0 Fin.elim0
    have hObj : JointObjMatchesExact ZFSetModel E0 Fin.elim0 :=
      jointObjMatchesExact_jointEnvObj ZFSetModel Fin.elim0 Fin.elim0
    have hEmpty : JointEnvEmptySem ZFSetModel E0 :=
      (jointEnvEmptySem_iff_matches ZFSetModel E0).1 hObj
    let env1 : Fin (dep + 1) → HigherObj ZFSetModel.Carrier :=
      choraPushEnv E0 env
    have hv0 : WellScopedChoraTerm (dep + 1) (var 0) = true :=
      wellScoped_var (d := dep + 1) (k := 0) (by omega)
    have hvar0 : ChoraEvalTerm ZFSetModel (var 0) hv0 x env1 = E0 :=
      choraEvalTerm_var_zero ZFSetModel E0 x env _
    have hlv1 : ChoraEvalTerm ZFSetModel (liftTerm 1 lvl)
        (wellScoped_liftTerm 1 hl) x env1 = baseObj ZFSetModel
          (ZFSetModel.natEmbed lv) := by
      rw [choraEvalTerm_liftTerm_succ ZFSetModel 0 lvl E0 x env _]
      rw [choraEvalTerm_liftTerm_zero_auto ZFSetModel lvl _ x env]
      exact hlv
    have hfv1 : ChoraEvalTerm ZFSetModel (liftTerm 1 fc)
        (wellScoped_liftTerm 1 hf) x env1 = baseObj ZFSetModel
          (ZFSetModel.natEmbed fv) := by
      rw [choraEvalTerm_liftTerm_succ ZFSetModel 0 fc E0 x env _]
      rw [choraEvalTerm_liftTerm_zero_auto ZFSetModel fc _ x env]
      exact hfv
    have hkv1 : ChoraEvalTerm ZFSetModel (liftTerm 1 k)
        (wellScoped_liftTerm 1 hk) x env1 = baseObj ZFSetModel
          (ZFSetModel.natEmbed kv) := by
      rw [choraEvalTerm_liftTerm_succ ZFSetModel 0 k E0 x env _]
      rw [choraEvalTerm_liftTerm_zero_auto ZFSetModel k _ x env]
      exact hkv
    have hbodyE : ChoraEvalWith ZFSetModel trPred
        (mkDefBodyF (liftTerm 1 lvl) (liftTerm 1 fc) (liftTerm 1 k) (var 0))
        hbody x env1 cEnv :=
      (mkDefBodyF_eval trPred (liftTerm 1 lvl) (liftTerm 1 fc)
        (liftTerm 1 k) (var 0) (wellScoped_liftTerm 1 hl)
        (wellScoped_liftTerm 1 hf) (wellScoped_liftTerm 1 hk) hv0 hbody
        x env1 cEnv lv fv kv E0 hlv1 hfv1 hkv1 hvar0 φ hvalid hws0 hcode
        hS hE1 hL hEmpty).2 H
    have hb0W := isBlock1F_wellScoped hv0
    have hb0 : ChoraEvalWith ZFSetModel trPred (isBlock1F (var 0)) hb0W
        x env1 Fin.elim0 := by
      apply (isBlock1F_eval ZFSetModel trPred (var 0) hv0 hb0W
        x env1 Fin.elim0).2
      simpa only [hvar0] using hE1
    have hb1 := (choraEvalWith_cd_drop ZFSetModel trPred
      (isBlock1F (var 0)) hb0W hb x env1 cEnv).2 hb0
    have hb2W := isLayer12LikeF_wellScoped hv0
    have hb20 : ChoraEvalWith ZFSetModel trPred (isLayer12LikeF (var 0))
        hb2W x env1 Fin.elim0 := by
      apply (isLayer12LikeF_eval ZFSetModel trPred (var 0) hv0 hb2W
        x env1 Fin.elim0).2
      simpa only [hvar0] using hL
    have hb21 := (choraEvalWith_cd_drop ZFSetModel trPred
      (isLayer12LikeF (var 0)) hb2W hb2 x env1 cEnv).2 hb20
    have hb3W := jointEnvEmptyF_wellScoped hv0
    have hb30 : ChoraEvalWith ZFSetModel trPred (jointEnvEmptyF (var 0))
        hb3W x env1 Fin.elim0 := by
      apply (jointEnvEmptyF_eval ZFSetModel trPred (var 0) hv0 hb3W
        x env1 Fin.elim0).2
      simpa only [hvar0] using hEmpty
    have hb31 := (choraEvalWith_cd_drop ZFSetModel trPred
      (jointEnvEmptyF (var 0)) hb3W hb3 x env1 cEnv).2 hb30
    have hparts : ChoraEvalWith ZFSetModel trPred
        (andF (isBlock1F (var 0))
          (andF (isLayer12LikeF (var 0))
            (andF (jointEnvEmptyF (var 0))
              (mkDefBodyF (liftTerm 1 lvl) (liftTerm 1 fc)
                (liftTerm 1 k) (var 0))))) hEx x env1 cEnv := by
      apply (andF_eval_canon ZFSetModel trPred _ _ hEx hb hr1
        x env1 cEnv).2
      refine ⟨hb1, ?_⟩
      apply (andF_eval_canon ZFSetModel trPred _ _ hr1 hb2 hr2 x env1 cEnv).2
      refine ⟨hb21, ?_⟩
      apply (andF_eval_canon ZFSetModel trPred _ _ hr2 hb3 hbody x env1 cEnv).2
      exact ⟨hb31, hbodyE⟩
    exact (existsF_eval_canon ZFSetModel trPred _ h hEx x env cEnv).2
      ⟨E0, hparts⟩
