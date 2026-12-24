/-
Copyright (c) 2026 Project Chora. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Project Chora
-/
module
public import Chora.MKSatAtomMCEval
/-! Object-language Tarski clause for MK negation. -/
set_option linter.style.longLine false
set_option linter.unusedSimpArgs false
set_option linter.style.multiGoal false
set_option linter.longDeclaration false
@[expose] public section
universe u
/-- Guard for the `.n` Tarski clause at eight bound variables. -/
def mkClauseNGuardF : ChoraFormula :=
  andF (stdNatF (var 7))
    (andF (baseF (var 5))
      (andF (stdNatF (var 6))
        (andF (stdNatF (var 3))
          (andF (stdNatF (var 2))
            (andF (stdNatF (var 1))
              (andF (isJointEnvOfDepthF (var 4) (var 3))
                (andF (wMkFormAtF true (var 6) (var 3) (var 2))
                  (andF (wMkFormAtF true (var 1) (var 3) (var 2))
                    (mkAstNatUnaryF 6 (var 1) (var 6))))))))))
/-- Body of the negation rule, before its eight outer quantifiers. -/
def mkClauseNBodyF : ChoraFormula :=
  impF mkClauseNGuardF
    (iffF (mkFormSatF (var 7) (var 6) (var 5) (var 4))
      (notF (mkFormSatF (var 7) (var 1) (var 5) (var 4))))
/-- Object-language Tarski clause for `.n`. -/
def mkClauseNRuleF : ChoraFormula :=
  wrap2F (wrap2F (wrap2F (wrap2F mkClauseNBodyF)))
theorem mkClauseNGuardF_wellScoped :
    WellScopedChora 8 0 mkClauseNGuardF = true := by decide
theorem mkClauseNBodyF_wellScoped :
    WellScopedChora 8 1 mkClauseNBodyF = true := by
  unfold mkClauseNBodyF
  apply impF_wellScoped
  · exact wellScopedChora_mono_cd (Nat.zero_le 1) mkClauseNGuardF_wellScoped
  apply iffF_wellScoped
  · exact mkFormSatF_wellScoped (wellScoped_var (d := 8) (k := 7) (by omega))
      (wellScoped_var (d := 8) (k := 6) (by omega))
      (wellScoped_var (d := 8) (k := 5) (by omega))
      (wellScoped_var (d := 8) (k := 4) (by omega))
  · apply notF_wellScoped
    exact mkFormSatF_wellScoped (wellScoped_var (d := 8) (k := 7) (by omega))
      (wellScoped_var (d := 8) (k := 1) (by omega))
      (wellScoped_var (d := 8) (k := 5) (by omega))
      (wellScoped_var (d := 8) (k := 4) (by omega))
theorem mkClauseNRuleF_wellScoped :
    WellScopedChora 0 1 mkClauseNRuleF = true := by
  unfold mkClauseNRuleF
  exact wrap2F4_wellScoped (by simpa only [Nat.zero_add] using mkClauseNBodyF_wellScoped)
theorem mkClauseNGuardF_noTr : noTr mkClauseNGuardF = true := by decide
theorem mkClauseNBodyF_noTr : noTr mkClauseNBodyF = true := by
  unfold mkClauseNBodyF
  apply impF_noTr
  · exact mkClauseNGuardF_noTr
  · apply iffF_noTr
    · exact mkFormSatF_noTr _ _ _ _
    · exact notF_noTr (mkFormSatF_noTr _ _ _ _)
theorem mkClauseNRuleF_noTr : noTr mkClauseNRuleF = true := by
  unfold mkClauseNRuleF
  exact forallF_noTr (forallF_noTr (forallF_noTr (forallF_noTr
    (forallF_noTr (forallF_noTr (forallF_noTr (forallF_noTr
      mkClauseNBodyF_noTr)))))))
theorem mkClauseNGuardF_len_le : mkClauseNGuardF.len ≤ 10 ^ 18 := by
  have h7 := stdNatF_len_le (var 7)
  have h5 := baseF_len_le (var 5)
  have h6 := stdNatF_len_le (var 6)
  have h3 := stdNatF_len_le (var 3)
  have h2 := stdNatF_len_le (var 2)
  have h1 := stdNatF_len_le (var 1)
  have hJ := isJointEnvOfDepthF_len_le (var 4) (var 3)
  have hW6 := wMkFormAtF_len_le true (var 6) (var 3) (var 2)
  have hW1 := wMkFormAtF_len_le true (var 1) (var 3) (var 2)
  have hU := mkAstNatUnaryF_len_le 6 (var 1) (var 6)
  simp only [var_len] at *
  unfold mkClauseNGuardF
  simp only [andF_len]
  omega
theorem mkClauseNBodyF_len_le : mkClauseNBodyF.len ≤ 10 ^ 19 := by
  have hG := mkClauseNGuardF_len_le
  have hSat := mkFormSatF_len_le (var 7) (var 6) (var 5) (var 4)
  have hSat1 := mkFormSatF_len_le (var 7) (var 1) (var 5) (var 4)
  simp only [var_len] at hSat hSat1
  unfold mkClauseNBodyF
  simp only [impF_len, iffF_len, notF_len]
  omega
theorem mkClauseNRuleF_len_le : mkClauseNRuleF.len ≤ 10 ^ 20 := by
  have hB := mkClauseNBodyF_len_le
  unfold mkClauseNRuleF wrap2F
  simp only [forallF_len]
  omega
theorem mkClauseNGuardF_eval_canon
    (trPred : HigherObj ZFSetModel.Carrier → HigherObj ZFSetModel.Carrier → Prop)
    (lvl fc ds dc : ℕ) (φ : SDMKFormula) (a : ZFSet.{0})
    (E : HigherObj ZFSetModel.Carrier) (senv : Fin ds → ZFSet.{0})
    (hws : SDMKFormula.WellScoped ds dc φ = true)
    (hfc : fc = sdMkAstNat (.n φ))
    (hE1 : E.1 = 1) (hL : IsLayer12Like ZFSetModel E)
    (hObj : JointObjMatchesExact ZFSetModel E senv)
    (x : HigherObj ZFSetModel.Carrier) (cEnv : Fin 0 → MetaClass ZFSetModel.Carrier)
    (hG : WellScopedChora 8 0 mkClauseNGuardF = true) :
    ChoraEvalWith ZFSetModel trPred mkClauseNGuardF hG x
      (mkClauseBinEnv8 lvl fc a E ds dc (sdMkAstNat φ) 0) cEnv := by
  let env8 := mkClauseBinEnv8 lvl fc a E ds dc (sdMkAstNat φ) 0
  have hV := mkClauseBinEnv8_evalVars lvl fc a E ds dc (sdMkAstNat φ) 0 x
  rcases hV with ⟨hv7, hv6, hv5, hv4, hv3, hv2, hv1, hv0⟩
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
    (wellScoped_var (d := 8) (k := 1) (by omega)) x env8 cEnv).2
    ⟨sdMkAstNat φ, hv1⟩
  have hEnvSem : IsJointEnvOfDepthSem ZFSetModel E ds :=
    (isJointEnvOfDepthSem_iff ZFSetModel E ds).2 ⟨hE1, hL, senv, hObj⟩
  have hJ := (isJointEnvOfDepthF_eval ZFSetModel trPred (var 4) (var 3)
    (wellScoped_var (d := 8) (k := 4) (by omega))
    (wellScoped_var (d := 8) (k := 3) (by omega))
    (isJointEnvOfDepthF_wellScoped
      (wellScoped_var (d := 8) (k := 4) (by omega))
      (wellScoped_var (d := 8) (k := 3) (by omega)))
    x env8 cEnv).2 ⟨ds, hv3, by simpa only [env8, hv4] using hEnvSem⟩
  have hW6 := (wMkFormAtF_eval_nat ZFSetModel trPred true (var 6) (var 3) (var 2)
    (wellScoped_var (d := 8) (k := 6) (by omega))
    (wellScoped_var (d := 8) (k := 3) (by omega))
    (wellScoped_var (d := 8) (k := 2) (by omega))
    (wMkFormAtF_wellScoped true
      (wellScoped_var (d := 8) (k := 6) (by omega))
      (wellScoped_var (d := 8) (k := 3) (by omega))
      (wellScoped_var (d := 8) (k := 2) (by omega)))
    x env8 cEnv fc ds dc hv6 hv3 hv2).2
    ⟨SDMKFormula.n φ, by simpa only [SDMKFormula.WellScoped] using hws, Or.inl rfl, hfc⟩
  have hW1 := (wMkFormAtF_eval_nat ZFSetModel trPred true (var 1) (var 3) (var 2)
    (wellScoped_var (d := 8) (k := 1) (by omega))
    (wellScoped_var (d := 8) (k := 3) (by omega))
    (wellScoped_var (d := 8) (k := 2) (by omega))
    (wMkFormAtF_wellScoped true
      (wellScoped_var (d := 8) (k := 1) (by omega))
      (wellScoped_var (d := 8) (k := 3) (by omega))
      (wellScoped_var (d := 8) (k := 2) (by omega)))
    x env8 cEnv (sdMkAstNat φ) ds dc hv1 hv3 hv2).2
    ⟨φ, hws, Or.inl rfl, rfl⟩
  have hCodeW : WellScopedChora 8 0
      (mkAstNatUnaryF 6 (var 1) (var 6)) = true := by decide
  have hCodeArith : fc = 1 + Nat.pair 6 (sdMkAstNat φ) := by
    rw [hfc]; simp
  have hCode := (mkAstNatUnaryF_eval trPred 6 (var 1) (var 6)
    (wellScoped_var (d := 8) (k := 1) (by omega))
    (wellScoped_var (d := 8) (k := 6) (by omega))
    hCodeW x env8 cEnv (sdMkAstNat φ) fc hv1 hv6).2 hCodeArith
  unfold mkClauseNGuardF at hG ⊢
  simp only [andF_eval ZFSetModel trPred]
  exact ⟨h7, h5, h6, h3, h2, h1, hJ, hW6, hW1, hCode⟩
theorem sdMkEval_cd_drop {trPred : HigherObj ZFSetModel.Carrier →
      HigherObj ZFSetModel.Carrier → Prop} {d cd : ℕ} (φ : ChoraFormula)
    (h0 : WellScopedChora d 0 φ = true)
    {h : WellScopedChora d cd φ = true} {x : HigherObj ZFSetModel.Carrier}
    {env : Fin d → HigherObj ZFSetModel.Carrier}
    {cEnv : Fin cd → MetaClass ZFSetModel.Carrier}
    (H : ChoraEvalWith ZFSetModel trPred φ h x env cEnv) :
    ChoraEvalWith ZFSetModel trPred φ h0 x env Fin.elim0 :=
  (choraEvalWith_cd_drop ZFSetModel trPred φ h0 h x env cEnv).1 H
theorem mkClauseNRuleF_eval
    (trPred : HigherObj ZFSetModel.Carrier → HigherObj ZFSetModel.Carrier → Prop)
    (h : WellScopedChora 0 1 mkClauseNRuleF = true)
    (x : HigherObj ZFSetModel.Carrier) (cEnv : Fin 1 → MetaClass ZFSetModel.Carrier) :
    ChoraEvalWith ZFSetModel trPred mkClauseNRuleF h x Fin.elim0 cEnv ↔
      SDMKClauseN (cEnv ⟨0, by omega⟩) := by
  let hB : WellScopedChora (0 + 8) 1 mkClauseNBodyF = true := mkClauseNBodyF_wellScoped
  unfold mkClauseNRuleF at h ⊢
  rw [wrap2F4_eval ZFSetModel trPred mkClauseNBodyF h hB x Fin.elim0 cEnv]
  constructor
  · intro H
    unfold SDMKClauseN
    intro lvl ds dc φ hws a senv cenv E hE1 hL hObj hCls
    let fc := sdMkAstNat (.n φ)
    let env8 := mkClauseBinEnv8 lvl fc a E ds dc (sdMkAstNat φ) 0
    let y1 : HigherObj ZFSetModel.Carrier := baseObj ZFSetModel (ZFSetModel.natEmbed lvl)
    let y2 : HigherObj ZFSetModel.Carrier := baseObj ZFSetModel (ZFSetModel.natEmbed fc)
    let y3 : HigherObj ZFSetModel.Carrier := baseObj ZFSetModel a
    let y4 : HigherObj ZFSetModel.Carrier := E
    let y5 : HigherObj ZFSetModel.Carrier := baseObj ZFSetModel (ZFSetModel.natEmbed ds)
    let y6 : HigherObj ZFSetModel.Carrier := baseObj ZFSetModel (ZFSetModel.natEmbed dc)
    let y7 : HigherObj ZFSetModel.Carrier :=
      baseObj ZFSetModel (ZFSetModel.natEmbed (sdMkAstNat φ))
    let y8 : HigherObj ZFSetModel.Carrier := baseObj ZFSetModel (ZFSetModel.natEmbed 0)
    have hBody := H y1 y2 y3 y4 y5 y6 y7 y8
    change ChoraEvalWith ZFSetModel trPred mkClauseNBodyF hB x env8 cEnv at hBody
    have hG := mkClauseNGuardF_eval_canon trPred lvl fc ds dc φ a E senv hws rfl
      hE1 hL hObj x Fin.elim0 mkClauseNGuardF_wellScoped
    have hG1 : WellScopedChora (0 + 8) 1 mkClauseNGuardF = true :=
      wellScopedChora_mono_cd (Nat.zero_le 1) mkClauseNGuardF_wellScoped
    have hGuard1 : ChoraEvalWith ZFSetModel trPred mkClauseNGuardF hG1 x env8 cEnv :=
      (choraEvalWith_cEnv_agree ZFSetModel trPred (Nat.zero_le 1) mkClauseNGuardF
        mkClauseNGuardF_wellScoped hG1 x env8 Fin.elim0 cEnv
        (fun i => Fin.elim0 i)).1 hG
    have hBodyW : WellScopedChora (0 + 8) 1
        (impF mkClauseNGuardF
          (iffF (mkFormSatF (var 7) (var 6) (var 5) (var 4))
            (notF (mkFormSatF (var 7) (var 1) (var 5) (var 4))))) = true := by
      simpa only [mkClauseNBodyF] using hB
    have hIffW := wf_impF_right hB
    have hBody' := hBody
    unfold mkClauseNBodyF at hBody'
    rw [impF_eval_canon ZFSetModel trPred mkClauseNGuardF
      (iffF (mkFormSatF (var 7) (var 6) (var 5) (var 4))
        (notF (mkFormSatF (var 7) (var 1) (var 5) (var 4))))
      hBodyW hG1 hIffW x env8 cEnv] at hBody'
    have hIffE := hBody' hGuard1
    rcases mkClauseBinEnv8_evalVars lvl fc a E ds dc (sdMkAstNat φ) 0 x with
      ⟨hV7, hV6, hV5, hV4, hV3, hV2, hV1, hV0⟩
    have hSatW := mkFormSatF_wellScoped
      (wellScoped_var (d := 8) (k := 7) (by omega))
      (wellScoped_var (d := 8) (k := 6) (by omega))
      (wellScoped_var (d := 8) (k := 5) (by omega))
      (wellScoped_var (d := 8) (k := 4) (by omega))
    have hSat1W := mkFormSatF_wellScoped
      (wellScoped_var (d := 8) (k := 7) (by omega))
      (wellScoped_var (d := 8) (k := 1) (by omega))
      (wellScoped_var (d := 8) (k := 5) (by omega))
      (wellScoped_var (d := 8) (k := 4) (by omega))
    rw [iffF_eval ZFSetModel trPred _ _ hIffW x env8 cEnv] at hIffE
    have hSatEq := mkFormSatF_eval ZFSetModel trPred (var 7) (var 6) (var 5) (var 4)
      (wellScoped_var (d := 8) (k := 7) (by omega))
      (wellScoped_var (d := 8) (k := 6) (by omega))
      (wellScoped_var (d := 8) (k := 5) (by omega))
      (wellScoped_var (d := 8) (k := 4) (by omega))
      hSatW x env8 cEnv lvl fc a hV7 hV6 hV5
    rw [hV4] at hSatEq
    have hSat1Eq := mkFormSatF_eval ZFSetModel trPred (var 7) (var 1) (var 5) (var 4)
      (wellScoped_var (d := 8) (k := 7) (by omega))
      (wellScoped_var (d := 8) (k := 1) (by omega))
      (wellScoped_var (d := 8) (k := 5) (by omega))
      (wellScoped_var (d := 8) (k := 4) (by omega))
      hSat1W x env8 cEnv lvl (sdMkAstNat φ) a hV7 hV1 hV5
    rw [hV4] at hSat1Eq
    rw [notF_eval ZFSetModel trPred
      (mkFormSatF (var 7) (var 1) (var 5) (var 4)) _ x env8 cEnv] at hIffE
    rw [hSatEq, hSat1Eq] at hIffE
    exact hIffE
  · intro HS y1 y2 y3 y4 y5 y6 y7 y8
    let envA : Fin 8 → HigherObj ZFSetModel.Carrier :=
      choraPushEnv y8 (choraPushEnv y7 (choraPushEnv y6 (choraPushEnv y5
        (choraPushEnv y4 (choraPushEnv y3 (choraPushEnv y2
          (choraPushEnv y1 Fin.elim0)))))))
    have hBV := hB
    unfold mkClauseNBodyF at hBV ⊢
    have hG1u : WellScopedChora (0 + 8) 1 mkClauseNGuardF = true :=
      wellScopedChora_mono_cd (Nat.zero_le 1) mkClauseNGuardF_wellScoped
    rw [impF_eval_canon ZFSetModel trPred mkClauseNGuardF
      (iffF (mkFormSatF (var 7) (var 6) (var 5) (var 4))
        (notF (mkFormSatF (var 7) (var 1) (var 5) (var 4))))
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
        (wellScoped_var (d := 8) (by omega)) x envA = y8 := by
      simp only [envA, choraEvalTerm_var_zero, choraEvalTerm_var_succ_auto]
    have hGuard' := hGuard
    unfold mkClauseNGuardF at hGuard' hG1u
    simp only [andF_eval ZFSetModel trPred] at hGuard'
    rcases hGuard' with ⟨hLvl, hBase, hFc, hDs, hDc, hChild, hJoint,
      hWFc, hWChild, hCode⟩
    have h7_0 : WellScopedChora 8 0 (stdNatF (var 7)) = true :=
      stdNatF_wellScoped (wellScoped_var (d := 8) (k := 7) (by omega))
    have h5_0 : WellScopedChora 8 0 (baseF (var 5)) = true :=
      baseF_wellScoped (wellScoped_var (d := 8) (k := 5) (by omega))
    have h6_0 : WellScopedChora 8 0 (stdNatF (var 6)) = true :=
      stdNatF_wellScoped (wellScoped_var (d := 8) (k := 6) (by omega))
    have h3_0 : WellScopedChora 8 0 (stdNatF (var 3)) = true :=
      stdNatF_wellScoped (wellScoped_var (d := 8) (k := 3) (by omega))
    have h2_0 : WellScopedChora 8 0 (stdNatF (var 2)) = true :=
      stdNatF_wellScoped (wellScoped_var (d := 8) (k := 2) (by omega))
    have h1_0 : WellScopedChora 8 0 (stdNatF (var 1)) = true :=
      stdNatF_wellScoped (wellScoped_var (d := 8) (k := 1) (by omega))
    have hJ_0 : WellScopedChora 8 0 (isJointEnvOfDepthF (var 4) (var 3)) = true :=
      isJointEnvOfDepthF_wellScoped
        (wellScoped_var (d := 8) (k := 4) (by omega))
        (wellScoped_var (d := 8) (k := 3) (by omega))
    have hW6_0 : WellScopedChora 8 0
        (wMkFormAtF true (var 6) (var 3) (var 2)) = true :=
      wMkFormAtF_wellScoped true
        (wellScoped_var (d := 8) (k := 6) (by omega))
        (wellScoped_var (d := 8) (k := 3) (by omega))
        (wellScoped_var (d := 8) (k := 2) (by omega))
    have hW1_0 : WellScopedChora 8 0
        (wMkFormAtF true (var 1) (var 3) (var 2)) = true :=
      wMkFormAtF_wellScoped true
        (wellScoped_var (d := 8) (k := 1) (by omega))
        (wellScoped_var (d := 8) (k := 3) (by omega))
        (wellScoped_var (d := 8) (k := 2) (by omega))
    have hC_0 : WellScopedChora 8 0
        (mkAstNatUnaryF 6 (var 1) (var 6)) = true := by decide
    have hLvl0 := sdMkEval_cd_drop (stdNatF (var 7)) h7_0 hLvl
    have hBase0 := sdMkEval_cd_drop (baseF (var 5)) h5_0 hBase
    have hFc0 := sdMkEval_cd_drop (stdNatF (var 6)) h6_0 hFc
    have hDs0 := sdMkEval_cd_drop (stdNatF (var 3)) h3_0 hDs
    have hDc0 := sdMkEval_cd_drop (stdNatF (var 2)) h2_0 hDc
    have hChild0 := sdMkEval_cd_drop (stdNatF (var 1)) h1_0 hChild
    have hJoint0 := sdMkEval_cd_drop (isJointEnvOfDepthF (var 4) (var 3)) hJ_0 hJoint
    have hWFc0 := sdMkEval_cd_drop (wMkFormAtF true (var 6) (var 3) (var 2)) hW6_0 hWFc
    have hWCh0 := sdMkEval_cd_drop (wMkFormAtF true (var 1) (var 3) (var 2)) hW1_0 hWChild
    have hCode0 := sdMkEval_cd_drop (mkAstNatUnaryF 6 (var 1) (var 6)) hC_0 hCode
    rcases (stdNatF_eval ZFSetModel trPred (var 7) h7_0
      (wellScoped_var (d := 8) (k := 7) (by omega)) x envA Fin.elim0).1 hLvl0 with
      ⟨lv, hlvE⟩
    have hy1 : y1 = baseObj ZFSetModel (ZFSetModel.natEmbed lv) := by
      rw [← hV7]; exact hlvE
    have hbase5 : y3.1 = 0 := by
      have hb := (baseF_eval ZFSetModel trPred (var 5) h5_0
        (wellScoped_var (d := 8) (k := 5) (by omega)) x envA Fin.elim0).1 hBase0
      simpa only [hV5] using hb
    rcases exists_baseObj_eq_of_block0 hbase5 with ⟨av, rfl⟩
    rcases (stdNatF_eval ZFSetModel trPred (var 6) h6_0
      (wellScoped_var (d := 8) (k := 6) (by omega)) x envA Fin.elim0).1 hFc0 with
      ⟨fcv, hfcvE⟩
    have hy2 : y2 = baseObj ZFSetModel (ZFSetModel.natEmbed fcv) := by
      rw [← hV6]; exact hfcvE
    rcases (stdNatF_eval ZFSetModel trPred (var 3) h3_0
      (wellScoped_var (d := 8) (k := 3) (by omega)) x envA Fin.elim0).1 hDs0 with
      ⟨dsv, hdsvE⟩
    have hy5 : y5 = baseObj ZFSetModel (ZFSetModel.natEmbed dsv) := by
      rw [← hV3]; exact hdsvE
    rcases (stdNatF_eval ZFSetModel trPred (var 2) h2_0
      (wellScoped_var (d := 8) (k := 2) (by omega)) x envA Fin.elim0).1 hDc0 with
      ⟨dcv, hdcvE⟩
    have hy6 : y6 = baseObj ZFSetModel (ZFSetModel.natEmbed dcv) := by
      rw [← hV2]; exact hdcvE
    rcases (stdNatF_eval ZFSetModel trPred (var 1) h1_0
      (wellScoped_var (d := 8) (k := 1) (by omega)) x envA Fin.elim0).1 hChild0 with
      ⟨chv, hchvE⟩
    have hy7 : y7 = baseObj ZFSetModel (ZFSetModel.natEmbed chv) := by
      rw [← hV1]; exact hchvE
    rcases (isJointEnvOfDepthF_eval ZFSetModel trPred (var 4) (var 3)
      (wellScoped_var (d := 8) (k := 4) (by omega))
      (wellScoped_var (d := 8) (k := 3) (by omega)) hJ_0 x envA Fin.elim0).1 hJoint0 with
      ⟨d'', hd''E, hEnvSem⟩
    have hd''ds : d'' = dsv := by
      rw [hV3] at hd''E
      exact ZFSetModel.natEmbed_inj (baseObj_injective ZFSetModel (hd''E.symm.trans hdsvE))
    cases hd''ds
    rw [hV4] at hEnvSem
    rcases (isJointEnvOfDepthSem_iff ZFSetModel y4 dsv).1 hEnvSem with
      ⟨hE1, hL, senv0, hObj0⟩
    rcases (wMkFormAtF_eval_nat ZFSetModel trPred true (var 6) (var 3) (var 2)
      (wellScoped_var (d := 8) (k := 6) (by omega))
      (wellScoped_var (d := 8) (k := 3) (by omega))
      (wellScoped_var (d := 8) (k := 2) (by omega)) hW6_0 x envA Fin.elim0
      fcv dsv dcv (hV6.trans hy2) (hV3.trans hdsvE) (hV2.trans hdcvE)).1 hWFc0 with
      ⟨ψ1, hws1, _hno1, hfc1⟩
    rcases (wMkFormAtF_eval_nat ZFSetModel trPred true (var 1) (var 3) (var 2)
      (wellScoped_var (d := 8) (k := 1) (by omega))
      (wellScoped_var (d := 8) (k := 3) (by omega))
      (wellScoped_var (d := 8) (k := 2) (by omega)) hW1_0 x envA Fin.elim0
      chv dsv dcv (hV1.trans hy7) (hV3.trans hdsvE) (hV2.trans hdcvE)).1 hWCh0 with
      ⟨ψ2, hws2, _hno2, hφc2⟩
    have hCodeArith : fcv = 1 + Nat.pair 6 chv :=
      (mkAstNatUnaryF_eval trPred 6 (var 1) (var 6)
        (wellScoped_var (d := 8) (k := 1) (by omega))
        (wellScoped_var (d := 8) (k := 6) (by omega)) hC_0 x envA Fin.elim0
        chv fcv (hV1.trans hy7) (hV6.trans hy2)).1 hCode0
    have hψeq : ψ1 = SDMKFormula.n ψ2 := by
      apply sdMkAstNat_injective
      rw [← hfc1, hCodeArith, sdMkAstNat_n, hφc2]
    have hSatW := mkFormSatF_wellScoped
      (wellScoped_var (d := 8) (k := 7) (by omega))
      (wellScoped_var (d := 8) (k := 6) (by omega))
      (wellScoped_var (d := 8) (k := 5) (by omega))
      (wellScoped_var (d := 8) (k := 4) (by omega))
    have hSat1W := mkFormSatF_wellScoped
      (wellScoped_var (d := 8) (k := 7) (by omega))
      (wellScoped_var (d := 8) (k := 1) (by omega))
      (wellScoped_var (d := 8) (k := 5) (by omega))
      (wellScoped_var (d := 8) (k := 4) (by omega))
    rw [iffF_eval ZFSetModel trPred _ _ (wf_impF_right hB) x envA cEnv]
    rw [notF_eval ZFSetModel trPred
      (mkFormSatF (var 7) (var 1) (var 5) (var 4)) _ x envA cEnv]
    have hSatEq := mkFormSatF_eval ZFSetModel trPred (var 7) (var 6) (var 5) (var 4)
      (wellScoped_var (d := 8) (k := 7) (by omega))
      (wellScoped_var (d := 8) (k := 6) (by omega))
      (wellScoped_var (d := 8) (k := 5) (by omega))
      (wellScoped_var (d := 8) (k := 4) (by omega))
      hSatW x envA cEnv lv fcv av (hV7.trans hy1) (hV6.trans hy2) hV5
    rw [hV4] at hSatEq
    have hSat1Eq := mkFormSatF_eval ZFSetModel trPred (var 7) (var 1) (var 5) (var 4)
      (wellScoped_var (d := 8) (k := 7) (by omega))
      (wellScoped_var (d := 8) (k := 1) (by omega))
      (wellScoped_var (d := 8) (k := 5) (by omega))
      (wellScoped_var (d := 8) (k := 4) (by omega))
      hSat1W x envA cEnv lv chv av (hV7.trans hy1) (hV1.trans hy7) hV5
    rw [hV4] at hSat1Eq
    rw [hSatEq, hSat1Eq]
    have hSem := HS lv dsv dcv ψ2 hws2 av senv0 (clsEnvOf ZFSetModel y4 dcv) y4
      hE1 hL hObj0 (jointClsMatchesExact_clsEnvOf ZFSetModel y4 dcv)
    simpa only [hfc1, hψeq, hφc2] using hSem
