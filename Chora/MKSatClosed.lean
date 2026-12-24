/-
Copyright (c) 2026 Project Chora. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Project Chora
-/
module

public import Chora.MKSatSemAux

/-!
# Closure of the canonical MK satisfaction metaclass

Each of the nine Tarski clauses is obtained from the semantic unfoldings
already established for the canonical metaclass.  The two quantifier clauses
use the explicit pushed environments of `MKSatPush`.
-/

set_option linter.style.longLine false
set_option linter.unusedSimpArgs false
set_option linter.style.multiGoal false
set_option linter.longDeclaration false
@[expose] public section

universe u

private theorem sdMkClauseE : SDMKClauseE sdMkSatMetaClass := by
  intro lvl ds dc u v a senv cenv E hleU hleV hE1 hL hObj hCls
  have hws : SDMKFormula.WellScoped ds dc
      (SDMKFormula.e (sdVarOfNat u) (sdVarOfNat v)) = true := by
    simp only [SDMKFormula.WellScoped, Bool.and_eq_true]
    exact ⟨sdVarOfNat_wellScoped hleU, sdVarOfNat_wellScoped hleV⟩
  rw [mkFormSatSem_sdMkSatMetaClass_iff lvl _ hws a senv cenv E hE1 hL hObj hCls]
  rw [sdMkEval_eq_with lvl _ hws a senv cenv]
  simp only [SDMKEvalWith]
  have hU := mkVarEvalSem_sdVarOfNat_iff u hleU a senv E hObj
  have hV := mkVarEvalSem_sdVarOfNat_iff v hleV a senv E hObj
  constructor
  · intro hval
    exact ⟨sdEvalVar (sdVarOfNat u) (sdVarOfNat_wellScoped hleU) a senv,
      sdEvalVar (sdVarOfNat v) (sdVarOfNat_wellScoped hleV) a senv,
      (hU _).2 rfl, (hV _).2 rfl, hval⟩
  · rintro ⟨v₁, v₂, h₁, h₂, h₁₂⟩
    have e₁ := (hU v₁).1 h₁
    have e₂ := (hV v₂).1 h₂
    exact e₁.trans (h₁₂.trans e₂.symm)

private theorem sdMkClauseM : SDMKClauseM sdMkSatMetaClass := by
  intro lvl ds dc u v a senv cenv E hleU hleV hE1 hL hObj hCls
  have hws : SDMKFormula.WellScoped ds dc
      (SDMKFormula.m (sdVarOfNat u) (sdVarOfNat v)) = true := by
    simp only [SDMKFormula.WellScoped, Bool.and_eq_true]
    exact ⟨sdVarOfNat_wellScoped hleU, sdVarOfNat_wellScoped hleV⟩
  rw [mkFormSatSem_sdMkSatMetaClass_iff lvl _ hws a senv cenv E hE1 hL hObj hCls]
  rw [sdMkEval_eq_with lvl _ hws a senv cenv]
  simp only [SDMKEvalWith]
  have hU := mkVarEvalSem_sdVarOfNat_iff u hleU a senv E hObj
  have hV := mkVarEvalSem_sdVarOfNat_iff v hleV a senv E hObj
  constructor
  · intro hmem
    refine ⟨sdEvalVar (sdVarOfNat u) (sdVarOfNat_wellScoped hleU) a senv,
      sdEvalVar (sdVarOfNat v) (sdVarOfNat_wellScoped hleV) a senv,
      (hU _).2 rfl, (hV _).2 rfl, ?_⟩
    exact hmem
  · rintro ⟨v₁, v₂, h₁, h₂, h₁₂⟩
    have e₁ := (hU v₁).1 h₁
    have e₂ := (hV v₂).1 h₂
    rw [e₁, e₂]
    exact h₁₂

private theorem sdMkClauseMC : SDMKClauseMC sdMkSatMetaClass := by
  intro lvl ds dc cIdx u a senv cenv E hleU hlt hE1 hL hObj hCls
  have hws : SDMKFormula.WellScoped ds dc
      (SDMKFormula.mc (sdVarOfNat u) (SDIdx.ofNat cIdx)) = true := by
    simp only [SDMKFormula.WellScoped, Bool.and_eq_true, decide_eq_true_eq,
      SDIdx.toNat_ofNat]
    exact ⟨sdVarOfNat_wellScoped hleU, hlt⟩
  rw [mkFormSatSem_sdMkSatMetaClass_iff lvl _ hws a senv cenv E hE1 hL hObj hCls]
  rw [sdMkEval_eq_with lvl _ hws a senv cenv]
  simp only [SDMKEvalWith, SDIdx.toNat_ofNat]
  have hU := mkVarEvalSem_sdVarOfNat_iff u hleU a senv E hObj
  constructor
  · intro hcf
    have hc : cenv ⟨cIdx, hlt⟩
        (sdEvalVar (sdVarOfNat u) (sdVarOfNat_wellScoped hleU) a senv) := by
      simpa only using hcf
    exact ⟨sdEvalVar (sdVarOfNat u) (sdVarOfNat_wellScoped hleU) a senv,
      (hU _).2 rfl,
      (hCls ⟨cIdx, hlt⟩
        (sdEvalVar (sdVarOfNat u) (sdVarOfNat_wellScoped hleU) a senv)).2 hc⟩
  · rintro ⟨val, hv, hlook⟩
    have e := (hU val).1 hv
    have hc := (hCls ⟨cIdx, hlt⟩ val).1 hlook
    simpa only [e] using hc

private theorem sdMkClauseTrZero : SDMKClauseTrZero sdMkSatMetaClass := by
  intro lvl ds dc u v a senv cenv E hlvl hleU hleV hE1 hL hObj hCls
  subst lvl
  have hws : SDMKFormula.WellScoped ds dc
      (SDMKFormula.tr (sdVarOfNat u) (sdVarOfNat v)) = true := by
    simp only [SDMKFormula.WellScoped, Bool.and_eq_true]
    exact ⟨sdVarOfNat_wellScoped hleU, sdVarOfNat_wellScoped hleV⟩
  rw [mkFormSatSem_sdMkSatMetaClass_iff 0 _ hws a senv cenv E hE1 hL hObj hCls]
  rw [sdMkEval_eq_with 0 _ hws a senv cenv]
  simp only [SDMKEvalWith, sdMkTrPred]
  intro h
  exact h

private theorem sdMkClauseTrSucc : SDMKClauseTrSucc sdMkSatMetaClass := by
  intro lvl ds dc u v a senv cenv E hne hleU hleV hE1 hL hObj hCls
  have hws : SDMKFormula.WellScoped ds dc
      (SDMKFormula.tr (sdVarOfNat u) (sdVarOfNat v)) = true := by
    simp only [SDMKFormula.WellScoped, Bool.and_eq_true]
    exact ⟨sdVarOfNat_wellScoped hleU, sdVarOfNat_wellScoped hleV⟩
  rw [mkFormSatSem_sdMkSatMetaClass_iff lvl _ hws a senv cenv E hE1 hL hObj hCls]
  cases lvl with
  | zero => exact absurd rfl hne
  | succ m =>
      rw [sdMkEval_eq_with (m + 1) _ hws a senv cenv]
      simp only [SDMKEvalWith, sdMkTrPred]
      have hU := mkVarEvalSem_sdVarOfNat_iff u hleU a senv E hObj
      have hV := mkVarEvalSem_sdVarOfNat_iff v hleV a senv E hObj
      constructor
      · rintro ⟨ψ, hvalid, hcode, hev⟩
        let E0 : HigherObj ZFSetModel.Carrier :=
          jointEnvObj ZFSetModel Fin.elim0 Fin.elim0
        have hb0 : E0.1 = 1 := jointEnvObj_block1 ZFSetModel Fin.elim0 Fin.elim0
        have hl0 : IsLayer12Like ZFSetModel E0 :=
          isLayer12Like_jointEnvObj ZFSetModel Fin.elim0 Fin.elim0
        have hObj0 : JointObjMatchesExact ZFSetModel E0 Fin.elim0 :=
          jointObjMatchesExact_jointEnvObj ZFSetModel Fin.elim0 Fin.elim0
        have hempty : JointEnvEmptySem ZFSetModel E0 :=
          (jointEnvEmptySem_iff_matches ZFSetModel E0).1 hObj0
        have hCls0 : JointClsMatchesExact ZFSetModel E0 Fin.elim0 := by
          intro j z
          exact Fin.elim0 j
        have hmk := (mkFormSatSem_sdMkSatMetaClass_iff m ψ
          (sdMkValidAtLevel_wellScoped hvalid)
          (sdEvalVar (sdVarOfNat v) (sdVarOfNat_wellScoped hleV) a senv)
          Fin.elim0 Fin.elim0 E0 hb0 hl0 hObj0 hCls0).2 hev
        exact ⟨sdEvalVar (sdVarOfNat u) (sdVarOfNat_wellScoped hleU) a senv,
          sdEvalVar (sdVarOfNat v) (sdVarOfNat_wellScoped hleV) a senv,
          (hU _).2 rfl, (hV _).2 rfl, ψ, hvalid, E0, hb0, hl0, hempty,
          hcode, hmk⟩
      · rintro ⟨uVal, vVal, huVal, hvVal, ψ, hvalid, E0, hb0, hl0,
          hempty, hcode, hmk⟩
        have hdu : sdEvalVar (sdVarOfNat u) (sdVarOfNat_wellScoped hleU) a senv = uVal :=
          (hU uVal).1 huVal
        have hdv : sdEvalVar (sdVarOfNat v) (sdVarOfNat_wellScoped hleV) a senv = vVal :=
          (hV vVal).1 hvVal
        have hObj0 : JointObjMatchesExact ZFSetModel E0 Fin.elim0 :=
          (jointEnvEmptySem_iff_matches ZFSetModel E0).2 hempty
        have hCls0 : JointClsMatchesExact ZFSetModel E0 Fin.elim0 := by
          intro j z
          exact Fin.elim0 j
        have hev := (mkFormSatSem_sdMkSatMetaClass_iff m ψ
          (sdMkValidAtLevel_wellScoped hvalid) vVal Fin.elim0 Fin.elim0
          E0 hb0 hl0 hObj0 hCls0).1 hmk
        rw [← hdv] at hev
        exact ⟨ψ, hvalid, hdu.trans hcode, hev⟩

private theorem sdMkClauseN : SDMKClauseN sdMkSatMetaClass := by
  intro lvl ds dc φ hws a senv cenv E hE1 hL hObj hCls
  rw [mkFormSatSem_sdMkSatMetaClass_iff lvl (.n φ) hws a senv cenv E hE1 hL hObj hCls]
  rw [sdMkEval_eq_with lvl (.n φ) hws a senv cenv]
  simp only [SDMKEvalWith]
  have hcov := sdMkEvalWith_sdMkTrPred_iff lvl φ hws hws a senv cenv
  exact not_congr (hcov.trans
    (mkFormSatSem_sdMkSatMetaClass_iff lvl φ hws a senv cenv E hE1 hL hObj hCls).symm)

private theorem sdMkClauseC : SDMKClauseC sdMkSatMetaClass := by
  intro lvl ds dc φ ψ hwsφ hwsψ a senv cenv E hE1 hL hObj hCls
  have hws : SDMKFormula.WellScoped ds dc (SDMKFormula.c φ ψ) = true := by
    simp only [SDMKFormula.WellScoped, Bool.and_eq_true]
    exact ⟨hwsφ, hwsψ⟩
  rw [mkFormSatSem_sdMkSatMetaClass_iff lvl (.c φ ψ) hws a senv cenv E hE1 hL hObj hCls]
  rw [sdMkEval_eq_with lvl (.c φ ψ) hws a senv cenv]
  simp only [SDMKEvalWith]
  have hcovφ := sdMkEvalWith_sdMkTrPred_iff lvl φ hwsφ hwsφ a senv cenv
  have hcovψ := sdMkEvalWith_sdMkTrPred_iff lvl ψ hwsψ hwsψ a senv cenv
  exact and_congr
    (hcovφ.trans
      (mkFormSatSem_sdMkSatMetaClass_iff lvl φ hwsφ a senv cenv E hE1 hL hObj hCls).symm)
    (hcovψ.trans
      (mkFormSatSem_sdMkSatMetaClass_iff lvl ψ hwsψ a senv cenv E hE1 hL hObj hCls).symm)

private theorem sdMkClauseQ : SDMKClauseQ sdMkSatMetaClass := by
  intro lvl ds dc φ hws a senv cenv E hE1 hL hObj hCls
  rw [mkFormSatSem_sdMkSatMetaClass_iff lvl (.q φ) hws a senv cenv E hE1 hL hObj hCls]
  rw [sdMkEval_eq_with lvl (.q φ) hws a senv cenv]
  simp only [SDMKEvalWith]
  apply exists_congr
  intro y
  have hcov := sdMkEvalWith_sdMkTrPred_iff lvl φ hws hws a (sdPushEnv y senv) cenv
  constructor
  · intro hWith
    have heval := hcov.1 hWith
    rcases exists_jointPushObj ZFSetModel E y with ⟨E', hb, hl, hp⟩
    have hObj' : JointObjMatchesExact ZFSetModel E' (sdPushEnv y senv) :=
      jointPushObjSem_matches ZFSetModel hp hObj
    have hCls' := jointPushObj_clsMatches hp hCls
    have hmk := (mkFormSatSem_sdMkSatMetaClass_iff lvl φ hws
      a (sdPushEnv y senv) cenv E' hb hl hObj' hCls').2 heval
    exact ⟨E', hb, hl, hp, hmk⟩
  · rintro ⟨E', hb, hl, hp, hmk⟩
    have hObj' : JointObjMatchesExact ZFSetModel E' (sdPushEnv y senv) :=
      jointPushObjSem_matches ZFSetModel hp hObj
    have hCls' := jointPushObj_clsMatches hp hCls
    have heval := (mkFormSatSem_sdMkSatMetaClass_iff lvl φ hws
      a (sdPushEnv y senv) cenv E' hb hl hObj' hCls').1 hmk
    exact hcov.2 heval

private theorem sdMkClauseQC : SDMKClauseQC sdMkSatMetaClass := by
  intro lvl ds dc φ hws a senv cenv E hE1 hL hObj hCls
  rw [mkFormSatSem_sdMkSatMetaClass_iff lvl (.qc φ) hws a senv cenv E hE1 hL hObj hCls]
  rw [sdMkEval_eq_with lvl (.qc φ) hws a senv cenv]
  simp only [SDMKEvalWith]
  apply exists_congr
  intro X
  have hcov := sdMkEvalWith_sdMkTrPred_iff lvl φ hws hws a senv (sdPushClassEnv X cenv)
  constructor
  · intro hWith
    have heval := hcov.1 hWith
    rcases exists_jointPushCls ZFSetModel E (mkClassObj ZFSetModel X) with
      ⟨E', hb, hl, hp⟩
    have hObj' : JointObjMatchesExact ZFSetModel E' senv :=
      jointPushCls_objMatches_any ZFSetModel hp hObj
    have hCls' := jointPushCls_clsMatches hp hCls
    have hmk := (mkFormSatSem_sdMkSatMetaClass_iff lvl φ hws
      a senv (sdPushClassEnv X cenv) E' hb hl hObj' hCls').2 heval
    exact ⟨E', hb, hl, hp, hmk⟩
  · rintro ⟨E', hb, hl, hp, hmk⟩
    have hObj' : JointObjMatchesExact ZFSetModel E' senv :=
      jointPushCls_objMatches_any ZFSetModel hp hObj
    have hCls' := jointPushCls_clsMatches hp hCls
    have heval := (mkFormSatSem_sdMkSatMetaClass_iff lvl φ hws
      a senv (sdPushClassEnv X cenv) E' hb hl hObj' hCls').1 hmk
    exact hcov.2 heval

/-- The canonical satisfaction metaclass satisfies all nine closure clauses. -/
theorem sdMkClosed_sdMkSatMetaClass : SDMKClosed sdMkSatMetaClass :=
  ⟨sdMkClauseE, sdMkClauseM, sdMkClauseMC, sdMkClauseTrZero,
    sdMkClauseTrSucc, sdMkClauseN, sdMkClauseC, sdMkClauseQ, sdMkClauseQC⟩
