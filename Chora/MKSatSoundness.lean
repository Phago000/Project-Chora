/-
Copyright (c) 2026 Project Chora. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Project Chora
-/
module

public import Chora.MKSatClosed

/-!
# Soundness of the canonical MK satisfaction metaclass

The proof is an outer induction on the level and an inner structural induction
on the formula.  The nine closure clauses of a closed satisfaction metaclass
are unfolded directly, and the quantifier clauses use the pushed joint
environments of `MKSatPush`.
-/

set_option linter.style.longLine false
set_option linter.unusedSimpArgs false
set_option linter.style.multiGoal false
set_option linter.longDeclaration false
@[expose] public section

universe u
private theorem sdMkSat_unique_structural
    (S : MetaClass ZFSetModel.Carrier) (hS : SDMKClosed S) (lvl : ℕ)
    (ihPrev : lvl ≠ 0 → ∀ {ds dc : ℕ} (φ : SDMKFormula)
      (hws : SDMKFormula.WellScoped ds dc φ = true)
      (a : ZFSet.{0}) (senv : Fin ds → ZFSet.{0})
      (cenv : Fin dc → (ZFSet.{0} → Prop))
      (E : HigherObj ZFSetModel.Carrier),
      E.1 = 1 → IsLayer12Like ZFSetModel E →
      JointObjMatchesExact ZFSetModel E senv →
      JointClsMatchesExact ZFSetModel E cenv →
      (MKFormSatSem ZFSetModel S (lvl - 1) (sdMkAstNat φ) a E ↔
        SDMKEval (lvl - 1) φ hws a senv cenv)) :
    ∀ {ds dc : ℕ} (φ : SDMKFormula)
      (hws : SDMKFormula.WellScoped ds dc φ = true)
      (a : ZFSet.{0}) (senv : Fin ds → ZFSet.{0})
      (cenv : Fin dc → (ZFSet.{0} → Prop))
      (E : HigherObj ZFSetModel.Carrier),
      E.1 = 1 → IsLayer12Like ZFSetModel E →
      JointObjMatchesExact ZFSetModel E senv →
      JointClsMatchesExact ZFSetModel E cenv →
      (MKFormSatSem ZFSetModel S lvl (sdMkAstNat φ) a E ↔
        SDMKEval lvl φ hws a senv cenv) := by
  rcases hS with ⟨hE, hM, hMC, hTr0, hTrSucc, hN, hC, hQ, hQC⟩
  intro ds dc φ
  induction φ generalizing ds dc with
  | e u v =>
      intro hws a senv cenv E hE1 hL hObj hCls
      have hw := hws
      simp only [SDMKFormula.WellScoped, Bool.and_eq_true] at hw
      have hleU : sdVarNat u ≤ ds := (sdVarNat_le_iff ds u).2 hw.1
      have hleV : sdVarNat v ≤ ds := (sdVarNat_le_iff ds v).2 hw.2
      have hcl := hE lvl ds dc (sdVarNat u) (sdVarNat v) a senv cenv E
        hleU hleV hE1 hL hObj hCls
      simp only [sdVarOfNat_sdVarNat] at hcl
      rw [hcl, sdMkEval_eq_with]
      simp only [SDMKEvalWith]
      have hU := mkVarEvalSem_sdEvalVar_iff u hw.1 a senv E hObj
      have hV := mkVarEvalSem_sdEvalVar_iff v hw.2 a senv E hObj
      constructor
      · rintro ⟨v₁, v₂, h₁, h₂, h₁₂⟩
        have e₁ : sdEvalVar u hw.1 a senv = v₁ := (hU v₁).1 h₁
        have e₂ : sdEvalVar v hw.2 a senv = v₂ := (hV v₂).1 h₂
        exact e₁.trans (h₁₂.trans e₂.symm)
      · intro h
        exact ⟨sdEvalVar u hw.1 a senv, sdEvalVar v hw.2 a senv,
          (hU _).2 rfl, (hV _).2 rfl, h⟩
  | m u v =>
      intro hws a senv cenv E hE1 hL hObj hCls
      have hw := hws
      simp only [SDMKFormula.WellScoped, Bool.and_eq_true] at hw
      have hleU : sdVarNat u ≤ ds := (sdVarNat_le_iff ds u).2 hw.1
      have hleV : sdVarNat v ≤ ds := (sdVarNat_le_iff ds v).2 hw.2
      have hcl := hM lvl ds dc (sdVarNat u) (sdVarNat v) a senv cenv E
        hleU hleV hE1 hL hObj hCls
      simp only [sdVarOfNat_sdVarNat] at hcl
      rw [hcl, sdMkEval_eq_with]
      simp only [SDMKEvalWith]
      have hU := mkVarEvalSem_sdEvalVar_iff u hw.1 a senv E hObj
      have hV := mkVarEvalSem_sdEvalVar_iff v hw.2 a senv E hObj
      constructor
      · rintro ⟨v₁, v₂, h₁, h₂, hrel⟩
        have e₁ : sdEvalVar u hw.1 a senv = v₁ := (hU v₁).1 h₁
        have e₂ : sdEvalVar v hw.2 a senv = v₂ := (hV v₂).1 h₂
        rw [e₁, e₂]
        exact hrel
      · intro h
        exact ⟨sdEvalVar u hw.1 a senv, sdEvalVar v hw.2 a senv,
          (hU _).2 rfl, (hV _).2 rfl, h⟩
  | mc u idx =>
      intro hws a senv cenv E hE1 hL hObj hCls
      have hw := hws
      simp only [SDMKFormula.WellScoped, Bool.and_eq_true, decide_eq_true_eq] at hw
      have hleU : sdVarNat u ≤ ds := (sdVarNat_le_iff ds u).2 hw.1
      have hcl := hMC lvl ds dc idx.toNat (sdVarNat u) a senv cenv E
        hleU hw.2 hE1 hL hObj hCls
      simp only [sdVarOfNat_sdVarNat, SDIdx.ofNat_toNat] at hcl
      rw [hcl, sdMkEval_eq_with]
      simp only [SDMKEvalWith]
      have hU := mkVarEvalSem_sdEvalVar_iff u hw.1 a senv E hObj
      constructor
      · rintro ⟨val, hv, hlook⟩
        have huval := (hU val).1 hv
        have hc := (hCls ⟨idx.toNat, hw.2⟩ val).1 hlook
        simpa only [huval] using hc
      · intro hcf
        refine ⟨sdEvalVar u hw.1 a senv, (hU _).2 rfl, ?_⟩
        have hc' : cenv ⟨idx.toNat, hw.2⟩ (sdEvalVar u hw.1 a senv) := by
          simpa only using hcf
        exact (hCls ⟨idx.toNat, hw.2⟩ (sdEvalVar u hw.1 a senv)).2 hc'
  | n φ ihφ =>
      intro hws a senv cenv E hE1 hL hObj hCls
      have hcl := hN lvl ds dc φ hws a senv cenv E hE1 hL hObj hCls
      rw [hcl, sdMkEval_eq_with]
      simp only [SDMKEvalWith]
      have hcov := sdMkEvalWith_sdMkTrPred_iff lvl φ hws hws a senv cenv
      exact not_congr ((ihφ hws a senv cenv E hE1 hL hObj hCls).trans hcov.symm)
  | c φ ψ ihφ ihψ =>
      intro hws a senv cenv E hE1 hL hObj hCls
      have hw := hws
      simp only [SDMKFormula.WellScoped, Bool.and_eq_true] at hw
      have hcl := hC lvl ds dc φ ψ hw.1 hw.2 a senv cenv E hE1 hL hObj hCls
      rw [hcl, sdMkEval_eq_with]
      simp only [SDMKEvalWith]
      have hcφ := sdMkEvalWith_sdMkTrPred_iff lvl φ hw.1 hw.1 a senv cenv
      have hcψ := sdMkEvalWith_sdMkTrPred_iff lvl ψ hw.2 hw.2 a senv cenv
      exact and_congr
        ((ihφ hw.1 a senv cenv E hE1 hL hObj hCls).trans hcφ.symm)
        ((ihψ hw.2 a senv cenv E hE1 hL hObj hCls).trans hcψ.symm)
  | q φ ihφ =>
      intro hws a senv cenv E hE1 hL hObj hCls
      have hcl := hQ lvl ds dc φ hws a senv cenv E hE1 hL hObj hCls
      rw [hcl, sdMkEval_eq_with]
      simp only [SDMKEvalWith]
      apply exists_congr
      intro y
      have hcov := sdMkEvalWith_sdMkTrPred_iff lvl φ hws hws a (sdPushEnv y senv) cenv
      constructor
      · rintro ⟨E', hb, hl, hp, hmk⟩
        have hObj' : JointObjMatchesExact ZFSetModel E' (sdPushEnv y senv) := by
          exact jointPushObjSem_matches ZFSetModel hp hObj
        have hCls' := jointPushObj_clsMatches hp hCls
        exact hcov.2 ((ihφ hws a (sdPushEnv y senv) cenv E' hb hl hObj' hCls').1 hmk)
      · intro he
        rcases exists_jointPushObj ZFSetModel E y with ⟨E', hb, hl, hp⟩
        have hObj' : JointObjMatchesExact ZFSetModel E' (sdPushEnv y senv) := by
          exact jointPushObjSem_matches ZFSetModel hp hObj
        have hCls' := jointPushObj_clsMatches hp hCls
        exact ⟨E', hb, hl, hp,
          (ihφ hws a (sdPushEnv y senv) cenv E' hb hl hObj' hCls').2 (hcov.1 he)⟩
  | qc φ ihφ =>
      intro hws a senv cenv E hE1 hL hObj hCls
      have hcl := hQC lvl ds dc φ hws a senv cenv E hE1 hL hObj hCls
      rw [hcl, sdMkEval_eq_with]
      simp only [SDMKEvalWith]
      apply exists_congr
      intro X
      have hcov := sdMkEvalWith_sdMkTrPred_iff lvl φ hws hws a senv (sdPushClassEnv X cenv)
      constructor
      · rintro ⟨E', hb, hl, hp, hmk⟩
        have hObj' : JointObjMatchesExact ZFSetModel E' senv :=
          jointPushCls_objMatches_any ZFSetModel hp hObj
        have hCls' := jointPushCls_clsMatches hp hCls
        exact hcov.2 ((ihφ hws a senv (sdPushClassEnv X cenv) E' hb hl hObj' hCls').1 hmk)
      · intro he
        rcases exists_jointPushCls ZFSetModel E (mkClassObj ZFSetModel X) with
          ⟨E', hb, hl, hp⟩
        have hObj' : JointObjMatchesExact ZFSetModel E' senv :=
          jointPushCls_objMatches_any ZFSetModel hp hObj
        have hCls' := jointPushCls_clsMatches hp hCls
        exact ⟨E', hb, hl, hp,
          (ihφ hws a senv (sdPushClassEnv X cenv) E' hb hl hObj' hCls').2 (hcov.1 he)⟩
  | tr u v =>
      intro hws a senv cenv E hE1 hL hObj hCls
      have hw := hws
      simp only [SDMKFormula.WellScoped, Bool.and_eq_true] at hw
      have hleU : sdVarNat u ≤ ds := (sdVarNat_le_iff ds u).2 hw.1
      have hleV : sdVarNat v ≤ ds := (sdVarNat_le_iff ds v).2 hw.2
      cases lvl with
      | zero =>
          have hcl := hTr0 0 ds dc (sdVarNat u) (sdVarNat v) a senv cenv E
            rfl hleU hleV hE1 hL hObj hCls
          simp only [sdVarOfNat_sdVarNat] at hcl
          rw [sdMkEval_zero_iff]
          simp only [SDMKEvalWith]
          exact ⟨fun h => absurd h hcl, fun h => False.elim h⟩
      | succ m =>
          have hcl := hTrSucc (m + 1) ds dc (sdVarNat u) (sdVarNat v) a senv cenv E
            (Nat.succ_ne_zero m) hleU hleV hE1 hL hObj hCls
          simp only [sdVarOfNat_sdVarNat] at hcl
          rw [hcl, sdMkEval_eq_with]
          simp only [SDMKEvalWith, sdMkTrPred]
          have hU := mkVarEvalSem_sdEvalVar_iff u hw.1 a senv E hObj
          have hV := mkVarEvalSem_sdEvalVar_iff v hw.2 a senv E hObj
          constructor
          · rintro ⟨uVal, vVal, huVal, hvVal, ψ, hvalid, E0, hb0, hl0,
              hempty, hcode, hmk⟩
            have hdu : sdEvalVar u hw.1 a senv = uVal := (hU uVal).1 huVal
            have hdv : sdEvalVar v hw.2 a senv = vVal := (hV vVal).1 hvVal
            refine ⟨ψ, hvalid, hdu.trans hcode, ?_⟩
            have hObj0 : JointObjMatchesExact ZFSetModel E0 Fin.elim0 :=
              (jointEnvEmptySem_iff_matches ZFSetModel E0).2 hempty
            have hCls0 : JointClsMatchesExact ZFSetModel E0 Fin.elim0 := by
              intro j z
              exact Fin.elim0 j
            have hev := (ihPrev (Nat.succ_ne_zero m) ψ
              (sdMkValidAtLevel_wellScoped hvalid) vVal Fin.elim0 Fin.elim0
              E0 hb0 hl0 hObj0 hCls0).1 hmk
            rw [hdv]
            exact hev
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
            have hmk := (ihPrev (Nat.succ_ne_zero m) ψ
              (sdMkValidAtLevel_wellScoped hvalid) (sdEvalVar v hw.2 a senv)
              Fin.elim0 Fin.elim0 E0 hb0 hl0 hObj0 hCls0).2 hev
            exact ⟨sdEvalVar u hw.1 a senv, sdEvalVar v hw.2 a senv,
              (hU _).2 rfl, (hV _).2 rfl, ψ, hvalid, E0, hb0, hl0, hempty,
              hcode, hmk⟩

/-- Every closed MK satisfaction metaclass has the proof-guarded semantics at
every exact joint environment. -/
theorem sdMkSat_unique_of_closed (S : MetaClass ZFSetModel.Carrier)
    (hS : SDMKClosed S) (lvl : ℕ) :
    ∀ {ds dc : ℕ} (φ : SDMKFormula)
      (hws : SDMKFormula.WellScoped ds dc φ = true)
      (a : ZFSet.{0}) (senv : Fin ds → ZFSet.{0})
      (cenv : Fin dc → (ZFSet.{0} → Prop))
      (E : HigherObj ZFSetModel.Carrier),
      E.1 = 1 → IsLayer12Like ZFSetModel E →
      JointObjMatchesExact ZFSetModel E senv →
      JointClsMatchesExact ZFSetModel E cenv →
      (MKFormSatSem ZFSetModel S lvl (sdMkAstNat φ) a E ↔
        SDMKEval lvl φ hws a senv cenv) := by
  induction lvl with
  | zero =>
      exact sdMkSat_unique_structural S hS 0 (fun h => absurd rfl h)
  | succ m ih =>
      exact sdMkSat_unique_structural S hS (m + 1) (fun _ => ih)
