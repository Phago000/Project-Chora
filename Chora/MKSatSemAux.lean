/-
Copyright (c) 2026 Project Chora. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Project Chora
-/
module

public import Chora.MKSatSem
public import Chora.MKSatPush
public import Chora.SeventhDayTarget

/-!
# Soundness of the canonical MK satisfaction metaclass

The truth definition is unfolded along the nine closure clauses of a closed
satisfaction metaclass.  Arbitrary exact joint environments are pushed with
the constructions of `MKSatPush`, so the quantifier clauses need no canonical
environment shape.
-/

set_option linter.style.longLine false
set_option linter.unusedSimpArgs false
set_option linter.style.multiGoal false
set_option linter.longDeclaration false
@[expose] public section

universe u

/-- The canonical variable of a mirrored MK variable. -/
theorem sdVarOfNat_sdVarNat (u : SDVar) : sdVarOfNat (sdVarNat u) = u := by
  apply sdVarNat_injective
  simp only [sdVarNat_sdVarOfNat]

/-- Numeric well-scoped variables have bounded natural codes. -/
theorem sdWellScopedVar_sdVarOfNat_le {d u : ℕ}
    (h : sdWellScopedVar d (sdVarOfNat u) = true) : u ≤ d := by
  cases u with
  | zero => omega
  | succ k =>
      simp only [sdVarOfNat, sdWellScopedVar, decide_eq_true_eq, SDIdx.toNat_ofNat] at h
      omega

/-- Variable evaluation is insensitive to its scope-proof argument. -/
theorem sdEvalVar_proof_irrel {d : ℕ} (v : SDVar)
    (h₁ h₂ : sdWellScopedVar d v = true) (a : ZFSet.{0})
    (env : Fin d → ZFSet.{0}) :
    sdEvalVar v h₁ a env = sdEvalVar v h₂ a env := by
  rw [Subsingleton.elim h₁ h₂]

/-- A decoded set variable agrees with its finite-environment evaluation. -/
theorem mkVarEvalSem_sdEvalVar_iff {ds : ℕ} (u : SDVar)
    (hu : sdWellScopedVar ds u = true)
    (a : ZFSet.{0}) (senv : Fin ds → ZFSet.{0})
    (E : HigherObj ZFSetModel.Carrier)
    (hObj : JointObjMatchesExact ZFSetModel E senv) (v : ZFSet.{0}) :
    MkVarEvalSem ZFSetModel (sdVarNat u) a E v ↔
      sdEvalVar u hu a senv = v := by
  cases u with
  | x =>
      simp only [sdVarNat, MkVarEvalSem, sdVarOfNat, sdEvalVar]
      constructor
      · rintro (⟨_, hv⟩ | ⟨n, hn, _⟩)
        · exact hv.symm
        · omega
      · intro h
        exact Or.inl ⟨trivial, h.symm⟩
  | b i =>
      simp only [sdWellScopedVar, decide_eq_true_eq] at hu
      simp only [sdVarNat, sdEvalVar]
      constructor
      · rintro (⟨h0, _⟩ | ⟨n, hn, hlook⟩)
        · omega
        · have hni : n = i.toNat := by omega
          subst hni
          rcases (hObj i.toNat v).1 hlook with ⟨hk, hv⟩
          exact (congrArg senv (Fin.ext rfl)).trans hv.symm
      · intro h
        right
        refine ⟨i.toNat, rfl, (hObj i.toNat v).2 ⟨hu, ?_⟩⟩
        have h' : sdEvalVar (.b i) (by
            simpa only [sdWellScopedVar, decide_eq_true_eq] using hu) a senv =
            senv ⟨i.toNat, hu⟩ := by
          simp [sdEvalVar]
        exact h.symm.trans h'

/-- The canonical numeric variable decodes to its finite-environment value. -/
theorem mkVarEvalSem_sdVarOfNat_iff {ds : ℕ} (u : ℕ) (hle : u ≤ ds)
    (a : ZFSet.{0}) (senv : Fin ds → ZFSet.{0})
    (E : HigherObj ZFSetModel.Carrier)
    (hObj : JointObjMatchesExact ZFSetModel E senv) (v : ZFSet.{0}) :
    MkVarEvalSem ZFSetModel u a E v ↔
      sdEvalVar (sdVarOfNat u) (sdVarOfNat_wellScoped hle) a senv = v := by
  have h := mkVarEvalSem_sdEvalVar_iff (sdVarOfNat u)
    (sdVarOfNat_wellScoped hle) a senv E hObj v
  simpa only [sdVarNat_sdVarOfNat] using h

/-- Satisfaction at a fixed level unfolds through the auxiliary predicate. -/
noncomputable def sdMkTrPred : (m : ℕ) → ZFSet.{0} → ZFSet.{0} → Prop
  | 0 => fun _ _ => False
  | m + 1 => fun a v =>
      ∃ ψ : SDMKFormula, ∃ hvalid : sdMkValidAtLevel m ψ = true,
        a = sdMkAstZF.{0} ψ ∧
        SDMKEval m ψ (sdMkValidAtLevel_wellScoped hvalid)
          v Fin.elim0 Fin.elim0

theorem sdMkEval_eq_with (lvl : ℕ) {ds dc : ℕ} (φ : SDMKFormula)
    (hws : SDMKFormula.WellScoped ds dc φ = true)
    (a : ZFSet.{0}) (senv : Fin ds → ZFSet.{0})
    (cenv : Fin dc → (ZFSet.{0} → Prop)) :
    SDMKEval lvl φ hws a senv cenv ↔
      SDMKEvalWith (sdMkTrPred lvl) φ hws a senv cenv := by
  cases lvl <;> rfl

theorem sdMkEvalWith_sdMkTrPred_iff (lvl : ℕ) {ds dc : ℕ}
    (φ : SDMKFormula) (h₁ h₂ : SDMKFormula.WellScoped ds dc φ = true)
    (a : ZFSet.{0}) (senv : Fin ds → ZFSet.{0})
    (cenv : Fin dc → (ZFSet.{0} → Prop)) :
    SDMKEvalWith (sdMkTrPred lvl) φ h₁ a senv cenv ↔
      SDMKEval lvl φ h₂ a senv cenv := by
  rw [sdMkEvalWith_proof_irrel (sdMkTrPred lvl) φ h₁ h₂ a senv cenv]
  exact (sdMkEval_eq_with lvl φ h₂ a senv cenv).symm

/-- Class push preserves exact object agreement for any pushed class. -/
theorem jointPushCls_objMatches_any (M : UniverseModel.{u}) {d : ℕ}
    {E E' : HigherObj M.Carrier} {C : HigherObj M.Carrier}
    {senv : Fin d → M.Carrier}
    (H : JointPushClsSem M E C E')
    (hObj : JointObjMatchesExact M E senv) :
    JointObjMatchesExact M E' senv := by
  intro k z
  rw [H.1 k z, hObj k z]

/-- Pushing a class gives the exact class environment with the class at zero. -/
theorem jointPushCls_clsMatches {cd : ℕ}
    {E E' : HigherObj ZFSetModel.Carrier} {cenv : Fin cd → (ZFSet.{0} → Prop)}
    {X : ZFSet.{0} → Prop}
    (H : JointPushClsSem ZFSetModel E (mkClassObj ZFSetModel X) E')
    (hCls : JointClsMatchesExact ZFSetModel E cenv) :
    JointClsMatchesExact ZFSetModel E' (sdPushClassEnv X cenv) := by
  intro i z
  refine Fin.cases ?_ ?_ i
  · change ClsLookupSem ZFSetModel E' 0 z ↔ X z
    rw [H.2.1 z]
    exact mem_baseObj_mkClassObj ZFSetModel X z
  · intro j
    change ClsLookupSem ZFSetModel E' (j.val + 1) z ↔ cenv j z
    rw [H.2.2 j.val z]
    exact hCls j z

/-- Pushing an object preserves exact class agreement. -/
theorem jointPushObj_clsMatches {dc : ℕ}
    {E E' : HigherObj ZFSetModel.Carrier} {y : ZFSet.{0}}
    {cenv : Fin dc → (ZFSet.{0} → Prop)}
    (H : JointPushObjSem ZFSetModel E y E')
    (hCls : JointClsMatchesExact ZFSetModel E cenv) :
    JointClsMatchesExact ZFSetModel E' cenv := by
  intro j z
  rw [H.2.2 j.val z, hCls j z]
