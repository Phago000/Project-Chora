/-
Copyright (c) 2026 Project Chora. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Project Chora
-/
module
public import Chora.OrigLNGNSemantics
/-!
# Complete full-ordinal object-language `U₁` (`ZFC ∪ Henkin₁`)
This module defines the eight closed, `Θ`-free object-language `OrigFormula`
ZFC sentences (Extensionality, Empty, Pairing, Union, Powerset, Infinity,
Foundation, and Zermelo disjoint-family Choice), proves that every level
`origU h α` (`α < leastTI h`) satisfies all eight sentences together with the
full object-language Separation schema (`OrigExtendedSeparationParam`), the
full object-language Replacement schema (`OrigExtendedReplacementParam`), and
existence of Kuratowski choice functions in `origU h α` (`origU_choice_fn`).
Finally, `V_leastTI_FullModel_satisfies_origT_complete` bundles these with
layerwise `Henkin₁`, `U₂`, `U₃`, and `WO(U(0))` in `U(1)`.
-/
set_option linter.style.longLine false
set_option linter.unusedSimpArgs false
set_option linter.style.multiGoal false
set_option linter.style.numericProjections false
@[expose] public section
attribute [local instance] Classical.propDecidable

/-! ### Helper evaluation lemmas -/

private theorem origEvalWith_origSuccAt_eq (U : ZFSet.{0})
    (uFn tFn : ZFSet.{0} → ZFSet.{0}) (env : ℕ → ZFSet.{0}) (y s z e : ℕ)
    (hU : U.IsTransitive) (hy : env y ∈ U) (hs : env s ∈ U)
    (hzy : z ≠ y) (hzs : z ≠ s) (hze : z ≠ e) (hye : y ≠ e) :
    OrigEvalWith U uFn tFn (origSuccAt y s z e) env ↔
      env s = insert (env y) (env y) := by
  unfold origSuccAt
  rw [origEvalWith_origForall]
  constructor
  · intro h
    apply ZFSet.ext
    intro w
    by_cases hw : w ∈ U
    · have hh := h w hw
      have heq : OrigEvalWith U uFn tFn (origEqVar z y e) (Function.update env z w) ↔
          w = env y := by
        have hzU : Function.update env z w z ∈ U := by simpa using hw
        have hyU : Function.update env z w y ∈ U := by simpa [Function.update, hzy.symm] using hy
        have := origEvalWith_origEqVar_eq U uFn tFn (Function.update env z w) z y e hU
          hzU hyU hze hye
        simpa [Function.update, hzy.symm] using this
      rw [origEvalWith_origIff, origEvalWith_origOr, heq] at hh
      have h1 : OrigEvalWith U uFn tFn (.mem (.var z) (.var s))
          (Function.update env z w) ↔ w ∈ env s := by
        simp [OrigEvalWith, OrigEvalTerm, Function.update, hzs, hzs.symm]
      have h2 : OrigEvalWith U uFn tFn (.mem (.var z) (.var y))
          (Function.update env z w) ↔ w ∈ env y := by
        simp [OrigEvalWith, OrigEvalTerm, Function.update, hzy, hzy.symm]
      rw [h1, h2] at hh
      rw [ZFSet.mem_insert_iff]
      exact hh.trans or_comm
    · have hnots : w ∉ env s := fun hm => hw (hU.subset_of_mem hs hm)
      have hnoth : w ∉ insert (env y) (env y) := by
        intro hm
        rw [ZFSet.mem_insert_iff] at hm
        rcases hm with hm | hm
        · exact hw (hm ▸ hy)
        · exact hw (hU.subset_of_mem hy hm)
      simp [hnots, hnoth]
  · intro h w hw
    have heq : OrigEvalWith U uFn tFn (origEqVar z y e) (Function.update env z w) ↔
        w = env y := by
      have hzU : Function.update env z w z ∈ U := by simpa using hw
      have hyU : Function.update env z w y ∈ U := by simpa [Function.update, hzy.symm] using hy
      have := origEvalWith_origEqVar_eq U uFn tFn (Function.update env z w) z y e hU
        hzU hyU hze hye
      simpa [Function.update, hzy.symm] using this
    rw [origEvalWith_origIff, origEvalWith_origOr, heq]
    have h1 : OrigEvalWith U uFn tFn (.mem (.var z) (.var s))
        (Function.update env z w) ↔ w ∈ env s := by
      simp [OrigEvalWith, OrigEvalTerm, Function.update, hzs, hzs.symm]
    have h2 : OrigEvalWith U uFn tFn (.mem (.var z) (.var y))
        (Function.update env z w) ↔ w ∈ env y := by
      simp [OrigEvalWith, OrigEvalTerm, Function.update, hzy, hzy.symm]
    rw [h1, h2, h, ZFSet.mem_insert_iff]
    exact or_comm

private theorem origU_isSuccLimit (h : ∃ κ : Ordinal.{0}, TI κ) {α : Ordinal.{0}}
    (hα : α < leastTI h) : Order.IsSuccLimit (inaccOrd h α) :=
  Grothendieck.isSuccLimit_of_card_inaccessible
    (inaccOrd_card_isInaccessible_all h α hα)
    (inaccOrd_card_ord_eq_all h α hα)

private theorem origU_isTransitive (h : ∃ κ : Ordinal.{0}, TI κ) (α : Ordinal.{0}) :
    (origU h α).IsTransitive :=
  ZFSet.isTransitive_vonNeumann (inaccOrd h α)

/-! ### The 8 closed, `Θ`-free object-language ZFC sentences -/

/-- Leibniz-substitution Extensionality in `L_∈`:
`∀ x₀ ∀ x₁, (∀ x₂, x₂ ∈ x₀ ↔ x₂ ∈ x₁) → (∀ x₃, x₀ ∈ x₃ ↔ x₁ ∈ x₃)`. -/
def zfcExtensionalityFormula : OrigFormula :=
  origForall 0 (origForall 1
    (.imp (origEqVar 0 1 2)
      (origForall 3 (origIff (.mem (.var 0) (.var 3)) (.mem (.var 1) (.var 3))))))

/-- Empty set: `∃ x₀ ∀ x₁, ¬(x₁ ∈ x₀)`. -/
def zfcEmptyFormula : OrigFormula :=
  .ex 0 (origEmptyVar 0 1)

/-- Pairing: `∀ x₀ ∀ x₁ ∃ x₂ ∀ x₃, x₃ ∈ x₂ ↔ (x₃ = x₀ ∨ x₃ = x₁)`. -/
def zfcPairingFormula : OrigFormula :=
  origForall 0 (origForall 1
    (.ex 2 (origForall 3
      (origIff (.mem (.var 3) (.var 2))
        (origOr (origEqVar 3 0 4) (origEqVar 3 1 4))))))

/-- Union: `∀ x₀ ∃ x₁ ∀ x₂, x₂ ∈ x₁ ↔ ∃ x₃, x₃ ∈ x₀ ∧ x₂ ∈ x₃`. -/
def zfcUnionFormula : OrigFormula :=
  origForall 0
    (.ex 1 (origForall 2
      (origIff (.mem (.var 2) (.var 1))
        (.ex 3 (origAnd (.mem (.var 3) (.var 0)) (.mem (.var 2) (.var 3)))))))

/-- Powerset: `∀ x₀ ∃ x₁ ∀ x₂, x₂ ∈ x₁ ↔ x₂ ⊆ x₀`. -/
def zfcPowersetFormula : OrigFormula :=
  origForall 0
    (.ex 1 (origForall 2
      (origIff (.mem (.var 2) (.var 1)) (origSubVar 2 0 3))))

/-- Infinity (pure `∈`):
`∃ x₀, (∃ x₁, (∀ x₂, ¬(x₂ ∈ x₁)) ∧ x₁ ∈ x₀) ∧ ∀ x₁, x₁ ∈ x₀ → ∃ x₂, x₂ ∈ x₀ ∧ x₂ = x₁ ∪ {x₁}`. -/
def zfcInfinityFormula : OrigFormula :=
  .ex 0 (origAnd
    (.ex 1 (origAnd (origEmptyVar 1 2) (.mem (.var 1) (.var 0))))
    (origForall 1 (.imp (.mem (.var 1) (.var 0))
      (.ex 2 (origAnd (.mem (.var 2) (.var 0)) (origSuccAt 1 2 3 4))))))

/-- Foundation:
`∀ x₀, (∃ x₁, x₁ ∈ x₀) → ∃ x₁, x₁ ∈ x₀ ∧ ∀ x₂, ¬(x₂ ∈ x₁ ∧ x₂ ∈ x₀)`. -/
def zfcFoundationFormula : OrigFormula :=
  origForall 0
    (.imp (.ex 1 (.mem (.var 1) (.var 0)))
      (.ex 1 (origAnd (.mem (.var 1) (.var 0))
        (origForall 2 (.neg (origAnd (.mem (.var 2) (.var 1)) (.mem (.var 2) (.var 0))))))))

/-- Zermelo disjoint-family Choice (pure `∈`):
`∀ F, (∀ A ∈ F, ∃ x, x ∈ A) → (∀ A ∈ F, ∀ B ∈ F, (∃ z, z ∈ A ∧ z ∈ B) → A = B) → ∃ C, ∀ A ∈ F, ∃! x, x ∈ A ∧ x ∈ C`. -/
def zfcChoiceFormula : OrigFormula :=
  origForall 0
    (.imp
      (origForall 1 (.imp (.mem (.var 1) (.var 0)) (.ex 2 (.mem (.var 2) (.var 1)))))
      (.imp
        (origForall 1 (.imp (.mem (.var 1) (.var 0))
          (origForall 2 (.imp (.mem (.var 2) (.var 0))
            (.imp (.ex 3 (origAnd (.mem (.var 3) (.var 1)) (.mem (.var 3) (.var 2))))
              (origEqVar 1 2 3))))))
        (.ex 1 (origForall 2 (.imp (.mem (.var 2) (.var 0))
          (.ex 3 (origAnd
            (origAnd (.mem (.var 3) (.var 2)) (.mem (.var 3) (.var 1)))
            (origForall 4 (.imp
              (origAnd (.mem (.var 4) (.var 2)) (.mem (.var 4) (.var 1)))
              (origEqVar 4 3 5))))))))))

/-! ### `hasTheta = false` and `freeVars = ∅` -/

theorem zfcExtensionalityFormula_hasTheta : hasTheta zfcExtensionalityFormula = false := by
  decide
theorem zfcEmptyFormula_hasTheta : hasTheta zfcEmptyFormula = false := by
  decide
theorem zfcPairingFormula_hasTheta : hasTheta zfcPairingFormula = false := by
  decide
theorem zfcUnionFormula_hasTheta : hasTheta zfcUnionFormula = false := by
  decide
theorem zfcPowersetFormula_hasTheta : hasTheta zfcPowersetFormula = false := by
  decide
theorem zfcInfinityFormula_hasTheta : hasTheta zfcInfinityFormula = false := by
  decide
theorem zfcFoundationFormula_hasTheta : hasTheta zfcFoundationFormula = false := by
  decide
theorem zfcChoiceFormula_hasTheta : hasTheta zfcChoiceFormula = false := by
  decide

theorem zfcExtensionalityFormula_freeVars : freeVars zfcExtensionalityFormula = ∅ := by
  decide
theorem zfcEmptyFormula_freeVars : freeVars zfcEmptyFormula = ∅ := by
  decide
theorem zfcPairingFormula_freeVars : freeVars zfcPairingFormula = ∅ := by
  decide
theorem zfcUnionFormula_freeVars : freeVars zfcUnionFormula = ∅ := by
  decide
theorem zfcPowersetFormula_freeVars : freeVars zfcPowersetFormula = ∅ := by
  decide
theorem zfcInfinityFormula_freeVars : freeVars zfcInfinityFormula = ∅ := by
  decide
theorem zfcFoundationFormula_freeVars : freeVars zfcFoundationFormula = ∅ := by
  decide
theorem zfcChoiceFormula_freeVars : freeVars zfcChoiceFormula = ∅ := by
  decide

/-! ### Satisfaction of each ZFC sentence in `origU h α` -/

theorem origU_satisfies_extensionality (h : ∃ κ : Ordinal.{0}, TI κ) (α : Ordinal.{0})
    (_hα : α < leastTI h) (env : ℕ → ZFSet.{0}) :
    OrigEvalFull h α zfcExtensionalityFormula env := by
  have hU := origU_isTransitive h α
  unfold OrigEvalFull zfcExtensionalityFormula
  rw [origEvalWith_origForall]
  intro a ha
  rw [origEvalWith_origForall]
  intro b hb
  simp only [OrigEvalWith]
  intro heqVar
  have hab : a = b := by
    have := (origEvalWith_origEqVar_eq (origU h α) (origUFnAt h α) (origHenkinAt h α)
      (Function.update (Function.update env 0 a) 1 b) 0 1 2 hU
      (by simpa [Function.update] using ha) (by simpa [Function.update] using hb)
      (by decide) (by decide)).1 heqVar
    simpa [Function.update] using this
  rw [origEvalWith_origForall]
  intro c _hc
  rw [origEvalWith_origIff]
  simp [OrigEvalWith, OrigEvalTerm, Function.update, hab]

theorem origU_satisfies_empty (h : ∃ κ : Ordinal.{0}, TI κ) (α : Ordinal.{0})
    (hα : α < leastTI h) (env : ℕ → ZFSet.{0}) :
    OrigEvalFull h α zfcEmptyFormula env := by
  have h0 : (∅ : ZFSet.{0}) ∈ origU h α :=
    Grothendieck.empty_mem (inaccOrd_card_isInaccessible_all h α hα)
  unfold OrigEvalFull zfcEmptyFormula
  simp only [OrigEvalWith]
  refine ⟨∅, h0, ?_⟩
  rw [origEvalWith_origEmptyVar_eq (origU h α) (origUFnAt h α) (origHenkinAt h α)
    (Function.update env 0 ∅) 0 1 (origU_isTransitive h α)
    (by simpa [Function.update] using h0) (by decide)]
  simp [Function.update]

theorem origU_satisfies_pairing (h : ∃ κ : Ordinal.{0}, TI κ) (α : Ordinal.{0})
    (hα : α < leastTI h) (env : ℕ → ZFSet.{0}) :
    OrigEvalFull h α zfcPairingFormula env := by
  have hU := origU_isTransitive h α
  have hlim := origU_isSuccLimit h hα
  unfold OrigEvalFull zfcPairingFormula
  rw [origEvalWith_origForall]
  intro a ha
  rw [origEvalWith_origForall]
  intro b hb
  simp only [OrigEvalWith]
  have hpairU : ({a, b} : ZFSet.{0}) ∈ origU h α :=
    Grothendieck.pair_mem hlim ha hb
  refine ⟨({a, b} : ZFSet.{0}), hpairU, ?_⟩
  rw [origEvalWith_origForall]
  intro c hc
  rw [origEvalWith_origIff, origEvalWith_origOr]
  let e3 := Function.update (Function.update (Function.update (Function.update env 0 a) 1 b) 2 ({a, b} : ZFSet.{0})) 3 c
  have hmem : OrigEvalWith (origU h α) (origUFnAt h α) (origHenkinAt h α)
      (.mem (.var 3) (.var 2)) e3 ↔ c ∈ ({a, b} : ZFSet.{0}) := by
    simp [OrigEvalWith, OrigEvalTerm, e3, Function.update]
  have heqA : OrigEvalWith (origU h α) (origUFnAt h α) (origHenkinAt h α)
      (origEqVar 3 0 4) e3 ↔ c = a := by
    have := origEvalWith_origEqVar_eq (origU h α) (origUFnAt h α) (origHenkinAt h α)
      e3 3 0 4 hU (by simpa [e3, Function.update] using hc)
      (by simpa [e3, Function.update] using ha) (by decide) (by decide)
    simpa [e3, Function.update] using this
  have heqB : OrigEvalWith (origU h α) (origUFnAt h α) (origHenkinAt h α)
      (origEqVar 3 1 4) e3 ↔ c = b := by
    have := origEvalWith_origEqVar_eq (origU h α) (origUFnAt h α) (origHenkinAt h α)
      e3 3 1 4 hU (by simpa [e3, Function.update] using hc)
      (by simpa [e3, Function.update] using hb) (by decide) (by decide)
    simpa [e3, Function.update] using this
  rw [hmem, heqA, heqB, ZFSet.mem_pair]

theorem origU_satisfies_union (h : ∃ κ : Ordinal.{0}, TI κ) (α : Ordinal.{0})
    (_hα : α < leastTI h) (env : ℕ → ZFSet.{0}) :
    OrigEvalFull h α zfcUnionFormula env := by
  have hU := origU_isTransitive h α
  unfold OrigEvalFull zfcUnionFormula
  rw [origEvalWith_origForall]
  intro a ha
  simp only [OrigEvalWith]
  have hsU : ZFSet.sUnion a ∈ origU h α := Grothendieck.sUnion_mem ha
  refine ⟨ZFSet.sUnion a, hsU, ?_⟩
  rw [origEvalWith_origForall]
  intro c _hc
  rw [origEvalWith_origIff]
  simp only [OrigEvalWith, origEvalWith_origAnd, OrigEvalTerm, Function.update,
    show (1 = 2) = False by decide, show (1 = 0) = False by decide,
    show (2 = 1) = False by decide, show (2 = 0) = False by decide,
    show (2 = 3) = False by decide, show (3 = 2) = False by decide,
    show (3 = 1) = False by decide, show (3 = 0) = False by decide,
    show (0 = 3) = False by decide, show (0 = 2) = False by decide,
    show (0 = 1) = False by decide,
    ↓reduceDIte, ↓reduceIte, dite_true, dite_false]
  rw [ZFSet.mem_sUnion]
  constructor
  · rintro ⟨w, hwa, hcw⟩
    exact ⟨w, hU.subset_of_mem ha hwa, hwa, hcw⟩
  · rintro ⟨w, _, hwa, hcw⟩
    exact ⟨w, hwa, hcw⟩

theorem origU_satisfies_powerset (h : ∃ κ : Ordinal.{0}, TI κ) (α : Ordinal.{0})
    (hα : α < leastTI h) (env : ℕ → ZFSet.{0}) :
    OrigEvalFull h α zfcPowersetFormula env := by
  have hU := origU_isTransitive h α
  have hlim := origU_isSuccLimit h hα
  unfold OrigEvalFull zfcPowersetFormula
  rw [origEvalWith_origForall]
  intro a ha
  simp only [OrigEvalWith]
  have hpowU : a.powerset ∈ origU h α := Grothendieck.powerset_mem hlim ha
  refine ⟨a.powerset, hpowU, ?_⟩
  rw [origEvalWith_origForall]
  intro c hc
  rw [origEvalWith_origIff]
  let e2 := Function.update (Function.update (Function.update env 0 a) 1 a.powerset) 2 c
  have hmem : OrigEvalWith (origU h α) (origUFnAt h α) (origHenkinAt h α)
      (.mem (.var 2) (.var 1)) e2 ↔ c ∈ a.powerset := by
    simp [OrigEvalWith, OrigEvalTerm, e2, Function.update]
  have hsub : OrigEvalWith (origU h α) (origUFnAt h α) (origHenkinAt h α)
      (origSubVar 2 0 3) e2 ↔ c ⊆ a := by
    have := origEvalWith_origSubVar_subset (origU h α) (origUFnAt h α) (origHenkinAt h α)
      e2 2 0 3 hU (by simpa [e2, Function.update] using hc) (by decide) (by decide)
    simpa [e2, Function.update] using this
  rw [hmem, hsub, ZFSet.mem_powerset]

theorem origU_satisfies_infinity (h : ∃ κ : Ordinal.{0}, TI κ) (α : Ordinal.{0})
    (hα : α < leastTI h) (env : ℕ → ZFSet.{0}) :
    OrigEvalFull h α zfcInfinityFormula env := by
  have hU := origU_isTransitive h α
  have h0 : (∅ : ZFSet.{0}) ∈ origU h α :=
    Grothendieck.empty_mem (inaccOrd_card_isInaccessible_all h α hα)
  have hωU : (Ordinal.omega0 : Ordinal.{0}).toZFSet ∈ origU h α :=
    omegaSet_mem_origU h hα
  unfold OrigEvalFull zfcInfinityFormula
  simp only [OrigEvalWith, origEvalWith_origAnd]
  refine ⟨Ordinal.omega0.toZFSet, hωU, ?_, ?_⟩
  · refine ⟨∅, h0, ?_, ?_⟩
    · rw [origEvalWith_origEmptyVar_eq (origU h α) (origUFnAt h α) (origHenkinAt h α)
        (Function.update (Function.update env 0 Ordinal.omega0.toZFSet) 1 ∅) 1 2 hU
        (by simpa [Function.update] using h0) (by decide)]
      simp [Function.update]
    · simpa [OrigEvalTerm, Function.update] using omegaSet_inductive.1
  · rw [origEvalWith_origForall]
    intro a haU
    simp only [OrigEvalWith, origEvalWith_origAnd]
    intro haω
    have haω' : a ∈ Ordinal.omega0.toZFSet := by
      simpa [OrigEvalTerm, Function.update] using haω
    have hsuccU : insert a a ∈ origU h α := origU_insert_mem h hα a haU
    have hsuccω : insert a a ∈ Ordinal.omega0.toZFSet := omegaSet_inductive.2 a haω'
    refine ⟨insert a a, hsuccU, ?_, ?_⟩
    · simpa [OrigEvalTerm, Function.update] using hsuccω
    · let e2 := Function.update (Function.update (Function.update env 0 Ordinal.omega0.toZFSet) 1 a) 2 (insert a a)
      have := origEvalWith_origSuccAt_eq (origU h α) (origUFnAt h α) (origHenkinAt h α)
        e2 1 2 3 4 hU (by simpa [e2, Function.update] using haU)
        (by simpa [e2, Function.update] using hsuccU)
        (by decide) (by decide) (by decide) (by decide)
      exact this.2 (by simp [e2, Function.update])

theorem origU_satisfies_foundation (h : ∃ κ : Ordinal.{0}, TI κ) (α : Ordinal.{0})
    (_hα : α < leastTI h) (env : ℕ → ZFSet.{0}) :
    OrigEvalFull h α zfcFoundationFormula env := by
  have hU := origU_isTransitive h α
  unfold OrigEvalFull zfcFoundationFormula
  rw [origEvalWith_origForall]
  intro a ha
  simp only [OrigEvalWith]
  rintro ⟨b, _hb, hba⟩
  have hba' : b ∈ a := by simpa [OrigEvalTerm, Function.update] using hba
  have hne : a ≠ ∅ := by
    intro heq
    rw [heq] at hba'
    exact ZFSet.notMem_empty b hba'
  obtain ⟨y, hya, hdisj⟩ := ZFSet.regularity a hne
  refine ⟨y, hU.subset_of_mem ha hya, ?_⟩
  rw [origEvalWith_origAnd]
  refine ⟨by simpa [OrigEvalWith, OrigEvalTerm, Function.update] using hya, ?_⟩
  rw [origEvalWith_origForall]
  intro z _hz
  simp only [OrigEvalWith, origEvalWith_origAnd]
  rintro ⟨hzy, hza⟩
  have hzy' : z ∈ y := by simpa [OrigEvalTerm, Function.update] using hzy
  have hza' : z ∈ a := by simpa [OrigEvalTerm, Function.update] using hza
  have hmem : z ∈ a ∩ y := ZFSet.mem_inter.mpr ⟨hza', hzy'⟩
  rw [hdisj] at hmem
  exact ZFSet.notMem_empty z hmem

theorem origU_satisfies_choice (h : ∃ κ : Ordinal.{0}, TI κ) (α : Ordinal.{0})
    (_hα : α < leastTI h) (env : ℕ → ZFSet.{0}) :
    OrigEvalFull h α zfcChoiceFormula env := by
  have hU := origU_isTransitive h α
  unfold OrigEvalFull zfcChoiceFormula
  rw [origEvalWith_origForall]
  intro F hFU
  simp only [OrigEvalWith]
  intro hnonempty hdisjoint
  have hne : ∀ A ∈ F, ∃ x, x ∈ A := by
    rw [origEvalWith_origForall] at hnonempty
    intro A hAF
    have hAU : A ∈ origU h α := hU.subset_of_mem hFU hAF
    have hres := hnonempty A hAU
    simp only [OrigEvalWith] at hres
    rcases hres (by simpa [OrigEvalTerm, Function.update] using hAF) with ⟨x, _, hxA⟩
    exact ⟨x, by simpa [OrigEvalTerm, Function.update] using hxA⟩
  have hdisj : ∀ A ∈ F, ∀ B ∈ F, (∃ z, z ∈ A ∧ z ∈ B) → A = B := by
    rw [origEvalWith_origForall] at hdisjoint
    intro A hAF B hBF ⟨z, hzA, hzB⟩
    have hAU : A ∈ origU h α := hU.subset_of_mem hFU hAF
    have hBU : B ∈ origU h α := hU.subset_of_mem hFU hBF
    have hzU : z ∈ origU h α := hU.subset_of_mem hAU hzA
    have h1 := hdisjoint A hAU
    simp only [OrigEvalWith, origEvalWith_origForall] at h1
    have h2 := h1 (by simpa [OrigEvalTerm, Function.update] using hAF) B hBU
    have h3 := h2 (by simpa [OrigEvalTerm, Function.update] using hBF)
    have hwit : ∃ w ∈ origU h α,
        OrigEvalWith (origU h α) (origUFnAt h α) (origHenkinAt h α)
          (origAnd (.mem (.var 3) (.var 1)) (.mem (.var 3) (.var 2)))
          (Function.update (Function.update (Function.update env 0 F) 1 A) 2 B |> fun e => Function.update e 3 w) := by
      refine ⟨z, hzU, ?_⟩
      rw [origEvalWith_origAnd]
      exact ⟨by simpa [OrigEvalWith, OrigEvalTerm, Function.update] using hzA,
        by simpa [OrigEvalWith, OrigEvalTerm, Function.update] using hzB⟩
    have heqEval := h3 hwit
    have := (origEvalWith_origEqVar_eq (origU h α) (origUFnAt h α) (origHenkinAt h α)
      (Function.update (Function.update (Function.update env 0 F) 1 A) 2 B) 1 2 3 hU
      (by simpa [Function.update] using hAU) (by simpa [Function.update] using hBU)
      (by decide) (by decide)).1 heqEval
    simpa [Function.update] using this
  let C : ZFSet.{0} := ZFSet.sep (fun x => ∃ A ∈ F, x = zfChoice A) (ZFSet.sUnion F)
  have hCU : C ∈ origU h α := Grothendieck.sep_mem (Grothendieck.sUnion_mem hFU) _
  refine ⟨C, hCU, ?_⟩
  rw [origEvalWith_origForall]
  intro A hAU
  simp only [OrigEvalWith]
  intro hAF
  have hAF' : A ∈ F := by simpa [OrigEvalTerm, Function.update] using hAF
  have hcA : zfChoice A ∈ A := zfChoice_mem (hne A hAF')
  have hcS : zfChoice A ∈ ZFSet.sUnion F := ZFSet.mem_sUnion.mpr ⟨A, hAF', hcA⟩
  have hcC : zfChoice A ∈ C := ZFSet.mem_sep.mpr ⟨hcS, A, hAF', rfl⟩
  have hcU : zfChoice A ∈ origU h α := hU.subset_of_mem hAU hcA
  refine ⟨zfChoice A, hcU, ?_⟩
  rw [origEvalWith_origAnd, origEvalWith_origAnd]
  refine ⟨⟨by simpa [OrigEvalWith, OrigEvalTerm, Function.update] using hcA,
    by simpa [OrigEvalWith, OrigEvalTerm, Function.update] using hcC⟩, ?_⟩
  rw [origEvalWith_origForall]
  intro y hyU
  simp only [OrigEvalWith, origEvalWith_origAnd]
  rintro ⟨hyA, hyC⟩
  have hyA' : y ∈ A := by simpa [OrigEvalTerm, Function.update] using hyA
  have hyC' : y ∈ C := by simpa [OrigEvalTerm, Function.update] using hyC
  rcases (ZFSet.mem_sep.mp hyC').2 with ⟨B, hBF, rfl⟩
  have hcB : zfChoice B ∈ B := zfChoice_mem (hne B hBF)
  have hAB : A = B := hdisj A hAF' B hBF ⟨zfChoice B, hyA', hcB⟩
  subst hAB
  let e4 := Function.update (Function.update (Function.update (Function.update (Function.update env 0 F) 1 C) 2 A) 3 (zfChoice A)) 4 (zfChoice A)
  have := origEvalWith_origEqVar_eq (origU h α) (origUFnAt h α) (origHenkinAt h α)
    e4 4 3 5 hU (by simpa [e4, Function.update] using hyU)
    (by simpa [e4, Function.update] using hcU) (by decide) (by decide)
  exact this.2 (by simp [e4, Function.update])

/-! ### Full-ordinal ZFC (`U₁`), Separation, Choice functions, and complete theory -/

/-- Every level `origU h α` (`α < leastTI h`) satisfies all 8 closed, `Θ`-free
object-language ZFC sentences. -/
theorem origU_satisfies_ZFC_U1 (h : ∃ κ : Ordinal.{0}, TI κ) (α : Ordinal.{0})
    (hα : α < leastTI h) (env : ℕ → ZFSet.{0}) :
    OrigEvalFull h α zfcExtensionalityFormula env ∧
    OrigEvalFull h α zfcEmptyFormula env ∧
    OrigEvalFull h α zfcPairingFormula env ∧
    OrigEvalFull h α zfcUnionFormula env ∧
    OrigEvalFull h α zfcPowersetFormula env ∧
    OrigEvalFull h α zfcInfinityFormula env ∧
    OrigEvalFull h α zfcFoundationFormula env ∧
    OrigEvalFull h α zfcChoiceFormula env :=
  ⟨origU_satisfies_extensionality h α hα env,
   origU_satisfies_empty h α hα env,
   origU_satisfies_pairing h α hα env,
   origU_satisfies_union h α hα env,
   origU_satisfies_powerset h α hα env,
   origU_satisfies_infinity h α hα env,
   origU_satisfies_foundation h α hα env,
   origU_satisfies_choice h α hα env⟩

/-- Full object-language `OrigFormula` Separation schema across all levels
`α < leastTI h` (allowing `U` and `Θ` and arbitrary parameters in `origU h α`). -/
def OrigExtendedSeparationParam (h : ∃ κ : Ordinal.{0}, TI κ) : Prop :=
  ∀ (α : Ordinal.{0}), α < leastTI h → ∀ (P : OrigFormula) (A : ZFSet.{0})
      (i : ℕ) (env : ℕ → ZFSet.{0}),
    A ∈ origU h α → (∀ k, env k ∈ origU h α) →
    ∃ B : ZFSet.{0}, B ∈ origU h α ∧
      ∀ x : ZFSet.{0}, x ∈ B ↔ x ∈ A ∧ OrigEvalFull h α P (Function.update env i x)

theorem origExtendedSeparationParam (h : ∃ κ : Ordinal.{0}, TI κ) :
    OrigExtendedSeparationParam h := by
  intro α _hα P A i env hA _henv
  refine ⟨ZFSet.sep (fun x => OrigEvalFull h α P (Function.update env i x)) A,
    Grothendieck.sep_mem hA _, ?_⟩
  intro x
  exact ZFSet.mem_sep

/-- Existence of a Kuratowski choice function in `origU h α` (with exact domain `F`
and no extraneous elements) for every family `F ∈ origU h α` of nonempty sets. -/
theorem origU_choice_fn (h : ∃ κ : Ordinal.{0}, TI κ) {α : Ordinal.{0}}
    (hα : α < leastTI h) {F : ZFSet.{0}} (hF : F ∈ origU h α)
    (hne : ∀ A ∈ F, ∃ y, y ∈ A) :
    ∃ g ∈ origU h α,
      (∀ p ∈ g, ∃ A ∈ F, ∃ y ∈ A, p = ZFSet.pair A y) ∧
      (∀ A ∈ F, ∃! y, y ∈ A ∧ ZFSet.pair A y ∈ g) := by
  have hlim := origU_isSuccLimit h hα
  let dom := F ∪ ZFSet.sUnion F
  have hdomU : dom ∈ origU h α :=
    Grothendieck.union_mem hF (Grothendieck.sUnion_mem hF)
  let bound := ZFSet.powerset (ZFSet.powerset dom)
  have hboundU : bound ∈ origU h α :=
    Grothendieck.powerset_mem hlim (Grothendieck.powerset_mem hlim hdomU)
  let g : ZFSet.{0} :=
    ZFSet.sep (fun p => ∃ A ∈ F, p = ZFSet.pair A (zfChoice A)) bound
  have hgU : g ∈ origU h α := Grothendieck.sep_mem hboundU _
  refine ⟨g, hgU, ?_, ?_⟩
  · intro p hp
    rcases (ZFSet.mem_sep.mp hp).2 with ⟨A, hAF, rfl⟩
    exact ⟨A, hAF, zfChoice A, zfChoice_mem (hne A hAF), rfl⟩
  intro A hAF
  have hcA : zfChoice A ∈ A := zfChoice_mem (hne A hAF)
  have hpairB : ZFSet.pair A (zfChoice A) ∈ bound := by
    rw [ZFSet.mem_powerset]
    intro z hz
    rw [ZFSet.mem_powerset]
    intro w hw
    rw [ZFSet.pair, ZFSet.mem_pair] at hz
    rcases hz with rfl | rfl
    · rw [ZFSet.mem_singleton] at hw
      rw [hw]
      exact ZFSet.mem_union.mpr (Or.inl hAF)
    · rw [ZFSet.mem_pair] at hw
      rcases hw with rfl | rfl
      · exact ZFSet.mem_union.mpr (Or.inl hAF)
      · exact ZFSet.mem_union.mpr (Or.inr (ZFSet.mem_sUnion.mpr ⟨A, hAF, hcA⟩))
  have hpairG : ZFSet.pair A (zfChoice A) ∈ g :=
    ZFSet.mem_sep.mpr ⟨hpairB, A, hAF, rfl⟩
  refine ⟨zfChoice A, ⟨hcA, hpairG⟩, ?_⟩
  rintro y ⟨_, hpy⟩
  rcases (ZFSet.mem_sep.mp hpy).2 with ⟨B, _hBF, hpeq⟩
  have hinj := ZFSet.pair_injective hpeq
  have hAB : A = B := hinj.1
  subst hAB
  exact hinj.2

/-- The complete full-ordinal theory satisfied by `V_{leastTI h}`:
all 8 object-language ZFC sentences at every level `α < leastTI h`,
full object-language Separation, full object-language Replacement,
Kuratowski choice functions at every level, layerwise unary `Θ`-free `Henkin₁`,
`U₂`, `U₃`, and `WO(U(0))` in `U(1)`. -/
theorem V_leastTI_FullModel_satisfies_origT_complete (h : ∃ κ : Ordinal.{0}, TI κ) :
    (∀ (α : Ordinal.{0}), α < leastTI h → ∀ (env : ℕ → ZFSet.{0}),
      OrigEvalFull h α zfcExtensionalityFormula env ∧
      OrigEvalFull h α zfcEmptyFormula env ∧
      OrigEvalFull h α zfcPairingFormula env ∧
      OrigEvalFull h α zfcUnionFormula env ∧
      OrigEvalFull h α zfcPowersetFormula env ∧
      OrigEvalFull h α zfcInfinityFormula env ∧
      OrigEvalFull h α zfcFoundationFormula env ∧
      OrigEvalFull h α zfcChoiceFormula env) ∧
    OrigExtendedSeparationParam h ∧
    OrigExtendedReplacementParam h ∧
    (∀ (α : Ordinal.{0}), α < leastTI h → ∀ (F : ZFSet.{0}), F ∈ origU h α →
      (∀ A ∈ F, ∃ y, y ∈ A) →
      ∃ g ∈ origU h α,
        (∀ p ∈ g, ∃ A ∈ F, ∃ y ∈ A, p = ZFSet.pair A y) ∧
        (∀ A ∈ F, ∃! y, y ∈ A ∧ ZFSet.pair A y ∈ g)) ∧
    (∀ {α : Ordinal.{0}} (_hα : α < leastTI h) (i : ℕ) (P : OrigFormula)
      (env : ℕ → ZFSet.{0}),
      hasTheta P = false → freeVars P ⊆ {i} →
      (∃ x ∈ origU h α, OrigEvalFull h α P (Function.update env i x)) →
      OrigEvalFull h α P
        (Function.update env i (origHenkinAt h α (vnNat.{0} (origMetaCode P))))) ∧
    (∀ {β α : Ordinal.{0}}, β < α → α < leastTI h →
      univFnFull h β.toZFSet ∈ univFnFull h α.toZFSet ∧
        uFnAt h α β = univFnFull h β.toZFSet) ∧
    (∀ (α : Ordinal.{0}) (_hα : α < leastTI h),
      (inaccOrd h α).card.IsInaccessible ∧
      (inaccOrd h α).card.ord = inaccOrd h α ∧
      univFnFull h α.toZFSet = ZFSet.vonNeumann (inaccOrd h α) ∧
      (∅ : ZFSet.{0}) ∈ univFnFull h α.toZFSet ∧
      (∀ x ∈ univFnFull h α.toZFSet, ∀ y ∈ x, y ∈ univFnFull h α.toZFSet) ∧
      (∀ x ∈ univFnFull h α.toZFSet, ∀ y ∈ univFnFull h α.toZFSet,
        ({x, y} : ZFSet.{0}) ∈ univFnFull h α.toZFSet) ∧
      (∀ x ∈ univFnFull h α.toZFSet, ZFSet.sUnion x ∈ univFnFull h α.toZFSet) ∧
      (∀ x ∈ univFnFull h α.toZFSet, x.powerset ∈ univFnFull h α.toZFSet) ∧
      (∀ x ∈ univFnFull h α.toZFSet, ∀ P : ZFSet.{0} → Prop,
        ZFSet.sep P x ∈ univFnFull h α.toZFSet) ∧
      (∀ {n : ℕ} {A : ZFSet.{0}}, A ∈ univFnFull h α.toZFSet →
        ∀ (params : Fin n → ZFSet.{0}),
          (∀ i, params i ∈ univFnFull h α.toZFSet) →
        ∀ R : ZFSet.{0} → (Fin n → ZFSet.{0}) → ZFSet.{0} → Prop,
          (∀ x ∈ A, ∃! y, R x params y) →
          (∀ x ∈ A, ∀ y, R x params y → y ∈ univFnFull h α.toZFSet) →
          ∃ B : ZFSet.{0}, B ∈ univFnFull h α.toZFSet ∧
            ∀ y : ZFSet.{0}, y ∈ B ↔ ∃ x ∈ A, R x params y)) ∧
    (origHenkinAt h 1 (vnNat.{0} (origMetaCode origWOU0Formula)) ∈ origU h 1 ∧
      IsStrictWellOrderOn
        (origHenkinAt h 1 (vnNat.{0} (origMetaCode origWOU0Formula))) (origU h 0)) := by
  have hbase := V_leastTI_FullModel_satisfies_origT h
  exact ⟨fun α hα env => origU_satisfies_ZFC_U1 h α hα env,
    origExtendedSeparationParam h,
    hbase.1,
    fun α hα F hF hne => origU_choice_fn h hα hF hne,
    hbase.2.1,
    hbase.2.2.1,
    hbase.2.2.2.1,
    hbase.2.2.2.2⟩
