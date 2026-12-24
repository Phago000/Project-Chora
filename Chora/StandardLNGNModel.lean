/-
Copyright (c) 2026 Project Chora. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Project Chora
-/
module

public import Chora.GrothendieckUniverse
public import Chora.CoherentLNGN

/-!
# Standard LNGN models in rank initial segments

For a reflection hypothesis, `univFnRaw` interprets the universe operator on
coded ordinals as the next inaccessible rank.  The carrier `V_γ` with
`γ ≥ kappaEps0` is packaged as an `LNGNAdmissibleModel.{1}`; two instances are
the minimal model `I_min` at `κ_{ε₀}` and the model at `leastTI`.
-/

set_option linter.style.longLine false
set_option linter.unusedSimpArgs false
set_option linter.style.multiGoal false
set_option linter.style.numericProjections false
@[expose] public section

open Ordinal
attribute [local instance] Classical.propDecidable

theorem kappaEps0_pos (h : ∃ κ : Ordinal.{0}, TI κ) : 0 < kappaEps0 h :=
  lt_trans Ordinal.omega0_pos
    (Grothendieck.omega0_lt_of_card_inaccessible (kappaEps0_isInaccessible h))

/-- The raw universe operator on `ZFSet`: next inaccessible rank on coded ordinals. -/
noncomputable def univFnRaw (h : ∃ κ : Ordinal.{0}, TI κ) (x : ZFSet.{0}) : ZFSet.{0} :=
  if x = x.rank.toZFSet ∧ x.rank < eps0 then
    ZFSet.vonNeumann (inaccOrd h x.rank)
  else ∅

theorem univFnRaw_mem_vonNeumann (h : ∃ κ : Ordinal.{0}, TI κ)
    {γ : Ordinal.{0}} (hγ : kappaEps0 h ≤ γ) {x : ZFSet.{0}}
    (_hx : x ∈ ZFSet.vonNeumann γ) :
    univFnRaw h x ∈ ZFSet.vonNeumann γ := by
  unfold univFnRaw
  by_cases hc : x = x.rank.toZFSet ∧ x.rank < eps0
  · rw [ite_eq_left hc]
    rw [ZFSet.mem_vonNeumann, ZFSet.rank_vonNeumann]
    exact lt_of_lt_of_le (inaccOrd_lt_kappaEps0 h hc.2) hγ
  · rw [ite_eq_right hc, ZFSet.mem_vonNeumann, ZFSet.rank_empty]
    exact lt_of_lt_of_le
      (lt_trans Ordinal.omega0_pos
        (Grothendieck.omega0_lt_of_card_inaccessible (kappaEps0_isInaccessible h))) hγ

theorem univFnRaw_toZFSet (h : ∃ κ : Ordinal.{0}, TI κ) (α : CNFOrd) :
    univFnRaw h (α.val.toOrdinal).toZFSet = ZFSet.vonNeumann (inacc h α) := by
  unfold univFnRaw
  have hx : (α.val.toOrdinal).toZFSet =
      ((α.val.toOrdinal).toZFSet).rank.toZFSet ∧
      ((α.val.toOrdinal).toZFSet).rank < eps0 := by
    constructor
    · rw [Ordinal.rank_toZFSet]
    · rw [Ordinal.rank_toZFSet]
      exact cnf_toOrdinal_lt_eps0 α
  rw [ite_eq_left hx]
  rw [Ordinal.rank_toZFSet]
  rfl

/-- The common von Neumann carrier model with universe functions determined by `h`. -/
noncomputable def vonNeumannLNGNModel (h : ∃ κ : Ordinal.{0}, TI κ)
    (γ : Ordinal.{0}) (hγ : kappaEps0 h ≤ γ) : LNGNAdmissibleModel.{1} :=
  let C : Type 1 := {x : ZFSet.{0} // x ∈ ZFSet.vonNeumann γ}
  have hγpos : 0 < γ := lt_of_lt_of_le (kappaEps0_pos h) hγ
  have hγω : Ordinal.omega0 < γ :=
    lt_of_lt_of_le (Grothendieck.omega0_lt_of_card_inaccessible (kappaEps0_isInaccessible h)) hγ
  let natEmb : ℕ → C := fun k =>
    ⟨vnNat.{0} k, by
      rw [ZFSet.mem_vonNeumann]
      rw [show (vnNat.{0} k).rank = (k : Ordinal.{0}) by simp [vnNat]]
      exact lt_trans (Ordinal.natCast_lt_omega0 k) hγω⟩
  let univ : C → C := fun a =>
    ⟨univFnRaw h a.val, univFnRaw_mem_vonNeumann h hγ a.property⟩
  let theta : C → C := fun a =>
    ⟨zfChoice a.val, zfChoice_mem_vonNeumann hγpos a.property⟩
  let cnfEmb : CNFOrd → C := fun α =>
    ⟨(α.val.toOrdinal).toZFSet, by
      rw [ZFSet.mem_vonNeumann, Ordinal.rank_toZFSet]
      exact lt_of_lt_of_le (lt_trans (cnf_toOrdinal_lt_eps0 α) (eps0_lt_kappaEps0 h)) hγ⟩
  let univAt : CNFOrd → C → C := fun α a =>
    if (univ a).val ∈ ZFSet.vonNeumann (inacc h α) then univ a else natEmb 0
  let thetaAt : CNFOrd → C → C := fun α a =>
    if (theta a).val ∈ ZFSet.vonNeumann (inacc h α) then theta a else natEmb 0
  { Carrier := C
    mem := fun a b => a.val ∈ b.val
    univFn := univ
    thetaFn := theta
    natEmbed := natEmb
    natEmbed_inj := by
      intro i j hij
      exact vnNat_injective (congrArg Subtype.val hij)
    natEmbed_zero_empty := by
      intro z
      exact vnNat_zero_empty z.val
    natEmbed_zero_uniq := by
      intro a ha
      apply Subtype.ext
      apply vnNat_zero_uniq
      intro z hz
      have hzV : z ∈ ZFSet.vonNeumann γ :=
        (ZFSet.isTransitive_vonNeumann γ).subset_of_mem a.property hz
      exact (ha ⟨z, hzV⟩) hz
    natEmbed_succ_iff := by
      intro k z
      change z.val ∈ vnNat.{0} (k + 1) ↔ z.val ∈ vnNat.{0} k ∨ z = natEmb k
      rw [vnNat_succ_iff]
      constructor
      · intro h
        rcases h with h1 | h2
        · exact Or.inl h1
        · exact Or.inr (Subtype.ext h2)
      · intro h
        rcases h with h1 | h2
        · exact Or.inl h1
        · exact Or.inr (congrArg Subtype.val h2)
    natEmbed_succ_uniq := by
      intro k a ha
      apply Subtype.ext
      apply vnNat_succ_uniq k a.val
      intro z
      constructor
      · intro hz
        have hzV : z ∈ ZFSet.vonNeumann γ :=
          (ZFSet.isTransitive_vonNeumann γ).subset_of_mem a.property hz
        have hh := (ha ⟨z, hzV⟩).1 hz
        rcases hh with h1 | h2
        · exact Or.inl h1
        · exact Or.inr (congrArg Subtype.val h2)
      · intro hz
        have hzV : z ∈ ZFSet.vonNeumann γ := by
          rcases hz with h1 | rfl
          · exact (ZFSet.isTransitive_vonNeumann γ).subset_of_mem
              (natEmb k).property h1
          · exact (natEmb k).property
        have hh := (ha ⟨z, hzV⟩).2
        apply hh
        rcases hz with h1 | h2
        · exact Or.inl h1
        · exact Or.inr (Subtype.ext h2)
    cnfEmbed := cnfEmb
    univFnAt := univAt
    thetaFnAt := thetaAt
    univ_contains_nat := by
      intro α k
      have hval : (univ (cnfEmb α)).val = ZFSet.vonNeumann (inacc h α) :=
        univFnRaw_toZFSet h α
      change (natEmb k).val ∈ (univ (cnfEmb α)).val
      rw [hval]
      change vnNat.{0} k ∈ ZFSet.vonNeumann (inacc h α)
      rw [ZFSet.mem_vonNeumann]
      rw [show (vnNat.{0} k).rank = (k : Ordinal.{0}) by simp [vnNat]]
      exact lt_trans (Ordinal.natCast_lt_omega0 k) (omega0_lt_inacc h α)
    univFnAt_mem := by
      intro α x _hx
      have hval : (univ (cnfEmb α)).val = ZFSet.vonNeumann (inacc h α) :=
        univFnRaw_toZFSet h α
      dsimp only [univAt]
      by_cases hxmem : (univ x).val ∈ ZFSet.vonNeumann (inacc h α)
      · rw [ite_eq_left hxmem, hval]
        exact hxmem
      · rw [ite_eq_right hxmem, hval]
        change vnNat.{0} 0 ∈ ZFSet.vonNeumann (inacc h α)
        rw [ZFSet.mem_vonNeumann]
        rw [show (vnNat.{0} 0).rank = (0 : Ordinal.{0}) by simp [vnNat]]
        exact lt_trans Ordinal.omega0_pos (omega0_lt_inacc h α)
    univFnAt_agree := by
      intro α β hβα
      have hmem : (univ (cnfEmb β)).val ∈ ZFSet.vonNeumann (inacc h α) := by
        change univFnRaw h (β.val.toOrdinal).toZFSet ∈ ZFSet.vonNeumann (inacc h α)
        rw [univFnRaw_toZFSet h β, ZFSet.mem_vonNeumann, ZFSet.rank_vonNeumann]
        exact inacc_strictMono h hβα
      dsimp only [univAt]
      simp [hmem]
    thetaFnAt_mem := by
      intro α x _hx
      have hval : (univ (cnfEmb α)).val = ZFSet.vonNeumann (inacc h α) :=
        univFnRaw_toZFSet h α
      dsimp only [thetaAt]
      by_cases hxmem : (theta x).val ∈ ZFSet.vonNeumann (inacc h α)
      · rw [ite_eq_left hxmem, hval]
        exact hxmem
      · rw [ite_eq_right hxmem, hval]
        change vnNat.{0} 0 ∈ ZFSet.vonNeumann (inacc h α)
        rw [ZFSet.mem_vonNeumann]
        rw [show (vnNat.{0} 0).rank = (0 : Ordinal.{0}) by simp [vnNat]]
        exact lt_trans Ordinal.omega0_pos (omega0_lt_inacc h α) }

/-- The minimal model carried by `V_{κ_{ε₀}}`. -/
noncomputable def I_min (h : ∃ κ : Ordinal.{0}, TI κ) : LNGNAdmissibleModel.{1} :=
  vonNeumannLNGNModel h (kappaEps0 h) le_rfl

/-- The model carried by `V_{leastTI}`. -/
noncomputable def V_kappa0_Model (h : ∃ κ : Ordinal.{0}, TI κ) :
    LNGNAdmissibleModel.{1} :=
  vonNeumannLNGNModel h (leastTI h) (le_of_lt (kappaEps0_lt_leastTI h))


private theorem model_cnfEmbed_val (h : ∃ κ : Ordinal.{0}, TI κ)
    (γ : Ordinal.{0}) (hγ : kappaEps0 h ≤ γ) (α : CNFOrd) :
    ((vonNeumannLNGNModel h γ hγ).cnfEmbed α).val = (α.val.toOrdinal).toZFSet := rfl

private theorem model_univ_cnfEmbed_val (h : ∃ κ : Ordinal.{0}, TI κ)
    (γ : Ordinal.{0}) (hγ : kappaEps0 h ≤ γ) (α : CNFOrd) :
    ((vonNeumannLNGNModel h γ hγ).univFn
        ((vonNeumannLNGNModel h γ hγ).cnfEmbed α)).val =
      ZFSet.vonNeumann (inacc h α) := by
  change univFnRaw h (α.val.toOrdinal).toZFSet = _
  exact univFnRaw_toZFSet h α

/-- The standard models satisfy the coherence interface. -/
theorem vonNeumannLNGNModel_coherent (h : ∃ κ : Ordinal.{0}, TI κ)
    (γ : Ordinal.{0}) (hγ : kappaEps0 h ≤ γ) :
    CoherentLNGNModel (vonNeumannLNGNModel h γ hγ) := by
  classical
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro α x
    change x.val ∈ (α.val.toOrdinal).toZFSet ↔
      ∃ β : CNFOrd, β < α ∧ x = (vonNeumannLNGNModel h γ hγ).cnfEmbed β
    constructor
    · intro hx
      rcases Ordinal.mem_toZFSet_iff.mp hx with ⟨δ, hδ, hδx⟩
      rcases exists_cnfOrd_of_lt_eps0 δ
        (lt_trans hδ (cnf_toOrdinal_lt_eps0 α)) with ⟨β, hβδ⟩
      have hβα : β < α :=
        (cnf_lt_iff_toOrdinal_lt β α).2 (by rw [hβδ]; exact hδ)
      refine ⟨β, hβα, ?_⟩
      apply Subtype.ext
      change x.val = (β.val.toOrdinal).toZFSet
      rw [← hδx, ← hβδ]
    · rintro ⟨β, hβα, rfl⟩
      change (β.val.toOrdinal).toZFSet ∈ (α.val.toOrdinal).toZFSet
      rw [Ordinal.mem_toZFSet_iff]
      exact ⟨β.val.toOrdinal, (cnf_lt_iff_toOrdinal_lt β α).1 hβα, rfl⟩
  · intro α a ha
    apply Subtype.ext
    apply ZFSet.ext
    intro z
    constructor
    · intro hz
      have hzV : z ∈ ZFSet.vonNeumann γ :=
        (ZFSet.isTransitive_vonNeumann γ).subset_of_mem a.property hz
      have hx := (ha ⟨z, hzV⟩).1 hz
      rcases hx with ⟨β, hβα, hβeq⟩
      change z ∈ (α.val.toOrdinal).toZFSet
      rw [Ordinal.mem_toZFSet_iff]
      refine ⟨β.val.toOrdinal, (cnf_lt_iff_toOrdinal_lt β α).1 hβα, ?_⟩
      exact (congrArg Subtype.val hβeq).symm
    · intro hz
      change z ∈ (α.val.toOrdinal).toZFSet at hz
      rcases Ordinal.mem_toZFSet_iff.mp hz with ⟨δ, hδ, hδz⟩
      rcases exists_cnfOrd_of_lt_eps0 δ
        (lt_trans hδ (cnf_toOrdinal_lt_eps0 α)) with ⟨β, hβδ⟩
      have hβα : β < α :=
        (cnf_lt_iff_toOrdinal_lt β α).2 (by rw [hβδ]; exact hδ)
      have hzV : z ∈ ZFSet.vonNeumann γ := by
        rw [← hδz]
        rw [ZFSet.mem_vonNeumann, Ordinal.rank_toZFSet]
        exact lt_of_lt_of_le
          (lt_trans (lt_trans hδ (cnf_toOrdinal_lt_eps0 α)) (eps0_lt_kappaEps0 h)) hγ
      refine (ha ⟨z, hzV⟩).2 ⟨β, hβα, ?_⟩
      apply Subtype.ext
      change z = (β.val.toOrdinal).toZFSet
      rw [← hδz, ← hβδ]
  · intro α x hx hy
    have hval := model_univ_cnfEmbed_val h γ hγ α
    have hy' : ((vonNeumannLNGNModel h γ hγ).univFn x).val ∈
        ZFSet.vonNeumann (inacc h α) := by
      rw [← hval]
      exact hy
    change (if ((vonNeumannLNGNModel h γ hγ).univFn x).val ∈
        ZFSet.vonNeumann (inacc h α) then
          (vonNeumannLNGNModel h γ hγ).univFn x else
          (vonNeumannLNGNModel h γ hγ).natEmbed 0) =
      (vonNeumannLNGNModel h γ hγ).univFn x
    rw [ite_eq_left hy']
  · intro α x hx hy
    have hval := model_univ_cnfEmbed_val h γ hγ α
    have hy' : ((vonNeumannLNGNModel h γ hγ).univFn x).val ∉
        ZFSet.vonNeumann (inacc h α) := by
      intro hmem
      apply hy
      change ((vonNeumannLNGNModel h γ hγ).univFn x).val ∈
        ((vonNeumannLNGNModel h γ hγ).univFn
          ((vonNeumannLNGNModel h γ hγ).cnfEmbed α)).val
      rw [hval]
      exact hmem
    change (if ((vonNeumannLNGNModel h γ hγ).univFn x).val ∈
        ZFSet.vonNeumann (inacc h α) then
          (vonNeumannLNGNModel h γ hγ).univFn x else
          (vonNeumannLNGNModel h γ hγ).natEmbed 0) =
      (vonNeumannLNGNModel h γ hγ).natEmbed 0
    rw [ite_eq_right hy']
  · intro α x hx hy
    have hval := model_univ_cnfEmbed_val h γ hγ α
    have hy' : ((vonNeumannLNGNModel h γ hγ).thetaFn x).val ∈
        ZFSet.vonNeumann (inacc h α) := by
      rw [← hval]
      exact hy
    change (if ((vonNeumannLNGNModel h γ hγ).thetaFn x).val ∈
        ZFSet.vonNeumann (inacc h α) then
          (vonNeumannLNGNModel h γ hγ).thetaFn x else
          (vonNeumannLNGNModel h γ hγ).natEmbed 0) =
      (vonNeumannLNGNModel h γ hγ).thetaFn x
    rw [ite_eq_left hy']
  · intro α x hx hy
    have hval := model_univ_cnfEmbed_val h γ hγ α
    have hy' : ((vonNeumannLNGNModel h γ hγ).thetaFn x).val ∉
        ZFSet.vonNeumann (inacc h α) := by
      intro hmem
      apply hy
      change ((vonNeumannLNGNModel h γ hγ).thetaFn x).val ∈
        ((vonNeumannLNGNModel h γ hγ).univFn
          ((vonNeumannLNGNModel h γ hγ).cnfEmbed α)).val
      rw [hval]
      exact hmem
    change (if ((vonNeumannLNGNModel h γ hγ).thetaFn x).val ∈
        ZFSet.vonNeumann (inacc h α) then
          (vonNeumannLNGNModel h γ hγ).thetaFn x else
          (vonNeumannLNGNModel h γ hγ).natEmbed 0) =
      (vonNeumannLNGNModel h γ hγ).natEmbed 0
    rw [ite_eq_right hy']


/-- Replacement for the full-domain semantics of the extended language `{=,∈,U,Θ}`. -/
def FOUExtendedReplacement (M : UniverseModel.{u}) : Prop :=
  ∀ (φ : LNGNFormula) (hws : WellScoped 1 φ = true) (A : M.Carrier),
    (∀ x : M.Carrier, M.mem x A →
      ∃! y : M.Carrier, FOUEval M φ hws y (fun _ : Fin 1 => x)) →
    ∃ B : M.Carrier, ∀ y : M.Carrier,
      M.mem y B ↔ ∃ x : M.Carrier, M.mem x A ∧
        FOUEval M φ hws y (fun _ : Fin 1 => x)

/-- Replacement inside a local universe carrier `U(α)` of an LNGN model. -/
def LNGNInExtendedReplacement (M : LNGNAdmissibleModel.{u}) (α : CNFOrd) : Prop :=
  ∀ (φ : LNGNFormula) (hws : WellScoped 1 φ = true) (A : M.Carrier),
    M.mem A (univCarrier M α) →
    (∀ x : M.Carrier, M.mem x A →
      ∃! y : M.Carrier, M.mem y (univCarrier M α) ∧
        LNGNEvalIn M α φ hws y (fun _ : Fin 1 => x)) →
    ∃ B : M.Carrier, M.mem B (univCarrier M α) ∧ ∀ y : M.Carrier,
      M.mem y B ↔ M.mem y (univCarrier M α) ∧
        ∃ x : M.Carrier, M.mem x A ∧
          LNGNEvalIn M α φ hws y (fun _ : Fin 1 => x)

private theorem vonNeumannLNGNModel_foUExtendedReplacement
    (h : ∃ κ : Ordinal.{0}, TI κ) (γ : Ordinal.{0}) (hγ : kappaEps0 h ≤ γ)
    (hcard : γ.card.IsInaccessible) (hord : γ.card.ord = γ) :
    FOUExtendedReplacement (vonNeumannLNGNModel h γ hγ).toUniverseModel := by
  classical
  intro φ hws A hrel
  let M := vonNeumannLNGNModel h γ hγ
  let R : ZFSet.{0} → ZFSet.{0} → Prop := fun x y =>
    ∃ (hxV : x ∈ ZFSet.vonNeumann γ) (hyV : y ∈ ZFSet.vonNeumann γ),
      FOUEval M.toUniverseModel φ hws ⟨y, hyV⟩
        (fun _ : Fin 1 => (⟨x, hxV⟩ : M.Carrier))
  have hfunZ : ∀ x ∈ A.val, ∃! y : ZFSet.{0}, R x y := by
    intro x hx
    have hxV : x ∈ ZFSet.vonNeumann γ :=
      (ZFSet.isTransitive_vonNeumann γ).subset_of_mem A.property hx
    rcases hrel ⟨x, hxV⟩ hx with ⟨yc, hyc, huniqc⟩
    refine ⟨yc.val, ⟨hxV, yc.property, ?_⟩, ?_⟩
    · exact hyc
    · intro y hy
      rcases hy with ⟨hxV', hyV, hφ⟩
      let yc' : M.Carrier := ⟨y, hyV⟩
      have hφ' : FOUEval M.toUniverseModel φ hws yc'
          (fun _ : Fin 1 => (⟨x, hxV⟩ : M.Carrier)) := by
        simpa using hφ
      have hyeq : yc' = yc := huniqc yc' hφ'
      exact congrArg Subtype.val hyeq
  have hvalZ : ∀ x ∈ A.val, ∀ y : ZFSet.{0}, R x y →
      y ∈ ZFSet.vonNeumann γ := by
    intro x _ y hy
    exact hy.2.1
  rcases vonNeumann_secondOrder_replacement hcard hord A.property R hfunZ hvalZ with
    ⟨Bval, hBV, hBiff⟩
  refine ⟨⟨Bval, hBV⟩, ?_⟩
  intro y
  constructor
  · intro hyB
    rcases (hBiff y.val).1 hyB with ⟨x, hxA, hxR⟩
    rcases hxR with ⟨hxV, _hyV, hφ⟩
    refine ⟨⟨x, hxV⟩, hxA, ?_⟩
    have hycEq : (⟨y.val, _hyV⟩ : M.Carrier) = y := Subtype.ext rfl
    simpa [hycEq] using hφ
  · rintro ⟨x, hxA, hφ⟩
    have hxR : R x.val y.val := ⟨x.property, y.property, hφ⟩
    exact (hBiff y.val).2 ⟨x.val, hxA, hxR⟩

/-- The full-domain replacement scheme for the minimal model. -/
theorem I_min_extended_replacement (h : ∃ κ : Ordinal.{0}, TI κ) :
    FOUExtendedReplacement (I_min h).toUniverseModel :=
  vonNeumannLNGNModel_foUExtendedReplacement h (kappaEps0 h) le_rfl
    (kappaEps0_isInaccessible h) (kappaEps0_card_ord_eq h)


private theorem vonNeumannLNGNModel_lngnInExtendedReplacement
    (h : ∃ κ : Ordinal.{0}, TI κ) (γ : Ordinal.{0}) (hγ : kappaEps0 h ≤ γ)
    (_hcard : γ.card.IsInaccessible) (_hord : γ.card.ord = γ) (α : CNFOrd) :
    LNGNInExtendedReplacement (vonNeumannLNGNModel h γ hγ) α := by
  classical
  intro φ hws A hA hrel
  let M := vonNeumannLNGNModel h γ hγ
  let δ : Ordinal.{0} := inacc h α
  have hδltκ : δ < kappaEps0 h := inacc_lt_kappaEps0 h α
  have hδγ : δ ≤ γ := le_trans (le_of_lt hδltκ) hγ
  have hAV : A.val ∈ ZFSet.vonNeumann δ := by
    have h' : A.val ∈ (M.univFn (M.cnfEmbed α)).val := hA
    rw [model_univ_cnfEmbed_val h γ hγ α] at h'
    exact h'
  have hcardδ : δ.card.IsInaccessible := by
    simpa [δ, inacc] using inaccOrd_card_isInaccessible h α.val.toOrdinal
      (cnf_toOrdinal_lt_eps0 α)
  have hordδ : δ.card.ord = δ := inacc_card_ord_eq h α
  let embC : ∀ (z : ZFSet.{0}), z ∈ ZFSet.vonNeumann δ → M.Carrier :=
    fun z hz => ⟨z, ZFSet.vonNeumann_subset_of_le hδγ hz⟩
  let R : ZFSet.{0} → ZFSet.{0} → Prop := fun x y =>
    ∃ (hxU : x ∈ ZFSet.vonNeumann δ) (hyU : y ∈ ZFSet.vonNeumann δ),
      LNGNEvalIn M α φ hws (embC y hyU) (fun _ : Fin 1 => embC x hxU)
  have hfunZ : ∀ x ∈ A.val, ∃! y : ZFSet.{0}, R x y := by
    intro x hx
    have hxU : x ∈ ZFSet.vonNeumann δ :=
      (ZFSet.isTransitive_vonNeumann δ).subset_of_mem hAV hx
    have hxγ : x ∈ ZFSet.vonNeumann γ :=
      ZFSet.vonNeumann_subset_of_le hδγ hxU
    let xc : M.Carrier := ⟨x, hxγ⟩
    rcases hrel xc hx with ⟨yc, hyc, huniqc⟩
    have hycU : yc.val ∈ ZFSet.vonNeumann δ := by
      have h' : yc.val ∈ (M.univFn (M.cnfEmbed α)).val := hyc.1
      rw [model_univ_cnfEmbed_val h γ hγ α] at h'
      exact h'
    refine ⟨yc.val, ?_, ?_⟩
    · have hycEq : yc = embC yc.val hycU := Subtype.ext rfl
      have hxcEq : xc = embC x hxU := Subtype.ext rfl
      refine ⟨hxU, hycU, ?_⟩
      rw [← hycEq, ← hxcEq]
      exact hyc.2
    · intro y hy
      rcases hy with ⟨hxU', hyU, hφ⟩
      let yc' : M.Carrier := embC y hyU
      have hφ' : LNGNEvalIn M α φ hws yc' (fun _ : Fin 1 => xc) := by
        have hxcEq : embC x hxU' = xc := Subtype.ext rfl
        simpa [hxcEq] using hφ
      have hyc'In : M.mem yc' (univCarrier M α) := by
        change y ∈ (M.univFn (M.cnfEmbed α)).val
        rw [model_univ_cnfEmbed_val h γ hγ α]
        exact hyU
      have hyeq : yc' = yc := huniqc yc' ⟨hyc'In, hφ'⟩
      exact congrArg Subtype.val hyeq
  have hvalZ : ∀ x ∈ A.val, ∀ y : ZFSet.{0}, R x y →
      y ∈ ZFSet.vonNeumann δ := by
    intro x _ y hy
    exact hy.2.1
  rcases vonNeumann_secondOrder_replacement (γ := δ) hcardδ hordδ hAV R hfunZ hvalZ with
    ⟨Bval, hBV, hBiff⟩
  have hBγ : Bval ∈ ZFSet.vonNeumann γ :=
    ZFSet.vonNeumann_subset_of_le hδγ hBV
  refine ⟨⟨Bval, hBγ⟩, ?_, ?_⟩
  · change Bval ∈ (M.univFn (M.cnfEmbed α)).val
    rw [model_univ_cnfEmbed_val h γ hγ α]
    exact hBV
  · intro y
    constructor
    · intro hyB
      rcases (hBiff y.val).1 hyB with ⟨x, hxA, hxR⟩
      rcases hxR with ⟨hxU, hyU, hφ⟩
      have hyIn : M.mem y (univCarrier M α) := by
        change y.val ∈ (M.univFn (M.cnfEmbed α)).val
        rw [model_univ_cnfEmbed_val h γ hγ α]
        exact hyU
      refine ⟨hyIn, embC x hxU, hxA, ?_⟩
      have hyEq : y = embC y.val hyU := Subtype.ext rfl
      rw [hyEq]
      exact hφ
    · rintro ⟨hyIn, x, hxA, hφ⟩
      have hyU : y.val ∈ ZFSet.vonNeumann δ := by
        have h' : y.val ∈ (M.univFn (M.cnfEmbed α)).val := hyIn
        rw [model_univ_cnfEmbed_val h γ hγ α] at h'
        exact h'
      have hxU : x.val ∈ ZFSet.vonNeumann δ :=
        (ZFSet.isTransitive_vonNeumann δ).subset_of_mem hAV hxA
      have hxR : R x.val y.val := by
        refine ⟨hxU, hyU, ?_⟩
        have hxEq : x = embC x.val hxU := Subtype.ext rfl
        have hyEq : y = embC y.val hyU := Subtype.ext rfl
        rw [← hyEq, ← hxEq]
        exact hφ
      exact (hBiff y.val).2 ⟨x.val, hxA, hxR⟩

/-- Replacement in every local universe `U(α)` of the minimal model. -/
theorem I_min_univ_extended_replacement (h : ∃ κ : Ordinal.{0}, TI κ)
    (α : CNFOrd) : LNGNInExtendedReplacement (I_min h) α :=
  vonNeumannLNGNModel_lngnInExtendedReplacement h (kappaEps0 h) le_rfl
    (kappaEps0_isInaccessible h) (kappaEps0_card_ord_eq h) α


theorem I_min_coherent (h : ∃ κ : Ordinal.{0}, TI κ) :
    CoherentLNGNModel (I_min h) :=
  vonNeumannLNGNModel_coherent h (kappaEps0 h) le_rfl

theorem V_kappa0_coherent (h : ∃ κ : Ordinal.{0}, TI κ) :
    CoherentLNGNModel (V_kappa0_Model h) :=
  vonNeumannLNGNModel_coherent h (leastTI h) (le_of_lt (kappaEps0_lt_leastTI h))

/-- The reference-theory package: coherence, replacement, and the two universe axioms. -/
def LNGNReferenceTheory (M : LNGNAdmissibleModel.{1}) : Prop :=
  CoherentLNGNModel M ∧
    FOUExtendedReplacement M.toUniverseModel ∧
    (∀ α : CNFOrd, LNGNInExtendedReplacement M α)

theorem I_min_models_reference_theory (h : ∃ κ : Ordinal.{0}, TI κ) :
    LNGNReferenceTheory (I_min h) :=
  ⟨I_min_coherent h, I_min_extended_replacement h, I_min_univ_extended_replacement h⟩


private theorem model_univFn_val (h : ∃ κ : Ordinal.{0}, TI κ)
    (γ : Ordinal.{0}) (hγ : kappaEps0 h ≤ γ)
    (a : (vonNeumannLNGNModel h γ hγ).Carrier) :
    ((vonNeumannLNGNModel h γ hγ).univFn a).val = univFnRaw h a.val := rfl

private theorem model_thetaFn_val (h : ∃ κ : Ordinal.{0}, TI κ)
    (γ : Ordinal.{0}) (hγ : kappaEps0 h ≤ γ)
    (a : (vonNeumannLNGNModel h γ hγ).Carrier) :
    ((vonNeumannLNGNModel h γ hγ).thetaFn a).val = zfChoice a.val := rfl

private theorem model_univFnAt_val (h : ∃ κ : Ordinal.{0}, TI κ)
    (γ : Ordinal.{0}) (hγ : kappaEps0 h ≤ γ) (α : CNFOrd)
    (a : (vonNeumannLNGNModel h γ hγ).Carrier) :
    ((vonNeumannLNGNModel h γ hγ).univFnAt α a).val =
      if ((vonNeumannLNGNModel h γ hγ).univFn a).val ∈
          ZFSet.vonNeumann (inacc h α) then
        ((vonNeumannLNGNModel h γ hγ).univFn a).val
      else vnNat.{0} 0 := by
    unfold vonNeumannLNGNModel
    dsimp only
    split_ifs <;> rfl

private theorem model_thetaFnAt_val (h : ∃ κ : Ordinal.{0}, TI κ)
    (γ : Ordinal.{0}) (hγ : kappaEps0 h ≤ γ) (α : CNFOrd)
    (a : (vonNeumannLNGNModel h γ hγ).Carrier) :
    ((vonNeumannLNGNModel h γ hγ).thetaFnAt α a).val =
      if ((vonNeumannLNGNModel h γ hγ).thetaFn a).val ∈
          ZFSet.vonNeumann (inacc h α) then
        ((vonNeumannLNGNModel h γ hγ).thetaFn a).val
      else vnNat.{0} 0 := by
    unfold vonNeumannLNGNModel
    dsimp only
    split_ifs <;> rfl


private theorem evalInTerm_inc_val (h : ∃ κ : Ordinal.{0}, TI κ)
    {γ₁ γ₂ : Ordinal.{0}} (hγ₁ : kappaEps0 h ≤ γ₁) (hγ₂ : kappaEps0 h ≤ γ₂)
    (hle : γ₁ ≤ γ₂) :
    ∀ (α : CNFOrd) {d : ℕ} (t : LNGNTerm) (hws : WellScopedTerm d t = true)
      (a : (vonNeumannLNGNModel h γ₁ hγ₁).Carrier)
      (env : Fin d → (vonNeumannLNGNModel h γ₁ hγ₁).Carrier),
      (LNGNEvalInTerm (vonNeumannLNGNModel h γ₂ hγ₂) α t hws
          ⟨a.val, ZFSet.vonNeumann_subset_of_le hle a.property⟩
          (fun i => ⟨(env i).val,
            ZFSet.vonNeumann_subset_of_le hle (env i).property⟩)).val =
        (LNGNEvalInTerm (vonNeumannLNGNModel h γ₁ hγ₁) α t hws a env).val := by
  intro α d t
  induction t with
  | x => intro hws a env; rfl
  | b i => intro hws a env; rfl
  | u t ih =>
      intro hws a env
      change ((vonNeumannLNGNModel h γ₂ hγ₂).univFnAt α
          (LNGNEvalInTerm (vonNeumannLNGNModel h γ₂ hγ₂) α t hws
            ⟨a.val, ZFSet.vonNeumann_subset_of_le hle a.property⟩
            (fun i => ⟨(env i).val,
              ZFSet.vonNeumann_subset_of_le hle (env i).property⟩))).val =
        ((vonNeumannLNGNModel h γ₁ hγ₁).univFnAt α
          (LNGNEvalInTerm (vonNeumannLNGNModel h γ₁ hγ₁) α t hws a env)).val
      rw [model_univFnAt_val h γ₂ hγ₂ α, model_univFnAt_val h γ₁ hγ₁ α]
      have hval := ih hws a env
      simp only [model_univFn_val, hval]
      split_ifs <;> simp_all
  | theta t ih =>
      intro hws a env
      change ((vonNeumannLNGNModel h γ₂ hγ₂).thetaFnAt α
          (LNGNEvalInTerm (vonNeumannLNGNModel h γ₂ hγ₂) α t hws
            ⟨a.val, ZFSet.vonNeumann_subset_of_le hle a.property⟩
            (fun i => ⟨(env i).val,
              ZFSet.vonNeumann_subset_of_le hle (env i).property⟩))).val =
        ((vonNeumannLNGNModel h γ₁ hγ₁).thetaFnAt α
          (LNGNEvalInTerm (vonNeumannLNGNModel h γ₁ hγ₁) α t hws a env)).val
      rw [model_thetaFnAt_val h γ₂ hγ₂ α, model_thetaFnAt_val h γ₁ hγ₁ α]
      have hval := ih hws a env
      simp only [model_thetaFn_val, hval]
      split_ifs <;> simp_all


private noncomputable def vnInc (h : ∃ κ : Ordinal.{0}, TI κ)
    {γ₁ γ₂ : Ordinal.{0}} (hγ₁ : kappaEps0 h ≤ γ₁) (hγ₂ : kappaEps0 h ≤ γ₂)
    (hle : γ₁ ≤ γ₂) :
    (vonNeumannLNGNModel h γ₁ hγ₁).Carrier →
      (vonNeumannLNGNModel h γ₂ hγ₂).Carrier :=
  fun z => ⟨z.val, ZFSet.vonNeumann_subset_of_le hle z.property⟩

private theorem map_pushEnv_inc {α β : Type*} (f : α → β) {d : ℕ}
    (x : α) (env : Fin d → α) :
    (fun i : Fin (d + 1) => f (pushEnv x env i)) =
      pushEnv (f x) (fun i => f (env i)) := by
  funext i
  refine Fin.cases ?_ ?_ i
  · rfl
  · intro j
    rfl


private theorem evalInTerm_inc_val' (h : ∃ κ : Ordinal.{0}, TI κ)
    {γ₁ γ₂ : Ordinal.{0}} (hγ₁ : kappaEps0 h ≤ γ₁) (hγ₂ : kappaEps0 h ≤ γ₂)
    (hle : γ₁ ≤ γ₂) :
    ∀ (α : CNFOrd) {d : ℕ} (t : LNGNTerm) (hws : WellScopedTerm d t = true)
      (a : (vonNeumannLNGNModel h γ₁ hγ₁).Carrier)
      (env : Fin d → (vonNeumannLNGNModel h γ₁ hγ₁).Carrier),
      (LNGNEvalInTerm (vonNeumannLNGNModel h γ₂ hγ₂) α t hws
          (vnInc h hγ₁ hγ₂ hle a)
          (fun i => vnInc h hγ₁ hγ₂ hle (env i))).val =
        (LNGNEvalInTerm (vonNeumannLNGNModel h γ₁ hγ₁) α t hws a env).val := by
  intro α d t hws a env
  simpa [vnInc] using evalInTerm_inc_val h hγ₁ hγ₂ hle α t hws a env

private theorem evalIn_inc_iff (h : ∃ κ : Ordinal.{0}, TI κ)
    {γ₁ γ₂ : Ordinal.{0}} (hγ₁ : kappaEps0 h ≤ γ₁) (hγ₂ : kappaEps0 h ≤ γ₂)
    (hle : γ₁ ≤ γ₂) :
    ∀ (α : CNFOrd) {d : ℕ} (φ : LNGNFormula) (hws : WellScoped d φ = true)
      (a : (vonNeumannLNGNModel h γ₁ hγ₁).Carrier)
      (env : Fin d → (vonNeumannLNGNModel h γ₁ hγ₁).Carrier),
      LNGNEvalIn (vonNeumannLNGNModel h γ₂ hγ₂) α φ hws
          (vnInc h hγ₁ hγ₂ hle a)
          (fun i => vnInc h hγ₁ hγ₂ hle (env i)) ↔
        LNGNEvalIn (vonNeumannLNGNModel h γ₁ hγ₁) α φ hws a env := by
  intro α d φ
  induction φ generalizing d with
  | e t₁ t₂ =>
      intro hws a env
      have hh := (Bool.and_eq_true _ _).mp hws
      simp only [LNGNEvalIn]
      have ha := evalInTerm_inc_val' h hγ₁ hγ₂ hle α t₁ hh.1 a env
      have hb := evalInTerm_inc_val' h hγ₁ hγ₂ hle α t₂ hh.2 a env
      constructor
      · intro h
        apply Subtype.ext
        have hv := congrArg Subtype.val h
        rw [ha, hb] at hv
        exact hv
      · intro h
        apply Subtype.ext
        have hv := congrArg Subtype.val h
        rw [ha, hb]
        exact hv
  | m t₁ t₂ =>
      intro hws a env
      have hh := (Bool.and_eq_true _ _).mp hws
      simp only [LNGNEvalIn]
      change (LNGNEvalInTerm (vonNeumannLNGNModel h γ₂ hγ₂) α t₁ hh.1
          (vnInc h hγ₁ hγ₂ hle a) (fun i => vnInc h hγ₁ hγ₂ hle (env i))).val ∈
        (LNGNEvalInTerm (vonNeumannLNGNModel h γ₂ hγ₂) α t₂ hh.2
          (vnInc h hγ₁ hγ₂ hle a) (fun i => vnInc h hγ₁ hγ₂ hle (env i))).val ↔
        (LNGNEvalInTerm (vonNeumannLNGNModel h γ₁ hγ₁) α t₁ hh.1 a env).val ∈
          (LNGNEvalInTerm (vonNeumannLNGNModel h γ₁ hγ₁) α t₂ hh.2 a env).val
      rw [evalInTerm_inc_val' h hγ₁ hγ₂ hle α t₁ hh.1 a env,
        evalInTerm_inc_val' h hγ₁ hγ₂ hle α t₂ hh.2 a env]
  | n φ ih =>
      intro hws a env
      simp only [LNGNEvalIn]
      exact not_congr (ih hws a env)
  | c φ ψ ihφ ihψ =>
      intro hws a env
      have hh := (Bool.and_eq_true _ _).mp hws
      simp only [LNGNEvalIn]
      exact and_congr (ihφ hh.1 a env) (ihψ hh.2 a env)
  | q φ ih =>
      intro hws a env
      have hws' : WellScoped (d + 1) φ = true := hws
      simp only [LNGNEvalIn]
      constructor
      · rintro ⟨y, hyMem, hyEval⟩
        have hδγ₁ : inacc h α ≤ γ₁ :=
          le_trans (le_of_lt (inacc_lt_kappaEps0 h α)) hγ₁
        have hyα : y.val ∈ ZFSet.vonNeumann (inacc h α) := by
          have h' : y.val ∈
              ((vonNeumannLNGNModel h γ₂ hγ₂).univFn
                ((vonNeumannLNGNModel h γ₂ hγ₂).cnfEmbed α)).val := hyMem
          rw [model_univ_cnfEmbed_val h γ₂ hγ₂ α] at h'
          exact h'
        have hyγ₁ : y.val ∈ ZFSet.vonNeumann γ₁ :=
          ZFSet.vonNeumann_subset_of_le hδγ₁ hyα
        let x : (vonNeumannLNGNModel h γ₁ hγ₁).Carrier := ⟨y.val, hyγ₁⟩
        have hincx : vnInc h hγ₁ hγ₂ hle x = y := Subtype.ext rfl
        have hxMem : (vonNeumannLNGNModel h γ₁ hγ₁).mem x
            (univCarrier (vonNeumannLNGNModel h γ₁ hγ₁) α) := by
          change y.val ∈
            ((vonNeumannLNGNModel h γ₁ hγ₁).univFn
              ((vonNeumannLNGNModel h γ₁ hγ₁).cnfEmbed α)).val
          rw [model_univ_cnfEmbed_val h γ₁ hγ₁ α]
          exact hyα
        refine ⟨x, hxMem, ?_⟩
        have hpush := map_pushEnv_inc (vnInc h hγ₁ hγ₂ hle) x env
        have hyEval' : LNGNEvalIn (vonNeumannLNGNModel h γ₂ hγ₂) α φ hws'
            (vnInc h hγ₁ hγ₂ hle a)
            (fun i => vnInc h hγ₁ hγ₂ hle (pushEnv x env i)) := by
          rw [hpush, hincx]
          exact hyEval
        exact (ih hws' a (pushEnv x env)).mp hyEval'
      · rintro ⟨x, hxMem, hxEval⟩
        have hδγ₂ : inacc h α ≤ γ₂ :=
          le_trans (le_trans (le_of_lt (inacc_lt_kappaEps0 h α)) hγ₁) hle
        have hxα : x.val ∈ ZFSet.vonNeumann (inacc h α) := by
          have h' : x.val ∈
              ((vonNeumannLNGNModel h γ₁ hγ₁).univFn
                ((vonNeumannLNGNModel h γ₁ hγ₁).cnfEmbed α)).val := hxMem
          rw [model_univ_cnfEmbed_val h γ₁ hγ₁ α] at h'
          exact h'
        have hxγ₂ : x.val ∈ ZFSet.vonNeumann γ₂ :=
          ZFSet.vonNeumann_subset_of_le hδγ₂ hxα
        let y : (vonNeumannLNGNModel h γ₂ hγ₂).Carrier := ⟨x.val, hxγ₂⟩
        have hyInc : vnInc h hγ₁ hγ₂ hle x = y := Subtype.ext rfl
        have hyMem : (vonNeumannLNGNModel h γ₂ hγ₂).mem y
            (univCarrier (vonNeumannLNGNModel h γ₂ hγ₂) α) := by
          change x.val ∈
            ((vonNeumannLNGNModel h γ₂ hγ₂).univFn
              ((vonNeumannLNGNModel h γ₂ hγ₂).cnfEmbed α)).val
          rw [model_univ_cnfEmbed_val h γ₂ hγ₂ α]
          exact hxα
        refine ⟨y, hyMem, ?_⟩
        have hpush := map_pushEnv_inc (vnInc h hγ₁ hγ₂ hle) x env
        rw [← hyInc, ← hpush]
        exact (ih hws' a (pushEnv x env)).mpr hxEval


private theorem vnInc_finElim0 (h : ∃ κ : Ordinal.{0}, TI κ)
    {γ₁ γ₂ : Ordinal.{0}} (hγ₁ : kappaEps0 h ≤ γ₁) (hγ₂ : kappaEps0 h ≤ γ₂)
    (hle : γ₁ ≤ γ₂) :
    (fun i : Fin 0 => vnInc h hγ₁ hγ₂ hle (Fin.elim0 i)) = Fin.elim0 := by
  funext i
  exact Fin.elim0 i

private theorem vnInc_injective (h : ∃ κ : Ordinal.{0}, TI κ)
    {γ₁ γ₂ : Ordinal.{0}} (hγ₁ : kappaEps0 h ≤ γ₁) (hγ₂ : kappaEps0 h ≤ γ₂)
    (hle : γ₁ ≤ γ₂) : Function.Injective (vnInc h hγ₁ hγ₂ hle) := by
  intro a b hab
  exact Subtype.ext (congrArg (fun z => z.val) hab)

private theorem vnInc_natEmbed (h : ∃ κ : Ordinal.{0}, TI κ)
    {γ₁ γ₂ : Ordinal.{0}} (hγ₁ : kappaEps0 h ≤ γ₁) (hγ₂ : kappaEps0 h ≤ γ₂)
    (hle : γ₁ ≤ γ₂) (m : ℕ) :
    vnInc h hγ₁ hγ₂ hle
        ((vonNeumannLNGNModel h γ₁ hγ₁).natEmbed m) =
      (vonNeumannLNGNModel h γ₂ hγ₂).natEmbed m :=
  Subtype.ext rfl

private theorem univCarrier_inc_iff (h : ∃ κ : Ordinal.{0}, TI κ)
    {γ₁ γ₂ : Ordinal.{0}} (hγ₁ : kappaEps0 h ≤ γ₁) (hγ₂ : kappaEps0 h ≤ γ₂)
    (hle : γ₁ ≤ γ₂) (α : CNFOrd)
    (z : (vonNeumannLNGNModel h γ₁ hγ₁).Carrier) :
    (vonNeumannLNGNModel h γ₂ hγ₂).mem (vnInc h hγ₁ hγ₂ hle z)
        (univCarrier (vonNeumannLNGNModel h γ₂ hγ₂) α) ↔
      (vonNeumannLNGNModel h γ₁ hγ₁).mem z
        (univCarrier (vonNeumannLNGNModel h γ₁ hγ₁) α) := by
  change z.val ∈ ((vonNeumannLNGNModel h γ₂ hγ₂).univFn
      ((vonNeumannLNGNModel h γ₂ hγ₂).cnfEmbed α)).val ↔
    z.val ∈ ((vonNeumannLNGNModel h γ₁ hγ₁).univFn
      ((vonNeumannLNGNModel h γ₁ hγ₁).cnfEmbed α)).val
  rw [model_univ_cnfEmbed_val h γ₂ hγ₂ α, model_univ_cnfEmbed_val h γ₁ hγ₁ α]

private theorem defIn_inc_iff (h : ∃ κ : Ordinal.{0}, TI κ)
    {γ₁ γ₂ : Ordinal.{0}} (hγ₁ : kappaEps0 h ≤ γ₁) (hγ₂ : kappaEps0 h ≤ γ₂)
    (hle : γ₁ ≤ γ₂) (i : ℕ) (φ : LNGNFormula) (m : ℕ) :
    LNGNDefIn (vonNeumannLNGNModel h γ₂ hγ₂) i φ m ↔
      LNGNDefIn (vonNeumannLNGNModel h γ₁ hγ₁) i φ m := by
  constructor
  · rintro ⟨hws, H⟩
    refine ⟨hws, ?_⟩
    intro z hz
    have hz2 : (vonNeumannLNGNModel h γ₂ hγ₂).mem
        (vnInc h hγ₁ hγ₂ hle z)
        (univCarrier (vonNeumannLNGNModel h γ₂ hγ₂) (cnfOfNat i)) :=
      (univCarrier_inc_iff h hγ₁ hγ₂ hle (cnfOfNat i) z).2 hz
    have h2 := H (vnInc h hγ₁ hγ₂ hle z) hz2
    have hiff := evalIn_inc_iff h hγ₁ hγ₂ hle (cnfOfNat i) φ hws z Fin.elim0
    rw [vnInc_finElim0 h hγ₁ hγ₂ hle] at hiff
    have hnat : (vnInc h hγ₁ hγ₂ hle z =
        (vonNeumannLNGNModel h γ₂ hγ₂).natEmbed m) ↔
        (z = (vonNeumannLNGNModel h γ₁ hγ₁).natEmbed m) := by
      constructor
      · intro hzEq
        apply vnInc_injective h hγ₁ hγ₂ hle
        rw [hzEq, vnInc_natEmbed h hγ₁ hγ₂ hle m]
      · intro hzEq
        rw [hzEq, vnInc_natEmbed h hγ₁ hγ₂ hle m]
    constructor
    · intro hE
      exact hnat.1 (h2.1 (hiff.mpr hE))
    · intro hzEq
      exact hiff.mp (h2.2 (hnat.2 hzEq))
  · rintro ⟨hws, H⟩
    refine ⟨hws, ?_⟩
    intro z hz
    have hδγ₁ : inacc h (cnfOfNat i) ≤ γ₁ :=
      le_trans (le_of_lt (inacc_lt_kappaEps0 h (cnfOfNat i))) hγ₁
    have hzα : z.val ∈ ZFSet.vonNeumann (inacc h (cnfOfNat i)) := by
      have h' : z.val ∈ ((vonNeumannLNGNModel h γ₂ hγ₂).univFn
          ((vonNeumannLNGNModel h γ₂ hγ₂).cnfEmbed (cnfOfNat i))).val := hz
      rw [model_univ_cnfEmbed_val h γ₂ hγ₂ (cnfOfNat i)] at h'
      exact h'
    let z1 : (vonNeumannLNGNModel h γ₁ hγ₁).Carrier :=
      ⟨z.val, ZFSet.vonNeumann_subset_of_le hδγ₁ hzα⟩
    have hz1Mem : (vonNeumannLNGNModel h γ₁ hγ₁).mem z1
        (univCarrier (vonNeumannLNGNModel h γ₁ hγ₁) (cnfOfNat i)) := by
      change z.val ∈ ((vonNeumannLNGNModel h γ₁ hγ₁).univFn
        ((vonNeumannLNGNModel h γ₁ hγ₁).cnfEmbed (cnfOfNat i))).val
      rw [model_univ_cnfEmbed_val h γ₁ hγ₁ (cnfOfNat i)]
      exact hzα
    have hinc : vnInc h hγ₁ hγ₂ hle z1 = z := Subtype.ext rfl
    have hiff := evalIn_inc_iff h hγ₁ hγ₂ hle (cnfOfNat i) φ hws z1 Fin.elim0
    rw [vnInc_finElim0 h hγ₁ hγ₂ hle] at hiff
    have hEq : (z = (vonNeumannLNGNModel h γ₂ hγ₂).natEmbed m) ↔
        (z1 = (vonNeumannLNGNModel h γ₁ hγ₁).natEmbed m) := by
      constructor
      · intro hzz
        apply vnInc_injective h hγ₁ hγ₂ hle
        rw [hinc, hzz]
        exact (vnInc_natEmbed h hγ₁ hγ₂ hle m).symm
      · intro hz1eq
        rw [← hinc, hz1eq, vnInc_natEmbed h hγ₁ hγ₂ hle m]
    constructor
    · intro hzEval
      have hzEval1 : LNGNEvalIn (vonNeumannLNGNModel h γ₁ hγ₁) (cnfOfNat i) φ hws
          z1 Fin.elim0 := by
        apply hiff.mp
        rw [hinc]
        exact hzEval
      exact hEq.mpr ((H z1 hz1Mem).1 hzEval1)
    · intro hzeq
      have hzEval1 : LNGNEvalIn (vonNeumannLNGNModel h γ₁ hγ₁) (cnfOfNat i) φ hws
          z1 Fin.elim0 := (H z1 hz1Mem).2 (hEq.mp hzeq)
      have hzEval2 := hiff.mpr hzEval1
      rwa [hinc] at hzEval2

private theorem lngnRefCandidates_inc_eq (h : ∃ κ : Ordinal.{0}, TI κ)
    {γ₁ γ₂ : Ordinal.{0}} (hγ₁ : kappaEps0 h ≤ γ₁) (hγ₂ : kappaEps0 h ≤ γ₂)
    (hle : γ₁ ≤ γ₂) (n : ℕ) :
    LNGNRefCandidates (vonNeumannLNGNModel h γ₂ hγ₂) n =
      LNGNRefCandidates (vonNeumannLNGNModel h γ₁ hγ₁) n := by
  ext m
  constructor
  · rintro ⟨i, hi, φ, hlen, hdef⟩
    exact ⟨i, hi, φ, hlen, (defIn_inc_iff h hγ₁ hγ₂ hle i φ m).1 hdef⟩
  · rintro ⟨i, hi, φ, hlen, hdef⟩
    exact ⟨i, hi, φ, hlen, (defIn_inc_iff h hγ₁ hγ₂ hle i φ m).2 hdef⟩

private theorem lngnRefStepSum_inc_eq (h : ∃ κ : Ordinal.{0}, TI κ)
    {γ₁ γ₂ : Ordinal.{0}} (hγ₁ : kappaEps0 h ≤ γ₁) (hγ₂ : kappaEps0 h ≤ γ₂)
    (hle : γ₁ ≤ γ₂) (n : ℕ) :
    LNGNRefStepSum (vonNeumannLNGNModel h γ₂ hγ₂) n =
      LNGNRefStepSum (vonNeumannLNGNModel h γ₁ hγ₁) n := by
  unfold LNGNRefStepSum
  have hset := lngnRefCandidates_inc_eq h hγ₁ hγ₂ hle n
  apply Finset.sum_congr _ (fun x _ => rfl)
  apply Finset.ext
  intro m
  rw [Set.Finite.mem_toFinset, Set.Finite.mem_toFinset]
  rw [hset]

private theorem lngnRefStep_inc_eq (h : ∃ κ : Ordinal.{0}, TI κ)
    {γ₁ γ₂ : Ordinal.{0}} (hγ₁ : kappaEps0 h ≤ γ₁) (hγ₂ : kappaEps0 h ≤ γ₂)
    (hle : γ₁ ≤ γ₂) :
    LNGNRefStep (vonNeumannLNGNModel h γ₂ hγ₂) =
      LNGNRefStep (vonNeumannLNGNModel h γ₁ hγ₁) := by
  funext n
  unfold LNGNRefStep
  rw [lngnRefStepSum_inc_eq h hγ₁ hγ₂ hle n]

private theorem referenceLNGN_exactSum_inc_eq (h : ∃ κ : Ordinal.{0}, TI κ)
    {γ₁ γ₂ : Ordinal.{0}} (hγ₁ : kappaEps0 h ≤ γ₁) (hγ₂ : kappaEps0 h ≤ γ₂)
    (hle : γ₁ ≤ γ₂) :
    ReferenceLNGN_ExactSum (vonNeumannLNGNModel h γ₂ hγ₂) =
      ReferenceLNGN_ExactSum (vonNeumannLNGNModel h γ₁ hγ₁) := by
  unfold ReferenceLNGN_ExactSum
  congr 1
  funext n
  exact lngnRefStepSum_inc_eq h hγ₁ hγ₂ hle n

private theorem referenceLNGN_inc_eq (h : ∃ κ : Ordinal.{0}, TI κ)
    {γ₁ γ₂ : Ordinal.{0}} (hγ₁ : kappaEps0 h ≤ γ₁) (hγ₂ : kappaEps0 h ≤ γ₂)
    (hle : γ₁ ≤ γ₂) :
    ReferenceLNGN (vonNeumannLNGNModel h γ₂ hγ₂) =
      ReferenceLNGN (vonNeumannLNGNModel h γ₁ hγ₁) := by
  unfold ReferenceLNGN
  rw [lngnRefStep_inc_eq h hγ₁ hγ₂ hle]

theorem referenceLNGN_I_min_eq_V_kappa0 (h : ∃ κ : Ordinal.{0}, TI κ) :
    ReferenceLNGN (I_min h) = ReferenceLNGN (V_kappa0_Model h) := by
  let h1 : kappaEps0 h ≤ kappaEps0 h := le_rfl
  let h2 : kappaEps0 h ≤ leastTI h := le_of_lt (kappaEps0_lt_leastTI h)
  let hle : kappaEps0 h ≤ leastTI h := le_of_lt (kappaEps0_lt_leastTI h)
  have h := referenceLNGN_inc_eq (h := h) h1 h2 hle
  simpa [I_min, V_kappa0_Model] using h.symm


theorem referenceLNGN_ExactSum_I_min_eq_V_kappa0 (h : ∃ κ : Ordinal.{0}, TI κ) :
    ReferenceLNGN_ExactSum (I_min h) = ReferenceLNGN_ExactSum (V_kappa0_Model h) := by
  have h1 : kappaEps0 h ≤ kappaEps0 h := le_rfl
  have h2 : kappaEps0 h ≤ leastTI h := le_of_lt (kappaEps0_lt_leastTI h)
  have h3 : kappaEps0 h ≤ leastTI h := le_of_lt (kappaEps0_lt_leastTI h)
  have heq := referenceLNGN_exactSum_inc_eq (h := h) h1 h2 h3
  simpa [I_min, V_kappa0_Model] using heq.symm

private theorem lngnCodeCandidates_inc_eq (h : ∃ κ : Ordinal.{0}, TI κ)
    {γ₁ γ₂ : Ordinal.{0}} (hγ₁ : kappaEps0 h ≤ γ₁) (hγ₂ : kappaEps0 h ≤ γ₂)
    (hle : γ₁ ≤ γ₂) (code : LNGNFormula → ℕ) (n : ℕ) :
    LNGNCodeCandidates (vonNeumannLNGNModel h γ₂ hγ₂) code n =
      LNGNCodeCandidates (vonNeumannLNGNModel h γ₁ hγ₁) code n := by
  ext m
  constructor
  · rintro ⟨i, hi, φ, hcode, hdef⟩
    exact ⟨i, hi, φ, hcode, (defIn_inc_iff h hγ₁ hγ₂ hle i φ m).1 hdef⟩
  · rintro ⟨i, hi, φ, hcode, hdef⟩
    exact ⟨i, hi, φ, hcode, (defIn_inc_iff h hγ₁ hγ₂ hle i φ m).2 hdef⟩

private theorem lngnCodeStepSum_inc_eq (h : ∃ κ : Ordinal.{0}, TI κ)
    {γ₁ γ₂ : Ordinal.{0}} (hγ₁ : kappaEps0 h ≤ γ₁) (hγ₂ : kappaEps0 h ≤ γ₂)
    (hle : γ₁ ≤ γ₂) (code : LNGNFormula → ℕ)
    (hcode : ∀ φ, φ.len ≤ code φ) (n : ℕ) :
    (finite_lngnCodeCandidates (vonNeumannLNGNModel h γ₂ hγ₂) code hcode n).toFinset.sum id =
      (finite_lngnCodeCandidates (vonNeumannLNGNModel h γ₁ hγ₁) code hcode n).toFinset.sum id := by
  have hset := lngnCodeCandidates_inc_eq h hγ₁ hγ₂ hle code n
  have hft : (finite_lngnCodeCandidates (vonNeumannLNGNModel h γ₂ hγ₂) code hcode n).toFinset =
      (finite_lngnCodeCandidates (vonNeumannLNGNModel h γ₁ hγ₁) code hcode n).toFinset := by
    apply Finset.ext
    intro m
    rw [Set.Finite.mem_toFinset, Set.Finite.mem_toFinset, hset]
  rw [hft]

theorem referenceLNGN_code_I_min_eq_V_kappa0 (h : ∃ κ : Ordinal.{0}, TI κ)
    (code : LNGNFormula → ℕ) (hle : ∀ φ, φ.len ≤ code φ) :
    (fun n : ℕ => (finite_lngnCodeCandidates (I_min h) code hle n).toFinset.sum id)^[10]
        hyper10 =
      (fun n : ℕ => (finite_lngnCodeCandidates (V_kappa0_Model h) code hle n).toFinset.sum id)^[10]
        hyper10 := by
  have h1 : kappaEps0 h ≤ kappaEps0 h := le_rfl
  have h2 : kappaEps0 h ≤ leastTI h := le_of_lt (kappaEps0_lt_leastTI h)
  have h3 : kappaEps0 h ≤ leastTI h := le_of_lt (kappaEps0_lt_leastTI h)
  have hfun : (fun n : ℕ =>
      (finite_lngnCodeCandidates (vonNeumannLNGNModel h (leastTI h) h2) code hle n).toFinset.sum id) =
      (fun n : ℕ =>
      (finite_lngnCodeCandidates (vonNeumannLNGNModel h (kappaEps0 h) h1) code hle n).toFinset.sum id) :=
    funext (fun n => lngnCodeStepSum_inc_eq h h1 h2 h3 code hle n)
  have h := congrArg (fun f : ℕ → ℕ => f^[10] hyper10) hfun
  simpa [I_min, V_kappa0_Model] using h.symm
