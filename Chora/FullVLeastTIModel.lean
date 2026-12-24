/-
Copyright (c) 2026 Project Chora. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Project Chora
-/
module
public import Chora.StandardLNGNModel
/-!
# The full-ordinal universe model at `leastTI`
The inaccessible tower `inaccOrd h` is shown to be strictly increasing and to
stay below `leastTI h` for *all* ordinals below `leastTI h`, removing the
`ε₀` restriction of the Stage 5B tower.  The resulting full universe operator
`univFnFull h` (the next inaccessible rank on coded ordinals, empty otherwise)
gives a `UniverseModel.{1}` carried by `V_{leastTI h}`.  The local truncations
`uFnAt h α β` agree with the full operator for `β < α < leastTI h` (U₂), and
each `U(α)` is a strongly inaccessible Grothendieck universe with full
second-order replacement for arbitrary finite parameter tuples (U₃).
-/
set_option linter.style.longLine false
set_option linter.unusedSimpArgs false
set_option linter.style.multiGoal false
set_option linter.style.numericProjections false
@[expose] public section
open Ordinal
attribute [local instance] Classical.propDecidable
theorem leastTI_pos (h : ∃ κ : Ordinal.{0}, TI κ) : 0 < leastTI h :=
  lt_trans Ordinal.omega0_pos (TI.omega0_lt (leastTI_spec h))
theorem card_lt_leastTI_of_lt_leastTI (h : ∃ κ : Ordinal.{0}, TI κ)
    {γ : Ordinal.{0}} (hγ : γ < leastTI h) : γ.card < (leastTI h).card := by
  rcases lt_or_eq_of_le (Ordinal.card_le_card (le_of_lt hγ)) with hlt | heq
  · exact hlt
  · exfalso
    have hord : (leastTI h).card.ord ≤ γ := by
      rw [← heq]
      exact Cardinal.ord_card_le γ
    rw [TI.card_ord_eq (leastTI_spec h)] at hord
    exact not_lt_of_ge hord hγ
private theorem inaccOrd_zero' (h : ∃ κ : Ordinal.{0}, TI κ) :
    inaccOrd h 0 = leastInaccAbove h 0 := by
  unfold inaccOrd
  exact Ordinal.limitRecOn_zero _ _ _
private theorem inaccOrd_add_one' (h : ∃ κ : Ordinal.{0}, TI κ) (α : Ordinal.{0}) :
    inaccOrd h (α + 1) = leastInaccAbove h (inaccOrd h α) := by
  unfold inaccOrd
  rw [Ordinal.limitRecOn_add_one]
private theorem inaccOrd_limit' (h : ∃ κ : Ordinal.{0}, TI κ) {lam : Ordinal.{0}}
    (hlam : Order.IsSuccLimit lam) :
    inaccOrd h lam = leastInaccAbove h (⨆ β : Set.Iio lam, inaccOrd h β.1) := by
  unfold inaccOrd
  rw [Ordinal.limitRecOn_limit lam _ _ _ hlam]
theorem inaccOrd_lt_leastTI_all (h : ∃ κ : Ordinal.{0}, TI κ) :
    ∀ γ : Ordinal.{0}, γ < leastTI h → inaccOrd h γ < leastTI h := by
  intro γ
  refine Ordinal.limitRecOn (motive := fun x : Ordinal.{0} =>
    x < leastTI h → inaccOrd h x < leastTI h) γ ?_ ?_ ?_
  · intro _
    rw [inaccOrd_zero']
    exact (leastInaccAbove_spec h (leastTI_pos h)).2.1
  · intro α ih hα1
    have hα : α < leastTI h := lt_trans (lt_add_one α) hα1
    rw [inaccOrd_add_one']
    exact (leastInaccAbove_spec h (ih hα)).2.1
  · intro lam hlam ih hlamlt
    rw [inaccOrd_limit' h hlam]
    have hcardlt : lam.card < (leastTI h).card := card_lt_leastTI_of_lt_leastTI h hlamlt
    have hcard : Cardinal.lift.{0, 1} (Cardinal.mk (Set.Iio lam)) <
        (Ordinal.lift.{1, 0} (leastTI h)).cof := by
      rw [← Ordinal.lift_cof, TI.cof_eq_card (leastTI_spec h), Ordinal.cardinalMk_Iio]
      rw [Cardinal.lift_id']
      exact (Cardinal.lift_lt).2 hcardlt
    have hsup : (⨆ β : Set.Iio lam, inaccOrd h β.1) < leastTI h := by
      apply Ordinal.lift_iSup_lt_of_lt_cof hcard
      intro β
      exact ih β.1 β.2 (lt_trans β.2 hlamlt)
    exact (leastInaccAbove_spec h hsup).2.1
private theorem sup_inaccOrd_lt_leastTI_all (h : ∃ κ : Ordinal.{0}, TI κ)
    {lam : Ordinal.{0}} (hlam : lam < leastTI h) :
    (⨆ β : Set.Iio lam, inaccOrd h β.1) < leastTI h := by
  have hcardlt : lam.card < (leastTI h).card := card_lt_leastTI_of_lt_leastTI h hlam
  have hcard : Cardinal.lift.{0, 1} (Cardinal.mk (Set.Iio lam)) <
      (Ordinal.lift.{1, 0} (leastTI h)).cof := by
    rw [← Ordinal.lift_cof, TI.cof_eq_card (leastTI_spec h), Ordinal.cardinalMk_Iio]
    rw [Cardinal.lift_id']
    exact (Cardinal.lift_lt).2 hcardlt
  apply Ordinal.lift_iSup_lt_of_lt_cof hcard
  intro β
  exact inaccOrd_lt_leastTI_all h β.1 (lt_trans β.2 hlam)
theorem inaccOrd_pos_and_strictMono_all (h : ∃ κ : Ordinal.{0}, TI κ) :
    ∀ γ : Ordinal.{0}, γ < leastTI h →
      γ < inaccOrd h γ ∧ ∀ β < γ, inaccOrd h β < inaccOrd h γ := by
  intro γ
  refine Ordinal.limitRecOn (motive := fun x : Ordinal.{0} =>
    x < leastTI h → x < inaccOrd h x ∧
      ∀ β < x, inaccOrd h β < inaccOrd h x) γ ?_ ?_ ?_
  · intro _
    constructor
    · rw [inaccOrd_zero']
      exact (leastInaccAbove_spec h (leastTI_pos h)).1
    · intro β hβ
      exact (not_lt_of_ge (zero_le : (0 : Ordinal.{0}) ≤ β) hβ).elim
  · intro α ih hα1
    have hα : α < leastTI h := lt_trans (lt_add_one α) hα1
    rcases ih hα with ⟨hαpos, hαmono⟩
    rw [inaccOrd_add_one']
    have hspec := leastInaccAbove_spec h (inaccOrd_lt_leastTI_all h α hα)
    constructor
    · have hsuccle : α + 1 ≤ inaccOrd h α := by
        simpa [Order.succ_eq_add_one] using Order.succ_le_of_lt hαpos
      exact lt_of_le_of_lt hsuccle hspec.1
    · intro β hβγ
      have hβγ' : β < Order.succ α := by
        rw [Order.succ_eq_add_one]
        exact hβγ
      have hβle : β ≤ α := Order.le_of_lt_succ hβγ'
      rcases lt_or_eq_of_le hβle with hβα | rfl
      · exact lt_trans (hαmono β hβα) hspec.1
      · exact hspec.1
  · intro lam hlam ih hlamlt
    have : Small.{0, 1} (Set.Iio lam) := inferInstance
    rw [inaccOrd_limit' h hlam]
    have hsup := sup_inaccOrd_lt_leastTI_all h hlamlt
    have hspec := leastInaccAbove_spec h hsup
    constructor
    · have hlesup : lam ≤ ⨆ β : Set.Iio lam, inaccOrd h β.1 := by
        by_contra hnot
        have hsuplt : (⨆ β : Set.Iio lam, inaccOrd h β.1) < lam :=
          lt_of_not_ge hnot
        have hsucc_lt : Order.succ (⨆ β : Set.Iio lam, inaccOrd h β.1) < lam :=
          hlam.succ_lt hsuplt
        let bb : Set.Iio lam := ⟨Order.succ (⨆ β : Set.Iio lam, inaccOrd h β.1), hsucc_lt⟩
        have hbpos := (ih bb.1 bb.2 (lt_trans bb.2 hlamlt)).1
        have hle : inaccOrd h bb.1 ≤ ⨆ β : Set.Iio lam, inaccOrd h β.1 :=
          Ordinal.le_iSup (fun β : Set.Iio lam => inaccOrd h β.1) bb
        have hloop : Order.succ (⨆ β : Set.Iio lam, inaccOrd h β.1) <
            (⨆ β : Set.Iio lam, inaccOrd h β.1) := lt_of_lt_of_le hbpos hle
        exact (lt_asymm hloop (Order.lt_succ _)).elim
      exact lt_of_le_of_lt hlesup hspec.1
    · intro β hβ
      have hle : inaccOrd h β ≤ ⨆ γ : Set.Iio lam, inaccOrd h γ.1 :=
        Ordinal.le_iSup (fun γ : Set.Iio lam => inaccOrd h γ.1) ⟨β, hβ⟩
      exact lt_of_le_of_lt hle hspec.1
theorem inaccOrd_strictMono_all (h : ∃ κ : Ordinal.{0}, TI κ) :
    ∀ {β₁ β₂ : Ordinal.{0}}, β₁ < β₂ → β₂ < leastTI h →
      inaccOrd h β₁ < inaccOrd h β₂ := by
  intro β₁ β₂ hβ hβlt
  exact (inaccOrd_pos_and_strictMono_all h β₂ hβlt).2 β₁ hβ
theorem inaccOrd_card_isInaccessible_all (h : ∃ κ : Ordinal.{0}, TI κ) :
    ∀ γ : Ordinal.{0}, γ < leastTI h → (inaccOrd h γ).card.IsInaccessible := by
  intro γ
  refine Ordinal.limitRecOn (motive := fun x : Ordinal.{0} =>
    x < leastTI h → (inaccOrd h x).card.IsInaccessible) γ ?_ ?_ ?_
  · intro _
    rw [inaccOrd_zero']
    exact (leastInaccAbove_spec h (leastTI_pos h)).2.2
  · intro α ih hα1
    have hα : α < leastTI h := lt_trans (lt_add_one α) hα1
    rw [inaccOrd_add_one']
    exact (leastInaccAbove_spec h (inaccOrd_lt_leastTI_all h α hα)).2.2
  · intro lam hlam ih hlamlt
    rw [inaccOrd_limit' h hlam]
    exact (leastInaccAbove_spec h (sup_inaccOrd_lt_leastTI_all h hlamlt)).2.2
theorem inaccOrd_card_ord_eq_all (h : ∃ κ : Ordinal.{0}, TI κ) :
    ∀ γ : Ordinal.{0}, γ < leastTI h → (inaccOrd h γ).card.ord = inaccOrd h γ := by
  intro γ
  refine Ordinal.limitRecOn (motive := fun x : Ordinal.{0} =>
    x < leastTI h → (inaccOrd h x).card.ord = inaccOrd h x) γ ?_ ?_ ?_
  · intro _
    rw [inaccOrd_zero']
    exact leastInaccAbove_card_ord_eq h (leastTI_pos h)
  · intro α ih hα1
    have hα : α < leastTI h := lt_trans (lt_add_one α) hα1
    rw [inaccOrd_add_one']
    exact leastInaccAbove_card_ord_eq h (inaccOrd_lt_leastTI_all h α hα)
  · intro lam hlam ih hlamlt
    rw [inaccOrd_limit' h hlam]
    exact leastInaccAbove_card_ord_eq h (sup_inaccOrd_lt_leastTI_all h hlamlt)
/-- The full universe operator: the next inaccessible rank on coded ordinals. -/
noncomputable def univFnFull (h : ∃ κ : Ordinal.{0}, TI κ) (x : ZFSet.{0}) : ZFSet.{0} :=
  if x = x.rank.toZFSet then ZFSet.vonNeumann (inaccOrd h x.rank) else ∅
theorem univFnFull_toZFSet_ord (h : ∃ κ : Ordinal.{0}, TI κ) (γ : Ordinal.{0}) :
    univFnFull h γ.toZFSet = ZFSet.vonNeumann (inaccOrd h γ) := by
  unfold univFnFull
  have hfix : γ.toZFSet = (γ.toZFSet).rank.toZFSet := by rw [Ordinal.rank_toZFSet]
  rw [ite_eq_left hfix, Ordinal.rank_toZFSet]
theorem univFnFull_toZFSet (h : ∃ κ : Ordinal.{0}, TI κ) (α : CNFOrd) :
    univFnFull h (α.val.toOrdinal).toZFSet = ZFSet.vonNeumann (inacc h α) := by
  rw [univFnFull_toZFSet_ord]
  rfl
theorem univFnFull_mem_vonNeumann (h : ∃ κ : Ordinal.{0}, TI κ) {x : ZFSet.{0}}
    (hx : x ∈ ZFSet.vonNeumann (leastTI h)) :
    univFnFull h x ∈ ZFSet.vonNeumann (leastTI h) := by
  have hxrank : x.rank < leastTI h := ZFSet.mem_vonNeumann.mp hx
  unfold univFnFull
  by_cases hfix : x = x.rank.toZFSet
  · rw [ite_eq_left hfix, ZFSet.mem_vonNeumann, ZFSet.rank_vonNeumann]
    exact inaccOrd_lt_leastTI_all h x.rank hxrank
  · rw [ite_eq_right hfix, ZFSet.mem_vonNeumann, ZFSet.rank_empty]
    exact leastTI_pos h
theorem univFnFull_eq_univFnRaw_of_lt_eps0 (h : ∃ κ : Ordinal.{0}, TI κ)
    {x : ZFSet.{0}} (hx : x.rank < eps0) : univFnFull h x = univFnRaw h x := by
  unfold univFnFull univFnRaw
  by_cases hfix : x = x.rank.toZFSet
  · have hcond : x = x.rank.toZFSet ∧ x.rank < eps0 := ⟨hfix, hx⟩
    rw [ite_eq_left hfix, ite_eq_left hcond]
  · rw [ite_eq_right hfix, ite_eq_right (fun hc => hfix hc.1)]
theorem univFnFull_eq_univFnRaw_toZFSet (h : ∃ κ : Ordinal.{0}, TI κ) (α : CNFOrd) :
    univFnFull h (α.val.toOrdinal).toZFSet = univFnRaw h (α.val.toOrdinal).toZFSet := by
  apply univFnFull_eq_univFnRaw_of_lt_eps0
  rw [Ordinal.rank_toZFSet]
  exact cnf_toOrdinal_lt_eps0 α
/-- The model carried by `V_{leastTI h}` with the full universe operator. -/
noncomputable def V_leastTI_FullModel (h : ∃ κ : Ordinal.{0}, TI κ) : UniverseModel.{1} :=
  let C : Type 1 := {x : ZFSet.{0} // x ∈ ZFSet.vonNeumann (leastTI h)}
  let natEmb : ℕ → C := fun k =>
    ⟨vnNat.{0} k, by
      rw [ZFSet.mem_vonNeumann, show (vnNat.{0} k).rank = (k : Ordinal.{0}) by simp [vnNat]]
      exact lt_trans (Ordinal.natCast_lt_omega0 k) (TI.omega0_lt (leastTI_spec h))⟩
  { Carrier := C
    mem := fun a b => a.val ∈ b.val
    univFn := fun a => ⟨univFnFull h a.val, univFnFull_mem_vonNeumann h a.property⟩
    thetaFn := fun a => ⟨zfChoice a.val, zfChoice_mem_vonNeumann (leastTI_pos h) a.property⟩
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
      have hzV : z ∈ ZFSet.vonNeumann (leastTI h) :=
        (ZFSet.isTransitive_vonNeumann (leastTI h)).subset_of_mem a.property hz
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
        have hzV : z ∈ ZFSet.vonNeumann (leastTI h) :=
          (ZFSet.isTransitive_vonNeumann (leastTI h)).subset_of_mem a.property hz
        have hh := (ha ⟨z, hzV⟩).1 hz
        rcases hh with h1 | h2
        · exact Or.inl h1
        · exact Or.inr (congrArg Subtype.val h2)
      · intro hz
        have hzV : z ∈ ZFSet.vonNeumann (leastTI h) := by
          rcases hz with h1 | rfl
          · exact (ZFSet.isTransitive_vonNeumann (leastTI h)).subset_of_mem
              (natEmb k).property h1
          · exact (natEmb k).property
        have hh := (ha ⟨z, hzV⟩).2
        apply hh
        rcases hz with h1 | h2
        · exact Or.inl h1
        · exact Or.inr (Subtype.ext h2) }
/-- Local truncation of the full universe operator at the ordinal `α`. -/
noncomputable def uFnAt (h : ∃ κ : Ordinal.{0}, TI κ) (α β : Ordinal.{0}) : ZFSet.{0} :=
  if β < α then univFnFull h β.toZFSet else ∅
theorem uFnAt_eq_univFnFull (h : ∃ κ : Ordinal.{0}, TI κ) {α β : Ordinal.{0}}
    (hβα : β < α) : uFnAt h α β = univFnFull h β.toZFSet := by
  unfold uFnAt
  rw [ite_eq_left hβα]
theorem univFnFull_mem_of_lt (h : ∃ κ : Ordinal.{0}, TI κ) {β α : Ordinal.{0}}
    (hβα : β < α) (hα : α < leastTI h) :
    univFnFull h β.toZFSet ∈ univFnFull h α.toZFSet := by
  rw [univFnFull_toZFSet_ord, univFnFull_toZFSet_ord, ZFSet.mem_vonNeumann,
    ZFSet.rank_vonNeumann]
  exact inaccOrd_strictMono_all h hβα hα
/-- Full-ordinal U₂: coherence of the universe operator and its local truncation. -/
theorem univFnFull_U₂ (h : ∃ κ : Ordinal.{0}, TI κ) :
    ∀ {β α : Ordinal.{0}}, β < α → α < leastTI h →
      univFnFull h β.toZFSet ∈ univFnFull h α.toZFSet ∧
        uFnAt h α β = univFnFull h β.toZFSet := by
  intro β α hβα hα
  exact ⟨univFnFull_mem_of_lt h hβα hα, uFnAt_eq_univFnFull h hβα⟩
/-- Full second-order replacement in `U(α)` with an arbitrary finite parameter tuple. -/
theorem univFnFull_replacement_params (h : ∃ κ : Ordinal.{0}, TI κ) {α : Ordinal.{0}}
    (hα : α < leastTI h) {n : ℕ} {A : ZFSet.{0}}
    (hA : A ∈ univFnFull h α.toZFSet) (params : Fin n → ZFSet.{0})
    (_hp : ∀ i, params i ∈ univFnFull h α.toZFSet)
    (R : ZFSet.{0} → (Fin n → ZFSet.{0}) → ZFSet.{0} → Prop)
    (hfun : ∀ x ∈ A, ∃! y, R x params y)
    (hval : ∀ x ∈ A, ∀ y, R x params y → y ∈ univFnFull h α.toZFSet) :
    ∃ B : ZFSet.{0}, B ∈ univFnFull h α.toZFSet ∧
      ∀ y : ZFSet.{0}, y ∈ B ↔ ∃ x ∈ A, R x params y := by
  have hV : univFnFull h α.toZFSet = ZFSet.vonNeumann (inaccOrd h α) :=
    univFnFull_toZFSet_ord h α
  rw [hV] at hA hval ⊢
  exact vonNeumann_secondOrder_replacement'
    (inaccOrd_card_isInaccessible_all h α hα)
    (inaccOrd_card_ord_eq_all h α hα) hA (fun x y => R x params y) hfun hval
/-- Full-ordinal U₃: each `U(α)` is a strongly inaccessible Grothendieck universe. -/
theorem univFnFull_U₃ (h : ∃ κ : Ordinal.{0}, TI κ) (α : Ordinal.{0})
    (hα : α < leastTI h) :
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
            ∀ y : ZFSet.{0}, y ∈ B ↔ ∃ x ∈ A, R x params y) := by
  have hcard := inaccOrd_card_isInaccessible_all h α hα
  have hord := inaccOrd_card_ord_eq_all h α hα
  have hlim : Order.IsSuccLimit (inaccOrd h α) := by
    rw [← hord]
    exact Cardinal.isSuccLimit_ord (le_of_lt (Cardinal.isInaccessible_def.mp hcard).1)
  have hω : Ordinal.omega0 < inaccOrd h α := Grothendieck.omega0_lt_of_card_inaccessible hcard
  have hV : univFnFull h α.toZFSet = ZFSet.vonNeumann (inaccOrd h α) :=
    univFnFull_toZFSet_ord h α
  refine ⟨hcard, hord, hV, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hV]; exact Grothendieck.empty_mem hcard
  · intro x hx y hy
    rw [hV] at hx ⊢
    exact Grothendieck.transitive hx hy
  · intro x hx y hy
    rw [hV] at hx hy ⊢
    exact Grothendieck.pair_mem hlim hx hy
  · intro x hx
    rw [hV] at hx ⊢
    exact Grothendieck.sUnion_mem hx
  · intro x hx
    rw [hV] at hx ⊢
    exact Grothendieck.powerset_mem hlim hx
  · intro x hx P
    rw [hV] at hx ⊢
    exact Grothendieck.sep_mem hx P
  · intro n A hA params hp R hfun hval
    exact univFnFull_replacement_params h hα hA params hp R hfun hval
