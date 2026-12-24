/-
Copyright (c) 2026 Project Chora. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Project Chora
-/
module

public import Chora.InaccTower
public import Chora.ZFSetModel
public import Mathlib.SetTheory.Cardinal.Ordinal

/-!
# Grothendieck universes and global choice

Using the well-ordering theorem on `ZFSet`, a global choice function selects a
least member of every nonempty set.  A rank level `V_γ` for an initial
inaccessible cardinal `γ` is then shown closed under empty set, pairing,
unions, powersets, infinity, separation, and full second-order replacement.
-/

set_option linter.style.longLine false
set_option linter.unusedSimpArgs false
set_option linter.style.multiGoal false
@[expose] public section

open Ordinal

/-- A global choice function on `ZFSet`, obtained from a well-ordering. -/
noncomputable def zfChoice (x : ZFSet.{0}) : ZFSet.{0} :=
  by
    classical
    exact if hx : ∃ y, y ∈ x then
      WellFounded.min (WellOrderingRel.isWellOrder (α := ZFSet.{0})).wf
        {y : ZFSet.{0} | y ∈ x} hx
    else ∅

theorem zfChoice_mem {x : ZFSet.{0}} (hx : ∃ y, y ∈ x) : zfChoice x ∈ x := by
  unfold zfChoice
  rw [dite_eq_left hx]
  exact WellFounded.min_mem _
    {y : ZFSet.{0} | y ∈ x} hx

theorem zfChoice_empty : zfChoice (∅ : ZFSet.{0}) = ∅ := by
  unfold zfChoice
  rw [dite_eq_right]
  simp

theorem zfChoice_mem_vonNeumann {γ : Ordinal.{0}} (hγ : 0 < γ)
    {x : ZFSet.{0}} (hx : x ∈ ZFSet.vonNeumann γ) :
    zfChoice x ∈ ZFSet.vonNeumann γ := by
  by_cases hne : ∃ y, y ∈ x
  · exact (ZFSet.isTransitive_vonNeumann γ).subset_of_mem hx (zfChoice_mem hne)
  · have hxempty : x = ∅ := by
      exact (ZFSet.eq_empty x).2 (fun y hy => hne ⟨y, hy⟩)
    have hz : zfChoice x = ∅ := by
      unfold zfChoice
      rw [dite_eq_right hne]
    rw [hz, ZFSet.mem_vonNeumann, ZFSet.rank_empty]
    exact hγ

namespace Grothendieck

theorem omega0_lt_of_card_inaccessible {γ : Ordinal.{0}}
    (hcard : γ.card.IsInaccessible) : Ordinal.omega0 < γ := by
  by_contra hnot
  have hle : γ ≤ Ordinal.omega0 := le_of_not_gt hnot
  have hcle : γ.card ≤ Cardinal.aleph0 := by
    simpa [Ordinal.card_omega0] using Ordinal.card_le_card hle
  exact (not_lt_of_ge hcle) (Cardinal.isInaccessible_def.mp hcard).1

theorem isSuccLimit_of_card_inaccessible {γ : Ordinal.{0}}
    (hcard : γ.card.IsInaccessible) (hord : γ.card.ord = γ) :
    Order.IsSuccLimit γ := by
  rw [← hord]
  exact Cardinal.isSuccLimit_ord
    (le_of_lt (Cardinal.isInaccessible_def.mp hcard).1)

theorem empty_mem {γ : Ordinal.{0}} (hcard : γ.card.IsInaccessible) :
    (∅ : ZFSet.{0}) ∈ ZFSet.vonNeumann γ := by
  rw [ZFSet.mem_vonNeumann, ZFSet.rank_empty]
  exact lt_trans Ordinal.omega0_pos (omega0_lt_of_card_inaccessible hcard)

theorem transitive {γ : Ordinal.{0}} {x y : ZFSet.{0}}
    (hx : x ∈ ZFSet.vonNeumann γ) (hy : y ∈ x) :
    y ∈ ZFSet.vonNeumann γ :=
  (ZFSet.isTransitive_vonNeumann γ).subset_of_mem hx hy

theorem pair_mem {γ : Ordinal.{0}} (hlim : Order.IsSuccLimit γ)
    {x y : ZFSet.{0}} (hx : x ∈ ZFSet.vonNeumann γ)
    (hy : y ∈ ZFSet.vonNeumann γ) :
    ({x, y} : ZFSet.{0}) ∈ ZFSet.vonNeumann γ := by
  rw [ZFSet.mem_vonNeumann, ZFSet.rank_pair]
  exact max_lt (hlim.succ_lt (ZFSet.mem_vonNeumann.mp hx))
    (hlim.succ_lt (ZFSet.mem_vonNeumann.mp hy))

theorem singleton_mem {γ : Ordinal.{0}} (hlim : Order.IsSuccLimit γ)
    {x : ZFSet.{0}} (hx : x ∈ ZFSet.vonNeumann γ) :
    ({x} : ZFSet.{0}) ∈ ZFSet.vonNeumann γ := by
  simpa using pair_mem hlim hx hx

theorem union_mem {γ : Ordinal.{0}} {x y : ZFSet.{0}}
    (hx : x ∈ ZFSet.vonNeumann γ) (hy : y ∈ ZFSet.vonNeumann γ) :
    x ∪ y ∈ ZFSet.vonNeumann γ := by
  rw [ZFSet.mem_vonNeumann, ZFSet.rank_union]
  exact max_lt (ZFSet.mem_vonNeumann.mp hx) (ZFSet.mem_vonNeumann.mp hy)

theorem sUnion_mem {γ : Ordinal.{0}} {x : ZFSet.{0}}
    (hx : x ∈ ZFSet.vonNeumann γ) :
    ZFSet.sUnion x ∈ ZFSet.vonNeumann γ := by
  rw [ZFSet.mem_vonNeumann]
  exact lt_of_le_of_lt (ZFSet.rank_sUnion_le x) (ZFSet.mem_vonNeumann.mp hx)

theorem powerset_mem {γ : Ordinal.{0}} (hlim : Order.IsSuccLimit γ)
    {x : ZFSet.{0}} (hx : x ∈ ZFSet.vonNeumann γ) :
    x.powerset ∈ ZFSet.vonNeumann γ := by
  rw [ZFSet.mem_vonNeumann, ZFSet.rank_powerset]
  exact hlim.succ_lt (ZFSet.mem_vonNeumann.mp hx)

theorem omega_mem {γ : Ordinal.{0}} (hω : Ordinal.omega0 < γ) :
    Ordinal.omega0.toZFSet ∈ ZFSet.vonNeumann γ := by
  rw [ZFSet.mem_vonNeumann, Ordinal.rank_toZFSet]
  exact hω

theorem sep_mem {γ : Ordinal.{0}} {x : ZFSet.{0}}
    (hx : x ∈ ZFSet.vonNeumann γ) (P : ZFSet.{0} → Prop) :
    ZFSet.sep P x ∈ ZFSet.vonNeumann γ := by
  rw [ZFSet.mem_vonNeumann]
  exact lt_of_le_of_lt (ZFSet.rank_mono (ZFSet.sep_subset (p := P)))
    (ZFSet.mem_vonNeumann.mp hx)

theorem regularity {γ : Ordinal.{0}} {x : ZFSet.{0}}
    (_hx : x ∈ ZFSet.vonNeumann γ) (hne : x ≠ ∅) :
    ∃ y ∈ x, x ∩ y = ∅ :=
  ZFSet.regularity x hne

end Grothendieck


/-- Full second-order replacement in `V_γ` for an initial inaccessible cardinal `γ`. -/
theorem vonNeumann_secondOrder_replacement {γ : Ordinal.{0}}
    (hcard : γ.card.IsInaccessible) (hord : γ.card.ord = γ)
    {A : ZFSet.{0}} (hA : A ∈ ZFSet.vonNeumann γ)
    (R : ZFSet.{0} → ZFSet.{0} → Prop)
    (hfun : ∀ x ∈ A, ∃! y, R x y)
    (hval : ∀ x ∈ A, ∀ y, R x y → y ∈ ZFSet.vonNeumann γ) :
    ∃ B : ZFSet.{0}, B ∈ ZFSet.vonNeumann γ ∧
      ∀ y : ZFSet.{0}, y ∈ B ↔ ∃ x ∈ A, R x y := by
  classical
  have hω : Ordinal.omega0 < γ := Grothendieck.omega0_lt_of_card_inaccessible hcard
  have hlim : Order.IsSuccLimit γ :=
    Grothendieck.isSuccLimit_of_card_inaccessible hcard hord
  let dom := {x : ZFSet.{0} // x ∈ A}
  have hchoose : ∀ x : dom, ∃ y : ZFSet.{0}, R x.val y := by
    intro x
    rcases hfun x.val x.property with ⟨y, hy, _⟩
    exact ⟨y, hy⟩
  let yof : dom → ZFSet.{0} := fun x => Exists.choose (hchoose x)
  have hyofR : ∀ x : dom, R x.val (yof x) := fun x => Exists.choose_spec (hchoose x)
  have hyofV : ∀ x : dom, yof x ∈ ZFSet.vonNeumann γ :=
    fun x => hval x.val x.property (yof x) (hyofR x)
  have huniq : ∀ (x : dom) (y : ZFSet.{0}), R x.val y → y = yof x := by
    intro x y hy
    rcases hfun x.val x.property with ⟨z, hz, hzu⟩
    have hyz : y = z := hzu y hy
    have hzy : yof x = z := hzu (yof x) (hyofR x)
    exact hyz.trans hzy.symm
  have hA_lt_card : A.card < γ.card := by
    have hcardA : A.card ≤ (ZFSet.vonNeumann A.rank).card :=
      ZFSet.card_mono (ZFSet.subset_vonNeumann_self A)
    have hpre := (Cardinal.preBeth_lt_preBeth (o₁ := A.rank) (o₂ := γ)).2
      (ZFSet.mem_vonNeumann.mp hA)
    have hpreord : Cardinal.preBeth γ = γ.card := by
      have h := hcard.preBeth_ord
      rwa [hord] at h
    have hpre2 : Cardinal.preBeth A.rank < γ.card := by
      simpa [hpreord] using hpre
    exact lt_of_le_of_lt hcardA (by simpa [ZFSet.card_vonNeumann] using hpre2)
  have hcof : γ.cof = γ.card := by
    simpa [hord] using hcard.isRegular.cof_ord
  have hdommk : Cardinal.mk dom = Cardinal.lift.{1, 0} A.card :=
    ZFSet.cardinalMk_coe_sort (x := A)
  have hdomcard : Cardinal.lift.{0, 1} (Cardinal.mk dom) <
      (Ordinal.lift.{1, 0} γ).cof := by
    rw [hdommk, ← Ordinal.lift_cof, hcof, Cardinal.lift_id']
    exact (Cardinal.lift_lt).2 hA_lt_card
  let f0 : dom → Ordinal.{0} := fun x => (yof x).rank
  have hf0 : ∀ x : dom, f0 x < γ := by
    intro x
    exact ZFSet.mem_vonNeumann.mp (hyofV x)
  have hsup : (⨆ x : dom, f0 x) < γ :=
    Ordinal.lift_iSup_lt_of_lt_cof hdomcard hf0
  let β : Ordinal.{0} := Order.succ (⨆ x : dom, f0 x)
  have hβγ : β < γ := hlim.succ_lt hsup
  have hVβ : ZFSet.vonNeumann β ∈ ZFSet.vonNeumann γ :=
    ZFSet.mem_vonNeumann.mpr (by simpa [β] using hβγ)
  let B : ZFSet.{0} :=
    ZFSet.sep (fun y => ∃ x ∈ A, R x y) (ZFSet.vonNeumann β)
  refine ⟨B, ?_, ?_⟩
  · exact Grothendieck.sep_mem hVβ (fun y => ∃ x ∈ A, R x y)
  · intro y
    constructor
    · intro hyB
      exact (ZFSet.mem_sep.mp hyB).2
    · rintro ⟨x, hxA, hxy⟩
      let xd : dom := ⟨x, hxA⟩
      have hyeq : y = yof xd := huniq xd y hxy
      have hbdd : BddAbove (Set.range f0) := by
        refine ⟨γ, ?_⟩
        rintro _ ⟨z, rfl⟩
        exact le_of_lt (hf0 z)
      have hle : f0 xd ≤ ⨆ z : dom, f0 z := le_ciSup hbdd xd
      have hlt : f0 xd < β := lt_of_le_of_lt hle (Order.lt_succ _)
      have hyVβ : y ∈ ZFSet.vonNeumann β := by
        rw [ZFSet.mem_vonNeumann, hyeq]
        exact hlt
      exact ZFSet.mem_sep.mpr ⟨hyVβ, ⟨x, hxA, hxy⟩⟩

/-- Root-level name for the replacement scheme in rank initial segments. -/
theorem vonNeumann_secondOrder_replacement' {γ : Ordinal.{0}}
    (hcard : γ.card.IsInaccessible) (hord : γ.card.ord = γ)
    {A : ZFSet.{0}} (hA : A ∈ ZFSet.vonNeumann γ)
    (R : ZFSet.{0} → ZFSet.{0} → Prop)
    (hfun : ∀ x ∈ A, ∃! y, R x y)
    (hval : ∀ x ∈ A, ∀ y, R x y → y ∈ ZFSet.vonNeumann γ) :
    ∃ B : ZFSet.{0}, B ∈ ZFSet.vonNeumann γ ∧
      ∀ y : ZFSet.{0}, y ∈ B ↔ ∃ x ∈ A, R x y :=
  vonNeumann_secondOrder_replacement hcard hord hA R hfun hval
