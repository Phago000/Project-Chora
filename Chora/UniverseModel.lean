/-
Copyright (c) 2026 Project Chora. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Project Chora
-/
module

public import Mathlib.Logic.Equiv.Basic

/-!
# Symmetric universe-model signatures

This module defines the abstract signature shared by the Stage 0 universe models,
the notion of isomorphism between models, and the nonempty natural-number
regression model.
-/

@[expose] public section



/-- An abstract universe model with an injective copy of the finite ordinals. -/
structure UniverseModel.{u} where
  Carrier : Type u
  mem : Carrier → Carrier → Prop
  univFn : Carrier → Carrier
  thetaFn : Carrier → Carrier
  natEmbed : ℕ → Carrier
  natEmbed_inj : Function.Injective natEmbed
  natEmbed_zero_empty : ∀ z : Carrier, ¬ mem z (natEmbed 0)
  natEmbed_zero_uniq : ∀ a : Carrier, (∀ z : Carrier, ¬ mem z a) → a = natEmbed 0
  natEmbed_succ_iff : ∀ (k : ℕ) (z : Carrier),
    mem z (natEmbed (k + 1)) ↔ mem z (natEmbed k) ∨ z = natEmbed k
  natEmbed_succ_uniq : ∀ (k : ℕ) (a : Carrier),
    (∀ z : Carrier, mem z a ↔ mem z (natEmbed k) ∨ z = natEmbed k) → a = natEmbed (k + 1)

namespace UniverseModel

/-- Every finite ordinal belongs to its successor. -/
theorem natEmbed_mem_succ.{u} (M : UniverseModel.{u}) (k : ℕ) :
    M.mem (M.natEmbed k) (M.natEmbed (k + 1)) :=
  (M.natEmbed_succ_iff k (M.natEmbed k)).2 (Or.inr rfl)

/-- The empty ordinal belongs to one. -/
theorem natEmbed_zero_mem_one.{u} (M : UniverseModel.{u}) :
    M.mem (M.natEmbed 0) (M.natEmbed 1) :=
  natEmbed_mem_succ M 0

/-- One belongs to two. -/
theorem natEmbed_one_mem_two.{u} (M : UniverseModel.{u}) :
    M.mem (M.natEmbed 1) (M.natEmbed 2) :=
  natEmbed_mem_succ M 1

/-- The finite-ordinal triangle witness: zero belongs to two. -/
theorem natEmbed_zero_mem_two.{u} (M : UniverseModel.{u}) :
    M.mem (M.natEmbed 0) (M.natEmbed 2) :=
  (M.natEmbed_succ_iff 1 (M.natEmbed 0)).2 (Or.inl (natEmbed_zero_mem_one M))

/-- The embedded finite ordinals are strictly monotone in the membership order. -/
theorem natEmbed_mem_of_lt.{u} (M : UniverseModel.{u}) {i j : ℕ} (h : i < j) :
    M.mem (M.natEmbed i) (M.natEmbed j) := by
  induction j generalizing i with
  | zero => omega
  | succ j ih =>
      rcases Nat.lt_succ_iff_lt_or_eq.mp h with hij | rfl
      · exact (M.natEmbed_succ_iff j (M.natEmbed i)).2 (Or.inl (ih hij))
      · exact natEmbed_mem_succ M i

end UniverseModel

/-- Root-named alias of `UniverseModel.natEmbed_mem_succ`. -/
theorem natEmbed_mem_succ.{u} (M : UniverseModel.{u}) (k : ℕ) :
    M.mem (M.natEmbed k) (M.natEmbed (k + 1)) :=
  UniverseModel.natEmbed_mem_succ M k

/-- Root-named alias of `UniverseModel.natEmbed_zero_mem_one`. -/
theorem natEmbed_zero_mem_one.{u} (M : UniverseModel.{u}) :
    M.mem (M.natEmbed 0) (M.natEmbed 1) :=
  UniverseModel.natEmbed_zero_mem_one M

/-- Root-named alias of `UniverseModel.natEmbed_one_mem_two`. -/
theorem natEmbed_one_mem_two.{u} (M : UniverseModel.{u}) :
    M.mem (M.natEmbed 1) (M.natEmbed 2) :=
  UniverseModel.natEmbed_one_mem_two M

/-- Root-named alias of `UniverseModel.natEmbed_zero_mem_two`. -/
theorem natEmbed_zero_mem_two.{u} (M : UniverseModel.{u}) :
    M.mem (M.natEmbed 0) (M.natEmbed 2) :=
  UniverseModel.natEmbed_zero_mem_two M

/-- Root-named alias of `UniverseModel.natEmbed_mem_of_lt`. -/
theorem natEmbed_mem_of_lt.{u} (M : UniverseModel.{u}) {i j : ℕ} (h : i < j) :
    M.mem (M.natEmbed i) (M.natEmbed j) :=
  UniverseModel.natEmbed_mem_of_lt M h

/-- An isomorphism of universe models, preserving membership and all operations. -/
structure ModelIso.{u, v} (M : UniverseModel.{u}) (N : UniverseModel.{v}) where
  toEquiv : M.Carrier ≃ N.Carrier
  mem_iff : ∀ (x y : M.Carrier),
    N.mem (toEquiv x) (toEquiv y) ↔ M.mem x y
  univFn_comm : ∀ x : M.Carrier,
    toEquiv (M.univFn x) = N.univFn (toEquiv x)
  thetaFn_comm : ∀ x : M.Carrier,
    toEquiv (M.thetaFn x) = N.thetaFn (toEquiv x)
  natEmbed_comm : ∀ k : ℕ,
    toEquiv (M.natEmbed k) = N.natEmbed k

namespace ModelIso

/-- The identity isomorphism. -/
def refl.{u} (M : UniverseModel.{u}) : ModelIso M M where
  toEquiv := Equiv.refl M.Carrier
  mem_iff := by intro x y; rfl
  univFn_comm := by intro x; rfl
  thetaFn_comm := by intro x; rfl
  natEmbed_comm := by intro k; rfl

/-- The inverse isomorphism. -/
def symm.{u, v} {M : UniverseModel.{u}} {N : UniverseModel.{v}} (e : ModelIso M N) :
    ModelIso N M where
  toEquiv := e.toEquiv.symm
  mem_iff := by
    intro x y
    have h := e.mem_iff (e.toEquiv.symm x) (e.toEquiv.symm y)
    simpa using h.symm
  univFn_comm := by
    intro x
    have h := e.univFn_comm (e.toEquiv.symm x)
    simp only [Equiv.apply_symm_apply] at h
    rw [← h]
    simp
  thetaFn_comm := by
    intro x
    have h := e.thetaFn_comm (e.toEquiv.symm x)
    simp only [Equiv.apply_symm_apply] at h
    rw [← h]
    simp
  natEmbed_comm := by
    intro k
    have h := e.natEmbed_comm k
    rw [← h]
    simp

/-- Composition of model isomorphisms. -/
def trans.{u, v, w} {L : UniverseModel.{u}} {M : UniverseModel.{v}} {N : UniverseModel.{w}}
    (e : ModelIso L M) (f : ModelIso M N) : ModelIso L N where
  toEquiv := e.toEquiv.trans f.toEquiv
  mem_iff := by
    intro x y
    rw [Equiv.trans_apply, Equiv.trans_apply, f.mem_iff, e.mem_iff]
  univFn_comm := by
    intro x
    rw [Equiv.trans_apply, Equiv.trans_apply, e.univFn_comm, f.univFn_comm]
  thetaFn_comm := by
    intro x
    rw [Equiv.trans_apply, Equiv.trans_apply, e.thetaFn_comm, f.thetaFn_comm]
  natEmbed_comm := by
    intro k
    rw [Equiv.trans_apply, e.natEmbed_comm, f.natEmbed_comm]

end ModelIso

/-- The standard finite ordinal model on `ℕ`, with membership given by `<`. -/
def NatLTModel : UniverseModel.{0} where
  Carrier := ℕ
  mem := (· < ·)
  univFn := id
  thetaFn := id
  natEmbed := id
  natEmbed_inj := by intro a b h; exact h
  natEmbed_zero_empty := by intro z hz; exact Nat.not_lt_zero z hz
  natEmbed_zero_uniq := by
    intro a ha
    simp only [id_eq] at ha ⊢
    have hnot : ¬ 0 < a := ha 0
    omega
  natEmbed_succ_iff := by
    intro k z
    change z < k + 1 ↔ z < k ∨ z = k
    omega
  natEmbed_succ_uniq := by
    intro k a ha
    simp only [id_eq] at ha ⊢
    have hka : k < a := (ha k).2 (Or.inr rfl)
    have hnka : ¬ k + 1 < a := by
      intro hlt
      have h := (ha (k + 1)).1 hlt
      omega
    omega

theorem natLTModel_mem_iff (x y : ℕ) : NatLTModel.mem x y ↔ x < y := Iff.rfl

theorem natLTModel_univFn_spec (x : ℕ) : NatLTModel.univFn x = x := rfl

theorem natLTModel_thetaFn_spec (x : ℕ) : NatLTModel.thetaFn x = x := rfl

/-- The abstract signature is unconditionally nonempty. -/
theorem universeModel_nonempty : Nonempty UniverseModel.{0} := ⟨NatLTModel⟩
