/-
Copyright (c) 2026 Project Chora. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Project Chora
-/
module

public import Chora.UniverseModel
public import Mathlib.SetTheory.ZFC.VonNeumann

/-!
# The concrete von Neumann universe model on `ZFSet`

`ZFSet` with true membership is a universe model whose embedded finite
ordinals are the von Neumann naturals `(n : Ordinal.{u}).toZFSet`, exactly as
in Project SeventhDay.  No large-cardinal construction is used.
-/

set_option linter.style.longLine false
@[expose] public section

universe u

/-- The von Neumann natural `n` as a ZF set: `(n : Ordinal.{u}).toZFSet`. -/
noncomputable def vnNat (n : ℕ) : ZFSet.{u} :=
  (n : Ordinal.{u}).toZFSet

/-- Zero is the empty set. -/
theorem vnNat_zero : vnNat.{u} 0 = ∅ := by
  simp only [vnNat, Nat.cast_zero, Ordinal.toZFSet_zero]

/-- The successor of `vnNat n` is the unary insert of `vnNat n`. -/
theorem vnNat_succ (n : ℕ) :
    vnNat.{u} (n + 1) = insert (vnNat.{u} n) (vnNat.{u} n) := by
  simp only [vnNat, Nat.cast_add_one, Ordinal.toZFSet_add_one]

/-- The embedded zero has no members. -/
theorem vnNat_zero_empty (z : ZFSet.{u}) : ¬ z ∈ vnNat.{u} 0 := by
  rw [vnNat_zero]
  exact ZFSet.notMem_empty z

/-- Any set without members is the embedded zero. -/
theorem vnNat_zero_uniq (a : ZFSet.{u})
    (ha : ∀ z : ZFSet.{u}, ¬ z ∈ a) : a = vnNat.{u} 0 := by
  rw [vnNat_zero]
  apply ZFSet.ext
  intro z
  constructor
  · intro hz
    exact absurd hz (ha z)
  · intro hz
    exact absurd hz (ZFSet.notMem_empty z)

/-- Membership in a successor von Neumann natural. -/
theorem vnNat_succ_iff (k : ℕ) (z : ZFSet.{u}) :
    z ∈ vnNat.{u} (k + 1) ↔ z ∈ vnNat.{u} k ∨ z = vnNat.{u} k := by
  rw [vnNat_succ, ZFSet.mem_insert_iff]
  exact or_comm

/-- A successor von Neumann natural is unique. -/
theorem vnNat_succ_uniq (k : ℕ) (a : ZFSet.{u})
    (ha : ∀ z : ZFSet.{u}, z ∈ a ↔ z ∈ vnNat.{u} k ∨ z = vnNat.{u} k) :
    a = vnNat.{u} (k + 1) := by
  apply ZFSet.ext
  intro z
  rw [vnNat_succ, ZFSet.mem_insert_iff]
  exact (ha z).trans or_comm

/-- Strictly smaller von Neumann naturals are members. -/
theorem vnNat_mem_of_lt {m n : ℕ} (h : m < n) :
    vnNat.{u} m ∈ vnNat.{u} n := by
  simp only [vnNat, Ordinal.toZFSet_mem_toZFSet_iff]
  exact Nat.cast_lt.mpr h

/-- The von Neumann naturals are injective. -/
theorem vnNat_injective : Function.Injective (vnNat.{u}) := by
  intro m n h
  have hcast : (m : Ordinal.{u}) = (n : Ordinal.{u}) :=
    Ordinal.toZFSet_injective h
  exact Nat.cast_injective hcast

/-- No von Neumann natural is a member of itself. -/
theorem vnNat_mem_irrefl (n : ℕ) : vnNat.{u} n ∉ vnNat.{u} n :=
  ZFSet.mem_irrefl _

/-- The concrete universe model carried by `ZFSet.{0}` with true membership. -/
noncomputable def ZFSetModel : UniverseModel.{1} where
  Carrier := ZFSet.{0}
  mem := (· ∈ ·)
  univFn := fun _ => (∅ : ZFSet.{0})
  thetaFn := fun _ => (∅ : ZFSet.{0})
  natEmbed := vnNat.{0}
  natEmbed_inj := vnNat_injective.{0}
  natEmbed_zero_empty := vnNat_zero_empty.{0}
  natEmbed_zero_uniq := vnNat_zero_uniq.{0}
  natEmbed_succ_iff := vnNat_succ_iff.{0}
  natEmbed_succ_uniq := vnNat_succ_uniq.{0}

@[simp] theorem zfSetModel_natEmbed (k : ℕ) :
    ZFSetModel.natEmbed k = vnNat.{0} k := rfl
