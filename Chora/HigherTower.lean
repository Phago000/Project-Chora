/-
Copyright (c) 2026 Project Chora. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Project Chora
-/
module

public import Chora.UniverseModel

/-!
# The non-impredicative higher tower

This module constructs `ω²`-style layers inside a single universe, using `Prop`
for predicate towers.  The membership relation has disjoint right-hand shapes,
so the base and higher levels cannot overlap.
-/

@[expose] public section



/-- Finite iterates of the predicate-power-set operation. -/
@[reducible] def Order1.{u} (A : Type u) : ℕ → Type u
  | 0 => A
  | k + 1 => Order1 A k → Prop

/-- Nonempty layers above the base: internal index `k` is the `(k+1)`-th power set. -/
@[reducible] def OmegaStep.{u} (A : Type u) : Type u :=
  Σ k : ℕ, Order1 A (k + 1)

/-- Iterate the nonempty-step construction, starting from the base. -/
@[reducible] def Order2.{u} (A : Type u) : ℕ → Type u
  | 0 => A
  | m + 1 => OmegaStep (Order2 A m)

/-- Objects at every finite block of the higher tower. -/
abbrev HigherObj.{u} (A : Type u) : Type u :=
  Σ m : ℕ, Order2 A m

/-- Predicates on higher objects. -/
abbrev MetaClass.{u} (A : Type u) : Type u :=
  HigherObj A → Prop

/-- Isolated higher-tier membership with mutually exclusive right-hand shapes. -/
def higherMem.{u} (M : UniverseModel.{u}) :
    HigherObj M.Carrier → HigherObj M.Carrier → Prop
  | ⟨0, x⟩, ⟨0, y⟩ => M.mem x y
  | ⟨m, x⟩, ⟨m' + 1, ⟨0, Y⟩⟩ =>
      if h : m = m' then Y (h ▸ x) else False
  | ⟨m + 1, ⟨k, x⟩⟩, ⟨m' + 1, ⟨k' + 1, Y⟩⟩ =>
      if hm : m = m' then
        if hk : k = k' then Y (hk ▸ (hm ▸ x)) else False
      else False
  | _, _ => False

/-- The universe map only acts at the base block. -/
def higherUniv.{u} (M : UniverseModel.{u}) :
    HigherObj M.Carrier → HigherObj M.Carrier → Prop
  | ⟨0, x⟩, ⟨0, y⟩ => y = M.univFn x
  | _, _ => False

/-- The theta map only acts at the base block. -/
def higherTheta.{u} (M : UniverseModel.{u}) :
    HigherObj M.Carrier → HigherObj M.Carrier → Prop
  | ⟨0, x⟩, ⟨0, y⟩ => y = M.thetaFn x
  | _, _ => False

/-- Base membership is the original model membership. -/
@[simp] theorem higherMem_base.{u} (M : UniverseModel.{u}) (x y : M.Carrier) :
    higherMem M ⟨0, x⟩ ⟨0, y⟩ ↔ M.mem x y := Iff.rfl

/-- Lifting one block applies the predicate to the original object. -/
@[simp] theorem higherMem_lift.{u} (M : UniverseModel.{u}) {m : ℕ}
    (x : Order2 M.Carrier m) (Y : Order2 M.Carrier m → Prop) :
    higherMem M ⟨m, x⟩ ⟨m + 1, ⟨0, Y⟩⟩ ↔ Y x := by
  let Y' : Order1 (Order2 M.Carrier m) (0 + 1) := Y
  change higherMem M ⟨m, x⟩ ⟨m + 1, ⟨0, Y'⟩⟩ ↔ Y' x
  rw [higherMem.eq_2]
  simp

/-- Inside a block, stepping one inner tier applies the next predicate. -/
@[simp] theorem higherMem_step.{u} (M : UniverseModel.{u}) {m k : ℕ}
    (x : Order1 (Order2 M.Carrier m) (k + 1))
    (Y : Order1 (Order2 M.Carrier m) (k + 2)) :
    higherMem M ⟨m + 1, ⟨k, x⟩⟩ ⟨m + 1, ⟨k + 1, Y⟩⟩ ↔ Y x := by
  simp [higherMem]

/-- A positive-block object cannot belong to a base-block object. -/
@[simp] theorem higherMem_to_base_of_pos.{u} (M : UniverseModel.{u}) {m : ℕ}
    (x : Order2 M.Carrier (m + 1)) (y : M.Carrier) :
    ¬ higherMem M ⟨m + 1, x⟩ ⟨0, y⟩ := by
  simp [higherMem]

/-- Lift membership across different source and target blocks is impossible. -/
@[simp] theorem higherMem_lift_ne.{u} (M : UniverseModel.{u}) {m m' : ℕ} (h : m ≠ m')
    (x : Order2 M.Carrier m) (Y : Order2 M.Carrier m' → Prop) :
    ¬ higherMem M ⟨m, x⟩ ⟨m' + 1, ⟨0, Y⟩⟩ := by
  let Y' : Order1 (Order2 M.Carrier m') (0 + 1) := Y
  change ¬ higherMem M ⟨m, x⟩ ⟨m' + 1, ⟨0, Y'⟩⟩
  rw [higherMem.eq_2]
  simp [h]

/-- A base object cannot belong to a positive-inner-tier object. -/
@[simp] theorem higherMem_step_base_false.{u} (M : UniverseModel.{u}) {m' k' : ℕ}
    (x : M.Carrier) (Y : Order1 (Order2 M.Carrier m') (k' + 2)) :
    ¬ higherMem M ⟨0, x⟩ ⟨m' + 1, ⟨k' + 1, Y⟩⟩ := by
  simp [higherMem]

/-- Step membership cannot cross different outer blocks. -/
@[simp] theorem higherMem_step_ne_block.{u} (M : UniverseModel.{u}) {m m' k k' : ℕ}
    (hm : m ≠ m') (x : Order1 (Order2 M.Carrier m) (k + 1))
    (Y : Order1 (Order2 M.Carrier m') (k' + 2)) :
    ¬ higherMem M ⟨m + 1, ⟨k, x⟩⟩ ⟨m' + 1, ⟨k' + 1, Y⟩⟩ := by
  simp [higherMem, hm]

/-- Step membership cannot cross different inner tiers in the same block. -/
@[simp] theorem higherMem_step_ne_inner.{u} (M : UniverseModel.{u}) {m k k' : ℕ}
    (hk : k ≠ k') (x : Order1 (Order2 M.Carrier m) (k + 1))
    (Y : Order1 (Order2 M.Carrier m) (k' + 2)) :
    ¬ higherMem M ⟨m + 1, ⟨k, x⟩⟩ ⟨m + 1, ⟨k' + 1, Y⟩⟩ := by
  simp [higherMem, hk]

/-- Any two members of one container object lie in the same tower block. -/
theorem higherMem_same_container_block.{u} (M : UniverseModel.{u})
    {x y z : HigherObj M.Carrier} (hx : higherMem M x z) (hy : higherMem M y z) :
    x.1 = y.1 := by
  rcases x with ⟨mx, x⟩
  rcases y with ⟨my, y⟩
  rcases z with ⟨mz, z⟩
  cases mz with
  | zero =>
      cases mx <;> cases my <;> simp_all [higherMem]
  | succ mz =>
      rcases z with ⟨kz, z⟩
      cases kz with
      | zero =>
          rw [higherMem.eq_2] at hx hy
          split_ifs at hx hy
          simp_all
      | succ kz =>
          cases mx with
          | zero => exact absurd hx (higherMem_step_base_false M x z)
          | succ nx =>
              rcases x with ⟨kx, x⟩
              cases my with
              | zero => exact absurd hy (higherMem_step_base_false M y z)
              | succ ny =>
                  rcases y with ⟨ky, y⟩
                  rw [higherMem.eq_3] at hx hy
                  split_ifs at hx hy
                  simp_all

/-- Membership inside a positive block strictly raises the inner tier by one. -/
theorem higherMem_pos_block_succ.{u} (M : UniverseModel.{u}) {m : ℕ}
    {x y : OmegaStep (Order2 M.Carrier m)}
    (h : higherMem M ⟨m + 1, x⟩ ⟨m + 1, y⟩) : y.1 = x.1 + 1 := by
  rcases x with ⟨k, x⟩
  rcases y with ⟨k', y⟩
  cases k' with
  | zero => simp [higherMem] at h
  | succ k' =>
      simp only [higherMem] at h
      by_cases hk : k = k'
      · subst hk
        simp
      · simp [hk] at h

/-- There is no three-cycle of membership inside one positive block. -/
theorem higherMem_pos_block_no_triangle.{u} (M : UniverseModel.{u}) {m : ℕ}
    (a b c : OmegaStep (Order2 M.Carrier m)) :
    ¬ (higherMem M ⟨m + 1, a⟩ ⟨m + 1, b⟩ ∧
        higherMem M ⟨m + 1, b⟩ ⟨m + 1, c⟩ ∧
        higherMem M ⟨m + 1, a⟩ ⟨m + 1, c⟩) := by
  rintro ⟨hab, hbc, hac⟩
  have h1 := higherMem_pos_block_succ M hab
  have h2 := higherMem_pos_block_succ M hbc
  have h3 := higherMem_pos_block_succ M hac
  omega

/-- The canonical embedding of the base block into the higher tower. -/
def baseObj.{u} (M : UniverseModel.{u}) (x : M.Carrier) : HigherObj M.Carrier :=
  ⟨0, x⟩

/-- The uniform predicate container one block above any object. -/
def fullBlockContainer.{u} (M : UniverseModel.{u}) (m : ℕ) : HigherObj M.Carrier :=
  ⟨m + 1, ⟨0, fun _ => True⟩⟩

/-- Every object belongs to the uniform container one block above it. -/
theorem mem_fullBlockContainer.{u} (M : UniverseModel.{u}) (x : HigherObj M.Carrier) :
    higherMem M x (fullBlockContainer M x.1) := by
  rcases x with ⟨m, x⟩
  exact (higherMem_lift M x (fun _ => True)).2 trivial
