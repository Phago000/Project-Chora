/-
Copyright (c) 2026 Project Chora. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Project Chora
-/
module

public import Chora.HigherTower

/-!
# Definability of blocks and the base, and isomorphism lifting

The predicates below use only equality and `higherMem`.  They define the same
block and the base block internally, and are shown to agree with the external
block indices.  Model isomorphisms lift to all higher objects and preserve
membership, the universe map, and the theta map.
-/

@[expose] public section

/-- Two higher objects are in the same block when they share a container. -/
def SameBlockPred.{u} (M : UniverseModel.{u}) (x y : HigherObj M.Carrier) : Prop :=
  ∃ z : HigherObj M.Carrier, higherMem M x z ∧ higherMem M y z

/-- The base block is characterized by the existence of a membership triangle. -/
def BasePred.{u} (M : UniverseModel.{u}) (x : HigherObj M.Carrier) : Prop :=
  ∃ a b c : HigherObj M.Carrier,
    SameBlockPred M x a ∧ SameBlockPred M x b ∧ SameBlockPred M x c ∧
    higherMem M a b ∧ higherMem M b c ∧ higherMem M a c

/-- Internal same-block definability agrees with equality of block indices. -/
theorem sameBlock_iff.{u} (M : UniverseModel.{u}) (x y : HigherObj M.Carrier) :
    SameBlockPred M x y ↔ x.1 = y.1 := by
  constructor
  · rintro ⟨z, hx, hy⟩
    exact higherMem_same_container_block M hx hy
  · intro h
    refine ⟨fullBlockContainer M x.1, mem_fullBlockContainer M x, ?_⟩
    rw [h]
    exact mem_fullBlockContainer M y

/-- Internal base definability agrees with block index zero. -/
theorem baseFormula_iff.{u} (M : UniverseModel.{u}) (x : HigherObj M.Carrier) :
    BasePred M x ↔ x.1 = 0 := by
  constructor
  · rintro ⟨a, b, c, hxa, hxb, hxc, hab, hbc, hac⟩
    cases hxm : x.1 with
    | zero => rfl
    | succ m =>
        have ha : x.1 = a.1 := (sameBlock_iff M x a).1 hxa
        have hb : x.1 = b.1 := (sameBlock_iff M x b).1 hxb
        have hc : x.1 = c.1 := (sameBlock_iff M x c).1 hxc
        rcases a with ⟨ma, a⟩
        rcases b with ⟨mb, b⟩
        rcases c with ⟨mc, c⟩
        simp only at ha hb hc
        rw [hxm] at ha hb hc
        have hma : ma = m + 1 := ha.symm
        have hmb : mb = m + 1 := hb.symm
        have hmc : mc = m + 1 := hc.symm
        subst ma
        subst mb
        subst mc
        exfalso
        exact higherMem_pos_block_no_triangle M a b c ⟨hab, hbc, hac⟩
  · intro hx
    refine ⟨baseObj M (M.natEmbed 0), baseObj M (M.natEmbed 1),
      baseObj M (M.natEmbed 2), ?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact (sameBlock_iff M x _).2 (by simpa [baseObj] using hx)
    · exact (sameBlock_iff M x _).2 (by simpa [baseObj] using hx)
    · exact (sameBlock_iff M x _).2 (by simpa [baseObj] using hx)
    · simpa [baseObj] using M.natEmbed_zero_mem_one
    · simpa [baseObj] using M.natEmbed_one_mem_two
    · simpa [baseObj] using M.natEmbed_zero_mem_two

/-- Lift an equivalence through the finite predicate tower. -/
def liftOrder1Equiv.{u, v} {A : Type u} {B : Type v} (e : A ≃ B) :
    (k : ℕ) → Order1 A k ≃ Order1 B k
  | 0 => e
  | k + 1 =>
      { toFun := fun f (y : Order1 B k) => f ((liftOrder1Equiv e k).symm y)
        invFun := fun g (x : Order1 A k) => g (liftOrder1Equiv e k x)
        left_inv := by
          intro f
          funext x
          simp
        right_inv := by
          intro g
          funext y
          simp }

/-- The zero level of a lifted predicate tower is the original equivalence. -/
@[simp] theorem liftOrder1Equiv_zero.{u, v} {A : Type u} {B : Type v} (e : A ≃ B) :
    liftOrder1Equiv e 0 = e := rfl

/-- Lifted predicates evaluate to the original predicate on original inputs. -/
@[simp] theorem liftOrder1Equiv_succ_apply.{u, v} {A : Type u} {B : Type v}
    (e : A ≃ B) (k : ℕ) (f : Order1 A (k + 1)) (x : Order1 A k) :
    liftOrder1Equiv e (k + 1) f (liftOrder1Equiv e k x) = f x := by
  change f ((liftOrder1Equiv e k).symm (liftOrder1Equiv e k x)) = f x
  rw [Equiv.symm_apply_apply]

/-- Lift an equivalence through the nonempty higher blocks. -/
def liftOrder2Equiv.{u, v} {A : Type u} {B : Type v} (e : A ≃ B) :
    (m : ℕ) → Order2 A m ≃ Order2 B m
  | 0 => e
  | m + 1 =>
      { toFun := fun p =>
          ⟨p.1, liftOrder1Equiv (liftOrder2Equiv e m) (p.1 + 1) p.2⟩
        invFun := fun q =>
          ⟨q.1, (liftOrder1Equiv (liftOrder2Equiv e m) (q.1 + 1)).symm q.2⟩
        left_inv := by
          rintro ⟨k, x⟩
          simp
        right_inv := by
          rintro ⟨k, y⟩
          simp }

/-- Pointwise computation at a successor block. -/
@[simp] theorem liftOrder2Equiv_succ_apply.{u, v} {A : Type u} {B : Type v}
    (e : A ≃ B) (m : ℕ) (p : Order2 A (m + 1)) :
    liftOrder2Equiv e (m + 1) p =
      ⟨p.1, liftOrder1Equiv (liftOrder2Equiv e m) (p.1 + 1) p.2⟩ := rfl

/-- The zero level of a lifted higher tower is the original equivalence. -/
@[simp] theorem liftOrder2Equiv_zero.{u, v} {A : Type u} {B : Type v} (e : A ≃ B) :
    liftOrder2Equiv e 0 = e := rfl

/-- The first lifted predicate level is precomposition with the inverse. -/
@[simp] theorem liftOrder1Equiv_one_apply.{u, v} {A : Type u} {B : Type v}
    (e : A ≃ B) (f : A → Prop) (x : A) :
    liftOrder1Equiv e 1 f (e x) = f x := by
  change f (e.symm (e x)) = f x
  rw [Equiv.symm_apply_apply]

/-- A model isomorphism lifts to an equivalence of all higher objects. -/
def liftHigherObjEquiv.{u, v} {M : UniverseModel.{u}} {N : UniverseModel.{v}}
    (e : ModelIso M N) : HigherObj M.Carrier ≃ HigherObj N.Carrier where
  toFun := fun x => ⟨x.1, liftOrder2Equiv e.toEquiv x.1 x.2⟩
  invFun := fun y => ⟨y.1, (liftOrder2Equiv e.toEquiv y.1).symm y.2⟩
  left_inv := by
    rintro ⟨m, x⟩
    simp
  right_inv := by
    rintro ⟨m, y⟩
    simp

/-- Pointwise computation of the lifted higher-object equivalence. -/
@[simp] theorem liftHigherObjEquiv_apply.{u, v} {M : UniverseModel.{u}} {N : UniverseModel.{v}}
    (e : ModelIso M N) (x : HigherObj M.Carrier) :
    liftHigherObjEquiv e x = ⟨x.1, liftOrder2Equiv e.toEquiv x.1 x.2⟩ := rfl

/-- Pointwise computation on an explicitly packaged higher object. -/
@[simp] theorem liftHigherObjEquiv_mk.{u, v} {M : UniverseModel.{u}} {N : UniverseModel.{v}}
    (e : ModelIso M N) (m : ℕ) (x : Order2 M.Carrier m) :
    liftHigherObjEquiv e ⟨m, x⟩ = ⟨m, liftOrder2Equiv e.toEquiv m x⟩ := rfl

/-- Pointwise computation on a successor block packaged from a nonempty layer. -/
@[simp] theorem liftHigherObjEquiv_succ_mk.{u, v} {M : UniverseModel.{u}}
    {N : UniverseModel.{v}} (e : ModelIso M N) (m : ℕ)
    (x : OmegaStep (Order2 M.Carrier m)) :
    liftHigherObjEquiv e ⟨m + 1, x⟩ =
      ⟨m + 1, liftOrder2Equiv e.toEquiv (m + 1) x⟩ := rfl

/-- Lifted higher membership reflects the original membership. -/
theorem liftHigherObjEquiv_mem.{u, v} {M : UniverseModel.{u}} {N : UniverseModel.{v}}
    (e : ModelIso M N) (x y : HigherObj M.Carrier) :
    higherMem N (liftHigherObjEquiv e x) (liftHigherObjEquiv e y) ↔
      higherMem M x y := by
  rcases x with ⟨mx, x⟩
  rcases y with ⟨my, y⟩
  cases my with
  | zero =>
      rw [liftHigherObjEquiv_mk, liftHigherObjEquiv_mk, liftOrder2Equiv_zero]
      cases mx with
      | zero =>
          rw [liftOrder2Equiv_zero]
          change N.mem (e.toEquiv x) (e.toEquiv y) ↔ M.mem x y
          exact e.mem_iff x y
      | succ mx =>
          exact iff_of_false
            (higherMem_to_base_of_pos N (liftOrder2Equiv e.toEquiv (mx + 1) x)
              (e.toEquiv y))
            (higherMem_to_base_of_pos M x y)
  | succ my =>
      rcases y with ⟨ky, y⟩
      cases ky with
      | zero =>
          rw [liftHigherObjEquiv_succ_mk, liftHigherObjEquiv_mk,
            liftOrder2Equiv_succ_apply]
          let Y0 : Order2 M.Carrier my → Prop := y
          let Y1 : Order2 N.Carrier my → Prop :=
            liftOrder1Equiv (liftOrder2Equiv e.toEquiv my) 1 y
          change higherMem N ⟨mx, liftOrder2Equiv e.toEquiv mx x⟩
              ⟨my + 1, ⟨0, Y1⟩⟩ ↔
            higherMem M ⟨mx, x⟩ ⟨my + 1, ⟨0, Y0⟩⟩
          by_cases hm : mx = my
          · subst my
            rw [higherMem_lift, higherMem_lift]
            dsimp only [Y1, Y0]
            rw [liftOrder1Equiv_one_apply]
          · exact iff_of_false
              (higherMem_lift_ne N hm (liftOrder2Equiv e.toEquiv mx x) Y1)
              (higherMem_lift_ne M hm x Y0)
      | succ ky =>
          rw [liftHigherObjEquiv_succ_mk, liftHigherObjEquiv_mk,
            liftOrder2Equiv_succ_apply]
          cases mx with
          | zero =>
              rw [liftOrder2Equiv_zero]
              exact iff_of_false
                (higherMem_step_base_false N (e.toEquiv x)
                  (liftOrder1Equiv (liftOrder2Equiv e.toEquiv my) (ky + 1 + 1) y))
                (higherMem_step_base_false M x y)
          | succ mx =>
              rcases x with ⟨kx, x⟩
              rw [liftOrder2Equiv_succ_apply]
              by_cases hm : mx = my
              · subst my
                by_cases hk : kx = ky
                · subst ky
                  rw [higherMem_step, higherMem_step, liftOrder1Equiv_succ_apply]
                · exact iff_of_false
                    (higherMem_step_ne_inner N hk
                      (liftOrder1Equiv (liftOrder2Equiv e.toEquiv mx) (kx + 1) x)
                      (liftOrder1Equiv (liftOrder2Equiv e.toEquiv mx) (ky + 1 + 1) y))
                    (higherMem_step_ne_inner M hk x y)
              · exact iff_of_false
                  (higherMem_step_ne_block N hm
                    (liftOrder1Equiv (liftOrder2Equiv e.toEquiv mx) (kx + 1) x)
                    (liftOrder1Equiv (liftOrder2Equiv e.toEquiv my) (ky + 1 + 1) y))
                  (higherMem_step_ne_block M hm x y)

/-- Lifted higher-object equivalence preserves the universe map. -/
theorem liftHigherObjEquiv_univ.{u, v} {M : UniverseModel.{u}} {N : UniverseModel.{v}}
    (e : ModelIso M N) (x y : HigherObj M.Carrier) :
    higherUniv N (liftHigherObjEquiv e x) (liftHigherObjEquiv e y) ↔
      higherUniv M x y := by
  rcases x with ⟨mx, x⟩
  rcases y with ⟨my, y⟩
  cases mx with
  | zero =>
      cases my with
      | zero =>
          simp only [higherUniv, liftHigherObjEquiv_apply, liftOrder2Equiv_zero]
          let x' : M.Carrier := x
          let y' : M.Carrier := y
          change e.toEquiv y' = N.univFn (e.toEquiv x') ↔ y' = M.univFn x'
          rw [← e.univFn_comm x']
          exact e.toEquiv.apply_eq_iff_eq
      | succ my =>
          simp [higherUniv, liftHigherObjEquiv_apply, liftOrder2Equiv_zero]
  | succ mx =>
      cases my <;>
        simp [higherUniv, liftHigherObjEquiv_apply, liftOrder2Equiv_zero]

/-- Lifted higher-object equivalence preserves the theta map. -/
theorem liftHigherObjEquiv_theta.{u, v} {M : UniverseModel.{u}} {N : UniverseModel.{v}}
    (e : ModelIso M N) (x y : HigherObj M.Carrier) :
    higherTheta N (liftHigherObjEquiv e x) (liftHigherObjEquiv e y) ↔
      higherTheta M x y := by
  rcases x with ⟨mx, x⟩
  rcases y with ⟨my, y⟩
  cases mx with
  | zero =>
      cases my with
      | zero =>
          simp only [higherTheta, liftHigherObjEquiv_apply, liftOrder2Equiv_zero]
          let x' : M.Carrier := x
          let y' : M.Carrier := y
          change e.toEquiv y' = N.thetaFn (e.toEquiv x') ↔ y' = M.thetaFn x'
          rw [← e.thetaFn_comm x']
          exact e.toEquiv.apply_eq_iff_eq
      | succ my =>
          simp [higherTheta, liftHigherObjEquiv_apply, liftOrder2Equiv_zero]
  | succ mx =>
      cases my <;>
        simp [higherTheta, liftHigherObjEquiv_apply, liftOrder2Equiv_zero]
