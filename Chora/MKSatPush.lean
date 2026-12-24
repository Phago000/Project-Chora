/-
Copyright (c) 2026 Project Chora. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Project Chora
-/
module

public import Chora.MKJointEnv

/-!
# Pushed joint environments for exact MK semantics

The object and class push operations on exact joint environments are here
constructed on top of the semantic lookup relations, without any dependence
on a canonical environment object.
-/

set_option linter.style.longLine false
set_option linter.unusedSimpArgs false
set_option linter.style.multiGoal false
set_option linter.longDeclaration false
@[expose] public section

universe u

/-- Push a set value into an arbitrary joint environment. -/
def jointPushObj (M : UniverseModel.{u}) (E : HigherObj M.Carrier) (y : M.Carrier) :
    HigherObj M.Carrier :=
  ⟨1, ⟨2, fun P : Order1 M.Carrier 2 =>
    P = kPair (M.natEmbed 0) y ∨
    (∃ (k : ℕ) (z : M.Carrier), ObjLookupSem M E k z ∧
      P = kPair (M.natEmbed (2 * (k + 1))) z) ∨
    (∃ (j : ℕ) (z : M.Carrier), ClsLookupSem M E j z ∧
      P = kPair (M.natEmbed (2 * j + 1)) z)⟩⟩

/-- Push a class (given as a higher object) into an arbitrary joint environment. -/
def jointPushCls (M : UniverseModel.{u}) (E : HigherObj M.Carrier)
    (C : HigherObj M.Carrier) : HigherObj M.Carrier :=
  ⟨1, ⟨2, fun P : Order1 M.Carrier 2 =>
    (∃ z : M.Carrier, higherMem M (baseObj M z) C ∧
      P = kPair (M.natEmbed 1) z) ∨
    (∃ (k : ℕ) (z : M.Carrier), ObjLookupSem M E k z ∧
      P = kPair (M.natEmbed (2 * k)) z) ∨
    (∃ (j : ℕ) (z : M.Carrier), ClsLookupSem M E j z ∧
      P = kPair (M.natEmbed (2 * (j + 1) + 1)) z)⟩⟩

@[simp] theorem jointPushObj_block1 (M : UniverseModel.{u}) (E : HigherObj M.Carrier)
    (y : M.Carrier) : (jointPushObj M E y).1 = 1 := rfl

@[simp] theorem jointPushCls_block1 (M : UniverseModel.{u}) (E : HigherObj M.Carrier)
    (C : HigherObj M.Carrier) : (jointPushCls M E C).1 = 1 := rfl

private theorem higherMem_jointPushObj_iff (M : UniverseModel.{u})
    (E : HigherObj M.Carrier) (y : M.Carrier) (p : HigherObj M.Carrier) :
    higherMem M p (jointPushObj M E y) ↔
      ∃ P : Order1 M.Carrier 2, p = ⟨1, ⟨1, P⟩⟩ ∧
        (P = kPair (M.natEmbed 0) y ∨
          (∃ (k : ℕ) (z : M.Carrier), ObjLookupSem M E k z ∧
            P = kPair (M.natEmbed (2 * (k + 1))) z) ∨
          (∃ (j : ℕ) (z : M.Carrier), ClsLookupSem M E j z ∧
            P = kPair (M.natEmbed (2 * j + 1)) z)) := by
  rcases p with ⟨mp, p2⟩
  cases mp with
  | zero => simp [jointPushObj, higherMem]
  | succ mp =>
      rcases p2 with ⟨kp, P⟩
      cases mp with
      | zero =>
          cases kp with
          | zero => simp [jointPushObj, higherMem]
          | succ kp =>
              cases kp with
              | zero =>
                  simp only [jointPushObj, higherMem]
                  constructor
                  · intro h
                    exact ⟨P, rfl, h⟩
                  · rintro ⟨P, hp, hP⟩
                    cases hp
                    exact hP
              | succ kp => simp [jointPushObj, higherMem]
      | succ mp => simp [jointPushObj, higherMem]

private theorem higherMem_jointPushCls_iff (M : UniverseModel.{u})
    (E : HigherObj M.Carrier) (C : HigherObj M.Carrier) (p : HigherObj M.Carrier) :
    higherMem M p (jointPushCls M E C) ↔
      ∃ P : Order1 M.Carrier 2, p = ⟨1, ⟨1, P⟩⟩ ∧
        ((∃ z : M.Carrier, higherMem M (baseObj M z) C ∧
            P = kPair (M.natEmbed 1) z) ∨
          (∃ (k : ℕ) (z : M.Carrier), ObjLookupSem M E k z ∧
            P = kPair (M.natEmbed (2 * k)) z) ∨
          (∃ (j : ℕ) (z : M.Carrier), ClsLookupSem M E j z ∧
            P = kPair (M.natEmbed (2 * (j + 1) + 1)) z)) := by
  rcases p with ⟨mp, p2⟩
  cases mp with
  | zero => simp [jointPushCls, higherMem]
  | succ mp =>
      rcases p2 with ⟨kp, P⟩
      cases mp with
      | zero =>
          cases kp with
          | zero => simp [jointPushCls, higherMem]
          | succ kp =>
              cases kp with
              | zero =>
                  simp only [jointPushCls, higherMem]
                  constructor
                  · intro h
                    exact ⟨P, rfl, h⟩
                  · rintro ⟨P, hp, hP⟩
                    cases hp
                    exact hP
              | succ kp => simp [jointPushCls, higherMem]
      | succ mp => simp [jointPushCls, higherMem]

private theorem mem_jointPushObj_kPair_iff (M : UniverseModel.{u})
    (E : HigherObj M.Carrier) (y a b : M.Carrier) :
    higherMem M (kPairObj M a b) (jointPushObj M E y) ↔
      (a = M.natEmbed 0 ∧ b = y) ∨
      (∃ (k : ℕ) (z : M.Carrier), ObjLookupSem M E k z ∧
        a = M.natEmbed (2 * (k + 1)) ∧ b = z) ∨
      (∃ (j : ℕ) (z : M.Carrier), ClsLookupSem M E j z ∧
        a = M.natEmbed (2 * j + 1) ∧ b = z) := by
  rw [higherMem_jointPushObj_iff]
  constructor
  · rintro ⟨P, hp, hP⟩
    have hP' : P = kPair a b := by
      cases hp
      rfl
    rw [hP'] at hP
    rcases hP with h | ⟨k, z, hz, hk⟩ | ⟨j, z, hz, hj⟩
    · left
      exact kPair_inj h
    · right; left
      rcases kPair_inj hk with ⟨ha, hb⟩
      exact ⟨k, z, hz, ha, hb⟩
    · right; right
      rcases kPair_inj hj with ⟨ha, hb⟩
      exact ⟨j, z, hz, ha, hb⟩
  · rintro (⟨ha, hb⟩ | ⟨k, z, hz, ha, hb⟩ | ⟨j, z, hz, ha, hb⟩)
    · refine ⟨kPair a b, rfl, Or.inl ?_⟩
      rw [ha, hb]
    · refine ⟨kPair a b, rfl, Or.inr (Or.inl ⟨k, z, hz, ?_⟩)⟩
      rw [ha, hb]
    · refine ⟨kPair a b, rfl, Or.inr (Or.inr ⟨j, z, hz, ?_⟩)⟩
      rw [ha, hb]

private theorem mem_jointPushCls_kPair_iff (M : UniverseModel.{u})
    (E : HigherObj M.Carrier) (C : HigherObj M.Carrier) (a b : M.Carrier) :
    higherMem M (kPairObj M a b) (jointPushCls M E C) ↔
      (∃ z : M.Carrier, higherMem M (baseObj M z) C ∧
        a = M.natEmbed 1 ∧ b = z) ∨
      (∃ (k : ℕ) (z : M.Carrier), ObjLookupSem M E k z ∧
        a = M.natEmbed (2 * k) ∧ b = z) ∨
      (∃ (j : ℕ) (z : M.Carrier), ClsLookupSem M E j z ∧
        a = M.natEmbed (2 * (j + 1) + 1) ∧ b = z) := by
  rw [higherMem_jointPushCls_iff]
  constructor
  · rintro ⟨P, hp, hP⟩
    have hP' : P = kPair a b := by
      cases hp
      rfl
    rw [hP'] at hP
    rcases hP with ⟨z, hz, hk⟩ | ⟨k, z, hz, hk⟩ | ⟨j, z, hz, hk⟩
    · left
      rcases kPair_inj hk with ⟨ha, hb⟩
      exact ⟨z, hz, ha, hb⟩
    · right; left
      rcases kPair_inj hk with ⟨ha, hb⟩
      exact ⟨k, z, hz, ha, hb⟩
    · right; right
      rcases kPair_inj hk with ⟨ha, hb⟩
      exact ⟨j, z, hz, ha, hb⟩
  · rintro (⟨z, hz, ha, hb⟩ | ⟨k, z, hz, ha, hb⟩ | ⟨j, z, hz, ha, hb⟩)
    · refine ⟨kPair a b, rfl, Or.inl ⟨z, hz, ?_⟩⟩
      rw [ha, hb]
    · refine ⟨kPair a b, rfl, Or.inr (Or.inl ⟨k, z, hz, ?_⟩)⟩
      rw [ha, hb]
    · refine ⟨kPair a b, rfl, Or.inr (Or.inr ⟨j, z, hz, ?_⟩)⟩
      rw [ha, hb]

private theorem not_higherMem_baseObj_kPairObj (M : UniverseModel.{u})
    (a b z : M.Carrier) : ¬ higherMem M (baseObj M z) (kPairObj M a b) := by
  simp [baseObj, kPairObj, higherMem]

private theorem isLayer12Like_jointPushObj (M : UniverseModel.{u})
    (E : HigherObj M.Carrier) (y : M.Carrier) :
    IsLayer12Like M (jointPushObj M E y) := by
  intro s hs z
  rcases (higherMem_jointPushObj_iff M E y s).1 hs with ⟨P, rfl, hP⟩
  rcases hP with h | ⟨k, val, _, h⟩ | ⟨j, val, _, h⟩
  · rw [h]
    exact not_higherMem_baseObj_kPairObj M _ _ z
  · rw [h]
    exact not_higherMem_baseObj_kPairObj M _ _ z
  · rw [h]
    exact not_higherMem_baseObj_kPairObj M _ _ z

private theorem isLayer12Like_jointPushCls (M : UniverseModel.{u})
    (E : HigherObj M.Carrier) (C : HigherObj M.Carrier) :
    IsLayer12Like M (jointPushCls M E C) := by
  intro s hs z
  rcases (higherMem_jointPushCls_iff M E C s).1 hs with ⟨P, rfl, hP⟩
  rcases hP with ⟨val, _, h⟩ | ⟨k, val, _, h⟩ | ⟨j, val, _, h⟩
  · rw [h]
    exact not_higherMem_baseObj_kPairObj M _ _ z
  · rw [h]
    exact not_higherMem_baseObj_kPairObj M _ _ z
  · rw [h]
    exact not_higherMem_baseObj_kPairObj M _ _ z
private theorem envLookup_jointPushObj_iff (M : UniverseModel.{u})
    (E : HigherObj M.Carrier) (y : M.Carrier) (key : ℕ) (z : M.Carrier) :
    EnvLookupSem M (jointPushObj M E y) key z ↔
      (key = 0 ∧ z = y) ∨
      (∃ (k : ℕ) (w : M.Carrier), ObjLookupSem M E k w ∧
        key = 2 * (k + 1) ∧ z = w) ∨
      (∃ (j : ℕ) (w : M.Carrier), ClsLookupSem M E j w ∧
        key = 2 * j + 1 ∧ z = w) := by
  unfold EnvLookupSem
  constructor
  · rintro ⟨p, hp, hsem⟩
    rcases (higherMem_jointPushObj_iff M E y p).1 hp with ⟨P, rfl, hP⟩
    rcases hP with h | ⟨k, w, hlook, h⟩ | ⟨j, w, hlook, h⟩
    · rw [h] at hsem
      have huniq := isKPairSem_unique M hsem
        (isKPairSem_kPairObj M (M.natEmbed 0) y)
      exact Or.inl ⟨M.natEmbed_inj huniq.1, huniq.2⟩
    · rw [h] at hsem
      have huniq := isKPairSem_unique M hsem
        (isKPairSem_kPairObj M (M.natEmbed (2 * (k + 1))) w)
      exact Or.inr (Or.inl ⟨k, w, hlook, M.natEmbed_inj huniq.1, huniq.2⟩)
    · rw [h] at hsem
      have huniq := isKPairSem_unique M hsem
        (isKPairSem_kPairObj M (M.natEmbed (2 * j + 1)) w)
      exact Or.inr (Or.inr ⟨j, w, hlook, M.natEmbed_inj huniq.1, huniq.2⟩)
  · rintro (⟨hkey, hz⟩ | ⟨k, w, hlook, hkey, hz⟩ | ⟨j, w, hlook, hkey, hz⟩)
    · subst hkey
      subst z
      refine ⟨kPairObj M (M.natEmbed 0) y, ?_, ?_⟩
      · rw [higherMem_jointPushObj_iff]
        exact ⟨kPair (M.natEmbed 0) y, rfl, Or.inl rfl⟩
      · exact isKPairSem_kPairObj M (M.natEmbed 0) y
    · subst hkey
      subst z
      refine ⟨kPairObj M (M.natEmbed (2 * (k + 1))) w, ?_, ?_⟩
      · rw [higherMem_jointPushObj_iff]
        exact ⟨kPair (M.natEmbed (2 * (k + 1))) w, rfl,
          Or.inr (Or.inl ⟨k, w, hlook, rfl⟩)⟩
      · exact isKPairSem_kPairObj M (M.natEmbed (2 * (k + 1))) w
    · subst hkey
      subst z
      refine ⟨kPairObj M (M.natEmbed (2 * j + 1)) w, ?_, ?_⟩
      · rw [higherMem_jointPushObj_iff]
        exact ⟨kPair (M.natEmbed (2 * j + 1)) w, rfl,
          Or.inr (Or.inr ⟨j, w, hlook, rfl⟩)⟩
      · exact isKPairSem_kPairObj M (M.natEmbed (2 * j + 1)) w

private theorem envLookup_jointPushCls_iff (M : UniverseModel.{u})
    (E : HigherObj M.Carrier) (C : HigherObj M.Carrier) (key : ℕ) (z : M.Carrier) :
    EnvLookupSem M (jointPushCls M E C) key z ↔
      (key = 1 ∧ higherMem M (baseObj M z) C) ∨
      (∃ (k : ℕ) (w : M.Carrier), ObjLookupSem M E k w ∧
        key = 2 * k ∧ z = w) ∨
      (∃ (j : ℕ) (w : M.Carrier), ClsLookupSem M E j w ∧
        key = 2 * (j + 1) + 1 ∧ z = w) := by
  unfold EnvLookupSem
  constructor
  · rintro ⟨p, hp, hsem⟩
    rcases (higherMem_jointPushCls_iff M E C p).1 hp with ⟨P, rfl, hP⟩
    rcases hP with ⟨w, hw, h⟩ | ⟨k, w, hlook, h⟩ | ⟨j, w, hlook, h⟩
    · rw [h] at hsem
      have huniq := isKPairSem_unique M hsem
        (isKPairSem_kPairObj M (M.natEmbed 1) w)
      have hzw : z = w := huniq.2
      exact Or.inl ⟨M.natEmbed_inj huniq.1, by rw [hzw]; exact hw⟩
    · rw [h] at hsem
      have huniq := isKPairSem_unique M hsem
        (isKPairSem_kPairObj M (M.natEmbed (2 * k)) w)
      exact Or.inr (Or.inl ⟨k, w, hlook, M.natEmbed_inj huniq.1, huniq.2⟩)
    · rw [h] at hsem
      have huniq := isKPairSem_unique M hsem
        (isKPairSem_kPairObj M (M.natEmbed (2 * (j + 1) + 1)) w)
      exact Or.inr (Or.inr ⟨j, w, hlook, M.natEmbed_inj huniq.1, huniq.2⟩)
  · rintro (⟨hkey, hz⟩ | ⟨k, w, hlook, hkey, hz⟩ | ⟨j, w, hlook, hkey, hz⟩)
    · subst hkey
      refine ⟨kPairObj M (M.natEmbed 1) z, ?_, ?_⟩
      · rw [higherMem_jointPushCls_iff]
        exact ⟨kPair (M.natEmbed 1) z, rfl,
          Or.inl ⟨z, hz, rfl⟩⟩
      · exact isKPairSem_kPairObj M (M.natEmbed 1) z
    · subst hkey
      subst z
      refine ⟨kPairObj M (M.natEmbed (2 * k)) w, ?_, ?_⟩
      · rw [higherMem_jointPushCls_iff]
        exact ⟨kPair (M.natEmbed (2 * k)) w, rfl,
          Or.inr (Or.inl ⟨k, w, hlook, rfl⟩)⟩
      · exact isKPairSem_kPairObj M (M.natEmbed (2 * k)) w
    · subst hkey
      subst z
      refine ⟨kPairObj M (M.natEmbed (2 * (j + 1) + 1)) w, ?_, ?_⟩
      · rw [higherMem_jointPushCls_iff]
        exact ⟨kPair (M.natEmbed (2 * (j + 1) + 1)) w, rfl,
          Or.inr (Or.inr ⟨j, w, hlook, rfl⟩)⟩
      · exact isKPairSem_kPairObj M (M.natEmbed (2 * (j + 1) + 1)) w

theorem jointPushObjSem_self (M : UniverseModel.{u})
    (E : HigherObj M.Carrier) (y : M.Carrier) :
    JointPushObjSem M E y (jointPushObj M E y) := by
  refine ⟨?_, ?_, ?_⟩
  · intro z
    change EnvLookupSem M (jointPushObj M E y) 0 z ↔ z = y
    rw [envLookup_jointPushObj_iff]
    constructor
    · rintro (⟨h0, hz⟩ | ⟨k, w, _, hk, _⟩ | ⟨j, w, _, hj, _⟩)
      · exact hz
      · exfalso; omega
      · exfalso; omega
    · intro hz
      exact Or.inl ⟨rfl, hz⟩
  · intro k z
    change EnvLookupSem M (jointPushObj M E y) (2 * (k + 1)) z ↔
      EnvLookupSem M E (2 * k) z
    rw [envLookup_jointPushObj_iff]
    constructor
    · rintro (⟨h0, _⟩ | ⟨k', w, hlook, hk, hz⟩ | ⟨j, w, _, hj, _⟩)
      · exfalso; omega
      · have hkk : k' = k := by omega
        subst hkk
        subst z
        exact hlook
      · exfalso; omega
    · intro hlook
      exact Or.inr (Or.inl ⟨k, z, hlook, rfl, rfl⟩)
  · intro j z
    change EnvLookupSem M (jointPushObj M E y) (2 * j + 1) z ↔
      EnvLookupSem M E (2 * j + 1) z
    rw [envLookup_jointPushObj_iff]
    constructor
    · rintro (⟨h0, _⟩ | ⟨k, w, _, hk, _⟩ | ⟨j', w, hlook, hj, hz⟩)
      · exfalso; omega
      · exfalso; omega
      · have hjj : j' = j := by omega
        subst hjj
        subst z
        exact hlook
    · intro hlook
      exact Or.inr (Or.inr ⟨j, z, hlook, rfl, rfl⟩)

theorem jointPushClsSem_self (M : UniverseModel.{u})
    (E : HigherObj M.Carrier) (C : HigherObj M.Carrier) :
    JointPushClsSem M E C (jointPushCls M E C) := by
  refine ⟨?_, ?_, ?_⟩
  · intro j z
    change EnvLookupSem M (jointPushCls M E C) (2 * j) z ↔
      EnvLookupSem M E (2 * j) z
    rw [envLookup_jointPushCls_iff]
    constructor
    · rintro (⟨h1, _⟩ | ⟨k, w, hlook, hk, hz⟩ | ⟨j', w, _, hj, _⟩)
      · exfalso; omega
      · have hkj : k = j := by omega
        subst hkj
        subst z
        exact hlook
      · exfalso; omega
    · intro hlook
      exact Or.inr (Or.inl ⟨j, z, hlook, rfl, rfl⟩)
  · intro z
    change EnvLookupSem M (jointPushCls M E C) 1 z ↔
      higherMem M (baseObj M z) C
    rw [envLookup_jointPushCls_iff]
    constructor
    · rintro (⟨_, hz⟩ | ⟨k, w, _, hk, _⟩ | ⟨j, w, _, hj, _⟩)
      · exact hz
      · exfalso; omega
      · exfalso; omega
    · intro hz
      exact Or.inl ⟨rfl, hz⟩
  · intro j z
    change EnvLookupSem M (jointPushCls M E C) (2 * (j + 1) + 1) z ↔
      EnvLookupSem M E (2 * j + 1) z
    rw [envLookup_jointPushCls_iff]
    constructor
    · rintro (⟨h1, _⟩ | ⟨k, w, _, hk, _⟩ | ⟨j', w, hlook, hj, hz⟩)
      · exfalso; omega
      · exfalso; omega
      · have hjj : j' = j := by omega
        subst hjj
        subst z
        exact hlook
    · intro hlook
      exact Or.inr (Or.inr ⟨j, z, hlook, rfl, rfl⟩)

theorem exists_jointPushObj (M : UniverseModel.{u})
    (E : HigherObj M.Carrier) (y : M.Carrier) :
    ∃ E' : HigherObj M.Carrier,
      E'.1 = 1 ∧ IsLayer12Like M E' ∧ JointPushObjSem M E y E' :=
  ⟨jointPushObj M E y, jointPushObj_block1 M E y,
    isLayer12Like_jointPushObj M E y, jointPushObjSem_self M E y⟩

theorem exists_jointPushCls (M : UniverseModel.{u})
    (E : HigherObj M.Carrier) (C : HigherObj M.Carrier) :
    ∃ E' : HigherObj M.Carrier,
      E'.1 = 1 ∧ IsLayer12Like M E' ∧ JointPushClsSem M E C E' :=
  ⟨jointPushCls M E C, jointPushCls_block1 M E C,
    isLayer12Like_jointPushCls M E C, jointPushClsSem_self M E C⟩
