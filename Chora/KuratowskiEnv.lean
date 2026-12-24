/-
Copyright (c) 2026 Project Chora. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Project Chora
-/
module

public import Chora.PairRelDef

/-!
# External Kuratowski pairs and finite variable environments

This module defines the external Kuratowski pair object, its object-language
characterization, and exact finite environments for arbitrary universe models.
-/

set_option linter.style.longLine false
set_option linter.unusedSimpArgs false
set_option linter.style.multiGoal false
@[expose] public section

universe u

/-- The external Kuratowski ordered pair as a second-order predicate. -/
def kPair {A : Type u} (a b : A) : Order1 A 2 :=
  fun S => S = (fun z => z = a) ∨ S = (fun z => z = a ∨ z = b)

/-- The Kuratowski pair packaged as a first-block higher object. -/
def kPairObj (M : UniverseModel.{u}) (a b : M.Carrier) : HigherObj M.Carrier :=
  ⟨1, ⟨1, kPair a b⟩⟩

/-- The finite environmental predicate indexed by `Fin d`. -/
def envPred {M : UniverseModel.{u}} {d : ℕ} (env : Fin d → M.Carrier) : Order1 M.Carrier 3 :=
  fun P => ∃ i : Fin d, P = kPair (M.natEmbed i.val) (env i)

/-- The canonical environment object. -/
def envObj (M : UniverseModel.{u}) {d : ℕ} (env : Fin d → M.Carrier) : HigherObj M.Carrier :=
  ⟨1, ⟨2, envPred env⟩⟩

private theorem kPair_inter_iff {A : Type u} (a b z : A) :
    (∀ S : Order1 A 1, kPair a b S → S z) ↔ z = a := by
  constructor
  · intro h
    exact h (fun w => w = a) (Or.inl rfl)
  · rintro rfl S hS
    rcases hS with rfl | rfl <;> simp

private theorem kPair_union_iff {A : Type u} (a b z : A) :
    (∃ S : Order1 A 1, kPair a b S ∧ S z) ↔ z = a ∨ z = b := by
  constructor
  · rintro ⟨S, hS, hz⟩
    rcases hS with rfl | rfl
    · exact Or.inl hz
    · exact hz
  · intro hza
    rcases hza with hza | hza
    · exact ⟨fun w => w = a, Or.inl rfl, hza⟩
    · exact ⟨fun w => w = a ∨ w = b, Or.inr rfl, Or.inr hza⟩

/-- Equality of external Kuratowski pairs recovers both coordinates. -/
theorem kPair_inj {A : Type u} {a b c d : A} (h : kPair a b = kPair c d) :
    a = c ∧ b = d := by
  have hfun : ∀ S : Order1 A 1, kPair a b S ↔ kPair c d S := fun S => by
    rw [h]
  have hinter : ∀ z : A, (∀ S : Order1 A 1, kPair a b S → S z) ↔
      ∀ S : Order1 A 1, kPair c d S → S z := by
    intro z
    constructor
    · intro hz S hS
      exact hz S ((hfun S).2 hS)
    · intro hz S hS
      exact hz S ((hfun S).1 hS)
  have hac : a = c := by
    have hIa : ∀ S : Order1 A 1, kPair a b S → S a := (kPair_inter_iff a b a).2 rfl
    have hIc : ∀ S : Order1 A 1, kPair c d S → S a := (hinter a).1 hIa
    exact (kPair_inter_iff c d a).1 hIc
  have hunion : ∀ z : A, (z = a ∨ z = b) ↔ (z = c ∨ z = d) := by
    intro z
    have heq : (∃ S : Order1 A 1, kPair a b S ∧ S z) ↔
        ∃ S : Order1 A 1, kPair c d S ∧ S z := by
      constructor
      · rintro ⟨S, hS, hz⟩
        exact ⟨S, (hfun S).1 hS, hz⟩
      · rintro ⟨S, hS, hz⟩
        exact ⟨S, (hfun S).2 hS, hz⟩
    exact (kPair_union_iff a b z).symm.trans (heq.trans (kPair_union_iff c d z))
  have hbc_d : b = c ∨ b = d := (hunion b).1 (Or.inr rfl)
  have hdc_b : d = a ∨ d = b := (hunion d).2 (Or.inr rfl)
  constructor
  · exact hac
  · rcases hbc_d with hbc | hbd
    · have hba : b = a := hbc.trans hac.symm
      rcases hdc_b with hda | hdb
      · exact (hda.trans hba.symm).symm
      · exact hdb.symm
    · exact hbd

theorem mem_kPairObj_iff (M : UniverseModel.{u}) (a b : M.Carrier)
    (p : HigherObj M.Carrier) :
    higherMem M p (kPairObj M a b) ↔
      ∃ S : M.Carrier → Prop, p = ⟨1, ⟨0, S⟩⟩ ∧ kPair a b S := by
  rcases p with ⟨mp, p2⟩
  cases mp with
  | zero => simp [kPairObj, higherMem]
  | succ mp =>
      rcases p2 with ⟨kp, S⟩
      cases mp with
      | zero =>
          cases kp with
          | zero => simp [kPairObj, higherMem]
          | succ kp =>
              cases kp with
              | zero => simp [kPairObj, higherMem]
              | succ kp => simp [kPairObj, higherMem]
      | succ mp => simp [kPairObj, higherMem]

theorem mem_envObj_iff (M : UniverseModel.{u}) {d : ℕ} (env : Fin d → M.Carrier)
    (p : HigherObj M.Carrier) :
    higherMem M p (envObj M env) ↔
      ∃ i : Fin d, p = kPairObj M (M.natEmbed i.val) (env i) := by
  rcases p with ⟨mp, p2⟩
  cases mp with
  | zero =>
      simp [envObj, higherMem]
      intro i hi
      cases hi
  | succ mp =>
      rcases p2 with ⟨kp, S⟩
      cases mp with
      | zero =>
          cases kp with
          | zero =>
              simp [envObj, higherMem]
              intro i hi
              cases hi
          | succ kp =>
              cases kp with
              | zero =>
                  simp only [envObj, higherMem, envPred, kPairObj]
                  constructor
                  · rintro ⟨i, hi⟩
                    exact ⟨i, congrArg (fun P => (⟨1, ⟨1, P⟩⟩ : HigherObj M.Carrier)) hi⟩
                  · rintro ⟨i, hi⟩
                    injection hi with _ hi
                    injection hi with _ hS
                    exact ⟨i, hS⟩
              | succ kp =>
                  simp [envObj, higherMem]
                  intro i hi
                  cases hi
      | succ mp =>
          simp [envObj, higherMem]
          intro i hi
          cases hi

theorem exists_baseObj_of_zero {M : UniverseModel.{u}} {y : HigherObj M.Carrier}
    (hy : y.1 = 0) : ∃ c : M.Carrier, y = baseObj M c := by
  rcases y with ⟨m, x⟩
  cases m with
  | zero => exact ⟨x, rfl⟩
  | succ m => simp at hy

/-- Formula-level membership in a Kuratowski pair object. -/
def kPairAllF (p a b : ChoraTerm) : ChoraFormula :=
  forallF (impF (.m (var 0) (liftTerm 1 p))
    (orF (forallF (impF (baseF (var 0)) (iffF (.m (var 0) (var 1)) (.e (var 0) (liftTerm 2 a)))))
      (forallF (impF (baseF (var 0)) (iffF (.m (var 0) (var 1))
        (orF (.e (var 0) (liftTerm 2 a)) (.e (var 0) (liftTerm 2 b))))))))

/-- The object-language characterization of an external Kuratowski pair. -/
def isKPairF (p a b : ChoraTerm) : ChoraFormula :=
  andF (baseF a) (andF (baseF b) (andF (pairInF p a a)
    (andF (pairInF p a b) (kPairAllF p a b))))

/-- Exact semantic characterization of a Kuratowski pair object. -/
def IsKPairSem (M : UniverseModel.{u}) (p : HigherObj M.Carrier) (a b : M.Carrier) : Prop :=
  (∃ s, higherMem M s p ∧ ∀ z : HigherObj M.Carrier, z.1 = 0 → (higherMem M z s ↔ z = baseObj M a)) ∧
  (∃ s, higherMem M s p ∧ ∀ z : HigherObj M.Carrier, z.1 = 0 →
    (higherMem M z s ↔ z = baseObj M a ∨ z = baseObj M b)) ∧
  (∀ s, higherMem M s p → (∀ z : HigherObj M.Carrier, z.1 = 0 →
    (higherMem M z s ↔ z = baseObj M a)) ∨
      ∀ z : HigherObj M.Carrier, z.1 = 0 →
        (higherMem M z s ↔ z = baseObj M a ∨ z = baseObj M b))

private theorem kPairAllF_wellScoped {d : ℕ} {p a b : ChoraTerm}
    (hp : WellScopedChoraTerm d p = true) (ha : WellScopedChoraTerm d a = true)
    (hb : WellScopedChoraTerm d b = true) :
    WellScopedChora d 0 (kPairAllF p a b) = true := by
  unfold kPairAllF
  apply forallF_wellScoped
  apply impF_wellScoped
  · exact memF_wellScoped (wellScoped_var (d := d + 1) (by omega)) (wellScoped_liftTerm 1 hp)
  apply orF_wellScoped
  · apply forallF_wellScoped
    apply impF_wellScoped
    · exact baseF_wellScoped (wellScoped_var (d := d + 2) (by omega))
    · exact iffF_wellScoped (memF_wellScoped (wellScoped_var (d := d + 2) (by omega)) (wellScoped_var (d := d + 2) (k := 1) (by omega)))
        (eqF_wellScoped (wellScoped_var (d := d + 2) (by omega)) (wellScoped_liftTerm 2 ha))
  · apply forallF_wellScoped
    apply impF_wellScoped
    · exact baseF_wellScoped (wellScoped_var (d := d + 2) (by omega))
    · exact iffF_wellScoped (memF_wellScoped (wellScoped_var (d := d + 2) (by omega)) (wellScoped_var (d := d + 2) (k := 1) (by omega)))
        (orF_wellScoped (eqF_wellScoped (wellScoped_var (d := d + 2) (by omega)) (wellScoped_liftTerm 2 ha))
          (eqF_wellScoped (wellScoped_var (d := d + 2) (by omega)) (wellScoped_liftTerm 2 hb)))

theorem isKPairF_wellScoped {d : ℕ} {p a b : ChoraTerm}
    (hp : WellScopedChoraTerm d p = true) (ha : WellScopedChoraTerm d a = true)
    (hb : WellScopedChoraTerm d b = true) :
    WellScopedChora d 0 (isKPairF p a b) = true := by
  unfold isKPairF
  apply andF_wellScoped
  · exact baseF_wellScoped ha
  apply andF_wellScoped
  · exact baseF_wellScoped hb
  apply andF_wellScoped
  · exact pairInF_wellScoped hp ha ha
  apply andF_wellScoped
  · exact pairInF_wellScoped hp ha hb
  · exact kPairAllF_wellScoped hp ha hb

private theorem kPairAllF_noTr (p a b : ChoraTerm) : noTr (kPairAllF p a b) = true := by
  simp [kPairAllF, forallF, impF, orF, iffF, andF, noTr, baseF_noTr]

theorem isKPairF_noTr (p a b : ChoraTerm) : noTr (isKPairF p a b) = true := by
  simp [isKPairF, kPairAllF, forallF, impF, orF, iffF, andF, noTr, baseF_noTr, pairInF_noTr]

private theorem kPairAllF_len_le (p a b : ChoraTerm) :
    (kPairAllF p a b).len ≤ 10000 * ((encodeChoraTerm p).length +
      (encodeChoraTerm a).length + (encodeChoraTerm b).length) + 1000000 := by
  have hp := liftTerm_len_le 1 p
  have ha := liftTerm_len_le 2 a
  have hb := liftTerm_len_le 2 b
  have hbase := baseF_len_le (var 0)
  have hmem := memF_len (var 0) (var 1)
  have hmemp := memF_len (var 0) (liftTerm 1 p)
  have heqa := eqF_len (var 0) (liftTerm 2 a)
  have heqb := eqF_len (var 0) (liftTerm 2 b)
  have h0 := var_len 0
  have h1 := var_len 1
  simp only [kPairAllF, forallF_len, impF_len, orF_len, iffF_len, andF_len, heqa, heqb, hmemp]
  omega

theorem isKPairF_len_le (p a b : ChoraTerm) :
    (isKPairF p a b).len ≤ 100000 * ((encodeChoraTerm p).length +
      (encodeChoraTerm a).length + (encodeChoraTerm b).length) + 10000000 := by
  have hba := baseF_len_le a
  have hbb := baseF_len_le b
  have hpa := pairInF_len_le p a a
  have hpb := pairInF_len_le p a b
  have hk := kPairAllF_len_le p a b
  simp only [isKPairF, andF_len]
  omega

/-- A Kuratowski pair object satisfies the exact semantic predicate. -/
theorem isKPairSem_kPairObj (M : UniverseModel.{u}) (a b : M.Carrier) :
    IsKPairSem M (kPairObj M a b) a b := by
  have hsingleMem : higherMem M ⟨1, ⟨0, fun z => z = a⟩⟩ (kPairObj M a b) := by
    exact (higherMem_step M (m := 0) (k := 0) (fun z : M.Carrier => z = a) (kPair a b)).2 (Or.inl rfl)
  have hdoubleMem : higherMem M ⟨1, ⟨0, fun z => z = a ∨ z = b⟩⟩ (kPairObj M a b) := by
    exact (higherMem_step M (m := 0) (k := 0) (fun z : M.Carrier => z = a ∨ z = b) (kPair a b)).2 (Or.inr rfl)
  refine ⟨⟨⟨1, ⟨0, fun z => z = a⟩⟩, hsingleMem, ?_⟩, ⟨⟨1, ⟨0, fun z => z = a ∨ z = b⟩⟩, hdoubleMem, ?_⟩, ?_⟩
  · intro z hz
    rcases z with ⟨m, x⟩
    cases m with
    | zero => simp [baseObj, higherMem]
    | succ m => simp at hz
  · intro z hz
    rcases z with ⟨m, x⟩
    cases m with
    | zero => simp [baseObj, higherMem]
    | succ m => simp at hz
  · intro s hs
    rcases (mem_kPairObj_iff M a b s).1 hs with ⟨S, rfl, hS⟩
    rcases hS with rfl | rfl
    · left
      intro z hz
      rcases z with ⟨m, x⟩
      cases m with
      | zero => simp [baseObj, higherMem]
      | succ m => simp at hz
    · right
      intro z hz
      rcases z with ⟨m, x⟩
      cases m with
      | zero => simp [baseObj, higherMem]
      | succ m => simp at hz

private theorem isKPairSem_inter_iff (M : UniverseModel.{u}) {p : HigherObj M.Carrier}
    {a b : M.Carrier} (h : IsKPairSem M p a b) (x : M.Carrier) :
    (∀ s, higherMem M s p → higherMem M (baseObj M x) s) ↔ x = a := by
  rcases h with ⟨⟨s0, hs0, h0⟩, hrest⟩
  constructor
  · intro H
    have hx := H s0 hs0
    have hx' := (h0 (baseObj M x) rfl).1 hx
    exact baseObj_injective M hx'
  · intro hx s hs
    rw [hx]
    rcases hrest.2 s hs with h1 | h2
    · exact (h1 (baseObj M a) rfl).2 rfl
    · exact (h2 (baseObj M a) rfl).2 (Or.inl rfl)

private theorem isKPairSem_some_iff (M : UniverseModel.{u}) {p : HigherObj M.Carrier}
    {a b : M.Carrier} (h : IsKPairSem M p a b) (x : M.Carrier) :
    (∃ s, higherMem M s p ∧ higherMem M (baseObj M x) s) ↔ x = a ∨ x = b := by
  rcases h with ⟨⟨s0, hs0, h0⟩, ⟨s1, hs1, h1⟩, hall⟩
  constructor
  · rintro ⟨s, hs, hx⟩
    rcases hall s hs with hleft | hright
    · exact Or.inl (baseObj_injective M ((hleft (baseObj M x) rfl).1 hx))
    · have hx' := (hright (baseObj M x) rfl).1 hx
      rcases hx' with hxa | hxb
      · exact Or.inl (baseObj_injective M hxa)
      · exact Or.inr (baseObj_injective M hxb)
  · intro hx
    rcases hx with hx | hx
    · refine ⟨s0, hs0, ?_⟩
      simpa [hx] using (h0 (baseObj M a) rfl).2 rfl
    · refine ⟨s1, hs1, ?_⟩
      simpa [hx] using (h1 (baseObj M b) rfl).2 (Or.inr rfl)

/-- Any two Kuratowski-pair semantics for the same object have the same coordinates. -/
theorem isKPairSem_unique (M : UniverseModel.{u}) {p : HigherObj M.Carrier}
    {a b c d : M.Carrier} (h1 : IsKPairSem M p a b) (h2 : IsKPairSem M p c d) :
    a = c ∧ b = d := by
  have haInter : ∀ s, higherMem M s p → higherMem M (baseObj M a) s :=
    (isKPairSem_inter_iff M h1 a).2 rfl
  have hac : a = c := (isKPairSem_inter_iff M h2 a).1 haInter
  have hsome : ∀ x : M.Carrier,
      (x = a ∨ x = b) ↔ (x = a ∨ x = d) := by
    intro x
    have h1x := isKPairSem_some_iff M h1 x
    have h2x := isKPairSem_some_iff M h2 x
    rw [← hac] at h2x
    exact h1x.symm.trans h2x
  have hb : b = a ∨ b = d := (hsome b).1 (Or.inr rfl)
  have hd : d = a ∨ d = b := (hsome d).2 (Or.inr rfl)
  constructor
  · exact hac
  · rcases hb with hba | hbd
    · rcases hd with hda | hdb
      · exact (hda.trans hba.symm).symm
      · exact hdb.symm
    · exact hbd

private theorem kPairAllF_eval (M : UniverseModel.{u})
    (trPred : HigherObj M.Carrier → HigherObj M.Carrier → Prop) {d : ℕ} (p a b : ChoraTerm)
    (hp : WellScopedChoraTerm d p = true) (ha : WellScopedChoraTerm d a = true)
    (hb : WellScopedChoraTerm d b = true)
    (h : WellScopedChora d 0 (kPairAllF p a b) = true)
    (x : HigherObj M.Carrier) (env : Fin d → HigherObj M.Carrier)
    (cEnv : Fin 0 → MetaClass M.Carrier) :
    ChoraEvalWith M trPred (kPairAllF p a b) h x env cEnv ↔
      ∀ s : HigherObj M.Carrier, higherMem M s (ChoraEvalTerm M p hp x env) →
        (∀ z : HigherObj M.Carrier, z.1 = 0 →
          (higherMem M z s ↔ z = ChoraEvalTerm M a ha x env)) ∨
        (∀ z : HigherObj M.Carrier, z.1 = 0 →
          (higherMem M z s ↔ z = ChoraEvalTerm M a ha x env ∨
            z = ChoraEvalTerm M b hb x env)) := by
  simp only [kPairAllF, forallF, impF, orF, iffF, andF, existsF, ChoraEvalWith,
    baseF_eval M trPred (var 0) _ (wellScoped_var (d := d + 2) (by omega)),
    choraEvalTerm_liftTerm_succ,
    choraEvalTerm_var_succ_auto, choraEvalTerm_var_zero,
    choraEvalTerm_liftTerm_zero_auto]
  simp only [choraEvalTerm_proof_irrel M d p _ hp,
    choraEvalTerm_proof_irrel M d a _ ha,
    choraEvalTerm_proof_irrel M d b _ hb]
  classical
  simp only [not_exists, not_and, not_not, not_or]
  constructor
  · intro H s hs
    have hor := (or_iff_not_imp_left).2 (H s hs)
    rcases hor with hL | hR
    · left
      intro z hz
      have hz' := hL z hz
      tauto
    · right
      intro z hz
      have hz' := hR z hz
      tauto
  · intro H s hs
    rw [← or_iff_not_imp_left]
    rcases H s hs with hL | hR
    · left
      intro z hz
      have hz' := hL z hz
      tauto
    · right
      intro z hz
      have hz' := hR z hz
      tauto


/-- Object-language lookup in an environment object. -/
def envLookupF (E i y : ChoraTerm) : ChoraFormula :=
  andF (stdNatF i) (andF (baseF y)
    (existsF (andF (.m (var 0) (liftTerm 1 E))
      (isKPairF (var 0) (liftTerm 1 i) (liftTerm 1 y)))))

/-- Semantic lookup in an environment object. -/
def EnvLookupSem (M : UniverseModel.{u}) (E : HigherObj M.Carrier) (k : ℕ) (y : M.Carrier) : Prop :=
  ∃ p : HigherObj M.Carrier, higherMem M p E ∧ IsKPairSem M p (M.natEmbed k) y

/-- Object-language emptiness of an environment. -/
def envEmptyF (E : ChoraTerm) : ChoraFormula :=
  forallF (forallF (notF (envLookupF (liftTerm 2 E) (var 1) (var 0))))

/-- Semantic emptiness of an environment. -/
def EnvEmptySem (M : UniverseModel.{u}) (E : HigherObj M.Carrier) : Prop :=
  ∀ k z, ¬ EnvLookupSem M E k z

/-- The zero-slot clause of an environment push. -/
def envPushAtZeroF (E' y : ChoraTerm) : ChoraFormula :=
  forallF (impF (baseF (var 0))
      (iffF (existsF (andF (zeroF (var 0))
        (envLookupF (liftTerm 2 E') (var 0) (var 1))))
        (.e (var 0) (liftTerm 1 y))))

/-- The successor-slot clause of an environment push. -/
def envPushShiftF (E E' : ChoraTerm) : ChoraFormula :=
  forallF (forallF (forallF (impF
      (andF (stdNatF (var 2)) (andF (succF (var 2) (var 1)) (baseF (var 0))))
      (iffF (envLookupF (liftTerm 3 E') (var 1) (var 0))
        (envLookupF (liftTerm 3 E) (var 2) (var 0))))))

/-- Object-language environment push. -/
def envPushF (E y E' : ChoraTerm) : ChoraFormula :=
  andF (baseF y) (andF (envPushAtZeroF E' y) (envPushShiftF E E'))

/-- Semantic environment push. -/
def EnvPushSem (M : UniverseModel.{u}) (E : HigherObj M.Carrier) (y : M.Carrier)
    (E' : HigherObj M.Carrier) : Prop :=
  (∀ z : M.Carrier, EnvLookupSem M E' 0 z ↔ z = y) ∧
    ∀ (k : ℕ) (z : M.Carrier), EnvLookupSem M E' (k + 1) z ↔ EnvLookupSem M E k z

/-- Exact agreement between an environment object and a finite carrier environment. -/
def EnvMatchesExact (M : UniverseModel.{u}) {d : ℕ}
    (E : HigherObj M.Carrier) (env : Fin d → M.Carrier) : Prop :=
  ∀ (k : ℕ) (z : M.Carrier), EnvLookupSem M E k z ↔ ∃ h : k < d, z = env ⟨k, h⟩

theorem isKPairF_eval (M : UniverseModel.{u})
    (trPred : HigherObj M.Carrier → HigherObj M.Carrier → Prop) {d : ℕ} (p a b : ChoraTerm)
    (hp : WellScopedChoraTerm d p = true) (ha : WellScopedChoraTerm d a = true)
    (hb : WellScopedChoraTerm d b = true)
    (h : WellScopedChora d 0 (isKPairF p a b) = true)
    (x : HigherObj M.Carrier) (env : Fin d → HigherObj M.Carrier)
    (cEnv : Fin 0 → MetaClass M.Carrier) :
    ChoraEvalWith M trPred (isKPairF p a b) h x env cEnv ↔
      ∃ av bv : M.Carrier,
        ChoraEvalTerm M a ha x env = baseObj M av ∧
        ChoraEvalTerm M b hb x env = baseObj M bv ∧
        IsKPairSem M (ChoraEvalTerm M p hp x env) av bv := by
  have h' : WellScopedChora d 0 (andF (baseF a) (andF (baseF b) (andF (pairInF p a a)
      (andF (pairInF p a b) (kPairAllF p a b))))) = true := by
    simpa only [isKPairF] using h
  rw [choraEvalWith_proof_irrel M trPred (isKPairF p a b) h h' x env cEnv]
  delta isKPairF
  simp only [andF_eval M trPred,
    baseF_eval M trPred a _ ha, baseF_eval M trPred b _ hb,
    pairInF_eval M trPred p a a hp ha ha _ x env cEnv,
    pairInF_eval M trPred p a b hp ha hb _ x env cEnv,
    kPairAllF_eval M trPred p a b hp ha hb _ x env cEnv]
  constructor
  · rintro ⟨hbasea, hbaseb, hpair1, hpair2, hall⟩
    rcases exists_baseObj_of_zero hbasea with ⟨av, hav⟩
    rcases exists_baseObj_of_zero hbaseb with ⟨bv, hbv⟩
    refine ⟨av, bv, hav, hbv, ?_⟩
    refine ⟨?_, ?_, ?_⟩
    · rcases hpair1 with ⟨s, hs, hshape⟩
      exact ⟨s, hs, fun z hz => by
        have := hshape z hz
        rw [hav] at this
        constructor
        · intro hm
          rcases this.1 hm with h | h <;> exact h
        · intro heq
          exact this.2 (Or.inl heq)⟩
    · rcases hpair2 with ⟨s, hs, hshape⟩
      exact ⟨s, hs, fun z hz => by
        have := hshape z hz
        rw [hav, hbv] at this
        exact this⟩
    · intro s hs
      rcases hall s hs with hL | hR
      · left
        intro z hz
        have := hL z hz
        rw [hav] at this
        exact this
      · right
        intro z hz
        have := hR z hz
        rw [hav, hbv] at this
        exact this
  · rintro ⟨av, bv, hav, hbv, ⟨hsingle, hdouble, hall⟩⟩
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rw [hav]
      rfl
    · rw [hbv]
      rfl
    · rcases hsingle with ⟨s, hs, hshape⟩
      exact ⟨s, hs, fun z hz => by
        have := hshape z hz
        rw [← hav] at this
        constructor
        · intro hm
          exact Or.inl (this.1 hm)
        · rintro (heq | heq)
          · exact this.2 heq
          · exact this.2 heq⟩
    · rcases hdouble with ⟨s, hs, hshape⟩
      exact ⟨s, hs, fun z hz => by
        have := hshape z hz
        rw [← hav, ← hbv] at this
        exact this⟩
    · intro s hs
      rcases hall s hs with hL | hR
      · left
        intro z hz
        have := hL z hz
        rw [← hav] at this
        exact this
      · right
        intro z hz
        have := hR z hz
        rw [← hav, ← hbv] at this
        exact this

theorem envLookupF_wellScoped {d : ℕ} {E i y : ChoraTerm}
    (hE : WellScopedChoraTerm d E = true) (hi : WellScopedChoraTerm d i = true)
    (hy : WellScopedChoraTerm d y = true) :
    WellScopedChora d 0 (envLookupF E i y) = true := by
  unfold envLookupF
  apply andF_wellScoped
  · exact stdNatF_wellScoped hi
  apply andF_wellScoped
  · exact baseF_wellScoped hy
  apply existsF_wellScoped
  apply andF_wellScoped
  · exact memF_wellScoped (wellScoped_var (d := d + 1) (by omega)) (wellScoped_liftTerm 1 hE)
  · exact isKPairF_wellScoped (wellScoped_var (d := d + 1) (by omega))
      (wellScoped_liftTerm 1 hi) (wellScoped_liftTerm 1 hy)

theorem envLookupF_noTr (E i y : ChoraTerm) : noTr (envLookupF E i y) = true := by
  simp [envLookupF, andF, existsF, noTr, stdNatF_noTr, baseF_noTr, isKPairF_noTr]

theorem envLookupF_len_le (E i y : ChoraTerm) :
    (envLookupF E i y).len ≤ 300000 * ((encodeChoraTerm E).length +
      (encodeChoraTerm i).length + (encodeChoraTerm y).length) + 30000000 := by
  have hstd := stdNatF_len_le i
  have hbase := baseF_len_le y
  have hmem := memF_len (var 0) (liftTerm 1 E)
  have hk := isKPairF_len_le (var 0) (liftTerm 1 i) (liftTerm 1 y)
  have hE := liftTerm_len_le 1 E
  have hi := liftTerm_len_le 1 i
  have hy := liftTerm_len_le 1 y
  have h0 := var_len 0
  simp only [envLookupF, andF_len, existsF_len]
  omega

theorem envLookupF_eval (M : UniverseModel.{u})
    (trPred : HigherObj M.Carrier → HigherObj M.Carrier → Prop) {d : ℕ} (E i y : ChoraTerm)
    (hE : WellScopedChoraTerm d E = true) (hi : WellScopedChoraTerm d i = true)
    (hy : WellScopedChoraTerm d y = true)
    (h : WellScopedChora d 0 (envLookupF E i y) = true)
    (x : HigherObj M.Carrier) (env : Fin d → HigherObj M.Carrier)
    (cEnv : Fin 0 → MetaClass M.Carrier) :
    ChoraEvalWith M trPred (envLookupF E i y) h x env cEnv ↔
      ∃ kv : ℕ, ∃ yv : M.Carrier,
        ChoraEvalTerm M i hi x env = baseObj M (M.natEmbed kv) ∧
        ChoraEvalTerm M y hy x env = baseObj M yv ∧
        EnvLookupSem M (ChoraEvalTerm M E hE x env) kv yv := by
  have h' : WellScopedChora d 0 (andF (stdNatF i) (andF (baseF y)
      (existsF (andF (.m (var 0) (liftTerm 1 E))
        (isKPairF (var 0) (liftTerm 1 i) (liftTerm 1 y)))))) = true := by
    simpa only [envLookupF] using h
  rw [choraEvalWith_proof_irrel M trPred (envLookupF E i y) h h' x env cEnv]
  delta envLookupF
  simp only [andF_eval M trPred, existsF_eval M trPred,
    stdNatF_eval M trPred i _ hi x env cEnv,
    baseF_eval M trPred y _ hy x env cEnv,
    isKPairF_eval M trPred (var 0) (liftTerm 1 i) (liftTerm 1 y)
      (wellScoped_var (d := d + 1) (by omega)) (wellScoped_liftTerm 1 hi)
      (wellScoped_liftTerm 1 hy),
    choraEvalTerm_var_zero, choraEvalTerm_liftTerm_succ,
    choraEvalTerm_liftTerm_zero_auto,
    choraEvalTerm_proof_irrel M d i _ hi, choraEvalTerm_proof_irrel M d y _ hy]
  have hbody : WellScopedChora (d + 1) 0
      (andF (.m (var 0) (liftTerm 1 E)) (isKPairF (var 0) (liftTerm 1 i) (liftTerm 1 y))) = true := by
    apply andF_wellScoped
    · exact memF_wellScoped (wellScoped_var (d := d + 1) (by omega)) (wellScoped_liftTerm 1 hE)
    · exact isKPairF_wellScoped (wellScoped_var (d := d + 1) (by omega))
        (wellScoped_liftTerm 1 hi) (wellScoped_liftTerm 1 hy)
  constructor
  · rintro ⟨⟨kv, hkv⟩, hby, y1, hy1⟩
    rcases exists_baseObj_of_zero hby with ⟨yv, hyv⟩
    have hy1can : ChoraEvalWith M trPred
        (andF (.m (var 0) (liftTerm 1 E)) (isKPairF (var 0) (liftTerm 1 i) (liftTerm 1 y)))
        hbody x (choraPushEnv y1 env) cEnv :=
      (choraEvalWith_proof_irrel M trPred _ _ hbody x (choraPushEnv y1 env) cEnv).1 hy1
    rw [andF_eval M trPred] at hy1can
    have hkpCan : WellScopedChora (d + 1) 0
        (isKPairF (var 0) (liftTerm 1 i) (liftTerm 1 y)) = true :=
      isKPairF_wellScoped (wellScoped_var (d := d + 1) (by omega))
        (wellScoped_liftTerm 1 hi) (wellScoped_liftTerm 1 hy)
    have hkpEval : ChoraEvalWith M trPred
        (isKPairF (var 0) (liftTerm 1 i) (liftTerm 1 y)) hkpCan x
        (choraPushEnv y1 env) cEnv :=
      (choraEvalWith_proof_irrel M trPred _ _ hkpCan x (choraPushEnv y1 env) cEnv).1 hy1can.2
    have hk := (isKPairF_eval M trPred (var 0) (liftTerm 1 i) (liftTerm 1 y)
      (wellScoped_var (d := d + 1) (by omega)) (wellScoped_liftTerm 1 hi)
      (wellScoped_liftTerm 1 hy) hkpCan x (choraPushEnv y1 env) cEnv).1 hkpEval
    rcases hk with ⟨av, bv, hav, hbv, hsem⟩
    simp only [choraEvalTerm_liftTerm_succ, choraEvalTerm_liftTerm_zero_auto,
      choraEvalTerm_proof_irrel M d i _ hi, choraEvalTerm_proof_irrel M d y _ hy] at hav hbv
    have hav' : av = M.natEmbed kv := baseObj_injective M (hav.symm.trans hkv)
    have hbv' : bv = yv := baseObj_injective M (hbv.symm.trans hyv)
    refine ⟨kv, yv, hkv, hyv, y1, ?_, ?_⟩
    · simpa [ChoraEvalWith, choraEvalTerm_var_zero, choraEvalTerm_liftTerm_succ,
        choraEvalTerm_liftTerm_zero_auto,
        choraEvalTerm_proof_irrel M d E _ hE] using hy1can.1
    · simpa [hav', hbv', choraEvalTerm_var_zero] using hsem
  · rintro ⟨kv, yv, hkv, hyv, p, hp, hsem⟩
    refine ⟨⟨kv, hkv⟩, ?_, p, ?_⟩
    · rw [hyv]
      rfl
    · have hbodyEval : ChoraEvalWith M trPred
          (andF (.m (var 0) (liftTerm 1 E)) (isKPairF (var 0) (liftTerm 1 i) (liftTerm 1 y)))
          hbody x (choraPushEnv p env) cEnv := by
        rw [andF_eval M trPred]
        constructor
        · simpa [ChoraEvalWith, choraEvalTerm_var_zero, choraEvalTerm_liftTerm_succ,
            choraEvalTerm_liftTerm_zero_auto,
            choraEvalTerm_proof_irrel M d E _ hE] using hp
        · have hkpCan : WellScopedChora (d + 1) 0
              (isKPairF (var 0) (liftTerm 1 i) (liftTerm 1 y)) = true :=
            isKPairF_wellScoped (wellScoped_var (d := d + 1) (by omega))
              (wellScoped_liftTerm 1 hi) (wellScoped_liftTerm 1 hy)
          have hiE : ChoraEvalTerm M (liftTerm 1 i) (wellScoped_liftTerm 1 hi) x
              (choraPushEnv p env) = baseObj M (M.natEmbed kv) := by
            simpa [choraEvalTerm_liftTerm_succ, choraEvalTerm_liftTerm_zero_auto,
              choraEvalTerm_proof_irrel M d i _ hi] using hkv
          have hyE : ChoraEvalTerm M (liftTerm 1 y) (wellScoped_liftTerm 1 hy) x
              (choraPushEnv p env) = baseObj M yv := by
            simpa [choraEvalTerm_liftTerm_succ, choraEvalTerm_liftTerm_zero_auto,
              choraEvalTerm_proof_irrel M d y _ hy] using hyv
          have hcan : ChoraEvalWith M trPred
              (isKPairF (var 0) (liftTerm 1 i) (liftTerm 1 y)) hkpCan x
              (choraPushEnv p env) cEnv :=
            (isKPairF_eval M trPred (var 0) (liftTerm 1 i) (liftTerm 1 y)
              (wellScoped_var (d := d + 1) (by omega)) (wellScoped_liftTerm 1 hi)
              (wellScoped_liftTerm 1 hy) hkpCan x (choraPushEnv p env) cEnv).2
              ⟨M.natEmbed kv, yv, hiE, hyE, by
                simpa [choraEvalTerm_var_zero] using hsem⟩
          exact (choraEvalWith_proof_irrel M trPred _ _ hkpCan x
            (choraPushEnv p env) cEnv).2 hcan
      exact (choraEvalWith_proof_irrel M trPred _ _ hbody x (choraPushEnv p env) cEnv).2 hbodyEval

theorem envEmptyF_wellScoped {d : ℕ} {E : ChoraTerm}
    (hE : WellScopedChoraTerm d E = true) :
    WellScopedChora d 0 (envEmptyF E) = true := by
  unfold envEmptyF
  apply forallF_wellScoped
  apply forallF_wellScoped
  apply notF_wellScoped
  exact envLookupF_wellScoped (wellScoped_liftTerm 2 hE)
    (wellScoped_var (d := d + 2) (k := 1) (by omega))
    (wellScoped_var (d := d + 2) (by omega))

theorem envEmptyF_noTr (E : ChoraTerm) : noTr (envEmptyF E) = true := by
  simp [envEmptyF, forallF, notF, noTr, envLookupF_noTr]

theorem envEmptyF_len_le (E : ChoraTerm) :
    (envEmptyF E).len ≤ 1000000 * (encodeChoraTerm E).length + 40000000 := by
  have h := envLookupF_len_le (liftTerm 2 E) (var 1) (var 0)
  have hl := liftTerm_len_le 2 E
  have h1 := var_len 1
  have h0 := var_len 0
  simp only [envEmptyF, forallF_len, notF_len]
  omega

theorem envEmptyF_eval (M : UniverseModel.{u})
    (trPred : HigherObj M.Carrier → HigherObj M.Carrier → Prop) {d : ℕ} (E : ChoraTerm)
    (hE : WellScopedChoraTerm d E = true)
    (h : WellScopedChora d 0 (envEmptyF E) = true)
    (x : HigherObj M.Carrier) (env : Fin d → HigherObj M.Carrier)
    (cEnv : Fin 0 → MetaClass M.Carrier) :
    ChoraEvalWith M trPred (envEmptyF E) h x env cEnv ↔
      EnvEmptySem M (ChoraEvalTerm M E hE x env) := by
  have h' : WellScopedChora d 0
      (forallF (forallF (notF (envLookupF (liftTerm 2 E) (var 1) (var 0))))) = true := by
    simpa only [envEmptyF] using h
  rw [choraEvalWith_proof_irrel M trPred (envEmptyF E) h h' x env cEnv]
  delta envEmptyF
  simp only [forallF, notF, ChoraEvalWith,
    envLookupF_eval M trPred (liftTerm 2 E) (var 1) (var 0)
      (wellScoped_liftTerm 2 hE)
      (wellScoped_var (d := d + 2) (k := 1) (by omega))
      (wellScoped_var (d := d + 2) (by omega)),
    choraEvalTerm_var_zero, choraEvalTerm_var_succ_auto,
    choraEvalTerm_liftTerm_succ, choraEvalTerm_liftTerm_zero_auto,
    choraEvalTerm_proof_irrel M d E _ hE]
  classical
  simp only [not_not]
  constructor
  · intro H k z hkz
    apply H
    refine ⟨baseObj M (M.natEmbed k), baseObj M z, ?_⟩
    have hlenv : WellScopedChora (d + 2) 0
        (envLookupF (liftTerm 2 E) (var 1) (var 0)) = true :=
      envLookupF_wellScoped (wellScoped_liftTerm 2 hE)
        (wellScoped_var (d := d + 2) (k := 1) (by omega))
        (wellScoped_var (d := d + 2) (by omega))
    let env2 : Fin (d + 2) → HigherObj M.Carrier :=
      choraPushEnv (baseObj M z) (choraPushEnv (baseObj M (M.natEmbed k)) env)
    have hiE : ChoraEvalTerm M (var 1) (wellScoped_var (d := d + 2) (k := 1) (by omega)) x env2 =
        baseObj M (M.natEmbed k) := by
      simp [env2, choraEvalTerm_var_succ_auto, choraEvalTerm_var_zero]
    have hyE : ChoraEvalTerm M (var 0) (wellScoped_var (d := d + 2) (by omega)) x env2 =
        baseObj M z := by
      simp [env2, choraEvalTerm_var_zero]
    have hcan : ChoraEvalWith M trPred
        (envLookupF (liftTerm 2 E) (var 1) (var 0)) hlenv x env2 cEnv :=
      (envLookupF_eval M trPred (liftTerm 2 E) (var 1) (var 0)
        (wellScoped_liftTerm 2 hE)
        (wellScoped_var (d := d + 2) (k := 1) (by omega))
        (wellScoped_var (d := d + 2) (by omega)) hlenv x env2 cEnv).2
        ⟨k, z, hiE, hyE, by
          simpa [env2, choraEvalTerm_liftTerm_succ, choraEvalTerm_liftTerm_zero_auto,
            choraEvalTerm_proof_irrel M d E _ hE] using hkz⟩
    exact (choraEvalWith_proof_irrel M trPred
      (envLookupF (liftTerm 2 E) (var 1) (var 0)) _ hlenv x env2 cEnv).2 hcan
  · intro H
    rintro ⟨iObj, yObj, hlookup⟩
    have hlenv : WellScopedChora (d + 2) 0
        (envLookupF (liftTerm 2 E) (var 1) (var 0)) = true :=
      envLookupF_wellScoped (wellScoped_liftTerm 2 hE)
        (wellScoped_var (d := d + 2) (k := 1) (by omega))
        (wellScoped_var (d := d + 2) (by omega))
    let env2 : Fin (d + 2) → HigherObj M.Carrier :=
      choraPushEnv yObj (choraPushEnv iObj env)
    have hcan : ChoraEvalWith M trPred
        (envLookupF (liftTerm 2 E) (var 1) (var 0)) hlenv x env2 cEnv :=
      (choraEvalWith_proof_irrel M trPred
        (envLookupF (liftTerm 2 E) (var 1) (var 0)) _ hlenv x env2 cEnv).1 hlookup
    rcases (envLookupF_eval M trPred (liftTerm 2 E) (var 1) (var 0)
      (wellScoped_liftTerm 2 hE)
      (wellScoped_var (d := d + 2) (k := 1) (by omega))
      (wellScoped_var (d := d + 2) (by omega)) hlenv x env2 cEnv).1 hcan with
      ⟨k, yv, hik, hyv, hsem⟩
    have hsem' : EnvLookupSem M (ChoraEvalTerm M E hE x env) k yv := by
      simpa [env2, choraEvalTerm_liftTerm_succ, choraEvalTerm_liftTerm_zero_auto,
        choraEvalTerm_proof_irrel M d E _ hE] using hsem
    exact H k yv hsem'

theorem envPushF_wellScoped {d : ℕ} {E y E' : ChoraTerm}
    (hE : WellScopedChoraTerm d E = true) (hy : WellScopedChoraTerm d y = true)
    (hE' : WellScopedChoraTerm d E' = true) :
    WellScopedChora d 0 (envPushF E y E') = true := by
  unfold envPushF envPushAtZeroF envPushShiftF
  apply andF_wellScoped
  · exact baseF_wellScoped hy
  apply andF_wellScoped
  · apply forallF_wellScoped
    apply impF_wellScoped
    · exact baseF_wellScoped (wellScoped_var (d := d + 1) (by omega))
    · apply iffF_wellScoped
      · apply existsF_wellScoped
        apply andF_wellScoped
        · exact zeroF_wellScoped (wellScoped_var (d := d + 2) (by omega))
        · exact envLookupF_wellScoped (wellScoped_liftTerm 2 hE')
            (wellScoped_var (d := d + 2) (by omega))
            (wellScoped_var (d := d + 2) (k := 1) (by omega))
      · exact eqF_wellScoped (wellScoped_var (d := d + 1) (by omega))
          (wellScoped_liftTerm 1 hy)
  apply forallF_wellScoped
  apply forallF_wellScoped
  apply forallF_wellScoped
  apply impF_wellScoped
  · apply andF_wellScoped
    · exact stdNatF_wellScoped (wellScoped_var (d := d + 3) (k := 2) (by omega))
    apply andF_wellScoped
    · exact succF_wellScoped (wellScoped_var (d := d + 3) (k := 2) (by omega))
        (wellScoped_var (d := d + 3) (k := 1) (by omega))
    · exact baseF_wellScoped (wellScoped_var (d := d + 3) (by omega))
  apply iffF_wellScoped
  · exact envLookupF_wellScoped (wellScoped_liftTerm 3 hE')
      (wellScoped_var (d := d + 3) (k := 1) (by omega))
      (wellScoped_var (d := d + 3) (by omega))
  · exact envLookupF_wellScoped (wellScoped_liftTerm 3 hE)
      (wellScoped_var (d := d + 3) (k := 2) (by omega))
      (wellScoped_var (d := d + 3) (by omega))

theorem envPushF_noTr (E y E' : ChoraTerm) : noTr (envPushF E y E') = true := by
  simp [envPushF, envPushAtZeroF, envPushShiftF, andF, forallF, impF, iffF, existsF, noTr, baseF_noTr,
    stdNatF_noTr, succF_noTr, zeroF_noTr, envLookupF_noTr]

theorem envPushF_len_le (E y E' : ChoraTerm) :
    (envPushF E y E').len ≤ 100000000 * ((encodeChoraTerm E).length +
      (encodeChoraTerm y).length + (encodeChoraTerm E').length) + 10000000000 := by
  have hby := baseF_len_le y
  have hbase0 := baseF_len_le (var 0)
  have hzero := zeroF_len_le (var 0)
  have hstd := stdNatF_len_le (var 2)
  have hsucc := succF_len_le (var 2) (var 1)
  have hlook1 := envLookupF_len_le (liftTerm 2 E') (var 0) (var 1)
  have hlook2 := envLookupF_len_le (liftTerm 3 E') (var 1) (var 0)
  have hlook3 := envLookupF_len_le (liftTerm 3 E) (var 2) (var 0)
  have hE1 := liftTerm_len_le 1 E
  have hE'1 := liftTerm_len_le 1 E'
  have hy1 := liftTerm_len_le 1 y
  have hE'2 := liftTerm_len_le 2 E'
  have hE'3 := liftTerm_len_le 3 E'
  have hE3 := liftTerm_len_le 3 E
  have hv0 := var_len 0
  have hv1 := var_len 1
  have hv2 := var_len 2
  have hmem0 := memF_len (var 0) (liftTerm 1 y)
  have heq0 := eqF_len (var 0) (liftTerm 1 y)
  simp only [envPushF, envPushAtZeroF, envPushShiftF, andF_len, forallF_len,
    impF_len, iffF_len, existsF_len]
  omega



private theorem envPushAtZeroF_eval (M : UniverseModel.{u})
    (trPred : HigherObj M.Carrier → HigherObj M.Carrier → Prop) {d : ℕ} (E' y : ChoraTerm)
    (hE' : WellScopedChoraTerm d E' = true) (hy : WellScopedChoraTerm d y = true)
    (h : WellScopedChora d 0 (envPushAtZeroF E' y) = true)
    (x : HigherObj M.Carrier) (env : Fin d → HigherObj M.Carrier)
    (cEnv : Fin 0 → MetaClass M.Carrier) :
    ChoraEvalWith M trPred (envPushAtZeroF E' y) h x env cEnv ↔
      ∀ z : M.Carrier, EnvLookupSem M (ChoraEvalTerm M E' hE' x env) 0 z ↔
        baseObj M z = ChoraEvalTerm M y hy x env := by
  have hws : WellScopedChora d 0
      (forallF (impF (baseF (var 0))
        (iffF (existsF (andF (zeroF (var 0))
          (envLookupF (liftTerm 2 E') (var 0) (var 1))))
          (.e (var 0) (liftTerm 1 y))))) = true := by
    simpa only [envPushAtZeroF] using h
  rw [choraEvalWith_proof_irrel M trPred (envPushAtZeroF E' y) h hws x env cEnv]
  delta envPushAtZeroF
  have himp : WellScopedChora (d + 1) 0
      (impF (baseF (var 0))
        (iffF (existsF (andF (zeroF (var 0))
          (envLookupF (liftTerm 2 E') (var 0) (var 1))))
          (.e (var 0) (liftTerm 1 y)))) = true := hws
  have hiff : WellScopedChora (d + 1) 0
      (iffF (existsF (andF (zeroF (var 0))
        (envLookupF (liftTerm 2 E') (var 0) (var 1))))
        (.e (var 0) (liftTerm 1 y))) = true := by
    apply iffF_wellScoped
    · apply existsF_wellScoped
      apply andF_wellScoped
      · exact zeroF_wellScoped (wellScoped_var (d := d + 2) (by omega))
      · exact envLookupF_wellScoped (wellScoped_liftTerm 2 hE')
          (wellScoped_var (d := d + 2) (by omega))
          (wellScoped_var (d := d + 2) (k := 1) (by omega))
    · exact eqF_wellScoped (wellScoped_var (d := d + 1) (by omega))
        (wellScoped_liftTerm 1 hy)
  rw [forallF_eval M trPred]
  change (∀ y_1 : HigherObj M.Carrier, ChoraEvalWith M trPred
    (impF (baseF (var 0))
      (iffF (existsF (andF (zeroF (var 0))
        (envLookupF (liftTerm 2 E') (var 0) (var 1))))
        (.e (var 0) (liftTerm 1 y)))) himp x (choraPushEnv y_1 env) cEnv) ↔ _
  simp only [impF_eval M trPred,
    baseF_eval M trPred (var 0) _ (wellScoped_var (d := d + 1) (by omega))]
  change (∀ y_1 : HigherObj M.Carrier, y_1.fst = 0 → ChoraEvalWith M trPred
    (iffF (existsF (andF (zeroF (var 0))
      (envLookupF (liftTerm 2 E') (var 0) (var 1))))
      (.e (var 0) (liftTerm 1 y))) hiff x (choraPushEnv y_1 env) cEnv) ↔ _
  simp only [iffF_eval M trPred, existsF_eval M trPred, andF, ChoraEvalWith,
    baseF_eval M trPred (var 0) _ (wellScoped_var (d := d + 1) (by omega)),
    zeroF_eval M trPred (var 0) _ (wellScoped_var (d := d + 2) (by omega)),
    envLookupF_eval M trPred (liftTerm 2 E') (var 0) (var 1)
      (wellScoped_liftTerm 2 hE') (wellScoped_var (d := d + 2) (by omega))
      (wellScoped_var (d := d + 2) (k := 1) (by omega)),
    choraEvalTerm_var_zero, choraEvalTerm_var_succ_auto,
    choraEvalTerm_liftTerm_succ, choraEvalTerm_liftTerm_zero_auto,
    choraEvalTerm_proof_irrel M d E' _ hE', choraEvalTerm_proof_irrel M d y _ hy]
  constructor
  · intro H z
    have hz := H (baseObj M z) rfl
    constructor
    · intro hsl
      apply hz.1
      refine ⟨baseObj M (M.natEmbed 0), rfl, 0, z, rfl, rfl, hsl⟩
    · intro heq
      rcases hz.2 heq with ⟨y2, hy20, kv, yv, hy2k, hy1y, hs⟩
      have hkv : kv = 0 := (M.natEmbed_inj (baseObj_injective M
        (hy20.symm.trans hy2k))).symm
      have hzy : z = yv := baseObj_injective M hy1y
      simpa [hkv, hzy] using hs
  · intro H y1 hy1
    constructor
    · rintro ⟨y2, hy20, kv, yv, hy2k, hy1y, hs⟩
      have hkv : kv = 0 := (M.natEmbed_inj (baseObj_injective M
        (hy20.symm.trans hy2k))).symm
      have hs0 : EnvLookupSem M (ChoraEvalTerm M E' hE' x env) 0 yv := by
        simpa [hkv] using hs
      exact hy1y.trans ((H yv).1 hs0)
    · intro heq
      rcases exists_baseObj_of_zero hy1 with ⟨yv, hyv⟩
      subst hyv
      have hs : EnvLookupSem M (ChoraEvalTerm M E' hE' x env) 0 yv :=
        (H yv).2 heq
      exact ⟨baseObj M (M.natEmbed 0), rfl, 0, yv, rfl, rfl, hs⟩

private theorem envPushShiftF_eval (M : UniverseModel.{u})
    (trPred : HigherObj M.Carrier → HigherObj M.Carrier → Prop) {d : ℕ} (E E' : ChoraTerm)
    (hE : WellScopedChoraTerm d E = true) (hE' : WellScopedChoraTerm d E' = true)
    (h : WellScopedChora d 0 (envPushShiftF E E') = true)
    (x : HigherObj M.Carrier) (env : Fin d → HigherObj M.Carrier)
    (cEnv : Fin 0 → MetaClass M.Carrier) :
    ChoraEvalWith M trPred (envPushShiftF E E') h x env cEnv ↔
      ∀ (k : ℕ) (z : M.Carrier),
        EnvLookupSem M (ChoraEvalTerm M E' hE' x env) (k + 1) z ↔
          EnvLookupSem M (ChoraEvalTerm M E hE x env) k z := by
  let body : ChoraFormula := impF
    (andF (stdNatF (var 2)) (andF (succF (var 2) (var 1)) (baseF (var 0))))
    (iffF (envLookupF (liftTerm 3 E') (var 1) (var 0))
      (envLookupF (liftTerm 3 E) (var 2) (var 0)))
  have hb : WellScopedChora (d + 3) 0 body = true := by
    dsimp only [body]
    apply impF_wellScoped
    · apply andF_wellScoped
      · exact stdNatF_wellScoped (wellScoped_var (d := d + 3) (k := 2) (by omega))
      apply andF_wellScoped
      · exact succF_wellScoped (wellScoped_var (d := d + 3) (k := 2) (by omega))
          (wellScoped_var (d := d + 3) (k := 1) (by omega))
      · exact baseF_wellScoped (wellScoped_var (d := d + 3) (by omega))
    · apply iffF_wellScoped
      · exact envLookupF_wellScoped (wellScoped_liftTerm 3 hE')
          (wellScoped_var (d := d + 3) (k := 1) (by omega))
          (wellScoped_var (d := d + 3) (by omega))
      · exact envLookupF_wellScoped (wellScoped_liftTerm 3 hE)
          (wellScoped_var (d := d + 3) (k := 2) (by omega))
          (wellScoped_var (d := d + 3) (by omega))
  have hAnt : WellScopedChora (d + 3) 0
      (andF (stdNatF (var 2)) (andF (succF (var 2) (var 1)) (baseF (var 0)))) = true := by
    apply andF_wellScoped
    · exact stdNatF_wellScoped (wellScoped_var (d := d + 3) (k := 2) (by omega))
    apply andF_wellScoped
    · exact succF_wellScoped (wellScoped_var (d := d + 3) (k := 2) (by omega))
        (wellScoped_var (d := d + 3) (k := 1) (by omega))
    · exact baseF_wellScoped (wellScoped_var (d := d + 3) (by omega))
  have hCons : WellScopedChora (d + 3) 0
      (iffF (envLookupF (liftTerm 3 E') (var 1) (var 0))
        (envLookupF (liftTerm 3 E) (var 2) (var 0))) = true := by
    apply iffF_wellScoped
    · exact envLookupF_wellScoped (wellScoped_liftTerm 3 hE')
        (wellScoped_var (d := d + 3) (k := 1) (by omega))
        (wellScoped_var (d := d + 3) (by omega))
    · exact envLookupF_wellScoped (wellScoped_liftTerm 3 hE)
        (wellScoped_var (d := d + 3) (k := 2) (by omega))
        (wellScoped_var (d := d + 3) (by omega))
  let hFor2 : WellScopedChora (d + 2) 0 (forallF body) = true := forallF_wellScoped hb
  let hFor1 : WellScopedChora (d + 1) 0 (forallF (forallF body)) = true := forallF_wellScoped hFor2
  let hShift : WellScopedChora d 0 (forallF (forallF (forallF body))) = true := forallF_wellScoped hFor1
  rw [choraEvalWith_proof_irrel M trPred (envPushShiftF E E') h hShift x env cEnv]
  change ChoraEvalWith M trPred (forallF (forallF (forallF body))) hShift x env cEnv ↔ _
  rw [forallF_eval M trPred]
  change (∀ i :
    HigherObj M.Carrier, ChoraEvalWith M trPred (forallF (forallF body)) hFor1 x
      (choraPushEnv i env) cEnv) ↔ _
  simp only [forallF_eval M trPred]
  change (∀ (i i' : HigherObj M.Carrier),
    ChoraEvalWith M trPred (forallF body) hFor2 x
      (choraPushEnv i' (choraPushEnv i env)) cEnv) ↔ _
  simp only [forallF_eval M trPred]
  change (∀ (i i' zObj : HigherObj M.Carrier),
    ChoraEvalWith M trPred body hb x
      (choraPushEnv zObj (choraPushEnv i' (choraPushEnv i env))) cEnv) ↔ _
  simp only [body, impF_eval M trPred]
  change (∀ (i i' zObj : HigherObj M.Carrier),
    ChoraEvalWith M trPred
      (andF (stdNatF (var 2)) (andF (succF (var 2) (var 1)) (baseF (var 0)))) hAnt x
        (choraPushEnv zObj (choraPushEnv i' (choraPushEnv i env))) cEnv →
      ChoraEvalWith M trPred
        (iffF (envLookupF (liftTerm 3 E') (var 1) (var 0))
          (envLookupF (liftTerm 3 E) (var 2) (var 0))) hCons x
        (choraPushEnv zObj (choraPushEnv i' (choraPushEnv i env))) cEnv) ↔ _
  simp only [andF_eval M trPred, iffF_eval M trPred]
  simp only [stdNatF_eval M trPred (var 2) _ (wellScoped_var (d := d + 3) (k := 2) (by omega)),
    succF_eval M trPred (var 2) (var 1) _
      (wellScoped_var (d := d + 3) (k := 2) (by omega))
      (wellScoped_var (d := d + 3) (k := 1) (by omega)),
    baseF_eval M trPred (var 0) _ (wellScoped_var (d := d + 3) (by omega)),
    envLookupF_eval M trPred (liftTerm 3 E') (var 1) (var 0)
      (wellScoped_liftTerm 3 hE') (wellScoped_var (d := d + 3) (k := 1) (by omega))
      (wellScoped_var (d := d + 3) (by omega)),
    envLookupF_eval M trPred (liftTerm 3 E) (var 2) (var 0)
      (wellScoped_liftTerm 3 hE) (wellScoped_var (d := d + 3) (k := 2) (by omega))
      (wellScoped_var (d := d + 3) (by omega)),
    choraEvalTerm_var_zero, choraEvalTerm_var_succ_auto,
    choraEvalTerm_liftTerm_succ, choraEvalTerm_liftTerm_zero_auto,
    choraEvalTerm_proof_irrel M d E _ hE,
    choraEvalTerm_proof_irrel M d E' _ hE']
  constructor
  · intro H k z
    have hif := H (baseObj M (M.natEmbed k)) (baseObj M (M.natEmbed (k + 1)))
      (baseObj M z) ⟨⟨k, rfl⟩, ⟨rfl, rfl, fun w => succObj_iff_base M k w⟩, rfl⟩
    constructor
    · intro hl
      rcases hif.1 ⟨k + 1, z, rfl, rfl, hl⟩ with ⟨kv, yv, h1, h2, hlook⟩
      have hkv : k = kv := M.natEmbed_inj (baseObj_injective M h1)
      have hyv : z = yv := baseObj_injective M h2
      simpa [hkv, hyv] using hlook
    · intro hl
      rcases hif.2 ⟨k, z, rfl, rfl, hl⟩ with ⟨kv, yv, h1, h2, hlook⟩
      have hkv : kv = k + 1 := (M.natEmbed_inj (baseObj_injective M h1)).symm
      have hyv : yv = z := (baseObj_injective M h2).symm
      simpa [hkv, hyv] using hlook
  · intro H i i' zObj hant
    rcases hant with ⟨hstd, hsucc, hz⟩
    rcases hstd with ⟨k, rfl⟩
    have hi' : i' = baseObj M (M.natEmbed (k + 1)) :=
      succObj_eq_of_base_left M (u := baseObj M (M.natEmbed k)) rfl hsucc
    rcases exists_baseObj_of_zero hz with ⟨yv, hyvObj⟩
    rw [hi', hyvObj]
    constructor
    · rintro ⟨kv, yy, h1, h2, hlook⟩
      have hkv : kv = k + 1 := (M.natEmbed_inj (baseObj_injective M h1)).symm
      have hy : yy = yv := (baseObj_injective M h2).symm
      have hlook' : EnvLookupSem M (ChoraEvalTerm M E' hE' x env) (k + 1) yv := by
        simpa [hkv, hy] using hlook
      exact ⟨k, yv, rfl, rfl, (H k yv).1 hlook'⟩
    · rintro ⟨kv, yy, h1, h2, hlook⟩
      have hkv : kv = k := (M.natEmbed_inj (baseObj_injective M h1)).symm
      have hy : yy = yv := (baseObj_injective M h2).symm
      have hlook' : EnvLookupSem M (ChoraEvalTerm M E hE x env) k yv := by
        simpa [hkv, hy] using hlook
      exact ⟨k + 1, yv, rfl, rfl, (H k yv).2 hlook'⟩

theorem envPushF_eval (M : UniverseModel.{u})
    (trPred : HigherObj M.Carrier → HigherObj M.Carrier → Prop) {d : ℕ} (E y E' : ChoraTerm)
    (hE : WellScopedChoraTerm d E = true) (hy : WellScopedChoraTerm d y = true)
    (hE' : WellScopedChoraTerm d E' = true)
    (h : WellScopedChora d 0 (envPushF E y E') = true)
    (x : HigherObj M.Carrier) (env : Fin d → HigherObj M.Carrier)
    (cEnv : Fin 0 → MetaClass M.Carrier) :
    ChoraEvalWith M trPred (envPushF E y E') h x env cEnv ↔
      ∃ yv : M.Carrier, ChoraEvalTerm M y hy x env = baseObj M yv ∧
        EnvPushSem M (ChoraEvalTerm M E hE x env) yv (ChoraEvalTerm M E' hE' x env) := by
  have h' : WellScopedChora d 0 (andF (baseF y)
      (andF (envPushAtZeroF E' y) (envPushShiftF E E'))) = true := by
    simpa only [envPushF] using h
  rw [choraEvalWith_proof_irrel M trPred (envPushF E y E') h h' x env cEnv]
  delta envPushF
  simp only [andF_eval M trPred,
    baseF_eval M trPred y _ hy,
    envPushAtZeroF_eval M trPred E' y hE' hy _ x env cEnv,
    envPushShiftF_eval M trPred E E' hE hE' _ x env cEnv]
  constructor
  · rintro ⟨hy0, hzero, hshift⟩
    rcases exists_baseObj_of_zero hy0 with ⟨yv, hyv⟩
    refine ⟨yv, hyv, ?_, hshift⟩
    intro z
    have hz := hzero z
    rw [hyv] at hz
    constructor
    · intro h
      exact baseObj_injective M (hz.1 h)
    · intro h
      exact hz.2 (by rw [h])
  · rintro ⟨yv, hyv, hzero, hshift⟩
    refine ⟨?_, ?_, hshift⟩
    · rw [hyv]
      rfl
    · intro z
      have := hzero z
      rw [hyv]
      constructor
      · intro h
        rw [this.1 h]
      · intro h
        exact this.2 (baseObj_injective M h)

theorem envMatchesExact_envObj (M : UniverseModel.{u}) {d : ℕ} (env : Fin d → M.Carrier) :
    EnvMatchesExact M (envObj M env) env := by
  intro k z
  unfold EnvLookupSem
  constructor
  · rintro ⟨p, hp, hsem⟩
    rcases (mem_envObj_iff M env p).1 hp with ⟨i, rfl⟩
    have huniq := isKPairSem_unique M hsem (isKPairSem_kPairObj M (M.natEmbed i.val) (env i))
    have hki : k = i.val := M.natEmbed_inj huniq.1
    let hlt : k < d := hki ▸ i.isLt
    refine ⟨hlt, ?_⟩
    have hfin : i = ⟨k, hlt⟩ := Fin.ext hki.symm
    simpa [hfin] using huniq.2
  · rintro ⟨hlt, rfl⟩
    exact ⟨kPairObj M (M.natEmbed k) (env ⟨k, hlt⟩),
      (mem_envObj_iff M env _).2 ⟨⟨k, hlt⟩, rfl⟩,
      isKPairSem_kPairObj M (M.natEmbed k) (env ⟨k, hlt⟩)⟩

theorem envMatchesExact_empty_iff (M : UniverseModel.{u}) (E : HigherObj M.Carrier) :
    EnvMatchesExact M E Fin.elim0 ↔ EnvEmptySem M E := by
  unfold EnvMatchesExact EnvEmptySem
  constructor
  · intro H k z hlook
    rcases (H k z).1 hlook with ⟨hlt, _⟩
    omega
  · intro H k z
    constructor
    · intro hlook
      exact False.elim (H k z hlook)
    · rintro ⟨hlt, _⟩
      omega

private theorem finCases_succ_exists_iff {d k : ℕ} {α : Type u} (f : Fin d → α) (y z : α) :
    (∃ h : k + 1 < d + 1, z = Fin.cases y f ⟨k + 1, h⟩) ↔
      ∃ h : k < d, z = f ⟨k, h⟩ := by
  constructor
  · rintro ⟨hlt, hz⟩
    have hk : k < d := by omega
    refine ⟨hk, ?_⟩
    have hfin : (⟨k + 1, hlt⟩ : Fin (d + 1)) = Fin.succ (⟨k, hk⟩ : Fin d) := Fin.ext rfl
    rw [hfin] at hz
    simpa using hz
  · rintro ⟨hk, hz⟩
    refine ⟨by omega, ?_⟩
    have hfin : (⟨k + 1, by omega⟩ : Fin (d + 1)) = Fin.succ (⟨k, hk⟩ : Fin d) := Fin.ext rfl
    rw [hfin]
    simpa using hz

theorem envMatchesExact_push_of_sem (M : UniverseModel.{u}) {d : ℕ}
    {E E' : HigherObj M.Carrier} {env : Fin d → M.Carrier} {y : M.Carrier}
    (H : EnvMatchesExact M E env) (P : EnvPushSem M E y E') :
    EnvMatchesExact M E' (Fin.cases y env) := by
  intro k z
  by_cases hk0 : k = 0
  · subst k
    rw [P.1 z]
    constructor
    · intro hz
      exact ⟨Nat.zero_lt_succ d, by simpa using hz⟩
    · rintro ⟨hlt, hz⟩
      simpa using hz
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk0
    rw [P.2 m z, H m z]
    exact (finCases_succ_exists_iff env y z).symm

theorem envPushSem_envObj_of_matches (M : UniverseModel.{u}) {d : ℕ}
    {E : HigherObj M.Carrier} {env : Fin d → M.Carrier}
    (H : EnvMatchesExact M E env) (y : M.Carrier) :
    EnvPushSem M E y (envObj M (Fin.cases y env)) := by
  have Hobj := envMatchesExact_envObj M (Fin.cases y env)
  constructor
  · intro z
    rw [Hobj 0 z]
    constructor
    · rintro ⟨hlt, hz⟩
      simpa using hz
    · intro hz
      exact ⟨Nat.zero_lt_succ d, by simpa using hz⟩
  · intro k z
    by_cases hk0 : k = 0
    · subst k
      rw [Hobj 1 z, H 0 z]
      exact finCases_succ_exists_iff env y z
    · obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk0
      rw [Hobj (m + 2) z, H (m + 1) z]
      exact finCases_succ_exists_iff env y z
