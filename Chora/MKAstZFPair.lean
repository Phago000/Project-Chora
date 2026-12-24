/-
Copyright (c) 2026 Project Chora. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Project Chora
-/
module

public import Chora.MKWellFormDef
public import Chora.MKJointEnv

/-!
# Pure Block-0 Kuratowski pairing in the language

`zfPairF p a b` characterizes the actual `ZFSet.pair` of two Block-0 sets.
It is the base-level counterpart of `KuratowskiEnv.isKPairF` and is used by
the graph encoding of the mirrored MK syntax tree.
-/

set_option linter.style.longLine false
set_option linter.unusedSimpArgs false
set_option linter.style.multiGoal false
set_option linter.longDeclaration false
@[expose] public section

universe u

@[reducible] noncomputable def zfModel : UniverseModel.{1} where
  Carrier := ZFSet.{0}
  mem := fun x y => x ∈ y
  univFn := fun _ => ∅
  thetaFn := fun _ => ∅
  natEmbed := vnNat.{0}
  natEmbed_inj := vnNat_injective.{0}
  natEmbed_zero_empty := vnNat_zero_empty.{0}
  natEmbed_zero_uniq := vnNat_zero_uniq.{0}
  natEmbed_succ_iff := vnNat_succ_iff.{0}
  natEmbed_succ_uniq := vnNat_succ_uniq.{0}

/-- The ZFSet pairing function, named for the object-language interface. -/
noncomputable def sdPair (a b : ZFSet.{u}) : ZFSet.{u} :=
  ZFSet.pair a b

/-- Membership in a Block-0 object, read as membership of a carrier set. -/
theorem higherMem_baseObj_iff {M : UniverseModel.{u}} {x : M.Carrier}
    (z : HigherObj M.Carrier) :
    higherMem M z (baseObj M x) ↔
      ∃ y : M.Carrier, z = baseObj M y ∧ M.mem y x := by
  rcases z with ⟨m, z⟩
  cases m with
  | zero =>
      simp only [baseObj, higherMem]
      constructor
      · intro hz
        exact ⟨z, rfl, hz⟩
      · rintro ⟨y, hy, hmem⟩
        cases hy
        exact hmem
  | succ m =>
      constructor
      · intro hz
        simp [baseObj, higherMem] at hz
      · rintro ⟨y, hy, _⟩
        simp [baseObj, higherMem] at hy

/-- The singleton-membership part of a base pair characterization. -/
def zfSingletonMemF (a : ChoraTerm) : ChoraFormula :=
  forallF (impF (baseF (var 0))
    (iffF (.m (var 0) (var 1)) (.e (var 0) (liftTerm 1 a))))

/-- The doubleton-membership part of a base pair characterization. -/
def zfDoubletonMemF (a b : ChoraTerm) : ChoraFormula :=
  forallF (impF (baseF (var 0))
    (iffF (.m (var 0) (var 1))
      (orF (.e (var 0) (liftTerm 1 a)) (.e (var 0) (liftTerm 1 b)))))

/-- Object-language characterization of a Block-0 Kuratowski pair. -/
def zfPairF (p a b : ChoraTerm) : ChoraFormula :=
  andF (baseF p) <|
    andF (baseF a) <|
      andF (baseF b) <|
        forallF (impF (baseF (var 0))
          (iffF (.m (var 0) (liftTerm 1 p))
            (orF
              (forallF (impF (baseF (var 0))
                (iffF (.m (var 0) (var 1))
                  (.e (var 0) (liftTerm 2 a)))))
              (forallF (impF (baseF (var 0))
                (iffF (.m (var 0) (var 1))
                  (orF (.e (var 0) (liftTerm 2 a))
                    (.e (var 0) (liftTerm 2 b)))))))))

private theorem zfSingletonMemF_wellScoped {d : ℕ} {a : ChoraTerm} (hd : 1 ≤ d)
    (ha : WellScopedChoraTerm d a = true) :
    WellScopedChora d 0 (zfSingletonMemF a) = true := by
  unfold zfSingletonMemF
  apply forallF_wellScoped
  apply impF_wellScoped
  · exact baseF_wellScoped (wellScoped_var (d := d + 1) (by omega))
  · exact iffF_wellScoped
      (memF_wellScoped (wellScoped_var (d := d + 1) (by omega))
        (wellScoped_var (d := d + 1) (k := 1) (by omega)))
      (eqF_wellScoped (wellScoped_var (d := d + 1) (by omega))
        (wellScoped_liftTerm 1 ha))

private theorem zfDoubletonMemF_wellScoped {d : ℕ} {a b : ChoraTerm} (hd : 1 ≤ d)
    (ha : WellScopedChoraTerm d a = true)
    (hb : WellScopedChoraTerm d b = true) :
    WellScopedChora d 0 (zfDoubletonMemF a b) = true := by
  unfold zfDoubletonMemF
  apply forallF_wellScoped
  apply impF_wellScoped
  · exact baseF_wellScoped (wellScoped_var (d := d + 1) (by omega))
  · apply iffF_wellScoped
    · exact memF_wellScoped (wellScoped_var (d := d + 1) (by omega))
        (wellScoped_var (d := d + 1) (k := 1) (by omega))
    · apply orF_wellScoped
      · exact eqF_wellScoped (wellScoped_var (d := d + 1) (by omega))
          (wellScoped_liftTerm 1 ha)
      · exact eqF_wellScoped (wellScoped_var (d := d + 1) (by omega))
          (wellScoped_liftTerm 1 hb)

private theorem zfSingletonMemF_len_le (a : ChoraTerm) :
    (zfSingletonMemF a).len ≤ 50000 * (encodeChoraTerm a).length + 500000 := by
  have hb := baseF_len_le (var 0)
  have hm := memF_len (var 0) (var 1)
  have he := eqF_len (var 0) (liftTerm 1 a)
  have hl := liftTerm_len_le 1 a
  have h0 := var_len 0
  have h1 := var_len 1
  simp only [zfSingletonMemF, forallF_len, impF_len, iffF_len]
  omega

private theorem zfDoubletonMemF_len_le (a b : ChoraTerm) :
    (zfDoubletonMemF a b).len ≤
      100000 * ((encodeChoraTerm a).length + (encodeChoraTerm b).length) +
        1000000 := by
  have hb0 := baseF_len_le (var 0)
  have hm := memF_len (var 0) (var 1)
  have hea := eqF_len (var 0) (liftTerm 1 a)
  have heb := eqF_len (var 0) (liftTerm 1 b)
  have hla := liftTerm_len_le 1 a
  have hlb := liftTerm_len_le 1 b
  have h0 := var_len 0
  have h1 := var_len 1
  simp only [zfDoubletonMemF, forallF_len, impF_len, iffF_len, orF_len]
  omega

theorem zfPairF_wellScoped {d : ℕ} {p a b : ChoraTerm}
    (hp : WellScopedChoraTerm d p = true)
    (ha : WellScopedChoraTerm d a = true)
    (hb : WellScopedChoraTerm d b = true) :
    WellScopedChora d 0 (zfPairF p a b) = true := by
  unfold zfPairF
  apply andF_wellScoped
  · exact baseF_wellScoped hp
  apply andF_wellScoped
  · exact baseF_wellScoped ha
  apply andF_wellScoped
  · exact baseF_wellScoped hb
  apply forallF_wellScoped
  apply impF_wellScoped
  · exact baseF_wellScoped (wellScoped_var (d := d + 1) (by omega))
  apply iffF_wellScoped
  · exact memF_wellScoped (wellScoped_var (d := d + 1) (by omega))
      (wellScoped_liftTerm 1 hp)
  · apply orF_wellScoped
    · apply forallF_wellScoped
      apply impF_wellScoped
      · exact baseF_wellScoped (wellScoped_var (d := d + 2) (by omega))
      · exact iffF_wellScoped
          (memF_wellScoped (wellScoped_var (d := d + 2) (by omega))
            (wellScoped_var (d := d + 2) (k := 1) (by omega)))
          (eqF_wellScoped (wellScoped_var (d := d + 2) (by omega))
            (wellScoped_liftTerm 2 ha))
    · apply forallF_wellScoped
      apply impF_wellScoped
      · exact baseF_wellScoped (wellScoped_var (d := d + 2) (by omega))
      · exact iffF_wellScoped
          (memF_wellScoped (wellScoped_var (d := d + 2) (by omega))
            (wellScoped_var (d := d + 2) (k := 1) (by omega)))
          (orF_wellScoped
            (eqF_wellScoped (wellScoped_var (d := d + 2) (by omega))
              (wellScoped_liftTerm 2 ha))
            (eqF_wellScoped (wellScoped_var (d := d + 2) (by omega))
              (wellScoped_liftTerm 2 hb)))

theorem zfPairF_noTr (p a b : ChoraTerm) : noTr (zfPairF p a b) = true := by
  simp [zfPairF, zfSingletonMemF, zfDoubletonMemF, noTr, andF, forallF,
    impF, iffF, orF, baseF_noTr]

theorem zfPairF_len_le (p a b : ChoraTerm) :
    (zfPairF p a b).len ≤
      1000000 * ((encodeChoraTerm p).length + (encodeChoraTerm a).length +
        (encodeChoraTerm b).length) + 100000000 := by
  have hbp := baseF_len_le p
  have hba := baseF_len_le a
  have hbb := baseF_len_le b
  have hb1 := baseF_len_le (var 0)
  have hmem := memF_len (var 0) (liftTerm 1 p)
  have hmem2 := memF_len (var 0) (var 1)
  have heq1 := eqF_len (var 0) (liftTerm 2 a)
  have heq2 := eqF_len (var 0) (liftTerm 2 b)
  have hlp := liftTerm_len_le 1 p
  have hla := liftTerm_len_le 2 a
  have hlb := liftTerm_len_le 2 b
  have h0 := var_len 0
  have h1 := var_len 1
  simp only [zfPairF, andF_len, forallF_len, impF_len, iffF_len, orF_len]
  omega

private theorem boxIff (P A : Prop) :
    ¬((P → A) → ¬(A → P)) ↔ (P ↔ A) := by
  classical
  constructor
  · intro H
    constructor
    · intro hp
      by_contra hna
      apply H
      intro hPA hAP
      exact hna (hPA hp)
    · intro ha
      by_contra hnp
      apply H
      intro hPA hAP
      exact hnp (hAP ha)
  · intro h H
    rcases h with ⟨hPA, hAP⟩
    exact (H hPA) hAP

private theorem notImpOr (A B : Prop) : (¬A → B) ↔ A ∨ B := by
  classical
  by_cases ha : A
  · constructor
    · intro _; exact Or.inl ha
    · intro _ hna; exact (hna ha).elim
  · constructor
    · intro h; exact Or.inr (h ha)
    · intro h hna
      rcases h with hA | hB
      · exact (ha hA).elim
      · exact hB

private theorem boxImpBox (P A B : Prop) :
    ¬((P → ¬A → B) → ¬((¬A → B) → P)) ↔ (P ↔ A ∨ B) := by
  classical
  rw [boxIff P (¬A → B)]
  constructor
  · intro h
    constructor
    · intro hp
      exact (notImpOr A B).1 (h.1 hp)
    · intro hAB
      exact h.2 ((notImpOr A B).2 hAB)
  · intro h
    constructor
    · intro hp
      exact (notImpOr A B).2 (h.1 hp)
    · intro hna
      exact h.2 ((notImpOr A B).1 hna)

example (P A : Prop) (h : ¬((P → A) → ¬(A → P))) : P ↔ A := by
  rw [boxIff] at h
  exact h

private theorem higherMem_baseObj_baseObj_iff
    (x y : ZFSet.{0}) :
    higherMem zfModel (baseObj zfModel x) (baseObj zfModel y) ↔ x ∈ y := by
  simp [baseObj, higherMem, zfModel]

private theorem zfSetModel_mem_iff (a b : ZFSet.{0}) :
    zfModel.mem a b ↔ a ∈ b := Iff.rfl

private theorem baseObj_singleton_iff (s a : ZFSet.{0}) :
    (∀ z : HigherObj zfModel.Carrier,
      higherMem zfModel z (baseObj zfModel s) ↔
        z = baseObj zfModel a) ↔ s = ({a} : ZFSet.{0}) := by
  constructor
  · intro H
    apply ZFSet.ext
    intro y
    have hy := H (baseObj zfModel y)
    rw [higherMem_baseObj_iff (M := zfModel) (x := s)] at hy
    constructor
    · intro hys
      have hrel := hy.1 ⟨y, rfl, hys⟩
      have hya : y = a := baseObj_injective zfModel hrel
      simp [hya]
    · intro hya
      have hrel : baseObj zfModel y = baseObj zfModel a := by
        have hya' : y = a := by simpa [ZFSet.mem_singleton] using hya
        simp [hya']
      rcases hy.2 hrel with ⟨w, hw, hwy⟩
      have hwy' : w = y := baseObj_injective zfModel hw.symm
      simpa [hwy'] using hwy
  · intro h z
    subst h
    rw [higherMem_baseObj_iff (M := zfModel) (x := ({a} : ZFSet.{0}))]
    constructor
    · rintro ⟨y, rfl, hy⟩
      have hya : y = a := by simpa [ZFSet.mem_singleton] using hy
      simp [hya]
    · intro hz
      have hzy : z = baseObj zfModel a := hz
      refine ⟨a, hzy, ?_⟩
      simp [ZFSet.mem_singleton]

private theorem baseObj_doubleton_iff (s a b : ZFSet.{0}) :
    (∀ z : HigherObj zfModel.Carrier,
      higherMem zfModel z (baseObj zfModel s) ↔
        z = baseObj zfModel a ∨ z = baseObj zfModel b) ↔
      s = ({a, b} : ZFSet.{0}) := by
  constructor
  · intro H
    apply ZFSet.ext
    intro y
    have hy := H (baseObj zfModel y)
    rw [higherMem_baseObj_iff (M := zfModel) (x := s)] at hy
    constructor
    · intro hys
      have hrel := hy.1 ⟨y, rfl, hys⟩
      rcases hrel with hya | hyb
      · have hya' : y = a := baseObj_injective zfModel hya
        simp [hya', ZFSet.mem_pair]
      · have hyb' : y = b := baseObj_injective zfModel hyb
        simp [hyb', ZFSet.mem_pair]
    · intro hya
      rcases (by simpa [ZFSet.mem_pair] using hya) with hya_eq | hyb_eq
      · have hrel : baseObj zfModel y = baseObj zfModel a := by rw [hya_eq]
        rcases hy.2 (Or.inl hrel) with ⟨w, hw, hwy⟩
        have hwy' : w = y := baseObj_injective zfModel hw.symm
        simpa [hwy'] using hwy
      · have hrel : baseObj zfModel y = baseObj zfModel b := by rw [hyb_eq]
        rcases hy.2 (Or.inr hrel) with ⟨w, hw, hwy⟩
        have hwy' : w = y := baseObj_injective zfModel hw.symm
        simpa [hwy'] using hwy
  · intro h z
    subst h
    rw [higherMem_baseObj_iff (M := zfModel) (x := ({a, b} : ZFSet.{0}))]
    constructor
    · rintro ⟨y, rfl, hy⟩
      rcases (by simpa [ZFSet.mem_pair] using hy) with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr rfl
    · intro hz
      rcases hz with hza | hzb
      · subst hza
        refine ⟨a, rfl, ?_⟩
        simp [ZFSet.mem_pair]
      · subst hzb
        refine ⟨b, rfl, ?_⟩
        simp [ZFSet.mem_pair]

private theorem higherMem_baseObj_block_zero {z : HigherObj zfModel.Carrier}
    {s : ZFSet.{0}} (h : higherMem zfModel z (baseObj zfModel s)) : z.1 = 0 := by
  rcases z with ⟨m, z⟩
  cases m with
  | zero => rfl
  | succ m => simp [baseObj, higherMem] at h

private theorem baseObj_singleton_guarded_iff (s a : ZFSet.{0}) :
    (∀ z : HigherObj zfModel.Carrier, z.1 = 0 →
      (higherMem zfModel z (baseObj zfModel s) ↔
        z = baseObj zfModel a)) ↔ s = ({a} : ZFSet.{0}) := by
  constructor
  · intro H
    apply (baseObj_singleton_iff s a).1
    intro z
    constructor
    · intro hz
      have h0 : z.1 = 0 := higherMem_baseObj_block_zero hz
      exact (H z h0).1 hz
    · intro hz
      subst hz
      have h0 : (baseObj zfModel a).1 = 0 := rfl
      exact (H (baseObj zfModel a) h0).2 rfl
  · intro H z hz
    exact (baseObj_singleton_iff s a).2 H z

private theorem baseObj_doubleton_guarded_iff (s a b : ZFSet.{0}) :
    (∀ z : HigherObj zfModel.Carrier, z.1 = 0 →
      (higherMem zfModel z (baseObj zfModel s) ↔
        z = baseObj zfModel a ∨ z = baseObj zfModel b)) ↔
      s = ({a, b} : ZFSet.{0}) := by
  constructor
  · intro H
    apply (baseObj_doubleton_iff s a b).1
    intro z
    constructor
    · intro hz
      have h0 : z.1 = 0 := higherMem_baseObj_block_zero hz
      exact (H z h0).1 hz
    · intro hz
      rcases hz with hza | hzb
      · subst hza
        have h0 : (baseObj zfModel a).1 = 0 := rfl
        exact (H (baseObj zfModel a) h0).2 (Or.inl rfl)
      · subst hzb
        have h0 : (baseObj zfModel b).1 = 0 := rfl
        exact (H (baseObj zfModel b) h0).2 (Or.inr rfl)
  · intro H z hz
    exact (baseObj_doubleton_iff s a b).2 H z

private theorem pair_mem_iff_base (a b s : ZFSet.{0}) :
    s ∈ ZFSet.pair a b ↔
      s = ({a} : ZFSet.{0}) ∨ s = ({a, b} : ZFSet.{0}) := by
  simp only [ZFSet.pair]
  rw [ZFSet.mem_pair]

/-- Exact Block-0 evaluation of the pairing formula on `zfModel`. -/
theorem zfPairF_eval_zf
    (trPred : HigherObj zfModel.Carrier → HigherObj zfModel.Carrier → Prop)
    {dep : ℕ} (p a b : ChoraTerm)
    (hp : WellScopedChoraTerm dep p = true)
    (ha : WellScopedChoraTerm dep a = true)
    (hb : WellScopedChoraTerm dep b = true)
    (h : WellScopedChora dep 0 (zfPairF p a b) = true)
    (x : HigherObj zfModel.Carrier)
    (env : Fin dep → HigherObj zfModel.Carrier)
    (cEnv : Fin 0 → MetaClass zfModel.Carrier)
    (av bv : ZFSet.{0})
    (hav : ChoraEvalTerm zfModel a ha x env = baseObj zfModel av)
    (hbv : ChoraEvalTerm zfModel b hb x env = baseObj zfModel bv) :
    ChoraEvalWith zfModel trPred (zfPairF p a b) h x env cEnv ↔
      ChoraEvalTerm zfModel p hp x env =
        baseObj zfModel (sdPair av bv) := by
  simp only [zfPairF, andF, forallF, impF, iffF, orF, existsF, baseF, sameBlockF,
    ChoraEvalWith, choraEvalTerm_liftTerm_succ, choraEvalTerm_var_succ_auto,
    choraEvalTerm_var_zero, choraEvalTerm_liftTerm_zero_auto,
    choraEvalTerm_proof_irrel zfModel dep p _ hp,
    choraEvalTerm_proof_irrel zfModel dep a _ ha,
    choraEvalTerm_proof_irrel zfModel dep b _ hb]
  simp only [choraEvalTerm_liftTerm_succ (M := zfModel),
    choraEvalTerm_var_succ_auto (M := zfModel),
    choraEvalTerm_var_zero (M := zfModel),
    choraEvalTerm_liftTerm_zero_auto (M := zfModel)]
  classical
  simp only [not_exists, not_not, not_and, not_or]
  simp_rw [boxIff]
  simp_rw [notImpOr]
  change
    (BasePred zfModel (ChoraEvalTerm zfModel p hp x env) ∧
      BasePred zfModel (ChoraEvalTerm zfModel a ha x env) ∧
      BasePred zfModel (ChoraEvalTerm zfModel b hb x env) ∧
      (∀ y : HigherObj zfModel.Carrier, BasePred zfModel y →
        (higherMem zfModel y (ChoraEvalTerm zfModel p hp x env) ↔
          (∀ z : HigherObj zfModel.Carrier, BasePred zfModel z →
            (higherMem zfModel z y ↔ z = ChoraEvalTerm zfModel a ha x env)) ∨
          (∀ z : HigherObj zfModel.Carrier, BasePred zfModel z →
            (higherMem zfModel z y ↔
              z = ChoraEvalTerm zfModel a ha x env ∨
                z = ChoraEvalTerm zfModel b hb x env)))))
    ↔ ChoraEvalTerm zfModel p hp x env =
        baseObj zfModel (sdPair av bv)
  simp only [baseFormula_iff zfModel]
  constructor
  · rintro ⟨hp0, -, -, H⟩
    rcases exists_baseObj_of_zero (M := zfModel) hp0 with ⟨pv, hpveq⟩
    rw [hpveq] at H ⊢
    rw [hav, hbv] at H
    have hpvPair : pv = sdPair av bv := by
      apply ZFSet.ext
      intro z
      have hmem := H (baseObj zfModel z) rfl
      rw [higherMem_baseObj_baseObj_iff,
        baseObj_singleton_guarded_iff z av,
        baseObj_doubleton_guarded_iff z av bv] at hmem
      rw [hmem, sdPair]
      exact (pair_mem_iff_base av bv z).symm
    rw [hpvPair]
  · intro hEq
    have hp0 : (ChoraEvalTerm zfModel p hp x env).1 = 0 := by
      rw [hEq]
      rfl
    have ha0 : (ChoraEvalTerm zfModel a ha x env).1 = 0 := by
      rw [hav]
      rfl
    have hb0 : (ChoraEvalTerm zfModel b hb x env).1 = 0 := by
      rw [hbv]
      rfl
    refine ⟨hp0, ha0, hb0, ?_⟩
    intro s hs
    rcases exists_baseObj_of_zero (M := zfModel) hs with ⟨sv, hsveq⟩
    rw [hEq, hsveq, hav, hbv]
    change higherMem zfModel (baseObj zfModel sv) (baseObj zfModel (sdPair av bv)) ↔
      (∀ z : HigherObj zfModel.Carrier, z.1 = 0 →
        (higherMem zfModel z (baseObj zfModel sv) ↔
          z = baseObj zfModel av)) ∨
      (∀ z : HigherObj zfModel.Carrier, z.1 = 0 →
        (higherMem zfModel z (baseObj zfModel sv) ↔
          z = baseObj zfModel av ∨ z = baseObj zfModel bv))
    rw [higherMem_baseObj_baseObj_iff]
    rw [baseObj_singleton_guarded_iff sv av, baseObj_doubleton_guarded_iff sv av bv]
    rw [sdPair]
    exact pair_mem_iff_base av bv sv
