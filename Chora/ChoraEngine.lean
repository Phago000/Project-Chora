/-
Copyright (c) 2026 Project Chora. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Project Chora
-/
module

public import Chora.ChoraEval
public import Mathlib.Order.Lattice.Nat
public import Mathlib.Data.Set.Finite.Lattice

/-!
# The core Chora reflection engine

A closed Chora formula names a natural number when its truth set in the full
higher tower is exactly the embedded singleton.  `ChoraHier` is one plus the
supremum of the numbers named by formulas of bounded length at a level, and
`ChoraEngine` iterates the diagonal seven times.  The module proves the
compactness lemmas, cross-level invariance of `noTr` names, the two-formula
Stage 4A bridge, and invariance under model isomorphism.
-/

set_option linter.style.longLine false
@[expose] public section

universe u v

/-- A closed formula names `k` at a level when its full-domain truth set is `{k}`. -/
def ChoraName (M : UniverseModel.{u}) (level : ℕ) (φ : ChoraFormula) (k : ℕ) : Prop :=
  ∃ hws : UnaryClosed φ = true,
    ∀ a : HigherObj M.Carrier,
      ChoraEval M level φ hws a Fin.elim0 Fin.elim0 ↔ a = baseObj M (M.natEmbed k)

/-- The numbers named by formulas of bounded code length at a level. -/
def ChoraCandidates (M : UniverseModel.{u}) (level n : ℕ) : Set ℕ :=
  {k | ∃ φ : ChoraFormula, φ.len ≤ n ∧ ChoraName M level φ k}

/-- The hierarchy step at a level and code-length bound. -/
noncomputable def ChoraHier (M : UniverseModel.{u}) (level n : ℕ) : ℕ :=
  1 + sSup (insert 0 (ChoraCandidates M level n))

/-- The diagonal hierarchy function. -/
noncomputable def ChoraDiag (M : UniverseModel.{u}) (n : ℕ) : ℕ :=
  ChoraHier M n n

/-- The seven-fold iterated diagonal engine. -/
noncomputable def ChoraEngine (M : UniverseModel.{u}) (n : ℕ) : ℕ :=
  (ChoraDiag M)^[7] n

/-- A formula names at most one natural number. -/
theorem choraName_unique (M : UniverseModel.{u}) (level : ℕ) (φ : ChoraFormula) :
    Set.Subsingleton {k : ℕ | ChoraName M level φ k} := by
  intro k hk l hl
  rcases hk with ⟨hwk, Hk⟩
  rcases hl with ⟨hwl, Hl⟩
  have hEk : ChoraEval M level φ hwk (baseObj M (M.natEmbed k)) Fin.elim0 Fin.elim0 :=
    (Hk _).2 rfl
  have hEl : ChoraEval M level φ hwl (baseObj M (M.natEmbed k)) Fin.elim0 Fin.elim0 :=
    (choraEval_proof_irrel M level φ hwk hwl _ _ _).1 hEk
  exact M.natEmbed_inj (baseObj_injective M ((Hl _).1 hEl))

/-- Only finitely many numbers are named by formulas of bounded length. -/
theorem finite_choraCandidates (M : UniverseModel.{u}) (level n : ℕ) :
    (ChoraCandidates M level n).Finite := by
  have hfin : (⋃ φ ∈ choraFormulasLe n, {k : ℕ | ChoraName M level φ k}).Finite :=
    (finite_choraFormulasLe n).biUnion
      (fun φ _ => Set.Subsingleton.finite (choraName_unique M level φ))
  refine hfin.subset ?_
  intro k hk
  rcases hk with ⟨φ, hlen, hname⟩
  simp only [Set.mem_iUnion]
  exact ⟨φ, hlen, hname⟩

/-- The hierarchy step is positive. -/
theorem one_le_choraHier (M : UniverseModel.{u}) (level n : ℕ) :
    1 ≤ ChoraHier M level n := by
  unfold ChoraHier
  omega

/-- Every named value below the code bound lies strictly below the hierarchy step. -/
theorem lt_choraHier_of_name (M : UniverseModel.{u}) {level n k : ℕ} (φ : ChoraFormula)
    (hlen : φ.len ≤ n) (hname : ChoraName M level φ k) :
    k < ChoraHier M level n := by
  have hfin : (insert 0 (ChoraCandidates M level n)).Finite :=
    (finite_choraCandidates M level n).insert 0
  have hk : k ∈ insert 0 (ChoraCandidates M level n) :=
    Or.inr ⟨φ, hlen, hname⟩
  have hle : k ≤ sSup (insert 0 (ChoraCandidates M level n)) :=
    le_csSup hfin.bddAbove hk
  unfold ChoraHier
  omega

/-- A hierarchy step is at most `m` iff every candidate (including padding zero) is below `m`. -/
theorem choraHier_le_iff (M : UniverseModel.{u}) (level n m : ℕ) :
    ChoraHier M level n ≤ m ↔
      ∀ k ∈ insert 0 (ChoraCandidates M level n), k < m := by
  let S := insert 0 (ChoraCandidates M level n)
  have hfin : S.Finite := (finite_choraCandidates M level n).insert 0
  have hne : S.Nonempty := ⟨0, Or.inl rfl⟩
  constructor
  · intro h k hk
    have hle : k ≤ sSup S := le_csSup hfin.bddAbove hk
    unfold ChoraHier at h
    change 1 + sSup S ≤ m at h
    omega
  · intro h
    have h0 : 0 < m := h 0 (Or.inl rfl)
    have hsup : sSup S ≤ m - 1 := by
      apply csSup_le hne
      intro k hk
      have hk' : k < m := h k hk
      omega
    unfold ChoraHier
    change 1 + sSup S ≤ m
    omega

/-- The predecessor of a hierarchy step is zero or itself a named candidate. -/
theorem pred_choraHier_eq_zero_or_mem (M : UniverseModel.{u}) (level n : ℕ) :
    ChoraHier M level n - 1 = 0 ∨
      ChoraHier M level n - 1 ∈ ChoraCandidates M level n := by
  let S := insert 0 (ChoraCandidates M level n)
  have hfin : S.Finite := (finite_choraCandidates M level n).insert 0
  have hne : S.Nonempty := ⟨0, Or.inl rfl⟩
  have hstep : ChoraHier M level n - 1 = sSup S := by
    unfold ChoraHier
    change 1 + sSup S - 1 = sSup S
    omega
  rw [hstep]
  by_cases hzero : sSup S = 0
  · exact Or.inl hzero
  · right
    have hmem : sSup S ∈ S := Nat.sSup_mem hne hfin.bddAbove
    rcases hmem with h0 | hc
    · exact False.elim (hzero h0)
    · exact hc

/-- The hierarchy step is monotone in the code-length bound. -/
theorem choraHier_mono_len (M : UniverseModel.{u}) (level : ℕ) {n m : ℕ} (hnm : n ≤ m) :
    ChoraHier M level n ≤ ChoraHier M level m := by
  rw [choraHier_le_iff]
  intro k hk
  rcases hk with hk0 | hk
  · rw [hk0]
    unfold ChoraHier
    omega
  · rcases hk with ⟨φ, hlen, hname⟩
    exact lt_choraHier_of_name M φ (le_trans hlen hnm) hname

/-- A `noTr` formula names the same numbers at every external level. -/
theorem choraName_noTr_level_irrel (M : UniverseModel.{u}) {φ : ChoraFormula}
    (hno : noTr φ = true) (l₁ l₂ : ℕ) (k : ℕ) :
    ChoraName M l₁ φ k ↔ ChoraName M l₂ φ k := by
  constructor <;> rintro ⟨hws, H⟩ <;> refine ⟨hws, fun a => ?_⟩
  · exact (choraEval_noTr_level_irrel M φ hno hws l₂ l₁ a Fin.elim0 Fin.elim0).trans (H a)
  · exact (choraEval_noTr_level_irrel M φ hno hws l₁ l₂ a Fin.elim0 Fin.elim0).trans (H a)

/-- A `noTr` name at level zero lies below every higher-level hierarchy step of sufficient length. -/
theorem lt_choraHier_of_noTr_name (M : UniverseModel.{u}) {level n k : ℕ}
    (φ : ChoraFormula) (hno : noTr φ = true) (hlen : φ.len ≤ n)
    (hname : ChoraName M 0 φ k) : k < ChoraHier M level n := by
  have hname' : ChoraName M level φ k :=
    (choraName_noTr_level_irrel M hno 0 level k).1 hname
  exact lt_choraHier_of_name M φ hlen hname'

/-- A `noTr` name at level zero lies below the diagonal hierarchy value. -/
theorem lt_choraDiag_of_noTr_name (M : UniverseModel.{u}) {n k : ℕ}
    (φ : ChoraFormula) (hno : noTr φ = true) (hlen : φ.len ≤ n)
    (hname : ChoraName M 0 φ k) : k < ChoraDiag M n := by
  unfold ChoraDiag
  exact lt_choraHier_of_noTr_name M φ hno hlen hname

private theorem choraDiag_iterate_ge (M : UniverseModel.{u}) {n : ℕ}
    (φ : ChoraFormula) (hno : noTr φ = true) (hlen : φ.len ≤ n)
    (hname : ChoraName M 0 φ n) :
    ∀ j : ℕ, n ≤ (ChoraDiag M)^[j] n := by
  intro j
  induction j with
  | zero => simp
  | succ j ih =>
      rw [Function.iterate_succ_apply']
      have hlt := lt_choraDiag_of_noTr_name M φ hno (le_trans hlen ih) hname
      omega

/-- Two level-zero `noTr` names, for the bound and a target, put the target below the engine. -/
theorem lt_choraEngine_of_noTr_pair (M : UniverseModel.{u}) (n X : ℕ)
    (φ_base φ_target : ChoraFormula)
    (hno_base : noTr φ_base = true) (hno_target : noTr φ_target = true)
    (hlen_base : φ_base.len ≤ n) (hlen_target : φ_target.len ≤ n)
    (hname_base : ChoraName M 0 φ_base n) (hname_target : ChoraName M 0 φ_target X) :
    X < ChoraEngine M n := by
  have hbound : n ≤ (ChoraDiag M)^[6] n :=
    choraDiag_iterate_ge M φ_base hno_base hlen_base hname_base 6
  have hlt := lt_choraDiag_of_noTr_name M φ_target hno_target
    (le_trans hlen_target hbound) hname_target
  unfold ChoraEngine
  change X < (ChoraDiag M)^[6 + 1] n
  rw [Function.iterate_succ_apply']
  exact hlt

private theorem choraEval_iso_closed {M : UniverseModel.{u}} {N : UniverseModel.{v}}
    (e : ModelIso M N) (level : ℕ) {φ : ChoraFormula} (hws : UnaryClosed φ = true)
    (a : HigherObj M.Carrier) :
    ChoraEval M level φ hws a Fin.elim0 Fin.elim0 ↔
      ChoraEval N level φ hws (liftHigherObjEquiv e a) Fin.elim0 Fin.elim0 := by
  have h := choraEval_iso e level φ hws a Fin.elim0 Fin.elim0
  have hh : (fun i : Fin 0 => liftHigherObjEquiv e (Fin.elim0 i)) = Fin.elim0 := by
    funext i
    exact Fin.elim0 i
  have hm : (fun i : Fin 0 => liftMetaClassEquiv e (Fin.elim0 i)) = Fin.elim0 := by
    funext i
    exact Fin.elim0 i
  rw [hh, hm] at h
  exact h

/-- Naming is invariant under a model isomorphism. -/
theorem choraName_iso_iff {M : UniverseModel.{u}} {N : UniverseModel.{v}}
    (e : ModelIso M N) (level : ℕ) (φ : ChoraFormula) (k : ℕ) :
    ChoraName M level φ k ↔ ChoraName N level φ k := by
  have hbaseM : ∀ a : HigherObj M.Carrier,
      (a = baseObj M (M.natEmbed k)) ↔
        (liftHigherObjEquiv e a = baseObj N (N.natEmbed k)) := by
    intro a
    rw [← liftHigherObjEquiv_baseObj_natEmbed e k]
    exact (liftHigherObjEquiv e).apply_eq_iff_eq.symm
  constructor
  · rintro ⟨hws, H⟩
    refine ⟨hws, fun aN => ?_⟩
    let aM : HigherObj M.Carrier := (liftHigherObjEquiv e).symm aN
    have hLa : liftHigherObjEquiv e aM = aN :=
      (liftHigherObjEquiv e).apply_symm_apply aN
    have hbaseN : (aM = baseObj M (M.natEmbed k)) ↔
        (aN = baseObj N (N.natEmbed k)) := by
      rw [← hLa]
      exact hbaseM aM
    have hE := choraEval_iso_closed e level hws aM
    rw [hLa] at hE
    exact hE.symm.trans ((H aM).trans hbaseN)
  · rintro ⟨hws, H⟩
    refine ⟨hws, fun aM => ?_⟩
    exact (choraEval_iso_closed e level hws aM).trans
      ((H (liftHigherObjEquiv e aM)).trans (hbaseM aM).symm)

/-- The hierarchy step is invariant under a model isomorphism. -/
theorem choraHier_iso_invariant {M : UniverseModel.{u}} {N : UniverseModel.{v}}
    (e : ModelIso M N) (level n : ℕ) :
    ChoraHier M level n = ChoraHier N level n := by
  have hset : ChoraCandidates M level n = ChoraCandidates N level n := by
    ext k
    constructor
    · rintro ⟨φ, hlen, hname⟩
      exact ⟨φ, hlen, (choraName_iso_iff e level φ k).1 hname⟩
    · rintro ⟨φ, hlen, hname⟩
      exact ⟨φ, hlen, (choraName_iso_iff e level φ k).2 hname⟩
  unfold ChoraHier
  rw [hset]

/-- The diagonal hierarchy function is invariant under a model isomorphism. -/
theorem choraDiag_iso_invariant {M : UniverseModel.{u}} {N : UniverseModel.{v}}
    (e : ModelIso M N) (n : ℕ) : ChoraDiag M n = ChoraDiag N n := by
  unfold ChoraDiag
  exact choraHier_iso_invariant e n n

/-- The seven-fold Chora engine is invariant under a model isomorphism. -/
theorem choraEngine_iso_invariant {M : UniverseModel.{u}} {N : UniverseModel.{v}}
    (e : ModelIso M N) (n : ℕ) : ChoraEngine M n = ChoraEngine N n := by
  unfold ChoraEngine
  have hdiag : ChoraDiag M = ChoraDiag N := funext (choraDiag_iso_invariant e)
  rw [hdiag]
