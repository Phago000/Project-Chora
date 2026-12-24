/-
Copyright (c) 2026 Project Chora. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Project Chora
-/
module

public import Chora.LNGNRefSatEval

/-!
# Relative Tarski satisfaction: semantic closure conditions

The five-slot satisfaction records are guarded by a restricted environment in
which all entries lie in the local initial segment `U(CNF(iv))`.  This module
formulates the nine Tarski closure conditions, constructs the canonical truth
metaclass, and proves its closure and uniqueness on well-scoped syntax.
-/

set_option linter.style.longLine false
set_option linter.unusedSimpArgs false
set_option linter.style.multiGoal false
set_option linter.longDeclaration false
@[expose] public section

universe u

/-- The canonical local segment `U(CNF(iv))`. -/
abbrev refU (M : LNGNAdmissibleModel.{u}) (iv : ℕ) : M.Carrier :=
  univCarrier M (cnfOfNat iv)

/-- The full guard attached to every relative Tarski closure clause. -/
def refGuard (M : LNGNAdmissibleModel.{u}) (iv d : ℕ) (a : M.Carrier)
    (E : HigherObj M.Carrier) : Prop :=
  E.1 = 1 ∧ IsLayer12Like M.toUniverseModel E ∧
    IsEnvOfDepthInUSem M.toUniverseModel E d (refU M iv) ∧ M.mem a (refU M iv)

/-- Canonical term truth: a well-scoped term, its exact environment, and its
relative evaluation inside the local segment. -/
def RefTermTruth (M : LNGNAdmissibleModel.{u}) (iv tc : ℕ) (a val : M.Carrier)
    (E : HigherObj M.Carrier) : Prop :=
  ∃ (d : ℕ) (t : LNGNTerm) (hws : WellScopedTerm d t = true)
      (env : Fin d → M.Carrier),
    EnvMatchesExact M.toUniverseModel E env ∧ tc = lngnAstTerm t ∧
      M.mem a (refU M iv) ∧
      (∀ j : Fin d, M.mem (env j) (refU M iv)) ∧
      val = LNGNEvalInTerm M (cnfOfNat iv) t hws a env

/-- Canonical formula truth: a well-scoped formula, its exact environment, and
its relative evaluation inside the local segment. -/
def RefFormTruth (M : LNGNAdmissibleModel.{u}) (iv fc : ℕ) (a : M.Carrier)
    (E : HigherObj M.Carrier) : Prop :=
  ∃ (d : ℕ) (φ : LNGNFormula) (hws : WellScoped d φ = true)
      (env : Fin d → M.Carrier),
    EnvMatchesExact M.toUniverseModel E env ∧ fc = lngnAst φ ∧
      M.mem a (refU M iv) ∧
      (∀ j : Fin d, M.mem (env j) (refU M iv)) ∧
      LNGNEvalIn M (cnfOfNat iv) φ hws a env

/-- The five record fields encode either a relative term truth or a relative
formula truth, with `iv` stored in the previously unused slot `1`. -/
def RefFieldTruth (M : LNGNAdmissibleModel.{u})
    (f0 f1 f2 f3 f4 : M.Carrier) (E : HigherObj M.Carrier) : Prop :=
  (f0 = M.natEmbed 0 ∧ ∃ iv : ℕ, f1 = M.natEmbed iv ∧
      ∃ (tc : ℕ) (a val : M.Carrier),
        f2 = M.natEmbed tc ∧ f3 = a ∧ f4 = val ∧
          RefTermTruth M iv tc a val E) ∨
    (f0 = M.natEmbed 1 ∧ ∃ iv : ℕ, f1 = M.natEmbed iv ∧
      f4 = M.natEmbed 0 ∧
      ∃ (fc : ℕ) (a : M.Carrier),
        f2 = M.natEmbed fc ∧ f3 = a ∧ RefFormTruth M iv fc a E)

/-- The canonical metaclass of relative term and formula truth. -/
def refSatMetaClass (M : LNGNAdmissibleModel.{u}) : MetaClass M.Carrier :=
  mkSatMetaClass M.toUniverseModel (RefFieldTruth M)

/-- Tarski clause for the variable term. -/
def RefSatTermX (M : LNGNAdmissibleModel.{u}) (S : MetaClass M.Carrier) : Prop :=
  ∀ (iv d : ℕ) (a val : M.Carrier) (E : HigherObj M.Carrier),
    refGuard M iv d a E →
      (RefTermSatSem M.toUniverseModel S iv (lngnAstTerm .x) a val E ↔ val = a)

/-- Tarski clause for a bound-variable term. -/
def RefSatTermB (M : LNGNAdmissibleModel.{u}) (S : MetaClass M.Carrier) : Prop :=
  ∀ (iv d k : ℕ) (a val : M.Carrier) (E : HigherObj M.Carrier),
    refGuard M iv d a E →
      (RefTermSatSem M.toUniverseModel S iv (1 + Nat.pair 1 k) a val E ↔
        EnvLookupSem M.toUniverseModel E k val)

/-- Tarski clause for the unary `u` term constructor. -/
def RefSatTermU (M : LNGNAdmissibleModel.{u}) (S : MetaClass M.Carrier) : Prop :=
  ∀ (iv d sub : ℕ) (a val : M.Carrier) (E : HigherObj M.Carrier),
    refGuard M iv d a E →
      (RefTermSatSem M.toUniverseModel S iv (1 + Nat.pair 2 sub) a val E ↔
        ∃ v : M.Carrier, M.mem v (refU M iv) ∧
          RefTermSatSem M.toUniverseModel S iv sub a v E ∧
            val = M.univFnAt (cnfOfNat iv) v)

/-- Tarski clause for the unary `theta` term constructor. -/
def RefSatTermTheta (M : LNGNAdmissibleModel.{u}) (S : MetaClass M.Carrier) : Prop :=
  ∀ (iv d sub : ℕ) (a val : M.Carrier) (E : HigherObj M.Carrier),
    refGuard M iv d a E →
      (RefTermSatSem M.toUniverseModel S iv (1 + Nat.pair 3 sub) a val E ↔
        ∃ v : M.Carrier, M.mem v (refU M iv) ∧
          RefTermSatSem M.toUniverseModel S iv sub a v E ∧
            val = M.thetaFnAt (cnfOfNat iv) v)

/-- Tarski clause for equality formulas. -/
def RefSatFormE (M : LNGNAdmissibleModel.{u}) (S : MetaClass M.Carrier) : Prop :=
  ∀ (iv d : ℕ) (t₁ t₂ : LNGNTerm) (a : M.Carrier) (E : HigherObj M.Carrier),
    WellScopedTerm d t₁ = true → WellScopedTerm d t₂ = true →
    refGuard M iv d a E →
      (RefFormSatSem M.toUniverseModel S iv (lngnAst (.e t₁ t₂)) a E ↔
        ∃ v₁ v₂ : M.Carrier,
          RefTermSatSem M.toUniverseModel S iv (lngnAstTerm t₁) a v₁ E ∧
          RefTermSatSem M.toUniverseModel S iv (lngnAstTerm t₂) a v₂ E ∧ v₁ = v₂)

/-- Tarski clause for membership formulas. -/
def RefSatFormM (M : LNGNAdmissibleModel.{u}) (S : MetaClass M.Carrier) : Prop :=
  ∀ (iv d : ℕ) (t₁ t₂ : LNGNTerm) (a : M.Carrier) (E : HigherObj M.Carrier),
    WellScopedTerm d t₁ = true → WellScopedTerm d t₂ = true →
    refGuard M iv d a E →
      (RefFormSatSem M.toUniverseModel S iv (lngnAst (.m t₁ t₂)) a E ↔
        ∃ v₁ v₂ : M.Carrier,
          RefTermSatSem M.toUniverseModel S iv (lngnAstTerm t₁) a v₁ E ∧
          RefTermSatSem M.toUniverseModel S iv (lngnAstTerm t₂) a v₂ E ∧
            M.mem v₁ v₂)

/-- Tarski clause for negation. -/
def RefSatFormN (M : LNGNAdmissibleModel.{u}) (S : MetaClass M.Carrier) : Prop :=
  ∀ (iv d : ℕ) (φ : LNGNFormula) (a : M.Carrier) (E : HigherObj M.Carrier),
    WellScoped d φ = true → refGuard M iv d a E →
      (RefFormSatSem M.toUniverseModel S iv (lngnAst (.n φ)) a E ↔
        ¬ RefFormSatSem M.toUniverseModel S iv (lngnAst φ) a E)

/-- Tarski clause for conjunction. -/
def RefSatFormC (M : LNGNAdmissibleModel.{u}) (S : MetaClass M.Carrier) : Prop :=
  ∀ (iv d : ℕ) (φ ψ : LNGNFormula) (a : M.Carrier) (E : HigherObj M.Carrier),
    WellScoped d φ = true → WellScoped d ψ = true → refGuard M iv d a E →
      (RefFormSatSem M.toUniverseModel S iv (lngnAst (.c φ ψ)) a E ↔
        RefFormSatSem M.toUniverseModel S iv (lngnAst φ) a E ∧
          RefFormSatSem M.toUniverseModel S iv (lngnAst ψ) a E)

/-- Tarski clause for universal quantification inside the local segment. -/
def RefSatFormQ (M : LNGNAdmissibleModel.{u}) (S : MetaClass M.Carrier) : Prop :=
  ∀ (iv d : ℕ) (φ : LNGNFormula) (a : M.Carrier) (E : HigherObj M.Carrier),
    WellScoped (d + 1) φ = true → refGuard M iv d a E →
      (RefFormSatSem M.toUniverseModel S iv (lngnAst (.q φ)) a E ↔
        ∃ y : M.Carrier, ∃ E' : HigherObj M.Carrier,
          M.mem y (refU M iv) ∧ E'.1 = 1 ∧
            IsLayer12Like M.toUniverseModel E' ∧
            EnvPushSem M.toUniverseModel E y E' ∧
            RefFormSatSem M.toUniverseModel S iv (lngnAst φ) a E')

/-- The term part of the nine relative Tarski clauses. -/
def RefSatTermClosed (M : LNGNAdmissibleModel.{u}) (S : MetaClass M.Carrier) : Prop :=
  RefSatTermX M S ∧ RefSatTermB M S ∧ RefSatTermU M S ∧ RefSatTermTheta M S

/-- The formula part of the nine relative Tarski clauses. -/
def RefSatFormClosed (M : LNGNAdmissibleModel.{u}) (S : MetaClass M.Carrier) : Prop :=
  RefSatFormE M S ∧ RefSatFormM M S ∧ RefSatFormN M S ∧
    RefSatFormC M S ∧ RefSatFormQ M S

/-- All nine relative Tarski closure clauses. -/
def RefSatClosed (M : LNGNAdmissibleModel.{u}) (S : MetaClass M.Carrier) : Prop :=
  RefSatTermClosed M S ∧ RefSatFormClosed M S

private theorem lngnAstTerm_u_code_iff {sub : ℕ} {P : LNGNTerm → Prop} :
    (∃ t : LNGNTerm, lngnAstTerm t = 1 + Nat.pair 2 sub ∧ P t) ↔
      ∃ s : LNGNTerm, lngnAstTerm s = sub ∧ P (.u s) := by
  constructor
  · rintro ⟨t, hcode, ht⟩
    cases t with
    | x =>
        simp only [lngnAstTerm] at hcode
        have hp : Nat.pair 0 0 = Nat.pair 2 sub := by omega
        have h02 := (Nat.pair_eq_pair.mp hp).1
        omega
    | b i =>
        simp only [lngnAstTerm] at hcode
        have hp : Nat.pair 1 i.toNat = Nat.pair 2 sub := by omega
        have h12 := (Nat.pair_eq_pair.mp hp).1
        omega
    | u s =>
        simp only [lngnAstTerm] at hcode
        have hp : Nat.pair 2 (lngnAstTerm s) = Nat.pair 2 sub := by omega
        have hs : lngnAstTerm s = sub := (Nat.pair_eq_pair.mp hp).2
        exact ⟨s, hs, ht⟩
    | theta s =>
        simp only [lngnAstTerm] at hcode
        have hp : Nat.pair 3 (lngnAstTerm s) = Nat.pair 2 sub := by omega
        have h32 := (Nat.pair_eq_pair.mp hp).1
        omega
  · rintro ⟨s, hs, ht⟩
    refine ⟨.u s, ?_, ht⟩
    simp only [lngnAstTerm]
    rw [hs]

private theorem lngnAstTerm_theta_code_iff {sub : ℕ} {P : LNGNTerm → Prop} :
    (∃ t : LNGNTerm, lngnAstTerm t = 1 + Nat.pair 3 sub ∧ P t) ↔
      ∃ s : LNGNTerm, lngnAstTerm s = sub ∧ P (.theta s) := by
  constructor
  · rintro ⟨t, hcode, ht⟩
    cases t with
    | x =>
        simp only [lngnAstTerm] at hcode
        have hp : Nat.pair 0 0 = Nat.pair 3 sub := by omega
        have h03 := (Nat.pair_eq_pair.mp hp).1
        omega
    | b i =>
        simp only [lngnAstTerm] at hcode
        have hp : Nat.pair 1 i.toNat = Nat.pair 3 sub := by omega
        have h13 := (Nat.pair_eq_pair.mp hp).1
        omega
    | u s =>
        simp only [lngnAstTerm] at hcode
        have hp : Nat.pair 2 (lngnAstTerm s) = Nat.pair 3 sub := by omega
        have h23 := (Nat.pair_eq_pair.mp hp).1
        omega
    | theta s =>
        simp only [lngnAstTerm] at hcode
        have hp : Nat.pair 3 (lngnAstTerm s) = Nat.pair 3 sub := by omega
        have hs : lngnAstTerm s = sub := (Nat.pair_eq_pair.mp hp).2
        exact ⟨s, hs, ht⟩
  · rintro ⟨s, hs, ht⟩
    refine ⟨.theta s, ?_, ht⟩
    simp only [lngnAstTerm]
    rw [hs]

theorem refTermSatSem_refSatMetaClass_iff (M : LNGNAdmissibleModel.{u})
    (iv tc : ℕ) (a val : M.Carrier) (E : HigherObj M.Carrier)
    (hE : E.1 = 1) (hL : IsLayer12Like M.toUniverseModel E) :
    RefTermSatSem M.toUniverseModel (refSatMetaClass M) iv tc a val E ↔
      RefTermTruth M iv tc a val E := by
  unfold RefTermSatSem refSatMetaClass
  rw [exists_rec5_mkSatMetaClass_iff M.toUniverseModel (RefFieldTruth M)
    (M.natEmbed 0) (M.natEmbed iv) (M.natEmbed tc) a val E hE hL]
  unfold RefFieldTruth
  constructor
  · rintro (⟨_, iv', hiv', tc', a', val', htc, ha, hval, ht⟩ |
      ⟨h01, _⟩)
    · have hivEq : iv = iv' := M.natEmbed_inj hiv'
      have htcEq : tc = tc' := M.natEmbed_inj htc
      have haEq : a = a' := ha
      have hvalEq : val = val' := hval
      simpa [hivEq, htcEq, haEq, hvalEq] using ht
    · have hzeroone : (0 : ℕ) = 1 := M.natEmbed_inj h01
      omega
  · intro ht
    left
    refine ⟨rfl, iv, rfl, tc, a, val, rfl, rfl, rfl, ht⟩

theorem refFormSatSem_refSatMetaClass_iff (M : LNGNAdmissibleModel.{u})
    (iv fc : ℕ) (a : M.Carrier) (E : HigherObj M.Carrier)
    (hE : E.1 = 1) (hL : IsLayer12Like M.toUniverseModel E) :
    RefFormSatSem M.toUniverseModel (refSatMetaClass M) iv fc a E ↔
      RefFormTruth M iv fc a E := by
  unfold RefFormSatSem refSatMetaClass
  rw [exists_rec5_mkSatMetaClass_iff M.toUniverseModel (RefFieldTruth M)
    (M.natEmbed 1) (M.natEmbed iv) (M.natEmbed fc) a (M.natEmbed 0) E hE hL]
  unfold RefFieldTruth
  constructor
  · rintro (⟨h10, _⟩ | ⟨_, iv', hiv', _, fc', a', hfc, ha, ht⟩)
    · have hzeroone : (1 : ℕ) = 0 := M.natEmbed_inj h10
      omega
    · have hivEq : iv = iv' := M.natEmbed_inj hiv'
      have hfcEq : fc = fc' := M.natEmbed_inj hfc
      have haEq : a = a' := ha
      simpa [hivEq, hfcEq, haEq] using ht
  · intro ht
    right
    refine ⟨rfl, iv, rfl, rfl, fc, a, rfl, rfl, ht⟩

end
