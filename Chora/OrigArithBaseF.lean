/-
Copyright (c) 2026 Project Chora. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Project Chora
-/
module
public import Chora.NatPairDef
public import Mathlib.Data.Nat.Prime.Basic
/-!
# Object-language number theory: divisibility, primes, and powers

The formulas in this module are ordinary Chora formulas.  Every existential
over a number goes through `exNatF`, and every universal number quantifier
through `allNatF`, keeping the explicitly written quantifier prefix at most two.
The powers relation is given by the least class closed under the elementary
recurrence, not by a Kuratowski pair construction.
-/
set_option linter.style.longLine false
set_option linter.unusedSimpArgs false
set_option linter.style.multiGoal false
set_option linter.style.numericProjections false
set_option linter.longDeclaration false
@[expose] public section
universe u

/-- Existential quantification restricted to a standard natural number. -/
def exNatF (φ : ChoraFormula) : ChoraFormula :=
  existsF (andF (stdNatF (var 0)) φ)

/-- Universal quantification restricted to standard natural numbers. -/
def allNatF (φ : ChoraFormula) : ChoraFormula :=
  forallF (impF (stdNatF (var 0)) φ)

theorem allNatF_body_wellScoped {d : ℕ} {φ : ChoraFormula}
    (h : WellScopedChora d 0 (allNatF φ) = true) :
    WellScopedChora (d + 1) 0 φ = true := by
  have h' : WellScopedChora d 0 (forallF (impF (stdNatF (var 0)) φ)) = true := by
    simpa [allNatF] using h
  have hb : WellScopedChora (d + 1) 0
      (impF (stdNatF (var 0)) φ) = true := by
    simpa [forallF, notF, WellScopedChora] using h'
  have hc : WellScopedChora (d + 1) 0
      (andF (stdNatF (var 0)) (notF φ)) = true := by
    simpa [impF, andF, notF, WellScopedChora] using hb
  exact ((Bool.and_eq_true _ _).mp hc).2

theorem forallF_body_wellScoped {d : ℕ} {φ : ChoraFormula}
    (h : WellScopedChora d 0 (forallF φ) = true) :
    WellScopedChora (d + 1) 0 φ = true := by
  simpa [forallF, notF, WellScopedChora] using h

theorem forallF_eval_proofs (M : UniverseModel.{u})
    (trPred : HigherObj M.Carrier → HigherObj M.Carrier → Prop)
    {d : ℕ} (φ : ChoraFormula)
    (hφ : WellScopedChora (d + 1) 0 φ = true)
    (h : WellScopedChora d 0 (forallF φ) = true)
    (x : HigherObj M.Carrier) (env : Fin d → HigherObj M.Carrier)
    (cEnv : Fin 0 → MetaClass M.Carrier) :
    ChoraEvalWith M trPred (forallF φ) h x env cEnv ↔
      ∀ y : HigherObj M.Carrier, ChoraEvalWith M trPred φ hφ x
        (choraPushEnv y env) cEnv := by
  rw [forallF_eval M trPred φ h]

theorem exNatF_body_wellScoped {d : ℕ} {φ : ChoraFormula}
    (h : WellScopedChora d 0 (exNatF φ) = true) :
    WellScopedChora (d + 1) 0 φ = true := by
  have h' : WellScopedChora d 0
      (existsF (andF (stdNatF (var 0)) φ)) = true := by
    simpa [exNatF] using h
  have hb : WellScopedChora (d + 1) 0
      (andF (stdNatF (var 0)) φ) = true := by
    simpa [existsF, WellScopedChora] using h'
  exact ((Bool.and_eq_true _ _).mp hb).2

theorem exNatF_wellScoped {d : ℕ} {φ : ChoraFormula}
    (hφ : WellScopedChora (d + 1) 0 φ = true) :
    WellScopedChora d 0 (exNatF φ) = true := by
  unfold exNatF
  apply existsF_wellScoped
  apply andF_wellScoped
  · exact stdNatF_wellScoped (wellScoped_var (d := d + 1) (by omega))
  · exact hφ

theorem allNatF_wellScoped {d : ℕ} {φ : ChoraFormula}
    (hφ : WellScopedChora (d + 1) 0 φ = true) :
    WellScopedChora d 0 (allNatF φ) = true := by
  unfold allNatF
  apply forallF_wellScoped
  apply impF_wellScoped
  · exact stdNatF_wellScoped (wellScoped_var (d := d + 1) (by omega))
  · exact hφ

theorem exNatF_noTr (φ : ChoraFormula) (hφ : noTr φ = true) :
    noTr (exNatF φ) = true := by
  simp [exNatF, existsF, andF, noTr, stdNatF_noTr, hφ]

theorem allNatF_noTr (φ : ChoraFormula) (hφ : noTr φ = true) :
    noTr (allNatF φ) = true := by
  simp [allNatF, forallF, impF, noTr, stdNatF_noTr, hφ]

theorem exNatF_len_le (φ : ChoraFormula) :
    (exNatF φ).len ≤ φ.len + (stdNatF (var 0)).len + 3 := by
  simp only [exNatF, existsF_len, andF_len]
  omega

theorem allNatF_len_le (φ : ChoraFormula) :
    (allNatF φ).len ≤ φ.len + (stdNatF (var 0)).len + 7 := by
  simp only [allNatF, forallF_len, impF_len]
  omega

theorem exNatF_eval (M : UniverseModel.{u})
    (trPred : HigherObj M.Carrier → HigherObj M.Carrier → Prop)
    {d : ℕ} (φ : ChoraFormula) (hφ : WellScopedChora (d + 1) 0 φ = true)
    (h : WellScopedChora d 0 (exNatF φ) = true)
    (x : HigherObj M.Carrier) (env : Fin d → HigherObj M.Carrier)
    (cEnv : Fin 0 → MetaClass M.Carrier) :
    ChoraEvalWith M trPred (exNatF φ) h x env cEnv ↔
      ∃ n : ℕ, ChoraEvalWith M trPred φ hφ x
        (choraPushEnv (baseObj M (M.natEmbed n)) env) cEnv := by
  let hBody : WellScopedChora (d + 1) 0
      (andF (stdNatF (var 0)) φ) = true := h
  have h' : WellScopedChora d 0
      (existsF (andF (stdNatF (var 0)) φ)) = true := by
    simpa [exNatF] using h
  change ChoraEvalWith M trPred
    (existsF (andF (stdNatF (var 0)) φ)) h x env cEnv ↔ _
  rw [choraEvalWith_proof_irrel M trPred
    (existsF (andF (stdNatF (var 0)) φ)) h h' x env cEnv]
  rw [existsF_eval M trPred (andF (stdNatF (var 0)) φ) h' x env cEnv]
  constructor
  · rintro ⟨y, hy⟩
    have hy' := (andF_eval M trPred (stdNatF (var 0)) φ hBody x
      (choraPushEnv y env) cEnv).1 hy
    have hstd := (stdNatF_eval_auto M trPred (var 0)
      ((Bool.and_eq_true _ _).mp hBody).1 x (choraPushEnv y env) cEnv).1 hy'.1
    rcases hstd with ⟨n, hn⟩
    have hyEq : y = baseObj M (M.natEmbed n) := by
      simpa [choraEvalTerm_var_zero M y x env
        (wellScoped_var (d := d + 1) (by omega))] using hn
    subst hyEq
    refine ⟨n, ?_⟩
    exact (choraEvalWith_proof_irrel M trPred φ _ hφ x _ cEnv).1 hy'.2
  · rintro ⟨n, hn⟩
    refine ⟨baseObj M (M.natEmbed n), ?_⟩
    rw [andF_eval M trPred (stdNatF (var 0)) φ hBody]
    constructor
    · rw [stdNatF_eval_auto M trPred (var 0)
        ((Bool.and_eq_true _ _).mp hBody).1 x _ cEnv]
      exact ⟨n, by simp [choraEvalTerm_var_zero]⟩
    · exact (choraEvalWith_proof_irrel M trPred φ _ hφ x _ cEnv).2 hn

theorem allNatF_eval (M : UniverseModel.{u})
    (trPred : HigherObj M.Carrier → HigherObj M.Carrier → Prop)
    {d : ℕ} (φ : ChoraFormula) (hφ : WellScopedChora (d + 1) 0 φ = true)
    (h : WellScopedChora d 0 (allNatF φ) = true)
    (x : HigherObj M.Carrier) (env : Fin d → HigherObj M.Carrier)
    (cEnv : Fin 0 → MetaClass M.Carrier) :
    ChoraEvalWith M trPred (allNatF φ) h x env cEnv ↔
      ∀ n : ℕ, ChoraEvalWith M trPred φ hφ x
        (choraPushEnv (baseObj M (M.natEmbed n)) env) cEnv := by
  let hBody : WellScopedChora (d + 1) 0
      (impF (stdNatF (var 0)) φ) = true := h
  have h' : WellScopedChora d 0
      (forallF (impF (stdNatF (var 0)) φ)) = true := by
    simpa [allNatF] using h
  change ChoraEvalWith M trPred
    (forallF (impF (stdNatF (var 0)) φ)) h x env cEnv ↔ _
  rw [choraEvalWith_proof_irrel M trPred
    (forallF (impF (stdNatF (var 0)) φ)) h h' x env cEnv]
  rw [forallF_eval M trPred (impF (stdNatF (var 0)) φ) h' x env cEnv]
  have hImpBody : WellScopedChora (d + 1) 0
      (andF (stdNatF (var 0)) (notF φ)) = true := hBody
  constructor
  · intro hh n
    have hmem := hh (baseObj M (M.natEmbed n))
    have himp := (impF_eval M trPred (stdNatF (var 0)) φ hBody x
      (choraPushEnv (baseObj M (M.natEmbed n)) env) cEnv).1 hmem
    have hstd : ChoraEvalWith M trPred (stdNatF (var 0))
        ((Bool.and_eq_true _ _).mp hImpBody).1 x
        (choraPushEnv (baseObj M (M.natEmbed n)) env) cEnv := by
      rw [stdNatF_eval_auto M trPred (var 0)
        ((Bool.and_eq_true _ _).mp hImpBody).1 x _ cEnv]
      exact ⟨n, by simp [choraEvalTerm_var_zero]⟩
    exact (choraEvalWith_proof_irrel M trPred φ _ hφ x _ cEnv).1 (himp hstd)
  · intro hh y
    rw [impF_eval M trPred (stdNatF (var 0)) φ hBody]
    intro hstd
    have hstd' := (stdNatF_eval_auto M trPred (var 0)
      ((Bool.and_eq_true _ _).mp hImpBody).1 x (choraPushEnv y env) cEnv).1 hstd
    rcases hstd' with ⟨n, hn⟩
    have hyEq : y = baseObj M (M.natEmbed n) := by
      simpa [choraEvalTerm_var_zero M y x env
        (wellScoped_var (d := d + 1) (by omega))] using hn
    subst hyEq
    exact (choraEvalWith_proof_irrel M trPred φ _ hφ x _ cEnv).2 (hh n)

theorem andF_eval_proofs (M : UniverseModel.{u})
    (trPred : HigherObj M.Carrier → HigherObj M.Carrier → Prop)
    {d : ℕ} (φ ψ : ChoraFormula)
    (hφ : WellScopedChora d 0 φ = true)
    (hψ : WellScopedChora d 0 ψ = true)
    (h : WellScopedChora d 0 (andF φ ψ) = true)
    (x : HigherObj M.Carrier) (env : Fin d → HigherObj M.Carrier)
    (cEnv : Fin 0 → MetaClass M.Carrier) :
    ChoraEvalWith M trPred (andF φ ψ) h x env cEnv ↔
      ChoraEvalWith M trPred φ hφ x env cEnv ∧
        ChoraEvalWith M trPred ψ hψ x env cEnv := by
  rw [andF_eval M trPred φ ψ h]

theorem orF_eval_proofs (M : UniverseModel.{u})
    (trPred : HigherObj M.Carrier → HigherObj M.Carrier → Prop)
    {d : ℕ} (φ ψ : ChoraFormula)
    (hφ : WellScopedChora d 0 φ = true)
    (hψ : WellScopedChora d 0 ψ = true)
    (h : WellScopedChora d 0 (orF φ ψ) = true)
    (x : HigherObj M.Carrier) (env : Fin d → HigherObj M.Carrier)
    (cEnv : Fin 0 → MetaClass M.Carrier) :
    ChoraEvalWith M trPred (orF φ ψ) h x env cEnv ↔
      ChoraEvalWith M trPred φ hφ x env cEnv ∨
        ChoraEvalWith M trPred ψ hψ x env cEnv := by
  rw [orF_eval M trPred φ ψ h]

theorem impF_eval_proofs (M : UniverseModel.{u})
    (trPred : HigherObj M.Carrier → HigherObj M.Carrier → Prop)
    {d : ℕ} (φ ψ : ChoraFormula)
    (hφ : WellScopedChora d 0 φ = true)
    (hψ : WellScopedChora d 0 ψ = true)
    (h : WellScopedChora d 0 (impF φ ψ) = true)
    (x : HigherObj M.Carrier) (env : Fin d → HigherObj M.Carrier)
    (cEnv : Fin 0 → MetaClass M.Carrier) :
    ChoraEvalWith M trPred (impF φ ψ) h x env cEnv ↔
      (ChoraEvalWith M trPred φ hφ x env cEnv →
        ChoraEvalWith M trPred ψ hψ x env cEnv) := by
  rw [impF_eval M trPred φ ψ h]

theorem impF_parts_wellScoped {d : ℕ} {φ ψ : ChoraFormula}
    (h : WellScopedChora d 0 (impF φ ψ) = true) :
    WellScopedChora d 0 φ = true ∧ WellScopedChora d 0 ψ = true := by
  have h' : WellScopedChora d 0 (andF φ (notF ψ)) = true := by
    simpa [impF, andF, notF, WellScopedChora] using h
  have hh := (Bool.and_eq_true _ _).mp h'
  exact ⟨hh.1, hh.2⟩

/-- Evaluation of a term lifted through one pushed binder. -/
theorem origChoraEvalTerm_liftTerm_one_push (M : UniverseModel.{u}) {d : ℕ}
    (t : ChoraTerm) (h : WellScopedChoraTerm (d + 1) (liftTerm 1 t) = true)
    (y a : HigherObj M.Carrier) (env : Fin d → HigherObj M.Carrier)
    (ht : WellScopedChoraTerm d t = true) :
    ChoraEvalTerm M (liftTerm 1 t) h a (choraPushEnv y env) =
      ChoraEvalTerm M t ht a env := by
  have hz := choraEvalTerm_liftTerm_succ M 0 t y a env h
  have h0 := wellScoped_of_liftTerm_succ (d := d) 0 h
  rw [hz, choraEvalTerm_liftTerm_zero_auto M t h0 a env]

/-- Evaluation of a term lifted through two pushed binders. -/
theorem choraEvalTerm_liftTerm_two_push (M : UniverseModel.{u}) {d : ℕ}
    (t : ChoraTerm) (h : WellScopedChoraTerm (d + 2) (liftTerm 2 t) = true)
    (y₂ y₁ a : HigherObj M.Carrier) (env : Fin d → HigherObj M.Carrier)
    (ht : WellScopedChoraTerm d t = true) :
    ChoraEvalTerm M (liftTerm 2 t) h a
        (choraPushEnv y₂ (choraPushEnv y₁ env)) =
      ChoraEvalTerm M t ht a env := by
  have h1 := choraEvalTerm_liftTerm_succ M 1 t y₂ a
    (choraPushEnv y₁ env) h
  rw [h1]
  exact origChoraEvalTerm_liftTerm_one_push M t
    (wellScoped_of_liftTerm_succ (d := d + 1) 1 h) y₁ a env ht

/-- `d` divides `m`. -/
def dividesF (d m : ChoraTerm) : ChoraFormula :=
  andF (stdNatF d) (andF (stdNatF m)
    (exNatF (mulF (liftTerm 1 d) (var 0) (liftTerm 1 m))))

theorem dividesF_wellScoped {d : ℕ} {a b : ChoraTerm}
    (ha : WellScopedChoraTerm d a = true) (hb : WellScopedChoraTerm d b = true) :
    WellScopedChora d 0 (dividesF a b) = true := by
  unfold dividesF
  apply andF_wellScoped
  · exact stdNatF_wellScoped ha
  apply andF_wellScoped
  · exact stdNatF_wellScoped hb
  apply exNatF_wellScoped
  exact mulF_wellScoped (wellScoped_liftTerm 1 ha)
    (wellScoped_var (d := d + 1) (by omega)) (wellScoped_liftTerm 1 hb)

theorem dividesF_noTr (a b : ChoraTerm) : noTr (dividesF a b) = true := by
  simp [dividesF, andF, exNatF, existsF, noTr, stdNatF_noTr, mulF_noTr]

theorem dividesF_len_le (a b : ChoraTerm) :
    (dividesF a b).len ≤
      1000 * ((encodeChoraTerm a).length + (encodeChoraTerm b).length) + 100000 := by
  have ha := stdNatF_len_le a
  have hb := stdNatF_len_le b
  have hm := mulF_len_le (liftTerm 1 a) (var 0) (liftTerm 1 b)
  have hla := liftTerm_len_le 1 a
  have hlb := liftTerm_len_le 1 b
  have hv := var_len 0
  have he := exNatF_len_le (mulF (liftTerm 1 a) (var 0) (liftTerm 1 b))
  have hsvar := stdNatF_len_le (var 0)
  rw [var_len 0] at hsvar
  simp only [dividesF, andF_len]
  omega

theorem dividesF_eval_nat (M : UniverseModel.{u})
    (trPred : HigherObj M.Carrier → HigherObj M.Carrier → Prop)
    {d : ℕ} (a b : ChoraTerm)
    (ha : WellScopedChoraTerm d a = true)
    (hb : WellScopedChoraTerm d b = true)
    (h : WellScopedChora d 0 (dividesF a b) = true)
    (x : HigherObj M.Carrier) (env : Fin d → HigherObj M.Carrier)
    (cEnv : Fin 0 → MetaClass M.Carrier) (av bv : ℕ)
    (hav : ChoraEvalTerm M a ha x env = baseObj M (M.natEmbed av))
    (hbv : ChoraEvalTerm M b hb x env = baseObj M (M.natEmbed bv)) :
    ChoraEvalWith M trPred (dividesF a b) h x env cEnv ↔ av ∣ bv := by
  have hEx : WellScopedChora (d + 1) 0
      (mulF (liftTerm 1 a) (var 0) (liftTerm 1 b)) = true := by
    have h1 : WellScopedChora d 0
        (andF (stdNatF a) (andF (stdNatF b)
          (exNatF (mulF (liftTerm 1 a) (var 0) (liftTerm 1 b))))) = true := h
    have h2 := (Bool.and_eq_true _ _).mp h1
    have h3 := (Bool.and_eq_true _ _).mp h2.2
    have h4 : WellScopedChora (d + 1) 0
        (andF (stdNatF (var 0))
          (mulF (liftTerm 1 a) (var 0) (liftTerm 1 b))) = true := h3.2
    exact (Bool.and_eq_true _ _).mp h4 |>.2
  let hBody : WellScopedChora d 0
      (andF (stdNatF a) (andF (stdNatF b)
        (exNatF (mulF (liftTerm 1 a) (var 0) (liftTerm 1 b))))) = true := h
  unfold dividesF
  rw [andF_eval M trPred (stdNatF a) _ hBody]
  constructor
  · rintro ⟨hstdA, hrest⟩
    rw [andF_eval M trPred (stdNatF b) _ ((Bool.and_eq_true _ _).mp hBody).2] at hrest
    rcases hrest with ⟨hstdB, hex⟩
    have hex' := (exNatF_eval M trPred
      (mulF (liftTerm 1 a) (var 0) (liftTerm 1 b)) hEx _ x env cEnv).1 hex
    rcases hex' with ⟨q, hq⟩
    have hla : ChoraEvalTerm M (liftTerm 1 a)
        (wellScoped_liftTerm 1 ha) x (choraPushEnv (baseObj M (M.natEmbed q)) env) =
          baseObj M (M.natEmbed av) := by
      rw [origChoraEvalTerm_liftTerm_one_push M a (wellScoped_liftTerm 1 ha)
        (baseObj M (M.natEmbed q)) x env ha, hav]
    have hlb : ChoraEvalTerm M (liftTerm 1 b)
        (wellScoped_liftTerm 1 hb) x (choraPushEnv (baseObj M (M.natEmbed q)) env) =
          baseObj M (M.natEmbed bv) := by
      rw [origChoraEvalTerm_liftTerm_one_push M b (wellScoped_liftTerm 1 hb)
        (baseObj M (M.natEmbed q)) x env hb, hbv]
    have hqvar : ChoraEvalTerm M (var 0)
        (wellScoped_var (d := d + 1) (by omega)) x
          (choraPushEnv (baseObj M (M.natEmbed q)) env) =
        baseObj M (M.natEmbed q) := by
      simp [choraEvalTerm_var_zero]
    have hmul := (mulF_eval_nat M trPred (liftTerm 1 a) (var 0) (liftTerm 1 b)
      (wellScoped_liftTerm 1 ha) (wellScoped_var (d := d + 1) (by omega))
      (wellScoped_liftTerm 1 hb) hEx x _ cEnv av q bv hla hqvar hlb).1 hq
    exact ⟨q, hmul.symm⟩
  · rintro ⟨q, hqMul⟩
    constructor
    · rw [stdNatF_eval_auto M trPred a
        ((Bool.and_eq_true _ _).mp hBody).1 x env cEnv]
      exact ⟨av, hav⟩
    rw [andF_eval M trPred (stdNatF b) _ ((Bool.and_eq_true _ _).mp hBody).2]
    constructor
    · rw [stdNatF_eval_auto M trPred b
        ((Bool.and_eq_true _ _).mp
          ((Bool.and_eq_true _ _).mp hBody).2).1 x env cEnv]
      exact ⟨bv, hbv⟩
    rw [exNatF_eval M trPred
      (mulF (liftTerm 1 a) (var 0) (liftTerm 1 b)) hEx _ x env cEnv]
    refine ⟨q, ?_⟩
    have hla : ChoraEvalTerm M (liftTerm 1 a)
        (wellScoped_liftTerm 1 ha) x (choraPushEnv (baseObj M (M.natEmbed q)) env) =
          baseObj M (M.natEmbed av) := by
      rw [origChoraEvalTerm_liftTerm_one_push M a (wellScoped_liftTerm 1 ha)
        (baseObj M (M.natEmbed q)) x env ha, hav]
    have hlb : ChoraEvalTerm M (liftTerm 1 b)
        (wellScoped_liftTerm 1 hb) x (choraPushEnv (baseObj M (M.natEmbed q)) env) =
          baseObj M (M.natEmbed bv) := by
      rw [origChoraEvalTerm_liftTerm_one_push M b (wellScoped_liftTerm 1 hb)
        (baseObj M (M.natEmbed q)) x env hb, hbv]
    have hqvar : ChoraEvalTerm M (var 0)
        (wellScoped_var (d := d + 1) (by omega)) x
          (choraPushEnv (baseObj M (M.natEmbed q)) env) =
        baseObj M (M.natEmbed q) := by
      simp [choraEvalTerm_var_zero]
    exact (mulF_eval_nat M trPred (liftTerm 1 a) (var 0) (liftTerm 1 b)
      (wellScoped_liftTerm 1 ha) (wellScoped_var (d := d + 1) (by omega))
      (wellScoped_liftTerm 1 hb) hEx x _ cEnv av q bv hla hqvar hlb).2 hqMul.symm

/-- The first variable is a natural number strictly above `1`. -/
def oneLtF (p : ChoraTerm) : ChoraFormula :=
  exNatF (andF (constNatF 1 (var 0)) (natLtF (var 0) (liftTerm 1 p)))

theorem oneLtF_wellScoped {d : ℕ} {p : ChoraTerm}
    (hp : WellScopedChoraTerm d p = true) :
    WellScopedChora d 0 (oneLtF p) = true := by
  unfold oneLtF
  apply exNatF_wellScoped
  apply andF_wellScoped
  · exact constNatF_wellScoped 1 (d := d + 1)
      (wellScoped_var (d := d + 1) (by omega))
  · exact natLtF_wellScoped (wellScoped_var (d := d + 1) (by omega))
      (wellScoped_liftTerm 1 hp)

theorem oneLtF_noTr (p : ChoraTerm) : noTr (oneLtF p) = true := by
  simp [oneLtF, exNatF, andF, existsF, noTr, constNatF_noTr, natLtF_noTr,
    stdNatF_noTr]

theorem oneLtF_len_le (p : ChoraTerm) :
    (oneLtF p).len ≤ 100 * (encodeChoraTerm p).length + 10000 := by
  have hc := constNatF_len_le 1 (var 0)
  have hn := natLtF_len (var 0) (liftTerm 1 p)
  have hv := var_len 0
  have hl := liftTerm_len_le 1 p
  have hs := stdNatF_len_le (var 0)
  rw [var_len 0] at hc hn hs
  have he := exNatF_len_le (andF (constNatF 1 (var 0))
    (natLtF (var 0) (liftTerm 1 p)))
  simp only [oneLtF, andF_len] at he ⊢
  omega

theorem oneLtF_eval_nat (M : UniverseModel.{u})
    (trPred : HigherObj M.Carrier → HigherObj M.Carrier → Prop)
    {d : ℕ} (p : ChoraTerm) (hp : WellScopedChoraTerm d p = true)
    (h : WellScopedChora d 0 (oneLtF p) = true)
    (x : HigherObj M.Carrier) (env : Fin d → HigherObj M.Carrier)
    (cEnv : Fin 0 → MetaClass M.Carrier) (pv : ℕ)
    (hpv : ChoraEvalTerm M p hp x env = baseObj M (M.natEmbed pv)) :
    ChoraEvalWith M trPred (oneLtF p) h x env cEnv ↔ 1 < pv := by
  let hφ : WellScopedChora (d + 1) 0
      (andF (constNatF 1 (var 0)) (natLtF (var 0) (liftTerm 1 p))) = true := h
  unfold oneLtF
  rw [exNatF_eval M trPred
    (andF (constNatF 1 (var 0)) (natLtF (var 0) (liftTerm 1 p))) hφ h x env cEnv]
  constructor
  · rintro ⟨c, hc⟩
    rw [andF_eval M trPred (constNatF 1 (var 0)) _ hφ] at hc
    have hc1 := (constNatF_eval_auto M trPred 1 (var 0)
      ((Bool.and_eq_true _ _).mp hφ).1 x _ cEnv).1 hc.1
    have hcEq : c = 1 := by
      have hce : baseObj M (M.natEmbed c) = baseObj M (M.natEmbed 1) := by
        simpa [choraEvalTerm_var_zero M (baseObj M (M.natEmbed c)) x env
          (wellScoped_var (d := d + 1) (by omega))] using hc1
      exact M.natEmbed_inj (baseObj_injective M hce)
    subst hcEq
    let hLt : WellScopedChora (d + 1) 0
        (natLtF (var 0) (liftTerm 1 p)) = true :=
      natLtF_wellScoped (wellScoped_var (d := d + 1) (by omega))
        (wellScoped_liftTerm 1 hp)
    have hlt := (natLtF_eval_nat M trPred (var 0) (liftTerm 1 p) hLt
      (wellScoped_var (d := d + 1) (by omega))
      (wellScoped_liftTerm 1 hp) x _ cEnv 1 pv
      (by simp [choraEvalTerm_var_zero])
      (by
        rw [origChoraEvalTerm_liftTerm_one_push M p (wellScoped_liftTerm 1 hp)
          (baseObj M (M.natEmbed 1)) x env hp, hpv])).1 hc.2
    exact hlt
  · intro hlt
    refine ⟨1, ?_⟩
    rw [andF_eval M trPred (constNatF 1 (var 0)) _ hφ]
    constructor
    · rw [constNatF_eval_auto M trPred 1 (var 0)
        ((Bool.and_eq_true _ _).mp hφ).1 x _ cEnv]
      simp [choraEvalTerm_var_zero]
    · let hLt : WellScopedChora (d + 1) 0
        (natLtF (var 0) (liftTerm 1 p)) = true :=
        natLtF_wellScoped (wellScoped_var (d := d + 1) (by omega))
          (wellScoped_liftTerm 1 hp)
      exact (natLtF_eval_nat M trPred (var 0) (liftTerm 1 p) hLt
        (wellScoped_var (d := d + 1) (by omega))
        (wellScoped_liftTerm 1 hp) x _ cEnv 1 pv
        (by simp [choraEvalTerm_var_zero])
        (by
          rw [origChoraEvalTerm_liftTerm_one_push M p (wellScoped_liftTerm 1 hp)
            (baseObj M (M.natEmbed 1)) x env hp, hpv])).2 hlt

/-- At an environment with a preceding variable, the preceding variable equals `1`. -/
def prevEqOneF : ChoraFormula :=
  exNatF (andF (constNatF 1 (var 0)) (.e (var 1) (var 0)))

theorem prevEqOneF_wellScoped (d : ℕ) :
    WellScopedChora (d + 1) 0 prevEqOneF = true := by
  unfold prevEqOneF
  apply exNatF_wellScoped
  apply andF_wellScoped
  · exact constNatF_wellScoped 1 (d := d + 2)
      (wellScoped_var (d := d + 2) (by omega))
  · exact eqF_wellScoped (wellScoped_var (d := d + 2) (k := 1) (by omega))
      (wellScoped_var (d := d + 2) (k := 0) (by omega))

theorem prevEqOneF_noTr : noTr prevEqOneF = true := by
  simp [prevEqOneF, exNatF, andF, existsF, noTr, constNatF_noTr, stdNatF_noTr]

theorem prevEqOneF_len_le : prevEqOneF.len ≤ 10000 := by
  have hc := constNatF_len_le 1 (var 0)
  have hv0 := var_len 0
  have hv1 := var_len 1
  rw [hv0] at hc
  have hs := stdNatF_len_le (var 0)
  rw [hv0] at hs
  have heq := eqF_len (var 1) (var 0)
  simp only [prevEqOneF, exNatF, existsF_len, andF_len]
  omega

theorem prevEqOneF_eval (M : UniverseModel.{u})
    (trPred : HigherObj M.Carrier → HigherObj M.Carrier → Prop)
    (d : ℕ) (h : WellScopedChora (d + 1) 0 prevEqOneF = true)
    (x : HigherObj M.Carrier) (env : Fin (d + 1) → HigherObj M.Carrier)
    (cEnv : Fin 0 → MetaClass M.Carrier) :
    ChoraEvalWith M trPred prevEqOneF h x env cEnv ↔
      ChoraEvalTerm M (var 0) (wellScoped_var (d := d + 1) (by omega)) x env =
        baseObj M (M.natEmbed 1) := by
  let hφ : WellScopedChora (d + 2) 0
      (andF (constNatF 1 (var 0)) (.e (var 1) (var 0))) = true := h
  unfold prevEqOneF
  rw [exNatF_eval M trPred
    (andF (constNatF 1 (var 0)) (.e (var 1) (var 0))) hφ h x env cEnv]
  constructor
  · rintro ⟨c, hc⟩
    rw [andF_eval M trPred (constNatF 1 (var 0)) _ hφ] at hc
    have hc1 := (constNatF_eval_auto M trPred 1 (var 0)
      ((Bool.and_eq_true _ _).mp hφ).1 x _ cEnv).1 hc.1
    have hcEq : c = 1 := by
      have hce : baseObj M (M.natEmbed c) = baseObj M (M.natEmbed 1) := by
        simpa [choraEvalTerm_var_zero M (baseObj M (M.natEmbed c)) x env
          (wellScoped_var (d := d + 2) (by omega))] using hc1
      exact M.natEmbed_inj (baseObj_injective M hce)
    subst hcEq
    have heq := hc.2
    simp only [ChoraEvalWith] at heq
    simpa [choraEvalTerm_var_zero, choraEvalTerm_var_succ_auto
      M (baseObj M (M.natEmbed 1)) x env
      (wellScoped_var (d := d + 2) (k := 1) (by omega))] using heq
  · intro hprev
    refine ⟨1, ?_⟩
    rw [andF_eval M trPred (constNatF 1 (var 0)) _ hφ]
    constructor
    · rw [constNatF_eval_auto M trPred 1 (var 0)
        ((Bool.and_eq_true _ _).mp hφ).1 x _ cEnv]
      simp [choraEvalTerm_var_zero]
    · simp only [ChoraEvalWith]
      simpa [choraEvalTerm_var_zero, choraEvalTerm_var_succ_auto
        M (baseObj M (M.natEmbed 1)) x env
        (wellScoped_var (d := d + 2) (k := 1) (by omega))] using hprev

/-- `p` is a natural prime number. -/
def isPrimeF (p : ChoraTerm) : ChoraFormula :=
  andF (stdNatF p)
    (andF (oneLtF p)
      (allNatF (impF (dividesF (var 0) (liftTerm 1 p))
        (orF prevEqOneF (.e (var 0) (liftTerm 1 p))))))

theorem isPrimeF_wellScoped {d : ℕ} {p : ChoraTerm}
    (hp : WellScopedChoraTerm d p = true) :
    WellScopedChora d 0 (isPrimeF p) = true := by
  unfold isPrimeF
  apply andF_wellScoped
  · exact stdNatF_wellScoped hp
  apply andF_wellScoped
  · exact oneLtF_wellScoped hp
  apply allNatF_wellScoped
  apply impF_wellScoped
  · exact dividesF_wellScoped (wellScoped_var (d := d + 1) (by omega))
      (wellScoped_liftTerm 1 hp)
  · apply orF_wellScoped
    · exact prevEqOneF_wellScoped d
    · exact eqF_wellScoped (wellScoped_var (d := d + 1) (by omega))
        (wellScoped_liftTerm 1 hp)

theorem isPrimeF_noTr (p : ChoraTerm) : noTr (isPrimeF p) = true := by
  unfold isPrimeF
  simp [andF, allNatF, impF, forallF, orF, noTr, stdNatF_noTr,
    oneLtF_noTr, dividesF_noTr, prevEqOneF_noTr]

theorem isPrimeF_len_le (p : ChoraTerm) :
    (isPrimeF p).len ≤
      10000 * (encodeChoraTerm p).length + 1000000 := by
  have hs := stdNatF_len_le p
  have ho := oneLtF_len_le p
  have hd := dividesF_len_le (var 0) (liftTerm 1 p)
  have hv := var_len 0
  have hl := liftTerm_len_le 1 p
  have hdv := dividesF_len_le (var 0) (liftTerm 1 p)
  have hprev := prevEqOneF_len_le
  have heq := eqF_len (var 0) (liftTerm 1 p)
  have hor := orF_len prevEqOneF (.e (var 0) (liftTerm 1 p))
  have himp := impF_len (dividesF (var 0) (liftTerm 1 p))
    (orF prevEqOneF (.e (var 0) (liftTerm 1 p)))
  have hstdvar := stdNatF_len_le (var 0)
  rw [hv] at hstdvar
  have hall := allNatF_len_le (impF (dividesF (var 0) (liftTerm 1 p))
    (orF prevEqOneF (.e (var 0) (liftTerm 1 p))))
  simp only [isPrimeF, andF_len]
  omega

theorem isPrimeF_eval_nat (M : UniverseModel.{u})
    (trPred : HigherObj M.Carrier → HigherObj M.Carrier → Prop)
    {d : ℕ} (p : ChoraTerm) (hp : WellScopedChoraTerm d p = true)
    (h : WellScopedChora d 0 (isPrimeF p) = true)
    (x : HigherObj M.Carrier) (env : Fin d → HigherObj M.Carrier)
    (cEnv : Fin 0 → MetaClass M.Carrier) (pv : ℕ)
    (hpv : ChoraEvalTerm M p hp x env = baseObj M (M.natEmbed pv)) :
    ChoraEvalWith M trPred (isPrimeF p) h x env cEnv ↔ Nat.Prime pv := by
  let hBody : WellScopedChora d 0
      (andF (stdNatF p)
        (andF (oneLtF p)
          (allNatF (impF (dividesF (var 0) (liftTerm 1 p))
            (orF prevEqOneF (.e (var 0) (liftTerm 1 p))))))) = true := h
  have hOneWS : WellScopedChora d 0 (oneLtF p) = true :=
    ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp hBody).2).1
  have hAllWS : WellScopedChora d 0
      (allNatF (impF (dividesF (var 0) (liftTerm 1 p))
        (orF prevEqOneF (.e (var 0) (liftTerm 1 p))))) = true :=
    ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp hBody).2).2
  let hAllBody : WellScopedChora (d + 1) 0
      (impF (dividesF (var 0) (liftTerm 1 p))
        (orF prevEqOneF (.e (var 0) (liftTerm 1 p)))) = true := hAllWS
  let hDivWS : WellScopedChora (d + 1) 0
      (dividesF (var 0) (liftTerm 1 p)) = true :=
    dividesF_wellScoped (wellScoped_var (d := d + 1) (by omega))
      (wellScoped_liftTerm 1 hp)
  let hOrWS : WellScopedChora (d + 1) 0
      (orF prevEqOneF (.e (var 0) (liftTerm 1 p))) = true :=
    orF_wellScoped (prevEqOneF_wellScoped d)
      (eqF_wellScoped (wellScoped_var (d := d + 1) (by omega))
        (wellScoped_liftTerm 1 hp))
  have hDivIff : ∀ q : ℕ,
      ChoraEvalWith M trPred (dividesF (var 0) (liftTerm 1 p)) hDivWS x
          (choraPushEnv (baseObj M (M.natEmbed q)) env) cEnv ↔ q ∣ pv := by
    intro q
    exact dividesF_eval_nat M trPred (var 0) (liftTerm 1 p)
      (wellScoped_var (d := d + 1) (by omega))
      (wellScoped_liftTerm 1 hp) hDivWS x _ cEnv q pv
      (by simp [choraEvalTerm_var_zero])
      (by
        rw [origChoraEvalTerm_liftTerm_one_push M p (wellScoped_liftTerm 1 hp)
          (baseObj M (M.natEmbed q)) x env hp, hpv])
  have hPrevIff : ∀ q : ℕ,
      ChoraEvalWith M trPred prevEqOneF (prevEqOneF_wellScoped d) x
          (choraPushEnv (baseObj M (M.natEmbed q)) env) cEnv ↔ q = 1 := by
    intro q
    rw [prevEqOneF_eval M trPred d (prevEqOneF_wellScoped d) x _ cEnv]
    simp only [choraEvalTerm_var_zero]
    constructor
    · intro heq
      exact M.natEmbed_inj (baseObj_injective M heq)
    · intro hq
      subst hq
      rfl
  have hEqIff : ∀ q : ℕ,
      ChoraEvalWith M trPred (.e (var 0) (liftTerm 1 p))
          (eqF_wellScoped (wellScoped_var (d := d + 1) (by omega))
            (wellScoped_liftTerm 1 hp)) x
          (choraPushEnv (baseObj M (M.natEmbed q)) env) cEnv ↔ q = pv := by
    intro q
    simp only [ChoraEvalWith]
    rw [choraEvalTerm_var_zero M (baseObj M (M.natEmbed q)) x env
      (wellScoped_var (d := d + 1) (by omega))]
    rw [origChoraEvalTerm_liftTerm_one_push M p (wellScoped_liftTerm 1 hp)
      (baseObj M (M.natEmbed q)) x env hp, hpv]
    constructor
    · intro heq
      exact M.natEmbed_inj (baseObj_injective M heq)
    · intro hq
      subst hq
      rfl
  have hOrIff : ∀ q : ℕ,
      ChoraEvalWith M trPred (orF prevEqOneF (.e (var 0) (liftTerm 1 p))) hOrWS x
          (choraPushEnv (baseObj M (M.natEmbed q)) env) cEnv ↔
        q = 1 ∨ q = pv := by
    intro q
    rw [orF_eval_proofs M trPred prevEqOneF (.e (var 0) (liftTerm 1 p))
      (prevEqOneF_wellScoped d)
      (eqF_wellScoped (wellScoped_var (d := d + 1) (by omega))
        (wellScoped_liftTerm 1 hp)) hOrWS]
    exact or_congr (hPrevIff q) (hEqIff q)
  have hAllSem : (∀ q : ℕ, ChoraEvalWith M trPred
      (impF (dividesF (var 0) (liftTerm 1 p))
        (orF prevEqOneF (.e (var 0) (liftTerm 1 p)))) hAllBody x
        (choraPushEnv (baseObj M (M.natEmbed q)) env) cEnv) ↔
      ∀ q : ℕ, q ∣ pv → q = 1 ∨ q = pv := by
    constructor
    · intro hall q hq
      have hImp := (impF_eval_proofs M trPred
        (dividesF (var 0) (liftTerm 1 p))
        (orF prevEqOneF (.e (var 0) (liftTerm 1 p)))
        hDivWS hOrWS hAllBody x _ cEnv).1 (hall q)
      exact (hOrIff q).1 (hImp ((hDivIff q).2 hq))
    · intro hs q
      exact (impF_eval_proofs M trPred
        (dividesF (var 0) (liftTerm 1 p))
        (orF prevEqOneF (.e (var 0) (liftTerm 1 p)))
        hDivWS hOrWS hAllBody x _ cEnv).2 (fun hdiv => by
          have hq := hs q ((hDivIff q).1 hdiv)
          exact (hOrIff q).2 hq)
  unfold isPrimeF
  rw [andF_eval_proofs M trPred (stdNatF p)
    (andF (oneLtF p)
      (allNatF (impF (dividesF (var 0) (liftTerm 1 p))
        (orF prevEqOneF (.e (var 0) (liftTerm 1 p))))))
    (stdNatF_wellScoped hp) (andF_wellScoped hOneWS hAllWS) hBody]
  constructor
  · rintro ⟨_, hRest⟩
    have hRest' := (andF_eval_proofs M trPred (oneLtF p) _
      hOneWS hAllWS (andF_wellScoped hOneWS hAllWS) x env cEnv).1 hRest
    rcases hRest' with ⟨h1, h2⟩
    have hlt := (oneLtF_eval_nat M trPred p hp hOneWS x env cEnv pv hpv).1 h1
    have hall := (allNatF_eval M trPred _ hAllBody hAllWS x env cEnv).1 h2
    have hsem := hAllSem.1 hall
    rw [Nat.prime_def]
    exact ⟨by omega, hsem⟩
  · intro hPrime
    rw [Nat.prime_def] at hPrime
    rcases hPrime with ⟨h2, hforall⟩
    constructor
    · rw [stdNatF_eval_auto M trPred p (stdNatF_wellScoped hp) x env cEnv]
      exact ⟨pv, hpv⟩
    apply (andF_eval_proofs M trPred (oneLtF p) _
      hOneWS hAllWS (andF_wellScoped hOneWS hAllWS) x env cEnv).2
    constructor
    · exact (oneLtF_eval_nat M trPred p hp hOneWS x env cEnv pv hpv).2 (by omega)
    · rw [allNatF_eval M trPred _ hAllBody hAllWS x env cEnv]
      exact hAllSem.2 (by
        intro q hq
        exact hforall q hq)

/-- `p` is the least prime divisor of `m` (for `m ≥ 2`). -/
def minFacF (m p : ChoraTerm) : ChoraFormula :=
  andF (stdNatF m)
    (andF (stdNatF p)
      (andF (isPrimeF p)
        (andF (dividesF p m)
          (allNatF (impF (andF (isPrimeF (var 0))
            (dividesF (var 0) (liftTerm 1 m)))
            (natLeF (liftTerm 1 p) (var 0)))))))

theorem minFacF_wellScoped {d : ℕ} {m p : ChoraTerm}
    (hm : WellScopedChoraTerm d m = true)
    (hp : WellScopedChoraTerm d p = true) :
    WellScopedChora d 0 (minFacF m p) = true := by
  unfold minFacF
  apply andF_wellScoped
  · exact stdNatF_wellScoped hm
  apply andF_wellScoped
  · exact stdNatF_wellScoped hp
  apply andF_wellScoped
  · exact isPrimeF_wellScoped hp
  apply andF_wellScoped
  · exact dividesF_wellScoped hp hm
  apply allNatF_wellScoped
  apply impF_wellScoped
  · apply andF_wellScoped
    · exact isPrimeF_wellScoped (wellScoped_var (d := d + 1) (by omega))
    · exact dividesF_wellScoped (wellScoped_var (d := d + 1) (by omega))
        (wellScoped_liftTerm 1 hm)
  · exact natLeF_wellScoped (wellScoped_liftTerm 1 hp)
      (wellScoped_var (d := d + 1) (by omega))

theorem minFacF_noTr (m p : ChoraTerm) : noTr (minFacF m p) = true := by
  unfold minFacF
  simp [andF, allNatF, impF, forallF, noTr, stdNatF_noTr, isPrimeF_noTr,
    dividesF_noTr, natLeF_noTr]

theorem minFacF_len_le (m p : ChoraTerm) :
    (minFacF m p).len ≤
      100000 * ((encodeChoraTerm m).length + (encodeChoraTerm p).length) + 10000000 := by
  have hsm := stdNatF_len_le m
  have hsp := stdNatF_len_le p
  have hip := isPrimeF_len_le p
  have hdiv := dividesF_len_le p m
  have hv := var_len 0
  have hlm := liftTerm_len_le 1 m
  have hlp := liftTerm_len_le 1 p
  have hipv := isPrimeF_len_le (var 0)
  rw [hv] at hipv
  have hdivv := dividesF_len_le (var 0) (liftTerm 1 m)
  have hle := natLeF_len_le (liftTerm 1 p) (var 0)
  rw [hv] at hdivv hle
  have hante := andF_len (isPrimeF (var 0))
    (dividesF (var 0) (liftTerm 1 m))
  have himp := impF_len
    (andF (isPrimeF (var 0)) (dividesF (var 0) (liftTerm 1 m)))
    (natLeF (liftTerm 1 p) (var 0))
  have hstdvar := stdNatF_len_le (var 0)
  rw [hv] at hstdvar
  have hall := allNatF_len_le
    (impF (andF (isPrimeF (var 0)) (dividesF (var 0) (liftTerm 1 m)))
      (natLeF (liftTerm 1 p) (var 0)))
  simp only [minFacF, andF_len]
  omega

theorem minFacF_eval_nat (M : UniverseModel.{u})
    (trPred : HigherObj M.Carrier → HigherObj M.Carrier → Prop)
    {d : ℕ} (m p : ChoraTerm)
    (hm : WellScopedChoraTerm d m = true)
    (hp : WellScopedChoraTerm d p = true)
    (h : WellScopedChora d 0 (minFacF m p) = true)
    (x : HigherObj M.Carrier) (env : Fin d → HigherObj M.Carrier)
    (cEnv : Fin 0 → MetaClass M.Carrier) (mv pv : ℕ)
    (hmv : ChoraEvalTerm M m hm x env = baseObj M (M.natEmbed mv))
    (hpv : ChoraEvalTerm M p hp x env = baseObj M (M.natEmbed pv))
    (hm2 : 2 ≤ mv) :
    ChoraEvalWith M trPred (minFacF m p) h x env cEnv ↔ pv = Nat.minFac mv := by
  let hBody : WellScopedChora d 0
      (andF (stdNatF m)
        (andF (stdNatF p)
          (andF (isPrimeF p)
            (andF (dividesF p m)
              (allNatF (impF (andF (isPrimeF (var 0))
                (dividesF (var 0) (liftTerm 1 m)))
                (natLeF (liftTerm 1 p) (var 0)))))))) = true := h
  have hRest1WS : WellScopedChora d 0
      (andF (stdNatF p)
        (andF (isPrimeF p)
          (andF (dividesF p m)
            (allNatF (impF (andF (isPrimeF (var 0))
              (dividesF (var 0) (liftTerm 1 m)))
              (natLeF (liftTerm 1 p) (var 0))))))) = true :=
    ((Bool.and_eq_true _ _).mp hBody).2
  have hRest2WS : WellScopedChora d 0
      (andF (isPrimeF p)
        (andF (dividesF p m)
          (allNatF (impF (andF (isPrimeF (var 0))
            (dividesF (var 0) (liftTerm 1 m)))
            (natLeF (liftTerm 1 p) (var 0)))))) = true :=
    ((Bool.and_eq_true _ _).mp hRest1WS).2
  have hRest3WS : WellScopedChora d 0
      (andF (dividesF p m)
        (allNatF (impF (andF (isPrimeF (var 0))
          (dividesF (var 0) (liftTerm 1 m)))
          (natLeF (liftTerm 1 p) (var 0))))) = true :=
    ((Bool.and_eq_true _ _).mp hRest2WS).2
  have hPrimeWS : WellScopedChora d 0 (isPrimeF p) = true :=
    ((Bool.and_eq_true _ _).mp hRest2WS).1
  have hDivWS : WellScopedChora d 0 (dividesF p m) = true :=
    ((Bool.and_eq_true _ _).mp hRest3WS).1
  have hAllWS : WellScopedChora d 0
      (allNatF (impF (andF (isPrimeF (var 0))
        (dividesF (var 0) (liftTerm 1 m)))
        (natLeF (liftTerm 1 p) (var 0)))) = true :=
    ((Bool.and_eq_true _ _).mp hRest3WS).2
  let hAllBody := allNatF_body_wellScoped (d := d)
    (φ := impF (andF (isPrimeF (var 0))
      (dividesF (var 0) (liftTerm 1 m)))
      (natLeF (liftTerm 1 p) (var 0))) hAllWS
  have hAnteWS : WellScopedChora (d + 1) 0
      (andF (isPrimeF (var 0))
        (dividesF (var 0) (liftTerm 1 m))) = true :=
    andF_wellScoped (isPrimeF_wellScoped (wellScoped_var (d := d + 1) (by omega)))
      (dividesF_wellScoped (wellScoped_var (d := d + 1) (by omega))
        (wellScoped_liftTerm 1 hm))
  have hLemWS : WellScopedChora (d + 1) 0
      (natLeF (liftTerm 1 p) (var 0)) = true :=
    natLeF_wellScoped (wellScoped_liftTerm 1 hp)
      (wellScoped_var (d := d + 1) (by omega))
  have hAllSem : (∀ q : ℕ,
      ChoraEvalWith M trPred
        (impF (andF (isPrimeF (var 0))
          (dividesF (var 0) (liftTerm 1 m)))
          (natLeF (liftTerm 1 p) (var 0))) hAllBody x
          (choraPushEnv (baseObj M (M.natEmbed q)) env) cEnv) ↔
      ∀ q : ℕ, Nat.Prime q → q ∣ mv → pv ≤ q := by
    constructor
    · intro hall q hq hd
      have hImp := (impF_eval_proofs M trPred
        (andF (isPrimeF (var 0)) (dividesF (var 0) (liftTerm 1 m)))
        (natLeF (liftTerm 1 p) (var 0)) hAnteWS hLemWS hAllBody x _ cEnv).1 (hall q)
      have hPrimeQ : ChoraEvalWith M trPred (isPrimeF (var 0))
          (isPrimeF_wellScoped (wellScoped_var (d := d + 1) (by omega))) x
            (choraPushEnv (baseObj M (M.natEmbed q)) env) cEnv :=
        (isPrimeF_eval_nat M trPred (var 0)
          (wellScoped_var (d := d + 1) (by omega))
          (isPrimeF_wellScoped (wellScoped_var (d := d + 1) (by omega))) x _ cEnv q
          (by simp [choraEvalTerm_var_zero])).2 hq
      have hDivQ : ChoraEvalWith M trPred (dividesF (var 0) (liftTerm 1 m))
          (dividesF_wellScoped (wellScoped_var (d := d + 1) (by omega))
            (wellScoped_liftTerm 1 hm)) x
            (choraPushEnv (baseObj M (M.natEmbed q)) env) cEnv :=
        (dividesF_eval_nat M trPred (var 0) (liftTerm 1 m)
          (wellScoped_var (d := d + 1) (by omega))
          (wellScoped_liftTerm 1 hm)
          (dividesF_wellScoped (wellScoped_var (d := d + 1) (by omega))
            (wellScoped_liftTerm 1 hm)) x _ cEnv q mv
          (by simp [choraEvalTerm_var_zero])
          (by
            rw [origChoraEvalTerm_liftTerm_one_push M m (wellScoped_liftTerm 1 hm)
              (baseObj M (M.natEmbed q)) x env hm, hmv])).2 hd
      have hAnte := (andF_eval_proofs M trPred (isPrimeF (var 0))
        (dividesF (var 0) (liftTerm 1 m))
        (isPrimeF_wellScoped (wellScoped_var (d := d + 1) (by omega)))
        (dividesF_wellScoped (wellScoped_var (d := d + 1) (by omega))
          (wellScoped_liftTerm 1 hm)) hAnteWS x _ cEnv).2 ⟨hPrimeQ, hDivQ⟩
      have hLe := hImp hAnte
      exact (natLeF_eval_nat M trPred (liftTerm 1 p) (var 0) hLemWS
        (wellScoped_liftTerm 1 hp)
        (wellScoped_var (d := d + 1) (by omega)) x _ cEnv pv q
        (by
          rw [origChoraEvalTerm_liftTerm_one_push M p (wellScoped_liftTerm 1 hp)
            (baseObj M (M.natEmbed q)) x env hp, hpv])
        (by simp [choraEvalTerm_var_zero])).1 hLe
    · intro hs q
      exact (impF_eval_proofs M trPred
        (andF (isPrimeF (var 0)) (dividesF (var 0) (liftTerm 1 m)))
        (natLeF (liftTerm 1 p) (var 0)) hAnteWS hLemWS hAllBody x _ cEnv).2
        (fun hAnte => by
          have hAnte' := (andF_eval_proofs M trPred (isPrimeF (var 0))
            (dividesF (var 0) (liftTerm 1 m))
            (isPrimeF_wellScoped (wellScoped_var (d := d + 1) (by omega)))
            (dividesF_wellScoped (wellScoped_var (d := d + 1) (by omega))
              (wellScoped_liftTerm 1 hm)) hAnteWS x _ cEnv).1 hAnte
          rcases hAnte' with ⟨hPrimeQ, hDivQ⟩
          have hq := (isPrimeF_eval_nat M trPred (var 0)
            (wellScoped_var (d := d + 1) (by omega))
            (isPrimeF_wellScoped (wellScoped_var (d := d + 1) (by omega))) x _ cEnv q
            (by simp [choraEvalTerm_var_zero])).1 hPrimeQ
          have hd := (dividesF_eval_nat M trPred (var 0) (liftTerm 1 m)
            (wellScoped_var (d := d + 1) (by omega))
            (wellScoped_liftTerm 1 hm)
            (dividesF_wellScoped (wellScoped_var (d := d + 1) (by omega))
              (wellScoped_liftTerm 1 hm)) x _ cEnv q mv
            (by simp [choraEvalTerm_var_zero])
            (by
              rw [origChoraEvalTerm_liftTerm_one_push M m (wellScoped_liftTerm 1 hm)
                (baseObj M (M.natEmbed q)) x env hm, hmv])).1 hDivQ
          exact (natLeF_eval_nat M trPred (liftTerm 1 p) (var 0) hLemWS
            (wellScoped_liftTerm 1 hp)
            (wellScoped_var (d := d + 1) (by omega)) x _ cEnv pv q
            (by
              rw [origChoraEvalTerm_liftTerm_one_push M p (wellScoped_liftTerm 1 hp)
                (baseObj M (M.natEmbed q)) x env hp, hpv])
            (by simp [choraEvalTerm_var_zero])).2 (hs q hq hd))
  unfold minFacF
  rw [andF_eval_proofs M trPred (stdNatF m) _
    (stdNatF_wellScoped hm) hRest1WS hBody]
  constructor
  · rintro ⟨_, hRest⟩
    have hRest1 := (andF_eval_proofs M trPred (stdNatF p) _
      (stdNatF_wellScoped hp) hRest2WS hRest1WS x env cEnv).1 hRest
    rcases hRest1 with ⟨_, hRest2⟩
    have hRest2' := (andF_eval_proofs M trPred (isPrimeF p) _
      hPrimeWS hRest3WS hRest2WS x env cEnv).1 hRest2
    rcases hRest2' with ⟨hP, hRest3⟩
    have hRest3' := (andF_eval_proofs M trPred (dividesF p m) _
      hDivWS hAllWS hRest3WS x env cEnv).1 hRest3
    rcases hRest3' with ⟨hD, hA⟩
    have hP' := (isPrimeF_eval_nat M trPred p hp hPrimeWS x env cEnv pv hpv).1 hP
    have hD' := (dividesF_eval_nat M trPred p m hp hm hDivWS x env cEnv pv mv hpv hmv).1 hD
    have hA' := (allNatF_eval M trPred
      (impF (andF (isPrimeF (var 0))
        (dividesF (var 0) (liftTerm 1 m)))
        (natLeF (liftTerm 1 p) (var 0)))
      hAllBody hAllWS x env cEnv).1 hA
    have hMinDvd : Nat.minFac mv ∣ mv := Nat.minFac_dvd mv
    have hMinPrime : Nat.Prime (Nat.minFac mv) := by
      apply Nat.minFac_prime
      omega
    have hle1 : pv ≤ Nat.minFac mv := (hAllSem.1 hA') (Nat.minFac mv) hMinPrime hMinDvd
    have hle2 : Nat.minFac mv ≤ pv := Nat.minFac_le_of_dvd hP'.two_le hD'
    omega
  · intro heq
    constructor
    · rw [stdNatF_eval_auto M trPred m (stdNatF_wellScoped hm) x env cEnv]
      exact ⟨mv, hmv⟩
    have hAndRest : ChoraEvalWith M trPred
        (andF (stdNatF p)
          (andF (isPrimeF p)
            (andF (dividesF p m)
              (allNatF (impF (andF (isPrimeF (var 0))
                (dividesF (var 0) (liftTerm 1 m)))
                (natLeF (liftTerm 1 p) (var 0))))))) hRest1WS x env cEnv := by
      rw [andF_eval_proofs M trPred (stdNatF p) _
        (stdNatF_wellScoped hp) hRest2WS hRest1WS x env cEnv]
      constructor
      · rw [stdNatF_eval_auto M trPred p (stdNatF_wellScoped hp) x env cEnv]
        exact ⟨pv, hpv⟩
      rw [andF_eval_proofs M trPred (isPrimeF p) _
        hPrimeWS hRest3WS hRest2WS x env cEnv]
      constructor
      · exact (isPrimeF_eval_nat M trPred p hp hPrimeWS x env cEnv pv hpv).2
          (by
            rw [heq]
            exact Nat.minFac_prime (by omega))
      rw [andF_eval_proofs M trPred (dividesF p m) _
        hDivWS hAllWS hRest3WS x env cEnv]
      constructor
      · exact (dividesF_eval_nat M trPred p m hp hm hDivWS x env cEnv pv mv hpv hmv).2
          (by rw [heq]; exact Nat.minFac_dvd mv)
      · rw [allNatF_eval M trPred
          (impF (andF (isPrimeF (var 0))
            (dividesF (var 0) (liftTerm 1 m)))
            (natLeF (liftTerm 1 p) (var 0)))
          hAllBody hAllWS x env cEnv]
        exact hAllSem.2 (by
          intro q hq hqdv
          rw [heq]
          exact Nat.minFac_le_of_dvd hq.two_le hqdv)
    exact hAndRest

/-- Membership of the pair of `a` and `b` in the class `T`. -/
def inPairF (a b T : ChoraTerm) : ChoraFormula :=
  existsF (andF (natPairF (liftTerm 1 a) (liftTerm 1 b) (var 0))
    (.m (var 0) (liftTerm 1 T)))

theorem inPairF_wellScoped {d : ℕ} {a b T : ChoraTerm}
    (ha : WellScopedChoraTerm d a = true)
    (hb : WellScopedChoraTerm d b = true)
    (hT : WellScopedChoraTerm d T = true) :
    WellScopedChora d 0 (inPairF a b T) = true := by
  unfold inPairF
  apply existsF_wellScoped
  apply andF_wellScoped
  · exact natPairF_wellScoped (wellScoped_liftTerm 1 ha)
      (wellScoped_liftTerm 1 hb) (wellScoped_var (d := d + 1) (by omega))
  · exact memF_wellScoped (wellScoped_var (d := d + 1) (by omega))
      (wellScoped_liftTerm 1 hT)

theorem inPairF_noTr (a b T : ChoraTerm) : noTr (inPairF a b T) = true := by
  unfold inPairF
  simp [existsF, andF, noTr, natPairF_noTr, memF_len, ChoraFormula.len,
    ChoraFormula.encode]

theorem inPairF_len_le (a b T : ChoraTerm) :
    (inPairF a b T).len ≤
      10000 * ((encodeChoraTerm a).length + (encodeChoraTerm b).length +
        (encodeChoraTerm T).length) + 1000000 := by
  have hp := natPairF_len_le (liftTerm 1 a) (liftTerm 1 b) (var 0)
  have ha := liftTerm_len_le 1 a
  have hb := liftTerm_len_le 1 b
  have hT := liftTerm_len_le 1 T
  have hv := var_len 0
  have hm := memF_len (var 0) (liftTerm 1 T)
  simp only [inPairF, existsF_len, andF_len]
  omega

theorem inPairF_eval (M : UniverseModel.{u})
    (trPred : HigherObj M.Carrier → HigherObj M.Carrier → Prop)
    {d : ℕ} (a b T : ChoraTerm)
    (ha : WellScopedChoraTerm d a = true)
    (hb : WellScopedChoraTerm d b = true)
    (hT : WellScopedChoraTerm d T = true)
    (h : WellScopedChora d 0 (inPairF a b T) = true)
    (x : HigherObj M.Carrier) (env : Fin d → HigherObj M.Carrier)
    (cEnv : Fin 0 → MetaClass M.Carrier) (av bv : ℕ)
    (Tval : HigherObj M.Carrier)
    (hav : ChoraEvalTerm M a ha x env = baseObj M (M.natEmbed av))
    (hbv : ChoraEvalTerm M b hb x env = baseObj M (M.natEmbed bv))
    (hTval : ChoraEvalTerm M T hT x env = Tval) :
    ChoraEvalWith M trPred (inPairF a b T) h x env cEnv ↔
      higherMem M (baseObj M (M.natEmbed (Nat.pair av bv))) Tval := by
  let hBody : WellScopedChora (d + 1) 0
      (andF (natPairF (liftTerm 1 a) (liftTerm 1 b) (var 0))
        (.m (var 0) (liftTerm 1 T))) = true := h
  have hNP : WellScopedChora (d + 1) 0
      (natPairF (liftTerm 1 a) (liftTerm 1 b) (var 0)) = true :=
    ((Bool.and_eq_true _ _).mp hBody).1
  have hMem : WellScopedChora (d + 1) 0
      (.m (var 0) (liftTerm 1 T)) = true :=
    ((Bool.and_eq_true _ _).mp hBody).2
  have hExists : WellScopedChora d 0
      (existsF (andF (natPairF (liftTerm 1 a) (liftTerm 1 b) (var 0))
        (.m (var 0) (liftTerm 1 T)))) = true := by
    simpa [inPairF] using h
  unfold inPairF
  rw [choraEvalWith_proof_irrel M trPred
    (existsF (andF (natPairF (liftTerm 1 a) (liftTerm 1 b) (var 0))
      (.m (var 0) (liftTerm 1 T)))) h hExists x env cEnv]
  rw [existsF_eval M trPred
    (andF (natPairF (liftTerm 1 a) (liftTerm 1 b) (var 0))
      (.m (var 0) (liftTerm 1 T))) hExists x env cEnv]
  constructor
  · rintro ⟨y, hy⟩
    have hy' := (andF_eval_proofs M trPred
      (natPairF (liftTerm 1 a) (liftTerm 1 b) (var 0))
      (.m (var 0) (liftTerm 1 T)) hNP hMem hBody x
      (choraPushEnv y env) cEnv).1 hy
    rcases hy' with ⟨hP, hM⟩
    have hPair := (natPairF_eval M trPred (liftTerm 1 a) (liftTerm 1 b) (var 0)
      (wellScoped_liftTerm 1 ha) (wellScoped_liftTerm 1 hb)
      (wellScoped_var (d := d + 1) (by omega)) hNP x
      (choraPushEnv y env) cEnv).1 hP
    rcases hPair with ⟨av', bv', pv, hav', hbv', hpv', hpair⟩
    have hLa : ChoraEvalTerm M (liftTerm 1 a) (wellScoped_liftTerm 1 ha) x
        (choraPushEnv y env) = baseObj M (M.natEmbed av) := by
      rw [origChoraEvalTerm_liftTerm_one_push M a (wellScoped_liftTerm 1 ha) y x env ha, hav]
    have hLb : ChoraEvalTerm M (liftTerm 1 b) (wellScoped_liftTerm 1 hb) x
        (choraPushEnv y env) = baseObj M (M.natEmbed bv) := by
      rw [origChoraEvalTerm_liftTerm_one_push M b (wellScoped_liftTerm 1 hb) y x env hb, hbv]
    have eav : av' = av := M.natEmbed_inj (baseObj_injective M (hav'.symm.trans hLa))
    have ebv : bv' = bv := M.natEmbed_inj (baseObj_injective M (hbv'.symm.trans hLb))
    have hyEq : y = baseObj M (M.natEmbed pv) := by
      have := hpv'
      simpa [choraEvalTerm_var_zero M y x env
        (wellScoped_var (d := d + 1) (by omega))] using this
    subst hyEq
    simp only [ChoraEvalWith] at hM
    have hTp : ChoraEvalTerm M (liftTerm 1 T) (wellScoped_liftTerm 1 hT) x
        (choraPushEnv (baseObj M (M.natEmbed pv)) env) = Tval := by
      rw [origChoraEvalTerm_liftTerm_one_push M T (wellScoped_liftTerm 1 hT)
        (baseObj M (M.natEmbed pv)) x env hT, hTval]
    rw [show ChoraEvalTerm M (var 0)
      (wellScoped_var (d := d + 1) (by omega)) x
      (choraPushEnv (baseObj M (M.natEmbed pv)) env) =
      baseObj M (M.natEmbed pv) by simp [choraEvalTerm_var_zero]] at hM
    rw [hTp] at hM
    have hEqPair : Nat.pair av bv = pv := by
      rw [← eav, ← ebv]
      exact hpair
    rw [hEqPair]
    exact hM
  · intro hmem
    refine ⟨baseObj M (M.natEmbed (Nat.pair av bv)), ?_⟩
    have hPair := (natPairF_eval_nat M trPred (liftTerm 1 a) (liftTerm 1 b) (var 0)
      (wellScoped_liftTerm 1 ha) (wellScoped_liftTerm 1 hb)
      (wellScoped_var (d := d + 1) (by omega)) hNP x
      (choraPushEnv (baseObj M (M.natEmbed (Nat.pair av bv))) env) cEnv
      av bv (Nat.pair av bv)
      (by
        rw [origChoraEvalTerm_liftTerm_one_push M a (wellScoped_liftTerm 1 ha)
          (baseObj M (M.natEmbed (Nat.pair av bv))) x env ha, hav])
      (by
        rw [origChoraEvalTerm_liftTerm_one_push M b (wellScoped_liftTerm 1 hb)
          (baseObj M (M.natEmbed (Nat.pair av bv))) x env hb, hbv])
      (by simp [choraEvalTerm_var_zero])).2 rfl
    have hMemEval : ChoraEvalWith M trPred (.m (var 0) (liftTerm 1 T)) hMem x
        (choraPushEnv (baseObj M (M.natEmbed (Nat.pair av bv))) env) cEnv := by
      simp only [ChoraEvalWith]
      rw [show ChoraEvalTerm M (var 0)
        (wellScoped_var (d := d + 1) (by omega)) x
        (choraPushEnv (baseObj M (M.natEmbed (Nat.pair av bv))) env) =
        baseObj M (M.natEmbed (Nat.pair av bv)) by simp [choraEvalTerm_var_zero]]
      rw [show ChoraEvalTerm M (liftTerm 1 T) (wellScoped_liftTerm 1 hT) x
        (choraPushEnv (baseObj M (M.natEmbed (Nat.pair av bv))) env) = Tval by
          rw [origChoraEvalTerm_liftTerm_one_push M T (wellScoped_liftTerm 1 hT)
            (baseObj M (M.natEmbed (Nat.pair av bv))) x env hT, hTval]]
      exact hmem
    exact (andF_eval_proofs M trPred
      (natPairF (liftTerm 1 a) (liftTerm 1 b) (var 0))
      (.m (var 0) (liftTerm 1 T)) hNP hMem hBody x
      (choraPushEnv (baseObj M (M.natEmbed (Nat.pair av bv))) env) cEnv).2
      ⟨hPair, hMemEval⟩

/-- Base case of the least power-closure: the pair `(0, 1)` belongs to `T`. -/
def powRuleBaseF (T : ChoraTerm) : ChoraFormula :=
  exNatF (exNatF (andF (zeroF (var 1))
    (andF (constNatF 1 (var 0))
      (inPairF (var 1) (var 0) (liftTerm 2 T)))))

/-- The consequent of the power step: `(j+1, b*v)` belongs to `T`. -/
def powStepConseqF (b j v T : ChoraTerm) : ChoraFormula :=
  exNatF (exNatF (andF (succF (liftTerm 2 j) (var 1))
    (andF (mulF (liftTerm 2 b) (liftTerm 2 v) (var 0))
      (inPairF (var 1) (var 0) (liftTerm 2 T)))))

/-- The power step: membership of `(j,v)` in `T` implies membership of
`(j+1,b*v)` in `T`, for `j < e`. -/
def powRuleStepF (b e T : ChoraTerm) : ChoraFormula :=
  allNatF (allNatF (impF
    (andF (natLtF (var 1) (liftTerm 2 e))
      (inPairF (var 1) (var 0) (liftTerm 2 T)))
    (powStepConseqF (liftTerm 2 b) (var 1) (var 0) (liftTerm 2 T))))

/-- The power-closure implication inside the single universal closure. -/
def powImpF (b e r : ChoraTerm) : ChoraFormula :=
  impF (andF (powRuleBaseF (var 0)) (powRuleStepF b e (var 0)))
    (inPairF e r (var 0))

/-- The inner `r`-natural and closure part of `powF`. -/
def powRest2F (b e r : ChoraTerm) : ChoraFormula :=
  andF (stdNatF r)
    (forallF (powImpF (liftTerm 1 b) (liftTerm 1 e) (liftTerm 1 r)))

/-- The `e`-natural and inner closure part of `powF`. -/
def powRest1F (b e r : ChoraTerm) : ChoraFormula :=
  andF (stdNatF e) (powRest2F b e r)

/-- The defining least-closure formula for `r = b ^ e`. -/
def powF (b e r : ChoraTerm) : ChoraFormula :=
  andF (stdNatF b) (powRest1F b e r)
theorem powRuleBaseF_wellScoped {d : ℕ} {T : ChoraTerm}
    (hT : WellScopedChoraTerm d T = true) :
    WellScopedChora d 0 (powRuleBaseF T) = true := by
  unfold powRuleBaseF
  apply exNatF_wellScoped
  apply exNatF_wellScoped
  apply andF_wellScoped
  · exact zeroF_wellScoped (wellScoped_var (d := d + 2) (k := 1) (by omega))
  apply andF_wellScoped
  · exact constNatF_wellScoped 1 (d := d + 2)
      (wellScoped_var (d := d + 2) (k := 0) (by omega))
  · exact inPairF_wellScoped
      (wellScoped_var (d := d + 2) (k := 1) (by omega))
      (wellScoped_var (d := d + 2) (k := 0) (by omega))
      (wellScoped_liftTerm 2 hT)

theorem powStepConseqF_wellScoped {d : ℕ} {b j v T : ChoraTerm}
    (hb : WellScopedChoraTerm d b = true)
    (hj : WellScopedChoraTerm d j = true)
    (hv : WellScopedChoraTerm d v = true)
    (hT : WellScopedChoraTerm d T = true) :
    WellScopedChora d 0 (powStepConseqF b j v T) = true := by
  unfold powStepConseqF
  apply exNatF_wellScoped
  apply exNatF_wellScoped
  apply andF_wellScoped
  · exact succF_wellScoped (wellScoped_liftTerm 2 hj)
      (wellScoped_var (d := d + 2) (k := 1) (by omega))
  apply andF_wellScoped
  · exact mulF_wellScoped (wellScoped_liftTerm 2 hb)
      (wellScoped_liftTerm 2 hv) (wellScoped_var (d := d + 2) (k := 0) (by omega))
  · exact inPairF_wellScoped
      (wellScoped_var (d := d + 2) (k := 1) (by omega))
      (wellScoped_var (d := d + 2) (k := 0) (by omega))
      (wellScoped_liftTerm 2 hT)

theorem powRuleStepF_wellScoped {d : ℕ} {b e T : ChoraTerm}
    (hb : WellScopedChoraTerm d b = true)
    (he : WellScopedChoraTerm d e = true)
    (hT : WellScopedChoraTerm d T = true) :
    WellScopedChora d 0 (powRuleStepF b e T) = true := by
  unfold powRuleStepF
  apply allNatF_wellScoped
  apply allNatF_wellScoped
  apply impF_wellScoped
  · apply andF_wellScoped
    · exact natLtF_wellScoped (wellScoped_var (d := d + 2) (k := 1) (by omega))
        (wellScoped_liftTerm 2 he)
    · exact inPairF_wellScoped
        (wellScoped_var (d := d + 2) (k := 1) (by omega))
        (wellScoped_var (d := d + 2) (k := 0) (by omega))
        (wellScoped_liftTerm 2 hT)
  · exact powStepConseqF_wellScoped (wellScoped_liftTerm 2 hb)
      (wellScoped_var (d := d + 2) (k := 1) (by omega))
      (wellScoped_var (d := d + 2) (k := 0) (by omega))
      (wellScoped_liftTerm 2 hT)

theorem powF_wellScoped {d : ℕ} {b e r : ChoraTerm}
    (hb : WellScopedChoraTerm d b = true)
    (he : WellScopedChoraTerm d e = true)
    (hr : WellScopedChoraTerm d r = true) :
    WellScopedChora d 0 (powF b e r) = true := by
  unfold powF powRest1F powRest2F powImpF
  apply andF_wellScoped
  · exact stdNatF_wellScoped hb
  apply andF_wellScoped
  · exact stdNatF_wellScoped he
  apply andF_wellScoped
  · exact stdNatF_wellScoped hr
  apply forallF_wellScoped
  apply impF_wellScoped
  · apply andF_wellScoped
    · exact powRuleBaseF_wellScoped
        (wellScoped_var (d := d + 1) (k := 0) (by omega))
    · exact powRuleStepF_wellScoped (wellScoped_liftTerm 1 hb)
        (wellScoped_liftTerm 1 he)
        (wellScoped_var (d := d + 1) (k := 0) (by omega))
  · exact inPairF_wellScoped (wellScoped_liftTerm 1 he)
      (wellScoped_liftTerm 1 hr)
      (wellScoped_var (d := d + 1) (k := 0) (by omega))

theorem powRuleBaseF_noTr (T : ChoraTerm) : noTr (powRuleBaseF T) = true := by
  unfold powRuleBaseF
  simp [exNatF, andF, existsF, noTr, stdNatF_noTr, zeroF_noTr,
    constNatF_noTr, inPairF_noTr]

theorem powStepConseqF_noTr (b j v T : ChoraTerm) :
    noTr (powStepConseqF b j v T) = true := by
  unfold powStepConseqF
  simp [exNatF, andF, existsF, noTr, stdNatF_noTr, succF_noTr,
    mulF_noTr, inPairF_noTr]

theorem powRuleStepF_noTr (b e T : ChoraTerm) :
    noTr (powRuleStepF b e T) = true := by
  unfold powRuleStepF
  simp [allNatF, impF, forallF, andF, noTr, stdNatF_noTr, natLtF_noTr,
    inPairF_noTr, powStepConseqF_noTr]

theorem powF_noTr (b e r : ChoraTerm) : noTr (powF b e r) = true := by
  unfold powF powRest1F powRest2F powImpF
  simp [andF, forallF, impF, existsF, noTr, stdNatF_noTr,
    powRuleBaseF_noTr, powRuleStepF_noTr, natPairF_noTr, inPairF_noTr]

theorem powStepConseqF_eval (M : UniverseModel.{u})
    (trPred : HigherObj M.Carrier → HigherObj M.Carrier → Prop)
    {d : ℕ} (b j v T : ChoraTerm)
    (hb : WellScopedChoraTerm d b = true)
    (hj : WellScopedChoraTerm d j = true)
    (hv : WellScopedChoraTerm d v = true)
    (hT : WellScopedChoraTerm d T = true)
    (h : WellScopedChora d 0 (powStepConseqF b j v T) = true)
    (x : HigherObj M.Carrier) (env : Fin d → HigherObj M.Carrier)
    (cEnv : Fin 0 → MetaClass M.Carrier) (bv jv vv : ℕ)
    (Tval : HigherObj M.Carrier)
    (hbv : ChoraEvalTerm M b hb x env = baseObj M (M.natEmbed bv))
    (hjv : ChoraEvalTerm M j hj x env = baseObj M (M.natEmbed jv))
    (hvv : ChoraEvalTerm M v hv x env = baseObj M (M.natEmbed vv))
    (hTval : ChoraEvalTerm M T hT x env = Tval) :
    ChoraEvalWith M trPred (powStepConseqF b j v T) h x env cEnv ↔
      higherMem M (baseObj M (M.natEmbed (Nat.pair (jv + 1) (bv * vv)))) Tval := by
  let hOuter : WellScopedChora (d + 1) 0
      (exNatF (andF (succF (liftTerm 2 j) (var 1))
        (andF (mulF (liftTerm 2 b) (liftTerm 2 v) (var 0))
          (inPairF (var 1) (var 0) (liftTerm 2 T))))) = true :=
    exNatF_body_wellScoped h
  let hInner : WellScopedChora (d + 2) 0
      (andF (succF (liftTerm 2 j) (var 1))
        (andF (mulF (liftTerm 2 b) (liftTerm 2 v) (var 0))
          (inPairF (var 1) (var 0) (liftTerm 2 T)))) = true :=
    exNatF_body_wellScoped hOuter
  have hSuccWS : WellScopedChora (d + 2) 0
      (succF (liftTerm 2 j) (var 1)) = true :=
    ((Bool.and_eq_true _ _).mp hInner).1
  have hRestWS : WellScopedChora (d + 2) 0
      (andF (mulF (liftTerm 2 b) (liftTerm 2 v) (var 0))
        (inPairF (var 1) (var 0) (liftTerm 2 T))) = true :=
    ((Bool.and_eq_true _ _).mp hInner).2
  have hMulWS : WellScopedChora (d + 2) 0
      (mulF (liftTerm 2 b) (liftTerm 2 v) (var 0)) = true :=
    ((Bool.and_eq_true _ _).mp hRestWS).1
  have hPairWS : WellScopedChora (d + 2) 0
      (inPairF (var 1) (var 0) (liftTerm 2 T)) = true :=
    ((Bool.and_eq_true _ _).mp hRestWS).2
  unfold powStepConseqF
  rw [exNatF_eval M trPred _ hOuter h x env cEnv]
  constructor
  · rintro ⟨j', hj'⟩
    have hj'w := (exNatF_eval M trPred _ hInner hOuter x
      (choraPushEnv (baseObj M (M.natEmbed j')) env) cEnv).1 hj'
    rcases hj'w with ⟨w, hw⟩
    have hw' := (andF_eval_proofs M trPred
      (succF (liftTerm 2 j) (var 1))
      (andF (mulF (liftTerm 2 b) (liftTerm 2 v) (var 0))
        (inPairF (var 1) (var 0) (liftTerm 2 T)))
      hSuccWS hRestWS hInner x
      (choraPushEnv (baseObj M (M.natEmbed w))
        (choraPushEnv (baseObj M (M.natEmbed j')) env)) cEnv).1 hw
    rcases hw' with ⟨hs, hr⟩
    have hr' := (andF_eval_proofs M trPred
      (mulF (liftTerm 2 b) (liftTerm 2 v) (var 0))
      (inPairF (var 1) (var 0) (liftTerm 2 T))
      hMulWS hPairWS hRestWS x
      (choraPushEnv (baseObj M (M.natEmbed w))
        (choraPushEnv (baseObj M (M.natEmbed j')) env)) cEnv).1 hr
    rcases hr' with ⟨hm, hp⟩
    have hLJ : ChoraEvalTerm M (liftTerm 2 j) (wellScoped_liftTerm 2 hj) x
        (choraPushEnv (baseObj M (M.natEmbed w))
          (choraPushEnv (baseObj M (M.natEmbed j')) env)) =
        baseObj M (M.natEmbed jv) := by
      rw [choraEvalTerm_liftTerm_two_push M j (wellScoped_liftTerm 2 hj)
        (baseObj M (M.natEmbed w)) (baseObj M (M.natEmbed j')) x env hj, hjv]
    have hJ' : j' = jv + 1 := by
      have hs' := (succF_eval_nat_left M trPred (liftTerm 2 j) (var 1) hSuccWS
        (wellScoped_liftTerm 2 hj)
        (wellScoped_var (d := d + 2) (k := 1) (by omega)) x
        (choraPushEnv (baseObj M (M.natEmbed w))
          (choraPushEnv (baseObj M (M.natEmbed j')) env)) cEnv jv hLJ).1 hs
      have hv1 : ChoraEvalTerm M (var 1)
          (wellScoped_var (d := d + 2) (k := 1) (by omega)) x
          (choraPushEnv (baseObj M (M.natEmbed w))
            (choraPushEnv (baseObj M (M.natEmbed j')) env)) =
          baseObj M (M.natEmbed j') := by
        simp [choraEvalTerm_var_succ_auto, choraEvalTerm_var_zero]
      rw [hv1] at hs'
      exact M.natEmbed_inj (baseObj_injective M hs')
    have hLB : ChoraEvalTerm M (liftTerm 2 b) (wellScoped_liftTerm 2 hb) x
        (choraPushEnv (baseObj M (M.natEmbed w))
          (choraPushEnv (baseObj M (M.natEmbed j')) env)) =
        baseObj M (M.natEmbed bv) := by
      rw [choraEvalTerm_liftTerm_two_push M b (wellScoped_liftTerm 2 hb)
        (baseObj M (M.natEmbed w)) (baseObj M (M.natEmbed j')) x env hb, hbv]
    have hLV : ChoraEvalTerm M (liftTerm 2 v) (wellScoped_liftTerm 2 hv) x
        (choraPushEnv (baseObj M (M.natEmbed w))
          (choraPushEnv (baseObj M (M.natEmbed j')) env)) =
        baseObj M (M.natEmbed vv) := by
      rw [choraEvalTerm_liftTerm_two_push M v (wellScoped_liftTerm 2 hv)
        (baseObj M (M.natEmbed w)) (baseObj M (M.natEmbed j')) x env hv, hvv]
    have hMuleq : bv * vv = w :=
      (mulF_eval_nat M trPred (liftTerm 2 b) (liftTerm 2 v) (var 0)
        (wellScoped_liftTerm 2 hb) (wellScoped_liftTerm 2 hv)
        (wellScoped_var (d := d + 2) (k := 0) (by omega)) hMulWS x _ cEnv
        bv vv w hLB hLV (by simp [choraEvalTerm_var_zero])).1 hm
    have hMem := (inPairF_eval M trPred (var 1) (var 0) (liftTerm 2 T)
      (wellScoped_var (d := d + 2) (k := 1) (by omega))
      (wellScoped_var (d := d + 2) (k := 0) (by omega))
      (wellScoped_liftTerm 2 hT) hPairWS x _ cEnv j' w Tval
      (by simp [choraEvalTerm_var_succ_auto, choraEvalTerm_var_zero])
      (by simp [choraEvalTerm_var_zero])
      (by
        rw [choraEvalTerm_liftTerm_two_push M T (wellScoped_liftTerm 2 hT)
          (baseObj M (M.natEmbed w)) (baseObj M (M.natEmbed j')) x env hT, hTval])).1 hp
    rw [hJ'] at hMem
    rw [hMuleq]
    exact hMem
  · intro hmem
    refine ⟨jv + 1, ?_⟩
    rw [exNatF_eval M trPred _ hInner hOuter x _ cEnv]
    refine ⟨bv * vv, ?_⟩
    apply (andF_eval_proofs M trPred
      (succF (liftTerm 2 j) (var 1))
      (andF (mulF (liftTerm 2 b) (liftTerm 2 v) (var 0))
        (inPairF (var 1) (var 0) (liftTerm 2 T)))
      hSuccWS hRestWS hInner x _ cEnv).2
    constructor
    · apply (succF_eval_nat_left M trPred (liftTerm 2 j) (var 1) hSuccWS
        (wellScoped_liftTerm 2 hj)
        (wellScoped_var (d := d + 2) (k := 1) (by omega)) x _ cEnv jv
        (by
          rw [choraEvalTerm_liftTerm_two_push M j (wellScoped_liftTerm 2 hj)
            (baseObj M (M.natEmbed (bv * vv)))
            (baseObj M (M.natEmbed (jv + 1))) x env hj, hjv])).2
      rw [choraEvalTerm_var_succ_auto M
        (baseObj M (M.natEmbed (bv * vv))) x
        (choraPushEnv (baseObj M (M.natEmbed (jv + 1))) env)
        (wellScoped_var (d := d + 2) (k := 1) (by omega))]
      exact choraEvalTerm_var_zero M (baseObj M (M.natEmbed (jv + 1))) x env
        (wellScoped_var (d := d + 1) (k := 0) (by omega))
    apply (andF_eval_proofs M trPred
      (mulF (liftTerm 2 b) (liftTerm 2 v) (var 0))
      (inPairF (var 1) (var 0) (liftTerm 2 T))
      hMulWS hPairWS hRestWS x _ cEnv).2
    constructor
    · let hmb := (mulF_eval_nat M trPred (liftTerm 2 b) (liftTerm 2 v) (var 0)
        (wellScoped_liftTerm 2 hb) (wellScoped_liftTerm 2 hv)
        (wellScoped_var (d := d + 2) (k := 0) (by omega)) hMulWS x
        (choraPushEnv (baseObj M (M.natEmbed (bv * vv)))
          (choraPushEnv (baseObj M (M.natEmbed (jv + 1))) env)) cEnv
        bv vv (bv * vv))
      have hLB' : ChoraEvalTerm M (liftTerm 2 b) (wellScoped_liftTerm 2 hb) x
          (choraPushEnv (baseObj M (M.natEmbed (bv * vv)))
            (choraPushEnv (baseObj M (M.natEmbed (jv + 1))) env)) =
          baseObj M (M.natEmbed bv) := by
        rw [choraEvalTerm_liftTerm_two_push M b (wellScoped_liftTerm 2 hb)
          (baseObj M (M.natEmbed (bv * vv)))
          (baseObj M (M.natEmbed (jv + 1))) x env hb, hbv]
      have hLV' : ChoraEvalTerm M (liftTerm 2 v) (wellScoped_liftTerm 2 hv) x
          (choraPushEnv (baseObj M (M.natEmbed (bv * vv)))
            (choraPushEnv (baseObj M (M.natEmbed (jv + 1))) env)) =
          baseObj M (M.natEmbed vv) := by
        rw [choraEvalTerm_liftTerm_two_push M v (wellScoped_liftTerm 2 hv)
          (baseObj M (M.natEmbed (bv * vv)))
          (baseObj M (M.natEmbed (jv + 1))) x env hv, hvv]
      have hW' : ChoraEvalTerm M (var 0)
          (wellScoped_var (d := d + 2) (k := 0) (by omega)) x
          (choraPushEnv (baseObj M (M.natEmbed (bv * vv)))
            (choraPushEnv (baseObj M (M.natEmbed (jv + 1))) env)) =
          baseObj M (M.natEmbed (bv * vv)) := by
        simp [choraEvalTerm_var_zero]
      exact (hmb hLB' hLV' hW').2 rfl
    · have hV1 : ChoraEvalTerm M (var 1)
          (wellScoped_var (d := d + 2) (k := 1) (by omega)) x
          (choraPushEnv (baseObj M (M.natEmbed (bv * vv)))
            (choraPushEnv (baseObj M (M.natEmbed (jv + 1))) env)) =
          baseObj M (M.natEmbed (jv + 1)) := by
        rw [choraEvalTerm_var_succ_auto M
          (baseObj M (M.natEmbed (bv * vv))) x
          (choraPushEnv (baseObj M (M.natEmbed (jv + 1))) env)
          (wellScoped_var (d := d + 2) (k := 1) (by omega))]
        exact choraEvalTerm_var_zero M (baseObj M (M.natEmbed (jv + 1))) x env
          (wellScoped_var (d := d + 1) (k := 0) (by omega))
      have hV0 : ChoraEvalTerm M (var 0)
          (wellScoped_var (d := d + 2) (k := 0) (by omega)) x
          (choraPushEnv (baseObj M (M.natEmbed (bv * vv)))
            (choraPushEnv (baseObj M (M.natEmbed (jv + 1))) env)) =
          baseObj M (M.natEmbed (bv * vv)) := by
        exact choraEvalTerm_var_zero M (baseObj M (M.natEmbed (bv * vv))) x
          (choraPushEnv (baseObj M (M.natEmbed (jv + 1))) env)
          (wellScoped_var (d := d + 2) (k := 0) (by omega))
      have hVT : ChoraEvalTerm M (liftTerm 2 T) (wellScoped_liftTerm 2 hT) x
          (choraPushEnv (baseObj M (M.natEmbed (bv * vv)))
            (choraPushEnv (baseObj M (M.natEmbed (jv + 1))) env)) = Tval := by
        rw [choraEvalTerm_liftTerm_two_push M T (wellScoped_liftTerm 2 hT)
          (baseObj M (M.natEmbed (bv * vv)))
          (baseObj M (M.natEmbed (jv + 1))) x env hT, hTval]
      exact (inPairF_eval M trPred (var 1) (var 0) (liftTerm 2 T)
        (wellScoped_var (d := d + 2) (k := 1) (by omega))
        (wellScoped_var (d := d + 2) (k := 0) (by omega))
        (wellScoped_liftTerm 2 hT) hPairWS x _ cEnv (jv + 1) (bv * vv) Tval
        hV1 hV0 hVT).2 hmem

theorem powRuleBaseF_eval (M : UniverseModel.{u})
    (trPred : HigherObj M.Carrier → HigherObj M.Carrier → Prop)
    {d : ℕ} (T : ChoraTerm) (hT : WellScopedChoraTerm d T = true)
    (h : WellScopedChora d 0 (powRuleBaseF T) = true)
    (x : HigherObj M.Carrier) (env : Fin d → HigherObj M.Carrier)
    (cEnv : Fin 0 → MetaClass M.Carrier) (Tval : HigherObj M.Carrier)
    (hTval : ChoraEvalTerm M T hT x env = Tval) :
    ChoraEvalWith M trPred (powRuleBaseF T) h x env cEnv ↔
      higherMem M (baseObj M (M.natEmbed (Nat.pair 0 1))) Tval := by
  let hOuter : WellScopedChora (d + 1) 0
      (exNatF (andF (zeroF (var 1))
        (andF (constNatF 1 (var 0))
          (inPairF (var 1) (var 0) (liftTerm 2 T))))) = true :=
    exNatF_body_wellScoped h
  let hInner : WellScopedChora (d + 2) 0
      (andF (zeroF (var 1))
        (andF (constNatF 1 (var 0))
          (inPairF (var 1) (var 0) (liftTerm 2 T)))) = true :=
    exNatF_body_wellScoped hOuter
  have hZeroWS : WellScopedChora (d + 2) 0 (zeroF (var 1)) = true :=
    ((Bool.and_eq_true _ _).mp hInner).1
  have hRestWS : WellScopedChora (d + 2) 0
      (andF (constNatF 1 (var 0))
        (inPairF (var 1) (var 0) (liftTerm 2 T))) = true :=
    ((Bool.and_eq_true _ _).mp hInner).2
  have hConstWS : WellScopedChora (d + 2) 0 (constNatF 1 (var 0)) = true :=
    ((Bool.and_eq_true _ _).mp hRestWS).1
  have hPairWS : WellScopedChora (d + 2) 0
      (inPairF (var 1) (var 0) (liftTerm 2 T)) = true :=
    ((Bool.and_eq_true _ _).mp hRestWS).2
  unfold powRuleBaseF
  rw [exNatF_eval M trPred _ hOuter h x env cEnv]
  constructor
  · rintro ⟨z, hz⟩
    have hzc := (exNatF_eval M trPred _ hInner hOuter x
      (choraPushEnv (baseObj M (M.natEmbed z)) env) cEnv).1 hz
    rcases hzc with ⟨c, hc⟩
    let env₂ := choraPushEnv (baseObj M (M.natEmbed c))
      (choraPushEnv (baseObj M (M.natEmbed z)) env)
    have hc' := (andF_eval_proofs M trPred (zeroF (var 1))
      (andF (constNatF 1 (var 0))
        (inPairF (var 1) (var 0) (liftTerm 2 T)))
      hZeroWS hRestWS hInner x env₂ cEnv).1 hc
    rcases hc' with ⟨hz0, hcRest⟩
    have hc'' := (andF_eval_proofs M trPred (constNatF 1 (var 0))
      (inPairF (var 1) (var 0) (liftTerm 2 T))
      hConstWS hPairWS hRestWS x env₂ cEnv).1 hcRest
    rcases hc'' with ⟨hc1, hp⟩
    have hVar1 : ChoraEvalTerm M (var 1)
        (wellScoped_var (d := d + 2) (k := 1) (by omega)) x env₂ =
        baseObj M (M.natEmbed z) := by
      rw [choraEvalTerm_var_succ_auto M
        (baseObj M (M.natEmbed c))
        x (choraPushEnv (baseObj M (M.natEmbed z)) env)
        (wellScoped_var (d := d + 2) (k := 1) (by omega))]
      exact choraEvalTerm_var_zero M (baseObj M (M.natEmbed z)) x env
        (wellScoped_var (d := d + 1) (k := 0) (by omega))
    have hz0' := (zeroF_eval_auto M trPred (var 1) hZeroWS x env₂ cEnv).1 hz0
    have hzEq : z = 0 := by
      have hb := hVar1.symm.trans hz0'
      exact M.natEmbed_inj (baseObj_injective M hb)
    have hVar0 : ChoraEvalTerm M (var 0)
        (wellScoped_var (d := d + 2) (k := 0) (by omega)) x env₂ =
        baseObj M (M.natEmbed c) := by
      exact choraEvalTerm_var_zero M (baseObj M (M.natEmbed c)) x
        (choraPushEnv (baseObj M (M.natEmbed z)) env)
        (wellScoped_var (d := d + 2) (k := 0) (by omega))
    have hc1' := (constNatF_eval_auto M trPred 1 (var 0) hConstWS x env₂ cEnv).1 hc1
    have hcEq : c = 1 := by
      have hb := hVar0.symm.trans hc1'
      exact M.natEmbed_inj (baseObj_injective M hb)
    have hMem := (inPairF_eval M trPred (var 1) (var 0) (liftTerm 2 T)
      (wellScoped_var (d := d + 2) (k := 1) (by omega))
      (wellScoped_var (d := d + 2) (k := 0) (by omega))
      (wellScoped_liftTerm 2 hT) hPairWS x env₂ cEnv z c Tval
      hVar1 hVar0
      (by
        rw [choraEvalTerm_liftTerm_two_push M T (wellScoped_liftTerm 2 hT)
          (baseObj M (M.natEmbed c)) (baseObj M (M.natEmbed z)) x env hT, hTval])).1 hp
    rw [hzEq, hcEq] at hMem
    simpa using hMem
  · intro hmem
    refine ⟨0, ?_⟩
    rw [exNatF_eval M trPred _ hInner hOuter x _ cEnv]
    refine ⟨1, ?_⟩
    let env₂ := choraPushEnv (baseObj M (M.natEmbed 1))
      (choraPushEnv (baseObj M (M.natEmbed 0)) env)
    apply (andF_eval_proofs M trPred (zeroF (var 1))
      (andF (constNatF 1 (var 0))
        (inPairF (var 1) (var 0) (liftTerm 2 T)))
      hZeroWS hRestWS hInner x env₂ cEnv).2
    constructor
    · apply (zeroF_eval_auto M trPred (var 1) hZeroWS x env₂ cEnv).2
      rw [choraEvalTerm_var_succ_auto M
        (baseObj M (M.natEmbed 1))
        x (choraPushEnv (baseObj M (M.natEmbed 0)) env)
        (wellScoped_var (d := d + 2) (k := 1) (by omega))]
      exact choraEvalTerm_var_zero M (baseObj M (M.natEmbed 0)) x env
        (wellScoped_var (d := d + 1) (k := 0) (by omega))
    apply (andF_eval_proofs M trPred (constNatF 1 (var 0))
      (inPairF (var 1) (var 0) (liftTerm 2 T))
      hConstWS hPairWS hRestWS x env₂ cEnv).2
    constructor
    · apply (constNatF_eval_auto M trPred 1 (var 0) hConstWS x env₂ cEnv).2
      exact choraEvalTerm_var_zero M (baseObj M (M.natEmbed 1)) x
        (choraPushEnv (baseObj M (M.natEmbed 0)) env)
        (wellScoped_var (d := d + 2) (k := 0) (by omega))
    · let hV1 : ChoraEvalTerm M (var 1)
          (wellScoped_var (d := d + 2) (k := 1) (by omega)) x env₂ =
          baseObj M (M.natEmbed 0) := by
        rw [choraEvalTerm_var_succ_auto M
          (baseObj M (M.natEmbed 1))
          x (choraPushEnv (baseObj M (M.natEmbed 0)) env)
          (wellScoped_var (d := d + 2) (k := 1) (by omega))]
        exact choraEvalTerm_var_zero M (baseObj M (M.natEmbed 0)) x env
          (wellScoped_var (d := d + 1) (k := 0) (by omega))
      let hV0 : ChoraEvalTerm M (var 0)
          (wellScoped_var (d := d + 2) (k := 0) (by omega)) x env₂ =
          baseObj M (M.natEmbed 1) := by
        exact choraEvalTerm_var_zero M (baseObj M (M.natEmbed 1)) x
          (choraPushEnv (baseObj M (M.natEmbed 0)) env)
          (wellScoped_var (d := d + 2) (k := 0) (by omega))
      let hVT : ChoraEvalTerm M (liftTerm 2 T) (wellScoped_liftTerm 2 hT) x env₂ =
          Tval := by
        rw [choraEvalTerm_liftTerm_two_push M T (wellScoped_liftTerm 2 hT)
          (baseObj M (M.natEmbed 1)) (baseObj M (M.natEmbed 0)) x env hT, hTval]
      exact (inPairF_eval M trPred (var 1) (var 0) (liftTerm 2 T)
        (wellScoped_var (d := d + 2) (k := 1) (by omega))
        (wellScoped_var (d := d + 2) (k := 0) (by omega))
        (wellScoped_liftTerm 2 hT) hPairWS x env₂ cEnv 0 1 Tval
        hV1 hV0 hVT).2 hmem

theorem powRuleStepF_eval (M : UniverseModel.{u})
    (trPred : HigherObj M.Carrier → HigherObj M.Carrier → Prop)
    {d : ℕ} (b e T : ChoraTerm)
    (hb : WellScopedChoraTerm d b = true)
    (he : WellScopedChoraTerm d e = true)
    (hT : WellScopedChoraTerm d T = true)
    (h : WellScopedChora d 0 (powRuleStepF b e T) = true)
    (x : HigherObj M.Carrier) (env : Fin d → HigherObj M.Carrier)
    (cEnv : Fin 0 → MetaClass M.Carrier) (bv ev : ℕ)
    (Tval : HigherObj M.Carrier)
    (hbv : ChoraEvalTerm M b hb x env = baseObj M (M.natEmbed bv))
    (hev : ChoraEvalTerm M e he x env = baseObj M (M.natEmbed ev))
    (hTval : ChoraEvalTerm M T hT x env = Tval) :
    ChoraEvalWith M trPred (powRuleStepF b e T) h x env cEnv ↔
      ∀ (j v : ℕ), j < ev →
        higherMem M (baseObj M (M.natEmbed (Nat.pair j v))) Tval →
        higherMem M (baseObj M (M.natEmbed (Nat.pair (j + 1) (bv * v)))) Tval := by
  let hOuter : WellScopedChora (d + 1) 0
      (allNatF (impF
        (andF (natLtF (var 1) (liftTerm 2 e))
          (inPairF (var 1) (var 0) (liftTerm 2 T)))
        (powStepConseqF (liftTerm 2 b) (var 1) (var 0) (liftTerm 2 T)))) = true :=
    allNatF_body_wellScoped h
  let hInner : WellScopedChora (d + 2) 0
      (impF
        (andF (natLtF (var 1) (liftTerm 2 e))
          (inPairF (var 1) (var 0) (liftTerm 2 T)))
        (powStepConseqF (liftTerm 2 b) (var 1) (var 0) (liftTerm 2 T))) = true :=
    allNatF_body_wellScoped hOuter
  have hParts := impF_parts_wellScoped hInner
  have hAnteWS : WellScopedChora (d + 2) 0
      (andF (natLtF (var 1) (liftTerm 2 e))
        (inPairF (var 1) (var 0) (liftTerm 2 T))) = true := hParts.1
  have hConsWS : WellScopedChora (d + 2) 0
      (powStepConseqF (liftTerm 2 b) (var 1) (var 0) (liftTerm 2 T)) = true :=
    hParts.2
  have hLtWS : WellScopedChora (d + 2) 0
      (natLtF (var 1) (liftTerm 2 e)) = true :=
    ((Bool.and_eq_true _ _).mp hAnteWS).1
  have hInWS : WellScopedChora (d + 2) 0
      (inPairF (var 1) (var 0) (liftTerm 2 T)) = true :=
    ((Bool.and_eq_true _ _).mp hAnteWS).2
  unfold powRuleStepF
  rw [allNatF_eval M trPred _ hOuter h x env cEnv]
  constructor
  · intro hall j v hj hmem
    have h1 := (allNatF_eval M trPred _ hInner hOuter x
      (choraPushEnv (baseObj M (M.natEmbed j)) env) cEnv).1 (hall j)
    have hImp := (impF_eval_proofs M trPred
      (andF (natLtF (var 1) (liftTerm 2 e))
        (inPairF (var 1) (var 0) (liftTerm 2 T)))
      (powStepConseqF (liftTerm 2 b) (var 1) (var 0) (liftTerm 2 T))
      hAnteWS hConsWS hInner x
      (choraPushEnv (baseObj M (M.natEmbed v))
        (choraPushEnv (baseObj M (M.natEmbed j)) env)) cEnv).1 (h1 v)
    let env₂ := choraPushEnv (baseObj M (M.natEmbed v))
      (choraPushEnv (baseObj M (M.natEmbed j)) env)
    have hLt : ChoraEvalWith M trPred (natLtF (var 1) (liftTerm 2 e)) hLtWS x env₂ cEnv := by
      have hv1 : ChoraEvalTerm M (var 1)
          (wellScoped_var (d := d + 2) (k := 1) (by omega)) x env₂ =
          baseObj M (M.natEmbed j) := by
        rw [choraEvalTerm_var_succ_auto M
          (baseObj M (M.natEmbed v)) x
          (choraPushEnv (baseObj M (M.natEmbed j)) env)
          (wellScoped_var (d := d + 2) (k := 1) (by omega))]
        exact choraEvalTerm_var_zero M (baseObj M (M.natEmbed j)) x env
          (wellScoped_var (d := d + 1) (k := 0) (by omega))
      have hLE : ChoraEvalTerm M (liftTerm 2 e) (wellScoped_liftTerm 2 he) x env₂ =
          baseObj M (M.natEmbed ev) := by
        rw [choraEvalTerm_liftTerm_two_push M e (wellScoped_liftTerm 2 he)
          (baseObj M (M.natEmbed v)) (baseObj M (M.natEmbed j)) x env he, hev]
      exact (natLtF_eval_nat M trPred (var 1) (liftTerm 2 e) hLtWS
        (wellScoped_var (d := d + 2) (k := 1) (by omega))
        (wellScoped_liftTerm 2 he) x env₂ cEnv j ev hv1 hLE).2 hj
    have hPairIn : ChoraEvalWith M trPred
        (inPairF (var 1) (var 0) (liftTerm 2 T)) hInWS x env₂ cEnv := by
      have hv1 : ChoraEvalTerm M (var 1)
          (wellScoped_var (d := d + 2) (k := 1) (by omega)) x env₂ =
          baseObj M (M.natEmbed j) := by
        rw [choraEvalTerm_var_succ_auto M
          (baseObj M (M.natEmbed v)) x
          (choraPushEnv (baseObj M (M.natEmbed j)) env)
          (wellScoped_var (d := d + 2) (k := 1) (by omega))]
        exact choraEvalTerm_var_zero M (baseObj M (M.natEmbed j)) x env
          (wellScoped_var (d := d + 1) (k := 0) (by omega))
      have hv0 : ChoraEvalTerm M (var 0)
          (wellScoped_var (d := d + 2) (k := 0) (by omega)) x env₂ =
          baseObj M (M.natEmbed v) := by
        exact choraEvalTerm_var_zero M (baseObj M (M.natEmbed v)) x
          (choraPushEnv (baseObj M (M.natEmbed j)) env)
          (wellScoped_var (d := d + 2) (k := 0) (by omega))
      have hTV : ChoraEvalTerm M (liftTerm 2 T) (wellScoped_liftTerm 2 hT) x env₂ = Tval := by
        rw [choraEvalTerm_liftTerm_two_push M T (wellScoped_liftTerm 2 hT)
          (baseObj M (M.natEmbed v)) (baseObj M (M.natEmbed j)) x env hT, hTval]
      exact (inPairF_eval M trPred (var 1) (var 0) (liftTerm 2 T)
        (wellScoped_var (d := d + 2) (k := 1) (by omega))
        (wellScoped_var (d := d + 2) (k := 0) (by omega))
        (wellScoped_liftTerm 2 hT) hInWS x env₂ cEnv j v Tval hv1 hv0 hTV).2 hmem
    have hAnte := (andF_eval_proofs M trPred
      (natLtF (var 1) (liftTerm 2 e))
      (inPairF (var 1) (var 0) (liftTerm 2 T))
      hLtWS hInWS hAnteWS x env₂ cEnv).2 ⟨hLt, hPairIn⟩
    have hConseq := hImp hAnte
    have hbEval : ChoraEvalTerm M (liftTerm 2 b) (wellScoped_liftTerm 2 hb) x env₂ =
        baseObj M (M.natEmbed bv) := by
      rw [choraEvalTerm_liftTerm_two_push M b (wellScoped_liftTerm 2 hb)
        (baseObj M (M.natEmbed v)) (baseObj M (M.natEmbed j)) x env hb, hbv]
    have hjEval : ChoraEvalTerm M (var 1)
        (wellScoped_var (d := d + 2) (k := 1) (by omega)) x env₂ =
        baseObj M (M.natEmbed j) := by
      rw [choraEvalTerm_var_succ_auto M
        (baseObj M (M.natEmbed v)) x
        (choraPushEnv (baseObj M (M.natEmbed j)) env)
        (wellScoped_var (d := d + 2) (k := 1) (by omega))]
      exact choraEvalTerm_var_zero M (baseObj M (M.natEmbed j)) x env
        (wellScoped_var (d := d + 1) (k := 0) (by omega))
    have hvEval : ChoraEvalTerm M (var 0)
        (wellScoped_var (d := d + 2) (k := 0) (by omega)) x env₂ =
        baseObj M (M.natEmbed v) := by
      exact choraEvalTerm_var_zero M (baseObj M (M.natEmbed v)) x
        (choraPushEnv (baseObj M (M.natEmbed j)) env)
        (wellScoped_var (d := d + 2) (k := 0) (by omega))
    have hTV : ChoraEvalTerm M (liftTerm 2 T) (wellScoped_liftTerm 2 hT) x env₂ = Tval := by
      rw [choraEvalTerm_liftTerm_two_push M T (wellScoped_liftTerm 2 hT)
        (baseObj M (M.natEmbed v)) (baseObj M (M.natEmbed j)) x env hT, hTval]
    exact (powStepConseqF_eval M trPred
      (liftTerm 2 b) (var 1) (var 0) (liftTerm 2 T)
      (wellScoped_liftTerm 2 hb)
      (wellScoped_var (d := d + 2) (k := 1) (by omega))
      (wellScoped_var (d := d + 2) (k := 0) (by omega))
      (wellScoped_liftTerm 2 hT) hConsWS x env₂ cEnv bv j v Tval
      hbEval hjEval hvEval hTV).1 hConseq
  · intro hsem j
    have h1 : ChoraEvalWith M trPred
        (allNatF (impF
          (andF (natLtF (var 1) (liftTerm 2 e))
            (inPairF (var 1) (var 0) (liftTerm 2 T)))
          (powStepConseqF (liftTerm 2 b) (var 1) (var 0) (liftTerm 2 T))))
        hOuter x (choraPushEnv (baseObj M (M.natEmbed j)) env) cEnv := by
      rw [allNatF_eval M trPred _ hInner hOuter x _ cEnv]
      intro v
      apply (impF_eval_proofs M trPred
        (andF (natLtF (var 1) (liftTerm 2 e))
          (inPairF (var 1) (var 0) (liftTerm 2 T)))
        (powStepConseqF (liftTerm 2 b) (var 1) (var 0) (liftTerm 2 T))
        hAnteWS hConsWS hInner x _ cEnv).2
      intro hAnte
      let env₂ := choraPushEnv (baseObj M (M.natEmbed v))
        (choraPushEnv (baseObj M (M.natEmbed j)) env)
      have hA := (andF_eval_proofs M trPred
        (natLtF (var 1) (liftTerm 2 e))
        (inPairF (var 1) (var 0) (liftTerm 2 T))
        hLtWS hInWS hAnteWS x env₂ cEnv).1 hAnte
      rcases hA with ⟨hLt, hIn⟩
      have hLt' : j < ev := by
        have hv1 : ChoraEvalTerm M (var 1)
            (wellScoped_var (d := d + 2) (k := 1) (by omega)) x env₂ =
            baseObj M (M.natEmbed j) := by
          rw [choraEvalTerm_var_succ_auto M
            (baseObj M (M.natEmbed v)) x
            (choraPushEnv (baseObj M (M.natEmbed j)) env)
            (wellScoped_var (d := d + 2) (k := 1) (by omega))]
          exact choraEvalTerm_var_zero M (baseObj M (M.natEmbed j)) x env
            (wellScoped_var (d := d + 1) (k := 0) (by omega))
        have hLE : ChoraEvalTerm M (liftTerm 2 e) (wellScoped_liftTerm 2 he) x env₂ =
            baseObj M (M.natEmbed ev) := by
          rw [choraEvalTerm_liftTerm_two_push M e (wellScoped_liftTerm 2 he)
            (baseObj M (M.natEmbed v)) (baseObj M (M.natEmbed j)) x env he, hev]
        exact (natLtF_eval_nat M trPred (var 1) (liftTerm 2 e) hLtWS
          (wellScoped_var (d := d + 2) (k := 1) (by omega))
          (wellScoped_liftTerm 2 he) x env₂ cEnv j ev hv1 hLE).1 hLt
      have hIn' : higherMem M (baseObj M (M.natEmbed (Nat.pair j v))) Tval := by
        have hv1 : ChoraEvalTerm M (var 1)
            (wellScoped_var (d := d + 2) (k := 1) (by omega)) x env₂ =
            baseObj M (M.natEmbed j) := by
          rw [choraEvalTerm_var_succ_auto M
            (baseObj M (M.natEmbed v)) x
            (choraPushEnv (baseObj M (M.natEmbed j)) env)
            (wellScoped_var (d := d + 2) (k := 1) (by omega))]
          exact choraEvalTerm_var_zero M (baseObj M (M.natEmbed j)) x env
            (wellScoped_var (d := d + 1) (k := 0) (by omega))
        have hv0 : ChoraEvalTerm M (var 0)
            (wellScoped_var (d := d + 2) (k := 0) (by omega)) x env₂ =
            baseObj M (M.natEmbed v) := by
          exact choraEvalTerm_var_zero M (baseObj M (M.natEmbed v)) x
            (choraPushEnv (baseObj M (M.natEmbed j)) env)
            (wellScoped_var (d := d + 2) (k := 0) (by omega))
        have hTV : ChoraEvalTerm M (liftTerm 2 T) (wellScoped_liftTerm 2 hT) x env₂ = Tval := by
          rw [choraEvalTerm_liftTerm_two_push M T (wellScoped_liftTerm 2 hT)
            (baseObj M (M.natEmbed v)) (baseObj M (M.natEmbed j)) x env hT, hTval]
        exact (inPairF_eval M trPred (var 1) (var 0) (liftTerm 2 T)
          (wellScoped_var (d := d + 2) (k := 1) (by omega))
          (wellScoped_var (d := d + 2) (k := 0) (by omega))
          (wellScoped_liftTerm 2 hT) hInWS x env₂ cEnv j v Tval hv1 hv0 hTV).1 hIn
      have hOut := hsem j v hLt' hIn'
      have hbEval : ChoraEvalTerm M (liftTerm 2 b) (wellScoped_liftTerm 2 hb) x env₂ =
          baseObj M (M.natEmbed bv) := by
        rw [choraEvalTerm_liftTerm_two_push M b (wellScoped_liftTerm 2 hb)
          (baseObj M (M.natEmbed v)) (baseObj M (M.natEmbed j)) x env hb, hbv]
      have hjEval : ChoraEvalTerm M (var 1)
          (wellScoped_var (d := d + 2) (k := 1) (by omega)) x env₂ =
          baseObj M (M.natEmbed j) := by
        rw [choraEvalTerm_var_succ_auto M
          (baseObj M (M.natEmbed v)) x
          (choraPushEnv (baseObj M (M.natEmbed j)) env)
          (wellScoped_var (d := d + 2) (k := 1) (by omega))]
        exact choraEvalTerm_var_zero M (baseObj M (M.natEmbed j)) x env
          (wellScoped_var (d := d + 1) (k := 0) (by omega))
      have hvEval : ChoraEvalTerm M (var 0)
          (wellScoped_var (d := d + 2) (k := 0) (by omega)) x env₂ =
          baseObj M (M.natEmbed v) := by
        exact choraEvalTerm_var_zero M (baseObj M (M.natEmbed v)) x
          (choraPushEnv (baseObj M (M.natEmbed j)) env)
          (wellScoped_var (d := d + 2) (k := 0) (by omega))
      have hTV : ChoraEvalTerm M (liftTerm 2 T) (wellScoped_liftTerm 2 hT) x env₂ = Tval := by
        rw [choraEvalTerm_liftTerm_two_push M T (wellScoped_liftTerm 2 hT)
          (baseObj M (M.natEmbed v)) (baseObj M (M.natEmbed j)) x env hT, hTval]
      exact (powStepConseqF_eval M trPred
        (liftTerm 2 b) (var 1) (var 0) (liftTerm 2 T)
        (wellScoped_liftTerm 2 hb)
        (wellScoped_var (d := d + 2) (k := 1) (by omega))
        (wellScoped_var (d := d + 2) (k := 0) (by omega))
        (wellScoped_liftTerm 2 hT) hConsWS x env₂ cEnv bv j v Tval
        hbEval hjEval hvEval hTV).2 hOut
    exact h1

theorem powImpF_parts_wellScoped {d : ℕ} {b e r : ChoraTerm}
    (h : WellScopedChora d 0 (powImpF b e r) = true) :
    WellScopedChora d 0
        (andF (powRuleBaseF (var 0)) (powRuleStepF b e (var 0))) = true ∧
      WellScopedChora d 0 (inPairF e r (var 0)) = true := by
  have h' : WellScopedChora d 0
      (impF (andF (powRuleBaseF (var 0)) (powRuleStepF b e (var 0)))
        (inPairF e r (var 0))) = true := by
    simpa [powImpF] using h
  exact impF_parts_wellScoped h'

theorem powImpF_eval_proofs (M : UniverseModel.{u})
    (trPred : HigherObj M.Carrier → HigherObj M.Carrier → Prop)
    {d : ℕ} (b e r : ChoraTerm)
    (hA : WellScopedChora d 0
      (andF (powRuleBaseF (var 0)) (powRuleStepF b e (var 0))) = true)
    (hC : WellScopedChora d 0 (inPairF e r (var 0)) = true)
    (h : WellScopedChora d 0 (powImpF b e r) = true)
    (x : HigherObj M.Carrier) (env : Fin d → HigherObj M.Carrier)
    (cEnv : Fin 0 → MetaClass M.Carrier) :
    ChoraEvalWith M trPred (powImpF b e r) h x env cEnv ↔
      (ChoraEvalWith M trPred
        (andF (powRuleBaseF (var 0)) (powRuleStepF b e (var 0))) hA x env cEnv →
        ChoraEvalWith M trPred (inPairF e r (var 0)) hC x env cEnv) := by
  have h' : WellScopedChora d 0
      (impF (andF (powRuleBaseF (var 0)) (powRuleStepF b e (var 0)))
        (inPairF e r (var 0))) = true := by
    simpa [powImpF] using h
  rw [choraEvalWith_proof_irrel M trPred (powImpF b e r) h h' x env cEnv]
  simpa [powImpF] using
    (impF_eval_proofs M trPred
      (andF (powRuleBaseF (var 0)) (powRuleStepF b e (var 0)))
      (inPairF e r (var 0)) hA hC h' x env cEnv)

theorem powRest2F_eval_proofs (M : UniverseModel.{u})
    (trPred : HigherObj M.Carrier → HigherObj M.Carrier → Prop)
    {d : ℕ} (b e r : ChoraTerm)
    (hStd : WellScopedChora d 0 (stdNatF r) = true)
    (hFor : WellScopedChora d 0
      (forallF (powImpF (liftTerm 1 b) (liftTerm 1 e) (liftTerm 1 r))) = true)
    (h : WellScopedChora d 0 (powRest2F b e r) = true)
    (x : HigherObj M.Carrier) (env : Fin d → HigherObj M.Carrier)
    (cEnv : Fin 0 → MetaClass M.Carrier) :
    ChoraEvalWith M trPred (powRest2F b e r) h x env cEnv ↔
      ChoraEvalWith M trPred (stdNatF r) hStd x env cEnv ∧
        ChoraEvalWith M trPred
          (forallF (powImpF (liftTerm 1 b) (liftTerm 1 e) (liftTerm 1 r))) hFor x env cEnv := by
  simpa [powRest2F] using
    (andF_eval_proofs M trPred (stdNatF r)
      (forallF (powImpF (liftTerm 1 b) (liftTerm 1 e) (liftTerm 1 r)))
      hStd hFor h x env cEnv)

theorem powRest1F_eval_proofs (M : UniverseModel.{u})
    (trPred : HigherObj M.Carrier → HigherObj M.Carrier → Prop)
    {d : ℕ} (b e r : ChoraTerm)
    (hStd : WellScopedChora d 0 (stdNatF e) = true)
    (hRest : WellScopedChora d 0 (powRest2F b e r) = true)
    (h : WellScopedChora d 0 (powRest1F b e r) = true)
    (x : HigherObj M.Carrier) (env : Fin d → HigherObj M.Carrier)
    (cEnv : Fin 0 → MetaClass M.Carrier) :
    ChoraEvalWith M trPred (powRest1F b e r) h x env cEnv ↔
      ChoraEvalWith M trPred (stdNatF e) hStd x env cEnv ∧
        ChoraEvalWith M trPred (powRest2F b e r) hRest x env cEnv := by
  simpa [powRest1F] using
    (andF_eval_proofs M trPred (stdNatF e) (powRest2F b e r)
      hStd hRest h x env cEnv)

theorem powClosure_iff (M : UniverseModel.{u}) (bv ev rv : ℕ) :
    (∀ T : HigherObj M.Carrier,
      higherMem M (baseObj M (M.natEmbed (Nat.pair 0 1))) T →
      (∀ j v : ℕ, j < ev →
        higherMem M (baseObj M (M.natEmbed (Nat.pair j v))) T →
        higherMem M (baseObj M (M.natEmbed (Nat.pair (j + 1) (bv * v)))) T) →
      higherMem M (baseObj M (M.natEmbed (Nat.pair ev rv))) T) ↔
    rv = bv ^ ev := by
  constructor
  · intro h
    let P : M.Carrier → Prop := fun z =>
      ∃ j : ℕ, j ≤ ev ∧ z = M.natEmbed (Nat.pair j (bv ^ j))
    let Tcan : HigherObj M.Carrier := ⟨1, ⟨0, P⟩⟩
    have hMemT : ∀ n : ℕ,
        higherMem M (baseObj M (M.natEmbed n)) Tcan ↔
          ∃ j : ℕ, j ≤ ev ∧ n = Nat.pair j (bv ^ j) := by
      intro n
      change higherMem M ⟨0, M.natEmbed n⟩ ⟨1, ⟨0, P⟩⟩ ↔ _
      rw [higherMem_lift (M := M) (m := 0) (x := M.natEmbed n) (Y := P)]
      constructor
      · rintro ⟨j, hj, heq⟩
        exact ⟨j, hj, M.natEmbed_inj heq⟩
      · rintro ⟨j, hj, heq⟩
        exact ⟨j, hj, by rw [heq]⟩
    have hbaseT : higherMem M (baseObj M (M.natEmbed (Nat.pair 0 1))) Tcan := by
      rw [hMemT]
      refine ⟨0, Nat.zero_le ev, ?_⟩
      rw [Nat.pow_zero]
    have hstepT : ∀ j v : ℕ, j < ev →
        higherMem M (baseObj M (M.natEmbed (Nat.pair j v))) Tcan →
        higherMem M (baseObj M (M.natEmbed (Nat.pair (j + 1) (bv * v)))) Tcan := by
      intro j v hj hmem
      rw [hMemT] at hmem
      rcases hmem with ⟨k, hk, heq⟩
      rcases Nat.pair_eq_pair.mp heq with ⟨rfl, hvk⟩
      rw [hMemT]
      refine ⟨j + 1, Nat.succ_le_of_lt hj, ?_⟩
      rw [hvk, Nat.mul_comm bv (bv ^ j), ← Nat.pow_succ]
    have hTarget := h Tcan hbaseT hstepT
    rw [hMemT] at hTarget
    rcases hTarget with ⟨j, hj, hp⟩
    rcases Nat.pair_eq_pair.mp hp with ⟨hevj, hrvj⟩
    rw [hrvj, hevj]
  · intro heq T hbase hstep
    have hAll : ∀ j : ℕ, j ≤ ev →
        higherMem M (baseObj M (M.natEmbed (Nat.pair j (bv ^ j)))) T := by
      intro j hj
      induction j with
      | zero =>
          simpa [Nat.pow_zero] using hbase
      | succ k ih =>
          have hklt : k < ev := by omega
          have hprev := ih (by omega)
          have hs := hstep k (bv ^ k) hklt hprev
          convert hs using 2
          rw [Nat.mul_comm bv (bv ^ k), ← Nat.pow_succ]
    have hTarget := hAll ev le_rfl
    convert hTarget using 2
    rw [heq]

theorem powF_eval_nat (M : UniverseModel.{u})
    (trPred : HigherObj M.Carrier → HigherObj M.Carrier → Prop)
    {d : ℕ} (b e r : ChoraTerm)
    (hb : WellScopedChoraTerm d b = true)
    (he : WellScopedChoraTerm d e = true)
    (hr : WellScopedChoraTerm d r = true)
    (h : WellScopedChora d 0 (powF b e r) = true)
    (x : HigherObj M.Carrier) (env : Fin d → HigherObj M.Carrier)
    (cEnv : Fin 0 → MetaClass M.Carrier) (bv ev rv : ℕ)
    (hbv : ChoraEvalTerm M b hb x env = baseObj M (M.natEmbed bv))
    (hev : ChoraEvalTerm M e he x env = baseObj M (M.natEmbed ev))
    (hrv : ChoraEvalTerm M r hr x env = baseObj M (M.natEmbed rv)) :
    ChoraEvalWith M trPred (powF b e r) h x env cEnv ↔ rv = bv ^ ev := by
  let hPow : WellScopedChora d 0
      (andF (stdNatF b) (powRest1F b e r)) = true := h
  have hR1 : WellScopedChora d 0 (powRest1F b e r) = true :=
    ((Bool.and_eq_true _ _).mp hPow).2
  let hR1u : WellScopedChora d 0
      (andF (stdNatF e) (powRest2F b e r)) = true := hR1
  have hR2 : WellScopedChora d 0 (powRest2F b e r) = true :=
    ((Bool.and_eq_true _ _).mp hR1u).2
  let hR2u : WellScopedChora d 0
      (andF (stdNatF r)
        (forallF (powImpF (liftTerm 1 b) (liftTerm 1 e) (liftTerm 1 r)))) = true := hR2
  have hForallWS : WellScopedChora d 0
      (forallF (powImpF (liftTerm 1 b) (liftTerm 1 e) (liftTerm 1 r))) = true :=
    ((Bool.and_eq_true _ _).mp hR2u).2
  have hImpWS : WellScopedChora (d + 1) 0
      (powImpF (liftTerm 1 b) (liftTerm 1 e) (liftTerm 1 r)) = true :=
    forallF_body_wellScoped hForallWS
  have hImpParts := powImpF_parts_wellScoped hImpWS
  have hAnteWS : WellScopedChora (d + 1) 0
      (andF (powRuleBaseF (var 0))
        (powRuleStepF (liftTerm 1 b) (liftTerm 1 e) (var 0))) = true :=
    hImpParts.1
  have hConsWS : WellScopedChora (d + 1) 0
      (inPairF (liftTerm 1 e) (liftTerm 1 r) (var 0)) = true := hImpParts.2
  have hBaseWS : WellScopedChora (d + 1) 0 (powRuleBaseF (var 0)) = true :=
    ((Bool.and_eq_true _ _).mp hAnteWS).1
  have hStepWS : WellScopedChora (d + 1) 0
      (powRuleStepF (liftTerm 1 b) (liftTerm 1 e) (var 0)) = true :=
    ((Bool.and_eq_true _ _).mp hAnteWS).2
  let RuleBase : HigherObj M.Carrier → Prop := fun T =>
    higherMem M (baseObj M (M.natEmbed (Nat.pair 0 1))) T
  let RuleStep : HigherObj M.Carrier → Prop := fun T =>
    ∀ j v : ℕ, j < ev →
      higherMem M (baseObj M (M.natEmbed (Nat.pair j v))) T →
      higherMem M (baseObj M (M.natEmbed (Nat.pair (j + 1) (bv * v)))) T
  let Target : HigherObj M.Carrier → Prop := fun T =>
    higherMem M (baseObj M (M.natEmbed (Nat.pair ev rv))) T
  have hBaseIff : ∀ T : HigherObj M.Carrier,
      ChoraEvalWith M trPred (powRuleBaseF (var 0)) hBaseWS x
          (choraPushEnv T env) cEnv ↔ RuleBase T := by
    intro T
    exact powRuleBaseF_eval M trPred (var 0)
      (wellScoped_var (d := d + 1) (k := 0) (by omega)) hBaseWS x _ cEnv T
      (by simp [choraEvalTerm_var_zero])
  have hStepIff : ∀ T : HigherObj M.Carrier,
      ChoraEvalWith M trPred
          (powRuleStepF (liftTerm 1 b) (liftTerm 1 e) (var 0)) hStepWS x
          (choraPushEnv T env) cEnv ↔ RuleStep T := by
    intro T
    exact powRuleStepF_eval M trPred (liftTerm 1 b) (liftTerm 1 e) (var 0)
      (wellScoped_liftTerm 1 hb) (wellScoped_liftTerm 1 he)
      (wellScoped_var (d := d + 1) (k := 0) (by omega)) hStepWS x _ cEnv bv ev T
      (by
        rw [origChoraEvalTerm_liftTerm_one_push M b (wellScoped_liftTerm 1 hb)
          T x env hb, hbv])
      (by
        rw [origChoraEvalTerm_liftTerm_one_push M e (wellScoped_liftTerm 1 he)
          T x env he, hev])
      (by simp [choraEvalTerm_var_zero])
  have hConIff : ∀ T : HigherObj M.Carrier,
      ChoraEvalWith M trPred
          (inPairF (liftTerm 1 e) (liftTerm 1 r) (var 0)) hConsWS x
          (choraPushEnv T env) cEnv ↔ Target T := by
    intro T
    exact inPairF_eval M trPred (liftTerm 1 e) (liftTerm 1 r) (var 0)
      (wellScoped_liftTerm 1 he) (wellScoped_liftTerm 1 hr)
      (wellScoped_var (d := d + 1) (k := 0) (by omega)) hConsWS x _ cEnv ev rv T
      (by
        rw [origChoraEvalTerm_liftTerm_one_push M e (wellScoped_liftTerm 1 he)
          T x env he, hev])
      (by
        rw [origChoraEvalTerm_liftTerm_one_push M r (wellScoped_liftTerm 1 hr)
          T x env hr, hrv])
      (by simp [choraEvalTerm_var_zero])
  have hImpIff : ∀ T : HigherObj M.Carrier,
      ChoraEvalWith M trPred
          (powImpF (liftTerm 1 b) (liftTerm 1 e) (liftTerm 1 r)) hImpWS x
          (choraPushEnv T env) cEnv ↔
        (RuleBase T ∧ RuleStep T) → Target T := by
    intro T
    rw [powImpF_eval_proofs M trPred
      (liftTerm 1 b) (liftTerm 1 e) (liftTerm 1 r)
      hAnteWS hConsWS hImpWS x _ cEnv]
    constructor
    · intro hh hrule
      have hAnte := (andF_eval_proofs M trPred (powRuleBaseF (var 0))
        (powRuleStepF (liftTerm 1 b) (liftTerm 1 e) (var 0))
        hBaseWS hStepWS hAnteWS x _ cEnv).2
        ⟨(hBaseIff T).2 hrule.1, (hStepIff T).2 hrule.2⟩
      exact (hConIff T).1 (hh hAnte)
    · intro hh hAnte
      have hA := (andF_eval_proofs M trPred (powRuleBaseF (var 0))
        (powRuleStepF (liftTerm 1 b) (liftTerm 1 e) (var 0))
        hBaseWS hStepWS hAnteWS x _ cEnv).1 hAnte
      rcases hA with ⟨hB, hS⟩
      exact (hConIff T).2 (hh ⟨(hBaseIff T).1 hB, (hStepIff T).1 hS⟩)
  change ChoraEvalWith M trPred
    (andF (stdNatF b) (powRest1F b e r)) h x env cEnv ↔ rv = bv ^ ev
  rw [andF_eval_proofs M trPred (stdNatF b) (powRest1F b e r)
    (stdNatF_wellScoped hb) hR1 hPow]
  constructor
  · rintro ⟨_, hRest⟩
    have hR := (andF_eval_proofs M trPred (stdNatF e) (powRest2F b e r)
      (stdNatF_wellScoped he) hR2 hR1 x env cEnv).1 hRest
    rcases hR with ⟨_, hR2'⟩
    have hR' := (andF_eval_proofs M trPred (stdNatF r)
      (forallF (powImpF (liftTerm 1 b) (liftTerm 1 e) (liftTerm 1 r)))
      (stdNatF_wellScoped hr) hForallWS hR2 x env cEnv).1 hR2'
    rcases hR' with ⟨_, hforall⟩
    have hClosureAll : ∀ T : HigherObj M.Carrier,
        higherMem M (baseObj M (M.natEmbed (Nat.pair 0 1))) T →
        (∀ j v : ℕ, j < ev →
          higherMem M (baseObj M (M.natEmbed (Nat.pair j v))) T →
          higherMem M (baseObj M (M.natEmbed (Nat.pair (j + 1) (bv * v)))) T) →
        higherMem M (baseObj M (M.natEmbed (Nat.pair ev rv))) T := by
      intro T hbT hsT
      have hEval := (forallF_eval_proofs M trPred
        (powImpF (liftTerm 1 b) (liftTerm 1 e) (liftTerm 1 r))
        hImpWS hForallWS x env cEnv).1 hforall T
      exact (hImpIff T).1 hEval ⟨hbT, hsT⟩
    exact (powClosure_iff M bv ev rv).1 hClosureAll
  · intro heq
    have hbStd : ChoraEvalWith M trPred (stdNatF b)
        ((Bool.and_eq_true _ _).mp hPow).1 x env cEnv := by
      rw [stdNatF_eval_auto M trPred b
        ((Bool.and_eq_true _ _).mp hPow).1 x env cEnv]
      exact ⟨bv, hbv⟩
    have heStd : ChoraEvalWith M trPred (stdNatF e)
        ((Bool.and_eq_true _ _).mp hR1u).1 x env cEnv := by
      rw [stdNatF_eval_auto M trPred e
        ((Bool.and_eq_true _ _).mp hR1u).1 x env cEnv]
      exact ⟨ev, hev⟩
    have hrStd : ChoraEvalWith M trPred (stdNatF r)
        ((Bool.and_eq_true _ _).mp hR2u).1 x env cEnv := by
      rw [stdNatF_eval_auto M trPred r
        ((Bool.and_eq_true _ _).mp hR2u).1 x env cEnv]
      exact ⟨rv, hrv⟩
    refine ⟨hbStd, ?_⟩
    rw [powRest1F_eval_proofs M trPred b e r
      ((Bool.and_eq_true _ _).mp hR1u).1 hR2 hR1 x env cEnv]
    constructor
    · exact heStd
    · rw [powRest2F_eval_proofs M trPred b e r
        ((Bool.and_eq_true _ _).mp hR2u).1 hForallWS hR2 x env cEnv]
      constructor
      · exact hrStd
      · have hClosureAll := (powClosure_iff M bv ev rv).2 heq
        apply (forallF_eval_proofs M trPred
          (powImpF (liftTerm 1 b) (liftTerm 1 e) (liftTerm 1 r))
          hImpWS hForallWS x env cEnv).2
        intro T
        apply (hImpIff T).2
        rintro ⟨hBase, hStep⟩
        exact hClosureAll T hBase hStep

theorem powRuleBaseF_len_le (T : ChoraTerm) :
    (powRuleBaseF T).len ≤ 100000 * (encodeChoraTerm T).length + 10000000 := by
  have hz := zeroF_len_le (var 1)
  have hc := constNatF_len_le 1 (var 0)
  have hin := inPairF_len_le (var 1) (var 0) (liftTerm 2 T)
  have hv0 := var_len 0
  have hv1 := var_len 1
  have hl := liftTerm_len_le 2 T
  rw [hv0] at hc hin
  rw [hv1] at hz hin
  have hs := stdNatF_len_le (var 0)
  rw [hv0] at hs
  have hbody := andF_len (zeroF (var 1))
    (andF (constNatF 1 (var 0))
      (inPairF (var 1) (var 0) (liftTerm 2 T)))
  have hrest := andF_len (constNatF 1 (var 0))
    (inPairF (var 1) (var 0) (liftTerm 2 T))
  have h1 := exNatF_len_le
    (andF (zeroF (var 1))
      (andF (constNatF 1 (var 0))
        (inPairF (var 1) (var 0) (liftTerm 2 T))))
  have h2 := exNatF_len_le
    (exNatF (andF (zeroF (var 1))
      (andF (constNatF 1 (var 0))
        (inPairF (var 1) (var 0) (liftTerm 2 T)))))
  simp only [powRuleBaseF]
  omega

theorem powStepConseqF_len_le (b j v T : ChoraTerm) :
    (powStepConseqF b j v T).len ≤
      100000 * ((encodeChoraTerm b).length + (encodeChoraTerm j).length +
        (encodeChoraTerm v).length + (encodeChoraTerm T).length) + 10000000 := by
  have hs := succF_len_le (liftTerm 2 j) (var 1)
  have hm := mulF_len_le (liftTerm 2 b) (liftTerm 2 v) (var 0)
  have hp := inPairF_len_le (var 1) (var 0) (liftTerm 2 T)
  have hv0 := var_len 0
  have hv1 := var_len 1
  have hlb := liftTerm_len_le 2 b
  have hlj := liftTerm_len_le 2 j
  have hlv := liftTerm_len_le 2 v
  have hlt := liftTerm_len_le 2 T
  rw [hv1] at hs
  rw [hv0] at hm
  rw [hv1, hv0] at hp
  have hrest := andF_len (mulF (liftTerm 2 b) (liftTerm 2 v) (var 0))
    (inPairF (var 1) (var 0) (liftTerm 2 T))
  have hbody := andF_len (succF (liftTerm 2 j) (var 1))
    (andF (mulF (liftTerm 2 b) (liftTerm 2 v) (var 0))
      (inPairF (var 1) (var 0) (liftTerm 2 T)))
  have hstd0 := stdNatF_len_le (var 0)
  have hstd1 := stdNatF_len_le (var 1)
  rw [hv0] at hstd0
  rw [hv1] at hstd1
  have h1 := exNatF_len_le
    (andF (succF (liftTerm 2 j) (var 1))
      (andF (mulF (liftTerm 2 b) (liftTerm 2 v) (var 0))
        (inPairF (var 1) (var 0) (liftTerm 2 T))))
  have h2 := exNatF_len_le
    (exNatF (andF (succF (liftTerm 2 j) (var 1))
      (andF (mulF (liftTerm 2 b) (liftTerm 2 v) (var 0))
        (inPairF (var 1) (var 0) (liftTerm 2 T)))))
  simp only [powStepConseqF]
  omega

theorem powRuleStepF_len_le (b e T : ChoraTerm) :
    (powRuleStepF b e T).len ≤
      1000000 * ((encodeChoraTerm b).length + (encodeChoraTerm e).length +
        (encodeChoraTerm T).length) + 100000000 := by
  have hlt := natLtF_len (var 1) (liftTerm 2 e)
  have hin := inPairF_len_le (var 1) (var 0) (liftTerm 2 T)
  have hc := powStepConseqF_len_le (liftTerm 2 b) (var 1) (var 0) (liftTerm 2 T)
  have hv0 := var_len 0
  have hv1 := var_len 1
  have hlb := liftTerm_len_le 2 b
  have hle := liftTerm_len_le 2 e
  have hltT := liftTerm_len_le 2 T
  rw [hv0] at hin
  rw [hv1] at hlt hin
  rw [hv0, hv1] at hc
  have hante := andF_len (natLtF (var 1) (liftTerm 2 e))
    (inPairF (var 1) (var 0) (liftTerm 2 T))
  have himp := impF_len (andF (natLtF (var 1) (liftTerm 2 e))
    (inPairF (var 1) (var 0) (liftTerm 2 T)))
    (powStepConseqF (liftTerm 2 b) (var 1) (var 0) (liftTerm 2 T))
  have hstd0 := stdNatF_len_le (var 0)
  have hstd1 := stdNatF_len_le (var 1)
  rw [hv0] at hstd0
  rw [hv1] at hstd1
  have h1 := allNatF_len_le (impF
    (andF (natLtF (var 1) (liftTerm 2 e))
      (inPairF (var 1) (var 0) (liftTerm 2 T)))
    (powStepConseqF (liftTerm 2 b) (var 1) (var 0) (liftTerm 2 T)))
  have h2 := allNatF_len_le (allNatF (impF
    (andF (natLtF (var 1) (liftTerm 2 e))
      (inPairF (var 1) (var 0) (liftTerm 2 T)))
    (powStepConseqF (liftTerm 2 b) (var 1) (var 0) (liftTerm 2 T))))
  simp only [powRuleStepF]
  omega

theorem powImpF_len_le (b e r : ChoraTerm) :
    (powImpF b e r).len ≤
      10000000 * ((encodeChoraTerm b).length + (encodeChoraTerm e).length +
        (encodeChoraTerm r).length) + 1000000000 := by
  have hb := powRuleBaseF_len_le (var 0)
  have hs := powRuleStepF_len_le b e (var 0)
  have hc := inPairF_len_le e r (var 0)
  have hv := var_len 0
  rw [hv] at hb
  have hhs := stdNatF_len_le (var 0)
  rw [hv] at hhs
  have hante := andF_len (powRuleBaseF (var 0)) (powRuleStepF b e (var 0))
  have himp := impF_len
    (andF (powRuleBaseF (var 0)) (powRuleStepF b e (var 0)))
    (inPairF e r (var 0))
  simp only [powImpF]
  omega

theorem powRest2F_len_le (b e r : ChoraTerm) :
    (powRest2F b e r).len ≤
      100000000 * ((encodeChoraTerm b).length + (encodeChoraTerm e).length +
        (encodeChoraTerm r).length) + 10000000000 := by
  have hs := stdNatF_len_le r
  have hi := powImpF_len_le (liftTerm 1 b) (liftTerm 1 e) (liftTerm 1 r)
  have hlb := liftTerm_len_le 1 b
  have hle := liftTerm_len_le 1 e
  have hlr := liftTerm_len_le 1 r
  have hf := forallF_len (powImpF (liftTerm 1 b) (liftTerm 1 e) (liftTerm 1 r))
  have ha := andF_len (stdNatF r)
    (forallF (powImpF (liftTerm 1 b) (liftTerm 1 e) (liftTerm 1 r)))
  simp only [powRest2F]
  omega

theorem powRest1F_len_le (b e r : ChoraTerm) :
    (powRest1F b e r).len ≤
      1000000000 * ((encodeChoraTerm b).length + (encodeChoraTerm e).length +
        (encodeChoraTerm r).length) + 100000000000 := by
  have hs := stdNatF_len_le e
  have hr := powRest2F_len_le b e r
  have ha := andF_len (stdNatF e) (powRest2F b e r)
  simp only [powRest1F]
  omega

theorem powF_len_le (b e r : ChoraTerm) :
    (powF b e r).len ≤
      10000000000 * ((encodeChoraTerm b).length + (encodeChoraTerm e).length +
        (encodeChoraTerm r).length) + 1000000000000 := by
  have hs := stdNatF_len_le b
  have hr := powRest1F_len_le b e r
  have ha := andF_len (stdNatF b) (powRest1F b e r)
  simp only [powF]
  omega
