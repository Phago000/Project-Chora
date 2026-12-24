/-
Copyright (c) 2026 Project Chora. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Project Chora
-/
module

public import Chora.ChoraEval

/-!
# Reusable de Bruijn combinators for Chora

This module fixes the first-order variable conventions and packages the
connectives and quantifiers with scope, truth-predicate, length, and
semantic laws.  All semantic statements are relative to an arbitrary truth
predicate, hence apply unchanged at every external level.
-/

set_option linter.style.longLine false
@[expose] public section

universe u

/-- The canonical de Bruijn index with value `k`. -/
def idxOfNat : ℕ → ChoraIndex
  | 0 => .z
  | k + 1 => .s (idxOfNat k)

/-- The variable at de Bruijn level `k`. -/
def var (k : ℕ) : ChoraTerm := .b (idxOfNat k)

/-- Add `k` successor constructors to an index. -/
def liftIdx : ℕ → ChoraIndex → ChoraIndex
  | 0, i => i
  | k + 1, i => .s (liftIdx k i)

/-- Shift all bound term variables by `k`. -/
def liftTerm (k : ℕ) : ChoraTerm → ChoraTerm
  | .x => .x
  | .b i => .b (liftIdx k i)

theorem idxOfNat_toNat (k : ℕ) : (idxOfNat k).toNat = k := by
  induction k with
  | zero => rfl
  | succ k ih => simp [idxOfNat, ChoraIndex.toNat, ih]

theorem liftIdx_toNat (k : ℕ) (i : ChoraIndex) :
    (liftIdx k i).toNat = i.toNat + k := by
  induction k generalizing i with
  | zero => simp [liftIdx]
  | succ k ih => simp [liftIdx, ChoraIndex.toNat, ih]; omega

theorem liftTerm_zero (t : ChoraTerm) : liftTerm 0 t = t := by
  cases t with
  | x => rfl
  | b i => rfl

theorem liftTerm_len_le (k : ℕ) (t : ChoraTerm) :
    (encodeChoraTerm (liftTerm k t)).length ≤ (encodeChoraTerm t).length + k := by
  cases t with
  | x => simp [liftTerm, encodeChoraTerm]
  | b i =>
      rw [show liftTerm k (.b i) = .b (liftIdx k i) from rfl]
      rw [encodeChoraTerm_len_b, encodeChoraTerm_len_b, liftIdx_toNat]
      omega

theorem var_len (k : ℕ) : (encodeChoraTerm (var k)).length = k + 2 := by
  simp [var, encodeChoraTerm, encodeChoraIdx_len, idxOfNat_toNat]

theorem wellScoped_var {d k : ℕ} (hk : k < d) :
    WellScopedChoraTerm d (var k) = true := by
  simp [WellScopedChoraTerm, var, idxOfNat_toNat, hk]

theorem wellScoped_liftTerm {d : ℕ} (k : ℕ) {t : ChoraTerm}
    (ht : WellScopedChoraTerm d t = true) :
    WellScopedChoraTerm (d + k) (liftTerm k t) = true := by
  cases t with
  | x => rfl
  | b i =>
      simp only [WellScopedChoraTerm, liftTerm, liftIdx_toNat] at ht ⊢
      rw [decide_eq_true_iff] at ht ⊢
      omega

theorem wellScoped_of_liftTerm_succ {d : ℕ} (k : ℕ) {t : ChoraTerm}
    (ht : WellScopedChoraTerm (d + 1) (liftTerm (k + 1) t) = true) :
    WellScopedChoraTerm d (liftTerm k t) = true := by
  cases t with
  | x => rfl
  | b i =>
      simp only [WellScopedChoraTerm, liftTerm, liftIdx_toNat] at ht ⊢
      rw [decide_eq_true_iff] at ht ⊢
      omega

theorem wellScoped_var_of_succ {d k : ℕ}
    (ht : WellScopedChoraTerm (d + 1) (var (k + 1)) = true) :
    WellScopedChoraTerm d (var k) = true := by
  simp only [WellScopedChoraTerm, var, idxOfNat_toNat] at ht ⊢
  rw [decide_eq_true_iff] at ht ⊢
  omega

@[simp] theorem choraPushEnv_zero {α : Type u} {d : ℕ} (y : α)
    (env : Fin d → α) :
    choraPushEnv y env ⟨0, Nat.zero_lt_succ d⟩ = y := rfl

@[simp] theorem choraPushEnv_succ {α : Type u} {d : ℕ} (y : α)
    (env : Fin d → α) (j : Fin d) :
    choraPushEnv y env j.succ = env j := rfl

/-- The innermost variable evaluates to the newly pushed value. -/
theorem choraEvalTerm_var_zero (M : UniverseModel.{u}) {d : ℕ}
    (y a : HigherObj M.Carrier) (env : Fin d → HigherObj M.Carrier)
    (h : WellScopedChoraTerm (d + 1) (var 0) = true) :
    ChoraEvalTerm M (var 0) h a (choraPushEnv y env) = y := by
  change choraPushEnv y env ⟨0, Nat.zero_lt_succ d⟩ = y
  exact choraPushEnv_zero y env

/-- The shifted variable evaluates one scope level outward. -/
theorem choraEvalTerm_var_succ (M : UniverseModel.{u}) {d k : ℕ}
    (y a : HigherObj M.Carrier) (env : Fin d → HigherObj M.Carrier)
    (h : WellScopedChoraTerm (d + 1) (var (k + 1)) = true)
    (h' : WellScopedChoraTerm d (var k) = true) :
    ChoraEvalTerm M (var (k + 1)) h a (choraPushEnv y env) =
      ChoraEvalTerm M (var k) h' a env := by
  have hk : k < d := by
    simp only [WellScopedChoraTerm, var, idxOfNat_toNat] at h'
    rwa [decide_eq_true_iff] at h'
  let j : Fin d := ⟨k, hk⟩
  simp only [ChoraEvalTerm, var, idxOfNat_toNat]
  change choraPushEnv y env j.succ = env j
  exact choraPushEnv_succ y env j

/-- Shifted evaluation with the scope proof produced automatically. -/
theorem choraEvalTerm_var_succ_auto (M : UniverseModel.{u}) {d k : ℕ}
    (y a : HigherObj M.Carrier) (env : Fin d → HigherObj M.Carrier)
    (h : WellScopedChoraTerm (d + 1) (var (k + 1)) = true) :
    ChoraEvalTerm M (var (k + 1)) h a (choraPushEnv y env) =
      ChoraEvalTerm M (var k) (wellScoped_var_of_succ h) a env :=
  choraEvalTerm_var_succ M y a env h _

/-- Lifting by zero changes neither the term nor its evaluation. -/
theorem choraEvalTerm_liftTerm_zero (M : UniverseModel.{u}) {d : ℕ}
    (t : ChoraTerm) (h : WellScopedChoraTerm d (liftTerm 0 t) = true)
    (h' : WellScopedChoraTerm d t = true)
    (a : HigherObj M.Carrier) (env : Fin d → HigherObj M.Carrier) :
    ChoraEvalTerm M (liftTerm 0 t) h a env = ChoraEvalTerm M t h' a env := by
  cases t <;> rfl

/-- Lifting by zero with the target scope proof produced automatically. -/
theorem choraEvalTerm_liftTerm_zero_auto (M : UniverseModel.{u}) {d : ℕ}
    (t : ChoraTerm) (h : WellScopedChoraTerm d (liftTerm 0 t) = true)
    (a : HigherObj M.Carrier) (env : Fin d → HigherObj M.Carrier) :
    ChoraEvalTerm M (liftTerm 0 t) h a env =
      ChoraEvalTerm M t (by simpa [liftTerm_zero] using h) a env := by
  cases t <;> rfl

/-- A lifted term evaluates in the environment with a fresh outermost value. -/
theorem choraEvalTerm_liftTerm_succ (M : UniverseModel.{u}) {d : ℕ} (k : ℕ)
    (t : ChoraTerm) (y a : HigherObj M.Carrier) (env : Fin d → HigherObj M.Carrier)
    (h : WellScopedChoraTerm (d + 1) (liftTerm (k + 1) t) = true) :
    ChoraEvalTerm M (liftTerm (k + 1) t) h a (choraPushEnv y env) =
      ChoraEvalTerm M (liftTerm k t) (wellScoped_of_liftTerm_succ k h) a env := by
  induction t generalizing d k with
  | x => rfl
  | b i =>
      have hk : i.toNat + k < d := by
        have hh := wellScoped_of_liftTerm_succ k h
        simp only [WellScopedChoraTerm, liftTerm, liftIdx_toNat] at hh
        rw [decide_eq_true_iff] at hh
        omega
      let j : Fin d := ⟨i.toNat + k, hk⟩
      simp only [ChoraEvalTerm, liftTerm, liftIdx_toNat]
      simpa [j, Nat.add_assoc] using choraPushEnv_succ y env j

def notF (φ : ChoraFormula) : ChoraFormula := .n φ
def andF (φ ψ : ChoraFormula) : ChoraFormula := .c φ ψ
def orF (φ ψ : ChoraFormula) : ChoraFormula := .n (.c (.n φ) (.n ψ))
def impF (φ ψ : ChoraFormula) : ChoraFormula := .n (.c φ (.n ψ))
def iffF (φ ψ : ChoraFormula) : ChoraFormula :=
  andF (impF φ ψ) (impF ψ φ)
def existsF (φ : ChoraFormula) : ChoraFormula := .q φ
def forallF (φ : ChoraFormula) : ChoraFormula := .n (.q (.n φ))
def existsClassF (φ : ChoraFormula) : ChoraFormula := .qClass φ
def forallClassF (φ : ChoraFormula) : ChoraFormula := .n (.qClass (.n φ))

theorem notF_wellScoped {d cd : ℕ} {φ : ChoraFormula}
    (h : WellScopedChora d cd φ = true) :
    WellScopedChora d cd (notF φ) = true := h

theorem andF_wellScoped {d cd : ℕ} {φ ψ : ChoraFormula}
    (hφ : WellScopedChora d cd φ = true) (hψ : WellScopedChora d cd ψ = true) :
    WellScopedChora d cd (andF φ ψ) = true := by
  simp [andF, WellScopedChora, hφ, hψ]

theorem orF_wellScoped {d cd : ℕ} {φ ψ : ChoraFormula}
    (hφ : WellScopedChora d cd φ = true) (hψ : WellScopedChora d cd ψ = true) :
    WellScopedChora d cd (orF φ ψ) = true := by
  simp [orF, WellScopedChora, hφ, hψ]

theorem impF_wellScoped {d cd : ℕ} {φ ψ : ChoraFormula}
    (hφ : WellScopedChora d cd φ = true) (hψ : WellScopedChora d cd ψ = true) :
    WellScopedChora d cd (impF φ ψ) = true := by
  simp [impF, WellScopedChora, hφ, hψ]

theorem iffF_wellScoped {d cd : ℕ} {φ ψ : ChoraFormula}
    (hφ : WellScopedChora d cd φ = true) (hψ : WellScopedChora d cd ψ = true) :
    WellScopedChora d cd (iffF φ ψ) = true := by
  simp [iffF, andF, impF, WellScopedChora, hφ, hψ]

theorem existsF_wellScoped {d cd : ℕ} {φ : ChoraFormula}
    (h : WellScopedChora (d + 1) cd φ = true) :
    WellScopedChora d cd (existsF φ) = true := h

theorem forallF_wellScoped {d cd : ℕ} {φ : ChoraFormula}
    (h : WellScopedChora (d + 1) cd φ = true) :
    WellScopedChora d cd (forallF φ) = true := h

theorem existsClassF_wellScoped {d cd : ℕ} {φ : ChoraFormula}
    (h : WellScopedChora d (cd + 1) φ = true) :
    WellScopedChora d cd (existsClassF φ) = true := h

theorem forallClassF_wellScoped {d cd : ℕ} {φ : ChoraFormula}
    (h : WellScopedChora d (cd + 1) φ = true) :
    WellScopedChora d cd (forallClassF φ) = true := h

theorem notF_noTr {φ : ChoraFormula} (h : noTr φ = true) : noTr (notF φ) = true := h
theorem andF_noTr {φ ψ : ChoraFormula} (hφ : noTr φ = true) (hψ : noTr ψ = true) :
    noTr (andF φ ψ) = true := by simp [andF, noTr, hφ, hψ]
theorem orF_noTr {φ ψ : ChoraFormula} (hφ : noTr φ = true) (hψ : noTr ψ = true) :
    noTr (orF φ ψ) = true := by simp [orF, noTr, hφ, hψ]
theorem impF_noTr {φ ψ : ChoraFormula} (hφ : noTr φ = true) (hψ : noTr ψ = true) :
    noTr (impF φ ψ) = true := by simp [impF, noTr, hφ, hψ]
theorem iffF_noTr {φ ψ : ChoraFormula} (hφ : noTr φ = true) (hψ : noTr ψ = true) :
    noTr (iffF φ ψ) = true := by simp [iffF, andF, impF, noTr, hφ, hψ]
theorem existsF_noTr {φ : ChoraFormula} (h : noTr φ = true) : noTr (existsF φ) = true := h
theorem forallF_noTr {φ : ChoraFormula} (h : noTr φ = true) : noTr (forallF φ) = true := h
theorem existsClassF_noTr {φ : ChoraFormula} (h : noTr φ = true) :
    noTr (existsClassF φ) = true := h
theorem forallClassF_noTr {φ : ChoraFormula} (h : noTr φ = true) :
    noTr (forallClassF φ) = true := h

theorem notF_len (φ : ChoraFormula) : (notF φ).len = φ.len + 1 := by
  simp [notF, ChoraFormula.len, ChoraFormula.encode]
theorem andF_len (φ ψ : ChoraFormula) :
    (andF φ ψ).len = φ.len + ψ.len + 1 := by
  simp [andF, ChoraFormula.len, ChoraFormula.encode]
theorem orF_len (φ ψ : ChoraFormula) :
    (orF φ ψ).len = φ.len + ψ.len + 4 := by
  simp [orF, ChoraFormula.len, ChoraFormula.encode]
  omega
theorem impF_len (φ ψ : ChoraFormula) :
    (impF φ ψ).len = φ.len + ψ.len + 3 := by
  simp [impF, ChoraFormula.len, ChoraFormula.encode]
  omega
theorem iffF_len (φ ψ : ChoraFormula) :
    (iffF φ ψ).len = φ.len + φ.len + ψ.len + ψ.len + 7 := by
  simp [iffF, andF, impF, ChoraFormula.len, ChoraFormula.encode]
  omega
theorem existsF_len (φ : ChoraFormula) : (existsF φ).len = φ.len + 1 := by
  simp [existsF, ChoraFormula.len, ChoraFormula.encode]
theorem forallF_len (φ : ChoraFormula) : (forallF φ).len = φ.len + 3 := by
  simp [forallF, ChoraFormula.len, ChoraFormula.encode]
theorem existsClassF_len (φ : ChoraFormula) : (existsClassF φ).len = φ.len + 1 := by
  simp [existsClassF, ChoraFormula.len, ChoraFormula.encode]
theorem forallClassF_len (φ : ChoraFormula) : (forallClassF φ).len = φ.len + 3 := by
  simp [forallClassF, ChoraFormula.len, ChoraFormula.encode]

theorem notF_eval (M : UniverseModel.{u})
    (trPred : HigherObj M.Carrier → HigherObj M.Carrier → Prop)
    {d cd : ℕ} (φ : ChoraFormula) (h : WellScopedChora d cd (notF φ) = true)
    (a : HigherObj M.Carrier) (env : Fin d → HigherObj M.Carrier)
    (cEnv : Fin cd → MetaClass M.Carrier) :
    ChoraEvalWith M trPred (notF φ) h a env cEnv ↔
      ¬ ChoraEvalWith M trPred φ h a env cEnv := Iff.rfl

theorem andF_eval (M : UniverseModel.{u})
    (trPred : HigherObj M.Carrier → HigherObj M.Carrier → Prop)
    {d cd : ℕ} (φ ψ : ChoraFormula) (h : WellScopedChora d cd (andF φ ψ) = true)
    (a : HigherObj M.Carrier) (env : Fin d → HigherObj M.Carrier)
    (cEnv : Fin cd → MetaClass M.Carrier) :
    ChoraEvalWith M trPred (andF φ ψ) h a env cEnv ↔
      ChoraEvalWith M trPred φ ((Bool.and_eq_true _ _).mp h).1 a env cEnv ∧
        ChoraEvalWith M trPred ψ ((Bool.and_eq_true _ _).mp h).2 a env cEnv := Iff.rfl

theorem orF_eval (M : UniverseModel.{u})
    (trPred : HigherObj M.Carrier → HigherObj M.Carrier → Prop)
    {d cd : ℕ} (φ ψ : ChoraFormula) (h : WellScopedChora d cd (orF φ ψ) = true)
    (a : HigherObj M.Carrier) (env : Fin d → HigherObj M.Carrier)
    (cEnv : Fin cd → MetaClass M.Carrier) :
    ChoraEvalWith M trPred (orF φ ψ) h a env cEnv ↔
      ChoraEvalWith M trPred φ ((Bool.and_eq_true _ _).mp h).1 a env cEnv ∨
        ChoraEvalWith M trPred ψ ((Bool.and_eq_true _ _).mp h).2 a env cEnv := by
  change (¬ (¬ ChoraEvalWith M trPred φ _ a env cEnv ∧
    ¬ ChoraEvalWith M trPred ψ _ a env cEnv)) ↔ _
  tauto

theorem impF_eval (M : UniverseModel.{u})
    (trPred : HigherObj M.Carrier → HigherObj M.Carrier → Prop)
    {d cd : ℕ} (φ ψ : ChoraFormula) (h : WellScopedChora d cd (impF φ ψ) = true)
    (a : HigherObj M.Carrier) (env : Fin d → HigherObj M.Carrier)
    (cEnv : Fin cd → MetaClass M.Carrier) :
    ChoraEvalWith M trPred (impF φ ψ) h a env cEnv ↔
      (ChoraEvalWith M trPred φ ((Bool.and_eq_true _ _).mp h).1 a env cEnv →
        ChoraEvalWith M trPred ψ ((Bool.and_eq_true _ _).mp h).2 a env cEnv) := by
  change (¬ (ChoraEvalWith M trPred φ _ a env cEnv ∧
    ¬ ChoraEvalWith M trPred ψ _ a env cEnv)) ↔ _
  tauto

theorem iffF_eval (M : UniverseModel.{u})
    (trPred : HigherObj M.Carrier → HigherObj M.Carrier → Prop)
    {d cd : ℕ} (φ ψ : ChoraFormula) (h : WellScopedChora d cd (iffF φ ψ) = true)
    (a : HigherObj M.Carrier) (env : Fin d → HigherObj M.Carrier)
    (cEnv : Fin cd → MetaClass M.Carrier) :
    ChoraEvalWith M trPred (iffF φ ψ) h a env cEnv ↔
      (ChoraEvalWith M trPred φ (by
          have hh : (WellScopedChora d cd φ = true ∧ WellScopedChora d cd ψ = true) ∧
              (WellScopedChora d cd ψ = true ∧ WellScopedChora d cd φ = true) := by
            simpa [iffF, andF, impF, WellScopedChora] using h
          exact hh.1.1) a env cEnv ↔
        ChoraEvalWith M trPred ψ (by
          have hh : (WellScopedChora d cd φ = true ∧ WellScopedChora d cd ψ = true) ∧
              (WellScopedChora d cd ψ = true ∧ WellScopedChora d cd φ = true) := by
            simpa [iffF, andF, impF, WellScopedChora] using h
          exact hh.1.2) a env cEnv) := by
  have hh : (WellScopedChora d cd φ = true ∧ WellScopedChora d cd ψ = true) ∧
      (WellScopedChora d cd ψ = true ∧ WellScopedChora d cd φ = true) := by
    simpa [iffF, andF, impF, WellScopedChora] using h
  have hφ : WellScopedChora d cd φ = true := hh.1.1
  have hψ : WellScopedChora d cd ψ = true := hh.1.2
  simp only [iffF, andF_eval, impF_eval,
    choraEvalWith_proof_irrel M trPred φ _ hφ,
    choraEvalWith_proof_irrel M trPred ψ _ hψ]
  tauto

theorem existsF_eval (M : UniverseModel.{u})
    (trPred : HigherObj M.Carrier → HigherObj M.Carrier → Prop)
    {d cd : ℕ} (φ : ChoraFormula) (h : WellScopedChora d cd (existsF φ) = true)
    (a : HigherObj M.Carrier) (env : Fin d → HigherObj M.Carrier)
    (cEnv : Fin cd → MetaClass M.Carrier) :
    ChoraEvalWith M trPred (existsF φ) h a env cEnv ↔
      ∃ y : HigherObj M.Carrier, ChoraEvalWith M trPred φ h a (choraPushEnv y env) cEnv := Iff.rfl

theorem forallF_eval (M : UniverseModel.{u})
    (trPred : HigherObj M.Carrier → HigherObj M.Carrier → Prop)
    {d cd : ℕ} (φ : ChoraFormula) (h : WellScopedChora d cd (forallF φ) = true)
    (a : HigherObj M.Carrier) (env : Fin d → HigherObj M.Carrier)
    (cEnv : Fin cd → MetaClass M.Carrier) :
    ChoraEvalWith M trPred (forallF φ) h a env cEnv ↔
      ∀ y : HigherObj M.Carrier, ChoraEvalWith M trPred φ h a (choraPushEnv y env) cEnv := by
  change (¬ ∃ y : HigherObj M.Carrier,
    ¬ ChoraEvalWith M trPred φ h a (choraPushEnv y env) cEnv) ↔ _
  rw [not_exists]
  constructor
  · intro h y
    by_contra hy
    exact h y hy
  · intro h y hy
    exact hy (h y)

theorem existsClassF_eval (M : UniverseModel.{u})
    (trPred : HigherObj M.Carrier → HigherObj M.Carrier → Prop)
    {d cd : ℕ} (φ : ChoraFormula) (h : WellScopedChora d cd (existsClassF φ) = true)
    (a : HigherObj M.Carrier) (env : Fin d → HigherObj M.Carrier)
    (cEnv : Fin cd → MetaClass M.Carrier) :
    ChoraEvalWith M trPred (existsClassF φ) h a env cEnv ↔
      ∃ S : MetaClass M.Carrier, ChoraEvalWith M trPred φ h a env (choraPushEnv S cEnv) := Iff.rfl

theorem forallClassF_eval (M : UniverseModel.{u})
    (trPred : HigherObj M.Carrier → HigherObj M.Carrier → Prop)
    {d cd : ℕ} (φ : ChoraFormula) (h : WellScopedChora d cd (forallClassF φ) = true)
    (a : HigherObj M.Carrier) (env : Fin d → HigherObj M.Carrier)
    (cEnv : Fin cd → MetaClass M.Carrier) :
    ChoraEvalWith M trPred (forallClassF φ) h a env cEnv ↔
      ∀ S : MetaClass M.Carrier, ChoraEvalWith M trPred φ h a env (choraPushEnv S cEnv) := by
  change (¬ ∃ S : MetaClass M.Carrier,
    ¬ ChoraEvalWith M trPred φ h a env (choraPushEnv S cEnv)) ↔ _
  rw [not_exists]
  constructor
  · intro h S
    by_contra hS
    exact h S hS
  · intro h S hS
    exact hS (h S)

/-- Level-zero evaluation is evaluation with the constantly false truth predicate. -/
theorem choraEval_zero_iff_evalWith (M : UniverseModel.{u})
    {d cd : ℕ} (φ : ChoraFormula) (h : WellScopedChora d cd φ = true)
    (a : HigherObj M.Carrier) (env : Fin d → HigherObj M.Carrier)
    (cEnv : Fin cd → MetaClass M.Carrier) :
    ChoraEval M 0 φ h a env cEnv ↔
      ChoraEvalWith M (fun _ _ => False) φ h a env cEnv := Iff.rfl
