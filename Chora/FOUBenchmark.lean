/-
Copyright (c) 2026 Project Chora. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Project Chora
-/
module

public import Chora.LNGNSyntax
public import Chora.KnuthUp
public import Chora.UniverseModel
public import Mathlib.Order.Lattice.Nat
public import Mathlib.Data.Set.Finite.Lattice

/-!
# The universal-domain first-order benchmark

Evaluation ranges over the full carrier of any `UniverseModel`.  A number is
named by a closed formula when exactly that embedded finite ordinal satisfies
the formula.  The benchmark step is one plus the supremum of the named values
of all formulas below the current code length.
-/
set_option linter.style.longLine false
@[expose] public section

universe u v

/-- Extend an environment by a new variable. -/
def pushEnv {α : Type u} {d : ℕ} (y : α) (env : Fin d → α) : Fin (d + 1) → α :=
  Fin.cases y env

/-- Evaluation of a well-scoped term in a universe model, over its full domain. -/
def FOUEvalTerm (M : UniverseModel.{u}) {d : ℕ} :
    (t : LNGNTerm) → WellScopedTerm d t = true → M.Carrier → (Fin d → M.Carrier) → M.Carrier
  | .x, _, a, _ => a
  | .b i, h, _, env => env ⟨i.toNat, of_decide_eq_true h⟩
  | .u t, h, a, env => M.univFn (FOUEvalTerm M t h a env)
  | .theta t, h, a, env => M.thetaFn (FOUEvalTerm M t h a env)

/-- Evaluation of a well-scoped formula in a universe model, over its full domain. -/
def FOUEval (M : UniverseModel.{u}) {d : ℕ} :
    (φ : LNGNFormula) → WellScoped d φ = true → M.Carrier → (Fin d → M.Carrier) → Prop
  | .e t₁ t₂, h, a, env =>
      FOUEvalTerm M t₁ ((Bool.and_eq_true _ _).mp h).1 a env =
        FOUEvalTerm M t₂ ((Bool.and_eq_true _ _).mp h).2 a env
  | .m t₁ t₂, h, a, env =>
      M.mem (FOUEvalTerm M t₁ ((Bool.and_eq_true _ _).mp h).1 a env)
        (FOUEvalTerm M t₂ ((Bool.and_eq_true _ _).mp h).2 a env)
  | .n φ, h, a, env => ¬ FOUEval M φ h a env
  | .c φ ψ, h, a, env =>
      FOUEval M φ ((Bool.and_eq_true _ _).mp h).1 a env ∧
        FOUEval M ψ ((Bool.and_eq_true _ _).mp h).2 a env
  | .q φ, h, a, env => ∃ y : M.Carrier, FOUEval M φ h a (pushEnv y env)

/-- Term evaluation does not depend on the proof of well-scopedness. -/
theorem fouEvalTerm_proof_irrel (M : UniverseModel.{u}) (d : ℕ) (t : LNGNTerm)
    (h₁ h₂ : WellScopedTerm d t = true) (a : M.Carrier) (env : Fin d → M.Carrier) :
    FOUEvalTerm M t h₁ a env = FOUEvalTerm M t h₂ a env := by
  induction t with
  | x => rfl
  | b i => exact congrArg env (Fin.ext rfl)
  | u t ih => exact congrArg M.univFn (ih h₁ h₂)
  | theta t ih => exact congrArg M.thetaFn (ih h₁ h₂)

/-- Formula evaluation does not depend on the proof of well-scopedness. -/
theorem fouEval_proof_irrel (M : UniverseModel.{u}) {d : ℕ} (φ : LNGNFormula)
    (h₁ h₂ : WellScoped d φ = true) (a : M.Carrier) (env : Fin d → M.Carrier) :
    FOUEval M φ h₁ a env ↔ FOUEval M φ h₂ a env := by
  induction φ generalizing d <;> simp only [FOUEval]

/-- A closed formula names `k` when its full-domain truth set is exactly `{k}`. -/
def FOUName (M : UniverseModel.{u}) (φ : LNGNFormula) (k : ℕ) : Prop :=
  ∃ hws : WellScoped 0 φ = true,
    ∀ a : M.Carrier, FOUEval M φ hws a Fin.elim0 ↔ a = M.natEmbed k

/-- Uniqueness of the number named by a formula. -/
theorem fouName_unique (M : UniverseModel.{u}) (φ : LNGNFormula) :
    Set.Subsingleton {k : ℕ | FOUName M φ k} := by
  intro k hk l hl
  rcases hk with ⟨hwk, Hk⟩
  rcases hl with ⟨hwl, Hl⟩
  have hEk : FOUEval M φ hwk (M.natEmbed k) Fin.elim0 := (Hk _).2 rfl
  have hEl : FOUEval M φ hwl (M.natEmbed k) Fin.elim0 :=
    (fouEval_proof_irrel M φ hwk hwl _ _).1 hEk
  exact M.natEmbed_inj ((Hl _).1 hEl)

/-- The numbers named by formulas whose code length is at most `n`. -/
def FOUCandidates (M : UniverseModel.{u}) (n : ℕ) : Set ℕ :=
  {k | ∃ φ : LNGNFormula, φ.len ≤ n ∧ FOUName M φ k}

/-- Only finitely many numbers are named by formulas of bounded length. -/
theorem finite_fouCandidates (M : UniverseModel.{u}) (n : ℕ) :
    (FOUCandidates M n).Finite := by
  have hfin : (⋃ φ ∈ lngnFormulasLe n, {k : ℕ | FOUName M φ k}).Finite :=
    (finite_lngnFormulasLe n).biUnion
      (fun φ _ => Set.Subsingleton.finite (fouName_unique M φ))
  refine hfin.subset ?_
  intro k hk
  rcases hk with ⟨φ, hlen, hname⟩
  simp only [Set.mem_iUnion]
  exact ⟨φ, hlen, hname⟩

/-- The universal-domain benchmark step at code bound `n`. -/
noncomputable def FOUStep (M : UniverseModel.{u}) (n : ℕ) : ℕ :=
  1 + sSup (insert 0 (FOUCandidates M n))

/-- Every named value at length bound `n` is strictly below the benchmark step. -/
theorem lt_fouStep_of_name (M : UniverseModel.{u}) {n k : ℕ} (φ : LNGNFormula)
    (hlen : φ.len ≤ n) (hname : FOUName M φ k) : k < FOUStep M n := by
  have hfin : (insert 0 (FOUCandidates M n)).Finite :=
    (finite_fouCandidates M n).insert 0
  have hk : k ∈ insert 0 (FOUCandidates M n) := Or.inr ⟨φ, hlen, hname⟩
  have hle : k ≤ sSup (insert 0 (FOUCandidates M n)) :=
    le_csSup hfin.bddAbove hk
  unfold FOUStep
  omega

/-- A step is at most `m` iff every candidate (including the padding zero) is below `m`. -/
theorem fouStep_le_iff (M : UniverseModel.{u}) (n m : ℕ) :
    FOUStep M n ≤ m ↔ ∀ k ∈ insert 0 (FOUCandidates M n), k < m := by
  let S := insert 0 (FOUCandidates M n)
  have hfin : S.Finite := (finite_fouCandidates M n).insert 0
  have hne : S.Nonempty := ⟨0, Or.inl rfl⟩
  constructor
  · intro h k hk
    have hle : k ≤ sSup S := le_csSup hfin.bddAbove hk
    unfold FOUStep at h
    change 1 + sSup S ≤ m at h
    omega
  · intro h
    have h0 : 0 < m := h 0 (Or.inl rfl)
    have hsup : sSup S ≤ m - 1 := by
      apply csSup_le hne
      intro k hk
      have hk' : k < m := h k hk
      omega
    unfold FOUStep
    change 1 + sSup S ≤ m
    omega

/-- The predecessor of a step is zero or is itself a named candidate. -/
theorem pred_fouStep_eq_zero_or_mem (M : UniverseModel.{u}) (n : ℕ) :
    FOUStep M n - 1 = 0 ∨ FOUStep M n - 1 ∈ FOUCandidates M n := by
  let S := insert 0 (FOUCandidates M n)
  have hfin : S.Finite := (finite_fouCandidates M n).insert 0
  have hne : S.Nonempty := ⟨0, Or.inl rfl⟩
  have hstep : FOUStep M n - 1 = sSup S := by
    unfold FOUStep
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

/-- The benchmark step is monotone in the code-length bound. -/
theorem fouStep_mono (M : UniverseModel.{u}) {n m : ℕ} (hnm : n ≤ m) :
    FOUStep M n ≤ FOUStep M m := by
  rw [fouStep_le_iff]
  intro k hk
  rcases hk with hk0 | hk
  · rw [hk0]
    unfold FOUStep
    omega
  · rcases hk with ⟨φ, hlen, hname⟩
    exact lt_fouStep_of_name M φ (le_trans hlen hnm) hname

private theorem map_pushEnv {α : Type u} {β : Type v} (f : α → β) {d : ℕ}
    (y : α) (env : Fin d → α) :
    (fun i : Fin (d + 1) => f (pushEnv y env i)) =
      pushEnv (f y) (fun i : Fin d => f (env i)) := by
  funext i
  refine Fin.cases ?_ ?_ i <;> simp [pushEnv]

private theorem fouEvalTerm_iso {M : UniverseModel.{u}} {N : UniverseModel.{v}}
    (e : ModelIso M N) :
    ∀ {d : ℕ} (t : LNGNTerm) (h : WellScopedTerm d t = true)
      (a : M.Carrier) (env : Fin d → M.Carrier),
      e.toEquiv (FOUEvalTerm M t h a env) =
        FOUEvalTerm N t h (e.toEquiv a) (fun i => e.toEquiv (env i)) := by
  intro d t
  induction t with
  | x => intro h a env; rfl
  | b i => intro h a env; rfl
  | u t ih =>
      intro h a env
      have ht : WellScopedTerm d t = true := h
      change e.toEquiv (M.univFn (FOUEvalTerm M t ht a env)) =
        N.univFn (FOUEvalTerm N t ht (e.toEquiv a) (fun i => e.toEquiv (env i)))
      rw [e.univFn_comm, ih ht]
  | theta t ih =>
      intro h a env
      have ht : WellScopedTerm d t = true := h
      change e.toEquiv (M.thetaFn (FOUEvalTerm M t ht a env)) =
        N.thetaFn (FOUEvalTerm N t ht (e.toEquiv a) (fun i => e.toEquiv (env i)))
      rw [e.thetaFn_comm, ih ht]

private theorem fouEval_iso {M : UniverseModel.{u}} {N : UniverseModel.{v}}
    (e : ModelIso M N) :
    ∀ {d : ℕ} (φ : LNGNFormula) (h : WellScoped d φ = true)
      (a : M.Carrier) (env : Fin d → M.Carrier),
      FOUEval M φ h a env ↔
        FOUEval N φ h (e.toEquiv a) (fun i => e.toEquiv (env i)) := by
  intro d φ
  induction φ generalizing d with
  | e t₁ t₂ =>
      intro h a env
      have hh := (Bool.and_eq_true _ _).mp h
      simp only [FOUEval]
      rw [← fouEvalTerm_iso e t₁ hh.1 a env, ← fouEvalTerm_iso e t₂ hh.2 a env]
      exact e.toEquiv.apply_eq_iff_eq.symm
  | m t₁ t₂ =>
      intro h a env
      have hh := (Bool.and_eq_true _ _).mp h
      simp only [FOUEval]
      rw [← fouEvalTerm_iso e t₁ hh.1 a env, ← fouEvalTerm_iso e t₂ hh.2 a env]
      exact (e.mem_iff _ _).symm
  | n φ ih =>
      intro h a env
      simp only [FOUEval]
      constructor
      · intro hn hN
        exact hn ((ih h a env).2 hN)
      · intro hn hM
        exact hn ((ih h a env).1 hM)
  | c φ ψ ihφ ihψ =>
      intro h a env
      have hh := (Bool.and_eq_true _ _).mp h
      simp only [FOUEval]
      constructor
      · rintro ⟨hφ, hψ⟩
        exact ⟨(ihφ hh.1 a env).1 hφ, (ihψ hh.2 a env).1 hψ⟩
      · rintro ⟨hφ, hψ⟩
        exact ⟨(ihφ hh.1 a env).2 hφ, (ihψ hh.2 a env).2 hψ⟩
  | q φ ih =>
      intro h a env
      simp only [FOUEval]
      constructor
      · rintro ⟨y, hy⟩
        refine ⟨e.toEquiv y, ?_⟩
        have hmap := (ih h a (pushEnv y env)).1 hy
        rw [map_pushEnv e.toEquiv y env] at hmap
        exact hmap
      · rintro ⟨yN, hyN⟩
        let y := e.toEquiv.symm yN
        refine ⟨y, ?_⟩
        have hyN' : FOUEval N φ h (e.toEquiv a)
            (pushEnv (e.toEquiv y) (fun i => e.toEquiv (env i))) := by
          simpa [y] using hyN
        exact (ih h a (pushEnv y env)).2 (by
          rw [map_pushEnv e.toEquiv y env]
          exact hyN')

private theorem fouName_iso_forward {M : UniverseModel.{u}}
    {N : UniverseModel.{v}} (e : ModelIso M N) {φ : LNGNFormula} {k : ℕ}
    (hk : FOUName M φ k) : FOUName N φ k := by
  rcases hk with ⟨hws, H⟩
  refine ⟨hws, fun b => ?_⟩
  let a := e.toEquiv.symm b
  have hNiff : FOUEval N φ hws b Fin.elim0 ↔ FOUEval M φ hws a Fin.elim0 := by
    have h := (fouEval_iso e φ hws a Fin.elim0).symm
    have hb : e.toEquiv a = b := e.toEquiv.apply_symm_apply b
    have hfun : (fun i : Fin 0 => e.toEquiv (Fin.elim0 i)) = Fin.elim0 := by
      funext i
      exact Fin.elim0 i
    simpa [a, hb, hfun] using h
  rw [hNiff, H a]
  rw [show b = e.toEquiv a from (e.toEquiv.apply_symm_apply b).symm]
  rw [← e.natEmbed_comm k]
  exact e.toEquiv.apply_eq_iff_eq.symm

private theorem fouName_iso_iff {M : UniverseModel.{u}} {N : UniverseModel.{v}}
    (e : ModelIso M N) (φ : LNGNFormula) (k : ℕ) : FOUName M φ k ↔ FOUName N φ k :=
  ⟨fouName_iso_forward e, fun hk => fouName_iso_forward (ModelIso.symm e) hk⟩

private theorem fouCandidates_iso_invariant {M : UniverseModel.{u}}
    {N : UniverseModel.{v}} (e : ModelIso M N) (n : ℕ) :
    FOUCandidates M n = FOUCandidates N n := by
  ext k
  constructor
  · rintro ⟨φ, hlen, hname⟩
    exact ⟨φ, hlen, (fouName_iso_iff e φ k).1 hname⟩
  · rintro ⟨φ, hlen, hname⟩
    exact ⟨φ, hlen, (fouName_iso_iff e φ k).2 hname⟩

/-- The benchmark step is invariant under model isomorphism. -/
theorem fouStep_iso_invariant {M : UniverseModel.{u}} {N : UniverseModel.{v}}
    (e : ModelIso M N) (n : ℕ) : FOUStep M n = FOUStep N n := by
  unfold FOUStep
  rw [fouCandidates_iso_invariant e n]

/-- The ten-step universal-domain benchmark starting from `hyper10`. -/
noncomputable def FOU10 (M : UniverseModel.{u}) : ℕ := (FOUStep M)^[10] hyper10

/-- `FOU10` is invariant under model isomorphism. -/
theorem fou10_iso_invariant {M : UniverseModel.{u}} {N : UniverseModel.{v}}
    (e : ModelIso M N) : FOU10 M = FOU10 N := by
  unfold FOU10
  have hiter : ∀ k : ℕ, (FOUStep M)^[k] hyper10 = (FOUStep N)^[k] hyper10 := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih =>
        calc
          (FOUStep M)^[k + 1] hyper10 = FOUStep M ((FOUStep M)^[k] hyper10) :=
            Function.iterate_succ_apply' _ k _
          _ = FOUStep M ((FOUStep N)^[k] hyper10) := by rw [ih]
          _ = FOUStep N ((FOUStep N)^[k] hyper10) :=
            fouStep_iso_invariant e ((FOUStep N)^[k] hyper10)
          _ = (FOUStep N)^[k + 1] hyper10 :=
            (Function.iterate_succ_apply' _ k _).symm
  exact hiter 10
