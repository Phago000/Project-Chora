/-
Copyright (c) 2026 Project Chora. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Project Chora
-/
module

public import Chora.FOUBenchmark
public import Chora.CNFOrd
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# The faithful Stage 1 reference function

The model interface has local truncation functions `U_α` and `Θ_α`, and
`U(CNF(i))` is represented by the carrier element `univFn (cnfEmbed (cnfOfNat i))`.
Evaluation is restricted to that carrier element.  The reference sum adds the
distinct values definitionally named inside these initial segments.
-/
set_option linter.style.longLine false
@[expose] public section

/-- An admissible universe model with a CNF-indexed universe embedding and local functions. -/
structure LNGNAdmissibleModel.{u} extends UniverseModel.{u} where
  cnfEmbed : CNFOrd → Carrier
  univFnAt : CNFOrd → Carrier → Carrier
  thetaFnAt : CNFOrd → Carrier → Carrier
  univ_contains_nat : ∀ (α : CNFOrd) (k : ℕ), mem (natEmbed k) (univFn (cnfEmbed α))
  univFnAt_mem : ∀ (α : CNFOrd) (x : Carrier),
    mem x (univFn (cnfEmbed α)) → mem (univFnAt α x) (univFn (cnfEmbed α))
  univFnAt_agree : ∀ (α β : CNFOrd), β < α →
    univFnAt α (cnfEmbed β) = univFn (cnfEmbed β)
  thetaFnAt_mem : ∀ (α : CNFOrd) (x : Carrier),
    mem x (univFn (cnfEmbed α)) → mem (thetaFnAt α x) (univFn (cnfEmbed α))

/-- The carrier element representing the initial segment `U(α)`. -/
abbrev univCarrier (M : LNGNAdmissibleModel.{u}) (α : CNFOrd) : M.Carrier :=
  M.univFn (M.cnfEmbed α)

/-- Term evaluation inside `U(α)`, using the locally truncated function symbols. -/
def LNGNEvalInTerm (M : LNGNAdmissibleModel.{u}) (α : CNFOrd) {d : ℕ} :
    (t : LNGNTerm) → WellScopedTerm d t = true → M.Carrier → (Fin d → M.Carrier) → M.Carrier
  | .x, _, a, _ => a
  | .b i, h, _, env => env ⟨i.toNat, of_decide_eq_true h⟩
  | .u t, h, a, env => M.univFnAt α (LNGNEvalInTerm M α t h a env)
  | .theta t, h, a, env => M.thetaFnAt α (LNGNEvalInTerm M α t h a env)

/-- Formula evaluation inside `U(α)`, with quantifiers restricted to that initial segment. -/
def LNGNEvalIn (M : LNGNAdmissibleModel.{u}) (α : CNFOrd) {d : ℕ} :
    (φ : LNGNFormula) → WellScoped d φ = true → M.Carrier → (Fin d → M.Carrier) → Prop
  | .e t₁ t₂, h, a, env =>
      LNGNEvalInTerm M α t₁ ((Bool.and_eq_true _ _).mp h).1 a env =
        LNGNEvalInTerm M α t₂ ((Bool.and_eq_true _ _).mp h).2 a env
  | .m t₁ t₂, h, a, env =>
      M.mem (LNGNEvalInTerm M α t₁ ((Bool.and_eq_true _ _).mp h).1 a env)
        (LNGNEvalInTerm M α t₂ ((Bool.and_eq_true _ _).mp h).2 a env)
  | .n φ, h, a, env => ¬ LNGNEvalIn M α φ h a env
  | .c φ ψ, h, a, env =>
      LNGNEvalIn M α φ ((Bool.and_eq_true _ _).mp h).1 a env ∧
        LNGNEvalIn M α ψ ((Bool.and_eq_true _ _).mp h).2 a env
  | .q φ, h, a, env =>
      ∃ y : M.Carrier, M.mem y (univCarrier M α) ∧
        LNGNEvalIn M α φ h a (pushEnv y env)

private theorem lngnEvalInTerm_proof_irrel (M : LNGNAdmissibleModel.{u}) (α : CNFOrd)
    (d : ℕ) (t : LNGNTerm) (h₁ h₂ : WellScopedTerm d t = true)
    (a : M.Carrier) (env : Fin d → M.Carrier) :
    LNGNEvalInTerm M α t h₁ a env = LNGNEvalInTerm M α t h₂ a env := by
  induction t with
  | x => rfl
  | b i => exact congrArg env (Fin.ext rfl)
  | u t ih => exact congrArg (M.univFnAt α) (ih h₁ h₂)
  | theta t ih => exact congrArg (M.thetaFnAt α) (ih h₁ h₂)

private theorem lngnEvalIn_proof_irrel (M : LNGNAdmissibleModel.{u}) (α : CNFOrd)
    {d : ℕ} (φ : LNGNFormula) (h₁ h₂ : WellScoped d φ = true)
    (a : M.Carrier) (env : Fin d → M.Carrier) :
    LNGNEvalIn M α φ h₁ a env ↔ LNGNEvalIn M α φ h₂ a env := by
  induction φ generalizing d <;> simp only [LNGNEvalIn]

/-- `φ` defines `m` in `U(CNF(i))`, with all quantifiers restricted to that initial segment. -/
def LNGNDefIn (M : LNGNAdmissibleModel.{u}) (i : ℕ) (φ : LNGNFormula) (m : ℕ) : Prop :=
  ∃ hws : WellScoped 0 φ = true,
    ∀ z : M.Carrier, M.mem z (univCarrier M (cnfOfNat i)) →
      (LNGNEvalIn M (cnfOfNat i) φ hws z Fin.elim0 ↔ z = M.natEmbed m)

/-- A relative formula defines at most one natural number. -/
theorem lngnDefIn_unique (M : LNGNAdmissibleModel.{u}) (i : ℕ) (φ : LNGNFormula) :
    Set.Subsingleton {m : ℕ | LNGNDefIn M i φ m} := by
  intro m hm l hl
  rcases hm with ⟨hwm, Hm⟩
  rcases hl with ⟨hwl, Hl⟩
  let α := cnfOfNat i
  have hzm : M.mem (M.natEmbed m) (univCarrier M α) := M.univ_contains_nat α m
  have hEm : LNGNEvalIn M α φ hwm (M.natEmbed m) Fin.elim0 := (Hm _ hzm).2 rfl
  have hEl : LNGNEvalIn M α φ hwl (M.natEmbed m) Fin.elim0 :=
    (lngnEvalIn_proof_irrel M α φ hwm hwl _ _).1 hEm
  exact M.natEmbed_inj ((Hl _ hzm).1 hEl)

/-- Values defined by formulas of length at most `n` in the first `n` initial segments. -/
def LNGNRefCandidates (M : LNGNAdmissibleModel.{u}) (n : ℕ) : Set ℕ :=
  {m | ∃ i < n, ∃ φ : LNGNFormula, φ.len ≤ n ∧ LNGNDefIn M i φ m}

/-- The reference candidate set at a fixed bound is finite. -/
theorem finite_lngnRefCandidates (M : LNGNAdmissibleModel.{u}) (n : ℕ) :
    (LNGNRefCandidates M n).Finite := by
  let I : Set ℕ := {i | i < n}
  have hI : I.Finite := Set.finite_lt_nat n
  have hF : (lngnFormulasLe n).Finite := finite_lngnFormulasLe n
  have hU : (⋃ i ∈ I, ⋃ φ ∈ lngnFormulasLe n, {m | LNGNDefIn M i φ m}).Finite :=
    hI.biUnion (fun i _ => hF.biUnion (fun φ _ =>
      Set.Subsingleton.finite (lngnDefIn_unique M i φ)))
  refine hU.subset ?_
  intro m hm
  rcases hm with ⟨i, hi, φ, hlen, hdef⟩
  simp only [Set.mem_iUnion]
  exact ⟨i, hi, φ, hlen, hdef⟩

/-- The exact reference sum: add each defined value once. -/
noncomputable def LNGNRefStepSum (M : LNGNAdmissibleModel.{u}) (n : ℕ) : ℕ :=
  (finite_lngnRefCandidates M n).toFinset.sum id

/-- The capped reference step: one plus the exact sum. -/
noncomputable def LNGNRefStep (M : LNGNAdmissibleModel.{u}) (n : ℕ) : ℕ :=
  1 + LNGNRefStepSum M n

/-- Ten uncapped sum iterations from `hyper10`. -/
noncomputable def ReferenceLNGN_ExactSum (M : LNGNAdmissibleModel.{u}) : ℕ :=
  (LNGNRefStepSum M)^[10] hyper10

/-- Ten capped reference iterations from `hyper10`. -/
noncomputable def ReferenceLNGN (M : LNGNAdmissibleModel.{u}) : ℕ :=
  (LNGNRefStep M)^[10] hyper10

/-- Every member of a finite set is bounded by the sum of its elements. -/
theorem mem_lngnRefCandidates_le_sum {M : LNGNAdmissibleModel.{u}} {n m : ℕ}
    (hm : m ∈ LNGNRefCandidates M n) : m ≤ LNGNRefStepSum M n := by
  have hfin := finite_lngnRefCandidates M n
  have hmF : m ∈ hfin.toFinset := (Set.Finite.mem_toFinset hfin).2 hm
  have hsub : ({m} : Finset ℕ) ⊆ hfin.toFinset := by
    intro x hx
    rw [Finset.mem_singleton] at hx
    subst x
    exact hmF
  have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub
    (fun x _ _ => Nat.zero_le x)
  simpa [LNGNRefStepSum] using hle

/-- A value defined at `(i, φ)` below the bounds is strictly below the capped step. -/
theorem lt_lngnRefStep_of_defIn {M : LNGNAdmissibleModel.{u}} {n i : ℕ} {φ : LNGNFormula}
    {m : ℕ} (hi : i < n) (hlen : φ.len ≤ n) (hdef : LNGNDefIn M i φ m) :
    m < LNGNRefStep M n := by
  have hm : m ∈ LNGNRefCandidates M n := ⟨i, hi, φ, hlen, hdef⟩
  have hle := mem_lngnRefCandidates_le_sum hm
  unfold LNGNRefStep
  omega

/-- The exact sum is monotone in the bound. -/
theorem lngnRefStepSum_mono (M : LNGNAdmissibleModel.{u}) {n n' : ℕ} (hnn' : n ≤ n') :
    LNGNRefStepSum M n ≤ LNGNRefStepSum M n' := by
  have hsub : (finite_lngnRefCandidates M n).toFinset ⊆
      (finite_lngnRefCandidates M n').toFinset := by
    intro m hm
    have hm' : m ∈ LNGNRefCandidates M n :=
      (Set.Finite.mem_toFinset (finite_lngnRefCandidates M n)).1 hm
    rcases hm' with ⟨i, hi, φ, hlen, hdef⟩
    exact (Set.Finite.mem_toFinset (finite_lngnRefCandidates M n')).2
      ⟨i, lt_of_lt_of_le hi hnn', φ, le_trans hlen hnn', hdef⟩
  have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub
    (fun x _ _ => Nat.zero_le x)
  simpa [LNGNRefStepSum] using hle

/-- The capped reference step is monotone in the bound. -/
theorem lngnRefStep_mono (M : LNGNAdmissibleModel.{u}) {n n' : ℕ} (hnn' : n ≤ n') :
    LNGNRefStep M n ≤ LNGNRefStep M n' := by
  have h := lngnRefStepSum_mono M hnn'
  unfold LNGNRefStep
  omega

/-- The exact sum is no larger than the capped step. -/
theorem lngnRefStepSum_le_step (M : LNGNAdmissibleModel.{u}) (n : ℕ) :
    LNGNRefStepSum M n ≤ LNGNRefStep M n := by
  unfold LNGNRefStep
  omega

private theorem iterate_le_of_step_le {f g : ℕ → ℕ} (hg : Monotone g)
    (hfg : ∀ x : ℕ, f x ≤ g x) (x : ℕ) :
    ∀ k : ℕ, f^[k] x ≤ g^[k] x := by
  intro k
  induction k with
  | zero => exact le_rfl
  | succ k ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      exact le_trans (hfg _) (hg ih)

/-- The uncapped ten-fold reference value is at most the capped one. -/
theorem referenceLNGN_exactSum_le (M : LNGNAdmissibleModel.{u}) :
    ReferenceLNGN_ExactSum M ≤ ReferenceLNGN M := by
  unfold ReferenceLNGN_ExactSum ReferenceLNGN
  have hmono : Monotone (LNGNRefStep M) := fun _ _ h => lngnRefStep_mono M h
  exact iterate_le_of_step_le hmono
    (fun n => lngnRefStepSum_le_step M n) hyper10 10

/-- Candidate values when `code` bounds the syntax length. -/
def LNGNCodeCandidates (M : LNGNAdmissibleModel.{u}) (code : LNGNFormula → ℕ) (n : ℕ) :
    Set ℕ :=
  {m | ∃ i < n, ∃ φ : LNGNFormula, code φ < n ∧ LNGNDefIn M i φ m}

/-- A dominating code produces a subset of the reference candidates. -/
theorem lngnCodeCandidates_subset (M : LNGNAdmissibleModel.{u})
    (code : LNGNFormula → ℕ) (hle : ∀ φ, φ.len ≤ code φ) (n : ℕ) :
    LNGNCodeCandidates M code n ⊆ LNGNRefCandidates M n := by
  intro m hm
  rcases hm with ⟨i, hi, φ, hcode, hdef⟩
  exact ⟨i, hi, φ, le_trans (hle φ) (Nat.le_of_lt hcode), hdef⟩

/-- The coded candidate set is finite under a dominating code. -/
theorem finite_lngnCodeCandidates (M : LNGNAdmissibleModel.{u})
    (code : LNGNFormula → ℕ) (hle : ∀ φ, φ.len ≤ code φ) (n : ℕ) :
    (LNGNCodeCandidates M code n).Finite :=
  (finite_lngnRefCandidates M n).subset (lngnCodeCandidates_subset M code hle n)

/-- A dominating code always gives a sum no larger than the reference sum. -/
theorem lngnCodeStepSum_le_refStepSum (M : LNGNAdmissibleModel.{u})
    (code : LNGNFormula → ℕ) (hle : ∀ φ, φ.len ≤ code φ) (n : ℕ) :
    (finite_lngnCodeCandidates M code hle n).toFinset.sum id ≤ LNGNRefStepSum M n := by
  have hsub : (finite_lngnCodeCandidates M code hle n).toFinset ⊆
      (finite_lngnRefCandidates M n).toFinset := by
    intro m hm
    have hm' : m ∈ LNGNCodeCandidates M code n :=
      (Set.Finite.mem_toFinset (finite_lngnCodeCandidates M code hle n)).1 hm
    exact (Set.Finite.mem_toFinset (finite_lngnRefCandidates M n)).2
      (lngnCodeCandidates_subset M code hle n hm')
  have hle' := Finset.sum_le_sum_of_subset_of_nonneg hsub
    (fun x _ _ => Nat.zero_le x)
  simpa [LNGNRefStepSum] using hle'

private theorem lngnCodeStepSum_mono (M : LNGNAdmissibleModel.{u})
    (code : LNGNFormula → ℕ) (hle : ∀ φ, φ.len ≤ code φ) :
    Monotone (fun n : ℕ => (finite_lngnCodeCandidates M code hle n).toFinset.sum id) := by
  intro n n' hnn'
  have hsub : (finite_lngnCodeCandidates M code hle n).toFinset ⊆
      (finite_lngnCodeCandidates M code hle n').toFinset := by
    intro m hm
    have hm' : m ∈ LNGNCodeCandidates M code n :=
      (Set.Finite.mem_toFinset (finite_lngnCodeCandidates M code hle n)).1 hm
    rcases hm' with ⟨i, hi, φ, hcode, hdef⟩
    exact (Set.Finite.mem_toFinset (finite_lngnCodeCandidates M code hle n')).2
      ⟨i, lt_of_lt_of_le hi hnn', φ, lt_of_lt_of_le hcode hnn', hdef⟩
  have hle' := Finset.sum_le_sum_of_subset_of_nonneg hsub
    (fun x _ _ => Nat.zero_le x)
  exact hle'

/-- Any dominating-code ten-fold sum is at most the uncapped reference value. -/
theorem referenceLNGN_code_le_exactSum (M : LNGNAdmissibleModel.{u})
    (code : LNGNFormula → ℕ) (hle : ∀ φ, φ.len ≤ code φ) :
    (fun n : ℕ => (finite_lngnCodeCandidates M code hle n).toFinset.sum id)^[10] hyper10 ≤
      ReferenceLNGN_ExactSum M := by
  unfold ReferenceLNGN_ExactSum
  have hmono : Monotone (LNGNRefStepSum M) := fun _ _ h => lngnRefStepSum_mono M h
  exact iterate_le_of_step_le hmono
    (fun n => lngnCodeStepSum_le_refStepSum M code hle n) hyper10 10
