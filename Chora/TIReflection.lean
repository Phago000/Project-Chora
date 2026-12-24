/-
Copyright (c) 2026 Project Chora. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Project Chora
-/
module

public import Chora.ZFSetModel
public import Mathlib.SetTheory.ZFC.VonNeumann
public import Mathlib.SetTheory.Ordinal.Rank

/-!
# A self-contained reflection language

This module ports only the reflection core needed by Stage 5B.  It defines
rank-initial models, formulas with equality, membership and one distinguished
unary predicate, their semantics, predicate truncation, the reflection scheme
`TI`, and the least reflection ordinal.  The existence of a reflection ordinal
is always an explicit parameter.
-/

set_option linter.style.longLine false
set_option linter.unusedSimpArgs false
set_option linter.style.multiGoal false
@[expose] public section

/-- The `γ`-th rank initial segment as a type. -/
abbrev RankModel (γ : Ordinal.{0}) : Type 1 :=
  {x : ZFSet.{0} // x ∈ ZFSet.vonNeumann γ}

/-- Formulas with `n` free variables for the language `{=, ∈, R}`. -/
inductive ReflFormula : ℕ → Type
  | eq {n : ℕ} (i j : Fin n) : ReflFormula n
  | mem {n : ℕ} (i j : Fin n) : ReflFormula n
  | predR {n : ℕ} (i : Fin n) : ReflFormula n
  | neg {n : ℕ} (φ : ReflFormula n) : ReflFormula n
  | conj {n : ℕ} (φ ψ : ReflFormula n) : ReflFormula n
  | ex {n : ℕ} (φ : ReflFormula (n + 1)) : ReflFormula n

/-- Sentences have no free variables. -/
abbrev ReflSentence : Type := ReflFormula 0

namespace ReflFormula

/-- Empty-domain-safe falsity. -/
def bot {n : ℕ} : ReflFormula n :=
  .conj (.ex (.eq (Fin.last n) (Fin.last n)))
    (.neg (.ex (.eq (Fin.last n) (Fin.last n))))

/-- Truth is the negation of falsity. -/
def top {n : ℕ} : ReflFormula n :=
  .neg .bot

/-- Classical disjunction. -/
def disj {n : ℕ} (φ ψ : ReflFormula n) : ReflFormula n :=
  .neg (.conj (.neg φ) (.neg ψ))

/-- Classical implication. -/
def imp {n : ℕ} (φ ψ : ReflFormula n) : ReflFormula n :=
  .neg (.conj φ (.neg ψ))

/-- Classical biconditional. -/
def iff {n : ℕ} (φ ψ : ReflFormula n) : ReflFormula n :=
  .conj (.imp φ ψ) (.imp ψ φ)

/-- Universal quantification. -/
def all {n : ℕ} (φ : ReflFormula (n + 1)) : ReflFormula n :=
  .neg (.ex (.neg φ))

end ReflFormula

/-- Evaluation in `V_γ` with distinguished predicate `R`. -/
def ReflEval {n : ℕ} (γ : Ordinal.{0}) (R : ZFSet.{0}) :
    ReflFormula n → (Fin n → RankModel γ) → Prop
  | .eq i j, env => (env i).val = (env j).val
  | .mem i j, env => (env i).val ∈ (env j).val
  | .predR i, env => (env i).val ∈ R
  | .neg φ, env => ¬ ReflEval γ R φ env
  | .conj φ ψ, env => ReflEval γ R φ env ∧ ReflEval γ R ψ env
  | .ex φ, env =>
      ∃ x : RankModel γ, ReflEval γ R φ
        (Fin.snoc (α := fun _ => RankModel γ) env x)

/-- Satisfaction of reflection sentences. -/
def ReflSat (γ : Ordinal.{0}) (R : ZFSet.{0}) (σ : ReflSentence) : Prop :=
  ReflEval γ R σ Fin.elim0

/-- Extend a finite variable map under one binder. -/
def liftFin {m n : ℕ} (f : Fin m → Fin n) : Fin (m + 1) → Fin (n + 1) :=
  Fin.lastCases (Fin.last n) (fun i => (f i).castSucc)

@[simp] theorem liftFin_castSucc {m n : ℕ} (f : Fin m → Fin n) (i : Fin m) :
    liftFin f i.castSucc = (f i).castSucc := by
  simp [liftFin]

@[simp] theorem liftFin_last {m n : ℕ} (f : Fin m → Fin n) :
    liftFin f (Fin.last m) = Fin.last n := by
  simp [liftFin]

theorem snoc_comp_liftFin {α : Type _} {m n : ℕ} (f : Fin m → Fin n)
    (env : Fin n → α) (a : α) :
    ((fun i : Fin (m + 1) =>
        Fin.snoc (α := fun _ => α) env a (liftFin f i)) : Fin (m + 1) → α) =
      (Fin.snoc (α := fun _ => α) (fun i => env (f i)) a : Fin (m + 1) → α) := by
  funext i
  refine Fin.lastCases ?_ ?_ i
  · simp [liftFin]
  · intro j
    simp [liftFin]

/-- Reindex the free variables of a reflection formula. -/
def ReflFormula.reindex {m n : ℕ} (f : Fin m → Fin n) :
    ReflFormula m → ReflFormula n
  | .eq i j => .eq (f i) (f j)
  | .mem i j => .mem (f i) (f j)
  | .predR i => .predR (f i)
  | .neg φ => .neg (ReflFormula.reindex f φ)
  | .conj φ ψ => .conj (ReflFormula.reindex f φ) (ReflFormula.reindex f ψ)
  | .ex φ => .ex (ReflFormula.reindex (liftFin f) φ)

theorem eval_reindex {γ : Ordinal.{0}} {R : ZFSet.{0}} {m n : ℕ}
    (f : Fin m → Fin n) (φ : ReflFormula m) (env : Fin n → RankModel γ) :
    ReflEval γ R (ReflFormula.reindex f φ) env ↔
      ReflEval γ R φ (fun i => env (f i)) := by
  induction φ generalizing n with
  | eq i j => rfl
  | mem i j => rfl
  | predR i => rfl
  | neg φ ih => simp [ReflFormula.reindex, ReflEval, ih]
  | conj φ ψ ihφ ihψ => simp [ReflFormula.reindex, ReflEval, ihφ, ihψ]
  | ex φ ih =>
      simp only [ReflFormula.reindex, ReflEval]
      constructor
      · rintro ⟨x, hx⟩
        refine ⟨x, ?_⟩
        have h := (ih (liftFin f) (Fin.snoc env x)).mp hx
        simpa [snoc_comp_liftFin] using h
      · rintro ⟨x, hx⟩
        refine ⟨x, ?_⟩
        have h := (ih (liftFin f) (Fin.snoc env x)).mpr ?_
        · exact h
        · simpa [snoc_comp_liftFin] using hx

@[simp] theorem reflEval_bot {γ : Ordinal.{0}} {R : ZFSet.{0}} {n : ℕ}
    (env : Fin n → RankModel γ) :
    ReflEval γ R (ReflFormula.bot (n := n)) env ↔ False := by
  simp [ReflFormula.bot, ReflEval]

@[simp] theorem reflEval_top {γ : Ordinal.{0}} {R : ZFSet.{0}} {n : ℕ}
    (env : Fin n → RankModel γ) :
    ReflEval γ R (ReflFormula.top (n := n)) env ↔ True := by
  simp [ReflFormula.top, ReflEval]

@[simp] theorem reflEval_disj {γ : Ordinal.{0}} {R : ZFSet.{0}} {n : ℕ}
    (φ ψ : ReflFormula n) (env : Fin n → RankModel γ) :
    ReflEval γ R (ReflFormula.disj φ ψ) env ↔
      ReflEval γ R φ env ∨ ReflEval γ R ψ env := by
  classical
  simp only [ReflFormula.disj, ReflEval]
  tauto

@[simp] theorem reflEval_imp {γ : Ordinal.{0}} {R : ZFSet.{0}} {n : ℕ}
    (φ ψ : ReflFormula n) (env : Fin n → RankModel γ) :
    ReflEval γ R (ReflFormula.imp φ ψ) env ↔
      (ReflEval γ R φ env → ReflEval γ R ψ env) := by
  classical
  simp only [ReflFormula.imp, ReflEval]
  tauto

@[simp] theorem reflEval_iff {γ : Ordinal.{0}} {R : ZFSet.{0}} {n : ℕ}
    (φ ψ : ReflFormula n) (env : Fin n → RankModel γ) :
    ReflEval γ R (ReflFormula.iff φ ψ) env ↔
      (ReflEval γ R φ env ↔ ReflEval γ R ψ env) := by
  classical
  simp only [ReflFormula.iff, ReflFormula.imp, ReflEval]
  tauto

@[simp] theorem reflEval_all {γ : Ordinal.{0}} {R : ZFSet.{0}} {n : ℕ}
    (φ : ReflFormula (n + 1)) (env : Fin n → RankModel γ) :
    ReflEval γ R (ReflFormula.all φ) env ↔
      ∀ x : RankModel γ, ReflEval γ R φ (Fin.snoc env x) := by
  classical
  simp [ReflFormula.all, ReflEval]

/-- Restrict a predicate to the rank level `V_α`. -/
def truncPred (R : ZFSet.{0}) (α : Ordinal.{0}) : ZFSet.{0} :=
  ZFSet.sep (fun x => x ∈ ZFSet.vonNeumann α) R

@[simp] theorem mem_truncPred {R : ZFSet.{0}} {α : Ordinal.{0}}
    {x : ZFSet.{0}} :
    x ∈ truncPred R α ↔ x ∈ ZFSet.vonNeumann α ∧ x ∈ R := by
  simp [truncPred, and_comm]

theorem truncPred_subset_vonNeumann (R : ZFSet.{0}) (α : Ordinal.{0}) :
    truncPred R α ⊆ ZFSet.vonNeumann α := by
  intro x hx
  exact (mem_truncPred.mp hx).1

theorem truncPred_sep_of_le {α β : Ordinal.{0}} (h : α ≤ β)
    (P : ZFSet.{0} → Prop) :
    truncPred (ZFSet.sep P (ZFSet.vonNeumann β)) α =
      ZFSet.sep P (ZFSet.vonNeumann α) := by
  ext x
  simp only [mem_truncPred, ZFSet.mem_sep]
  constructor
  · rintro ⟨hxα, _, hp⟩
    exact ⟨hxα, hp⟩
  · rintro ⟨hxα, hp⟩
    exact ⟨hxα, ZFSet.vonNeumann_subset_of_le h hxα, hp⟩

/-- The second-order reflection scheme, defined as a predicate. -/
def TI (κ : Ordinal.{0}) : Prop :=
  ∀ r : ℕ, 2 ≤ r →
  ∀ R : ZFSet.{0}, R ⊆ ZFSet.vonNeumann κ →
  ∀ φ : ReflSentence,
    ReflSat (κ + (r : Ordinal.{0})) R φ →
    ∃ α < κ, ReflSat (α + (r : Ordinal.{0})) (truncPred R α) φ

/-- The same scheme with the distinguished predicate presented by separation. -/
theorem TI_iff_pred (κ : Ordinal.{0}) :
    TI κ ↔
      ∀ (r : ℕ), 2 ≤ r →
      ∀ (P : ZFSet.{0} → Prop), ∀ φ : ReflSentence,
        ReflSat (κ + (r : Ordinal.{0}))
            (ZFSet.sep P (ZFSet.vonNeumann κ)) φ →
        ∃ α < κ, ReflSat (α + (r : Ordinal.{0}))
            (truncPred (ZFSet.sep P (ZFSet.vonNeumann κ)) α) φ := by
  constructor
  · intro hTI r hr P φ hs
    exact hTI r hr (ZFSet.sep P (ZFSet.vonNeumann κ))
      (ZFSet.sep_subset (p := P) (x := ZFSet.vonNeumann κ)) φ hs
  · intro hP r hr R hR φ hs
    let P : ZFSet.{0} → Prop := fun x => x ∈ R
    have hEq : ZFSet.sep P (ZFSet.vonNeumann κ) = R := by
      ext x
      constructor
      · intro hx
        exact (ZFSet.mem_sep.mp hx).2
      · intro hx
        exact ZFSet.mem_sep.mpr ⟨hR hx, hx⟩
    have hs' : ReflSat (κ + (r : Ordinal.{0}))
        (ZFSet.sep P (ZFSet.vonNeumann κ)) φ := by
      rw [hEq]
      exact hs
    have h := hP r hr P φ hs'
    rw [hEq] at h
    exact h

/-- The least ordinal satisfying `TI`. -/
noncomputable def leastTI (h : ∃ κ : Ordinal.{0}, TI κ) : Ordinal.{0} :=
  WellFounded.min Ordinal.lt_wf {κ : Ordinal.{0} | TI κ} h

/-- The least reflection ordinal satisfies the reflection scheme. -/
theorem leastTI_spec (h : ∃ κ : Ordinal.{0}, TI κ) : TI (leastTI h) := by
  simpa [leastTI] using
    (WellFounded.prop_min (p := fun κ : Ordinal.{0} => TI κ)
      Ordinal.lt_wf h)

theorem leastTI_le (h : ∃ κ : Ordinal.{0}, TI κ) {κ : Ordinal.{0}}
    (hκ : TI κ) : leastTI h ≤ κ := by
  have hnot : ¬ κ < WellFounded.min Ordinal.lt_wf
      {κ : Ordinal.{0} | TI κ} h := by
    simpa using (WellFounded.not_lt_min Ordinal.lt_wf
      {κ : Ordinal.{0} | TI κ} (x := κ) hκ)
  exact le_of_not_gt (by simpa [leastTI] using hnot)

theorem not_TI_of_lt_leastTI (h : ∃ κ : Ordinal.{0}, TI κ)
    {α : Ordinal.{0}} (hα : α < leastTI h) : ¬ TI α := by
  intro hTI
  exact (not_le_of_gt hα) (leastTI_le h hTI)

end
