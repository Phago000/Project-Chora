/-
Copyright (c) 2026 Project Chora. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Project Chora
-/
module

public import Chora.OrigFreeInEvalTermSemF

/-!
# Evaluation interfaces and semantic predicates for the formula free-in rules
-/
set_option linter.style.longLine false
set_option linter.unusedSimpArgs false
set_option linter.style.multiGoal false
set_option linter.style.numericProjections false
set_option linter.longDeclaration false
@[expose] public section

/-- Evaluation interface of a sibling syntax guard. -/
def OrigFreeInGuardEval (M : UniverseModel.{u})
    (trPred : HigherObj M.Carrier → HigherObj M.Carrier → Prop)
    (guard : ChoraTerm → ChoraFormula) (Gv : ℕ → Prop) : Prop :=
  ∀ {e : ℕ} (t : ChoraTerm) (ht : WellScopedChoraTerm e t = true)
    (hws : WellScopedChora e 0 (guard t) = true)
    (x : HigherObj M.Carrier) (env : Fin e → HigherObj M.Carrier)
    (cEnv : Fin 0 → MetaClass M.Carrier) (tv : ℕ)
    (_htv : ChoraEvalTerm M t ht x env = baseObj M (M.natEmbed tv)),
    ChoraEvalWith M trPred (guard t) hws x env cEnv ↔ Gv tv

/-- Semantic term-syntax guard used by the `mem` free-in rule. -/
def OrigFreeInTermGuard (tv : ℕ) : Prop :=
  ∃ t : OrigTerm, tv = origSyntaxTermCode t

/-- Semantic formula-syntax guard used by the `imp` free-in rule. -/
def OrigFreeInFormGuard (tv : ℕ) : Prop :=
  ∃ P : OrigFormula, tv = origMetaCode P

theorem origSyntaxGuardZeroF_zeroGuardEval (M : UniverseModel.{u})
    (trPred : HigherObj M.Carrier → HigherObj M.Carrier → Prop) :
    OrigFreeInGuardEval M trPred (origSyntaxGuardZeroF.{u} 0) OrigFreeInTermGuard := by
  intro e t ht hws x env cEnv tv htv
  constructor
  · intro H
    rcases (origSyntaxGuardZeroF_eval_nat M trPred 0 t ht hws x env cEnv tv htv).1 H with
      h0 | h1 | h2
    · exact h0.2
    · exact absurd h1.1 (by decide)
    · exact absurd h2.1 (by decide)
  · intro H
    exact (origSyntaxGuardZeroF_eval_nat M trPred 0 t ht hws x env cEnv tv htv).2
      (Or.inl ⟨rfl, H⟩)

theorem origSyntaxGuardZeroF_twoGuardEval (M : UniverseModel.{u})
    (trPred : HigherObj M.Carrier → HigherObj M.Carrier → Prop) :
    OrigFreeInGuardEval M trPred (origSyntaxGuardZeroF.{u} 2) OrigFreeInFormGuard := by
  intro e t ht hws x env cEnv tv htv
  constructor
  · intro H
    rcases (origSyntaxGuardZeroF_eval_nat M trPred 2 t ht hws x env cEnv tv htv).1 H with
      h0 | h1 | h2
    · exact absurd h0.1 (by decide)
    · exact absurd h1.1 (by decide)
    · exact h2.2
  · intro H
    exact (origSyntaxGuardZeroF_eval_nat M trPred 2 t ht hws x env cEnv tv htv).2
      (Or.inr (Or.inr ⟨rfl, H⟩))

theorem origFreeInEvalFormEqF_eval_nat (M : UniverseModel.{u})
    (trPred : HigherObj M.Carrier → HigherObj M.Carrier → Prop) {d : ℕ}
    (u v : ChoraTerm) (hu : WellScopedChoraTerm d u = true)
    (hv : WellScopedChoraTerm d v = true)
    (h : WellScopedChora d 0 (.e u v) = true)
    (x : HigherObj M.Carrier) (env : Fin d → HigherObj M.Carrier)
    (cEnv : Fin 0 → MetaClass M.Carrier) (uv vv : ℕ)
    (hue : ChoraEvalTerm M u hu x env = baseObj M (M.natEmbed uv))
    (hve : ChoraEvalTerm M v hv x env = baseObj M (M.natEmbed vv)) :
    ChoraEvalWith M trPred (.e u v) h x env cEnv ↔ uv = vv := by
  rw [choraEvalWith_proof_irrel M trPred (.e u v) h (eqF_wellScoped hu hv) x env cEnv]
  simp only [ChoraEvalWith, choraEvalTerm_proof_irrel M d u _ hu,
    choraEvalTerm_proof_irrel M d v _ hv]
  rw [hue, hve]
  constructor
  · intro hnum
    exact M.natEmbed_inj (baseObj_injective M hnum)
  · intro hnum
    rw [hnum]

theorem origFreeInEvalFormNotEq_eval_nat (M : UniverseModel.{u})
    (trPred : HigherObj M.Carrier → HigherObj M.Carrier → Prop) {d : ℕ}
    (u v : ChoraTerm) (hu : WellScopedChoraTerm d u = true)
    (hv : WellScopedChoraTerm d v = true)
    (h : WellScopedChora d 0 (notF (.e u v)) = true)
    (x : HigherObj M.Carrier) (env : Fin d → HigherObj M.Carrier)
    (cEnv : Fin 0 → MetaClass M.Carrier) (uv vv : ℕ)
    (hue : ChoraEvalTerm M u hu x env = baseObj M (M.natEmbed uv))
    (hve : ChoraEvalTerm M v hv x env = baseObj M (M.natEmbed vv)) :
    ChoraEvalWith M trPred (notF (.e u v)) h x env cEnv ↔ uv ≠ vv := by
  have hnum := origFreeInEvalFormEqF_eval_nat M trPred u v hu hv
    (eqF_wellScoped hu hv) x env cEnv uv vv hue hve
  rw [choraEvalWith_proof_irrel M trPred (notF (.e u v)) h
    (notF_wellScoped (eqF_wellScoped hu hv)) x env cEnv]
  change ¬ ChoraEvalWith M trPred (.e u v) (eqF_wellScoped hu hv) x env cEnv ↔ uv ≠ vv
  rw [hnum]

/-- Semantic body condition of a binary formula free-in rule. -/
def OrigFreeInBinSem (M : UniverseModel.{u}) (R : ℕ → Prop) (kc ck : ℕ)
    (Gv : ℕ → Prop) (kv cv kk : ℕ) (gv : HigherObj M.Carrier) : Prop :=
  kv = kc ∧
    ∃ sl sm sr t1v t2v : ℕ, ∃ B D : List ℕ,
      OrigSymLpPred sl ∧ R sm ∧ OrigSymRpPred sr ∧
      t1v = origEncode B ∧ t2v = origEncode D ∧
      ((higherMem M (baseObj M (M.natEmbed (code3 ck t1v kk))) gv ∧ Gv t2v) ∨
        (higherMem M (baseObj M (M.natEmbed (code3 ck t2v kk))) gv ∧ Gv t1v)) ∧
      cv = origEncode ([sl] ++ B ++ [sm] ++ D ++ [sr])

/-- Semantic body condition of an unparenthesised infix formula free-in rule (`mem`). -/
def OrigFreeInInfixSem (M : UniverseModel.{u}) (R : ℕ → Prop) (kc ck : ℕ)
    (Gv : ℕ → Prop) (kv cv kk : ℕ) (gv : HigherObj M.Carrier) : Prop :=
  kv = kc ∧
    ∃ sm t1v t2v : ℕ, ∃ B D : List ℕ,
      R sm ∧
      t1v = origEncode B ∧ t2v = origEncode D ∧
      ((higherMem M (baseObj M (M.natEmbed (code3 ck t1v kk))) gv ∧ Gv t2v) ∨
        (higherMem M (baseObj M (M.natEmbed (code3 ck t2v kk))) gv ∧ Gv t1v)) ∧
      cv = origEncode (B ++ [sm] ++ D)

/-- Semantic body condition of the `mem` free-in rule. -/
def OrigFreeInMemSem (M : UniverseModel.{u}) (kv cv kk : ℕ)
    (gv : HigherObj M.Carrier) : Prop :=
  OrigFreeInInfixSem M OrigSymMemPred 2 0 OrigFreeInTermGuard kv cv kk gv

/-- Semantic body condition of the `imp` free-in rule. -/
def OrigFreeInImpSem (M : UniverseModel.{u}) (kv cv kk : ℕ)
    (gv : HigherObj M.Carrier) : Prop :=
  OrigFreeInBinSem M OrigSymImpPred 2 2 OrigFreeInFormGuard kv cv kk gv

/-- Semantic body condition of the `rel` free-in rule. -/
def OrigFreeInRelSem (M : UniverseModel.{u}) (kv cv kk : ℕ)
    (gv : HigherObj M.Carrier) : Prop :=
  OrigFreeInIdx3Sem M OrigSymRelPred 2 1 kv cv kk gv

/-- Semantic body condition of the `neg` free-in rule. -/
def OrigFreeInNegSem (M : UniverseModel.{u}) (kv cv kk : ℕ)
    (gv : HigherObj M.Carrier) : Prop :=
  OrigFreeInUnarySem M OrigSymNegPred 2 2 kv cv kk gv

/-- Semantic body condition of the existential free-in rule. -/
def OrigFreeInExSem (M : UniverseModel.{u}) (kv cv kk : ℕ)
    (gv : HigherObj M.Carrier) : Prop :=
  kv = 2 ∧
    ∃ sex sv sl sr iv : ℕ, ∃ D : List ℕ,
      OrigSymExPred sex ∧ OrigSymVarPred iv sv ∧ OrigSymLpPred sl ∧ OrigSymRpPred sr ∧
      higherMem M (baseObj M (M.natEmbed (code3 2 (origEncode D) kk))) gv ∧
      kk ≠ iv ∧
      cv = origEncode ([sex] ++ [sv] ++ [sl] ++ D ++ [sr])
