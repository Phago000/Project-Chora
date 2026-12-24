/-
Copyright (c) 2026 Project Chora. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Project Chora
-/
module
public import Chora.OrigSatTermEvalF
public import Chora.OrigSyntaxEvalTermSymF
/-!
# Semantic evaluation of the term clause extensions and right-hand sides

The term clauses are evaluated at the six-push environment `origRuleEnv`, where
`var 5, …, var 0` evaluate to `A, …, F`.  This file evaluates the variable and
constant clause antecedents and right-hand sides, exposing the natural semantic
conditions needed by the canonical bridge.
-/
set_option linter.style.longLine false
set_option linter.unusedSimpArgs false
set_option linter.style.multiGoal false
set_option linter.style.numericProjections false
set_option linter.longDeclaration false
set_option linter.unusedVariables false
@[expose] public section

universe u

/-! ## General-`cd` versions of the base atom evaluations -/

/-- A base-object test is evaluation of a base object. -/
theorem baseF_eval_exists (M : UniverseModel.{u})
    (trPred : HigherObj M.Carrier → HigherObj M.Carrier → Prop) {d cd : ℕ}
    (t : ChoraTerm) (h : WellScopedChora d cd (baseF t) = true)
    (ht : WellScopedChoraTerm d t = true)
    (x : HigherObj M.Carrier) (env : Fin d → HigherObj M.Carrier)
    (cEnv : Fin cd → MetaClass M.Carrier) :
    ChoraEvalWith M trPred (baseF t) h x env cEnv ↔
      ∃ a : M.Carrier, ChoraEvalTerm M t ht x env = baseObj M a := by
  have h0 : WellScopedChora d 0 (baseF t) = true := baseF_wellScoped ht
  rw [choraEvalWith_cd_drop M trPred (baseF t) h0 h x env cEnv]
  rw [baseF_eval M trPred t h0 ht x env Fin.elim0]
  constructor
  · intro h0'
    cases hv : ChoraEvalTerm M t ht x env with
    | mk m c =>
        rw [hv] at h0'
        cases h0'
        exact ⟨c, rfl⟩
  · rintro ⟨a, ha⟩
    rw [ha]
    rfl

theorem origStdNatF_eval_cd (M : UniverseModel.{u})
    (trPred : HigherObj M.Carrier → HigherObj M.Carrier → Prop) {d cd : ℕ}
    (t : ChoraTerm) (h : WellScopedChora d cd (stdNatF t) = true)
    (ht : WellScopedChoraTerm d t = true)
    (x : HigherObj M.Carrier) (env : Fin d → HigherObj M.Carrier)
    (cEnv : Fin cd → MetaClass M.Carrier) :
    ChoraEvalWith M trPred (stdNatF t) h x env cEnv ↔
      ∃ k : ℕ, ChoraEvalTerm M t ht x env = baseObj M (M.natEmbed k) := by
  have h0 : WellScopedChora d 0 (stdNatF t) = true := stdNatF_wellScoped ht
  rw [choraEvalWith_cd_drop M trPred (stdNatF t) h0 h x env cEnv]
  exact stdNatF_eval M trPred t h0 ht x env Fin.elim0

theorem origZeroF_eval_cd (M : UniverseModel.{u})
    (trPred : HigherObj M.Carrier → HigherObj M.Carrier → Prop) {d cd : ℕ}
    (t : ChoraTerm) (h : WellScopedChora d cd (zeroF t) = true)
    (ht : WellScopedChoraTerm d t = true)
    (x : HigherObj M.Carrier) (env : Fin d → HigherObj M.Carrier)
    (cEnv : Fin cd → MetaClass M.Carrier) :
    ChoraEvalWith M trPred (zeroF t) h x env cEnv ↔
      ChoraEvalTerm M t ht x env = baseObj M (M.natEmbed 0) := by
  have h0 : WellScopedChora d 0 (zeroF t) = true := zeroF_wellScoped ht
  rw [choraEvalWith_cd_drop M trPred (zeroF t) h0 h x env cEnv]
  exact zeroF_eval M trPred t h0 ht x env Fin.elim0

theorem origEnvLookupF_eval_cd (M : UniverseModel.{u})
    (trPred : HigherObj M.Carrier → HigherObj M.Carrier → Prop) {d cd : ℕ}
    (E i y : ChoraTerm) (hE : WellScopedChoraTerm d E = true)
    (hi : WellScopedChoraTerm d i = true) (hy : WellScopedChoraTerm d y = true)
    (h : WellScopedChora d cd (envLookupF E i y) = true)
    (x : HigherObj M.Carrier) (env : Fin d → HigherObj M.Carrier)
    (cEnv : Fin cd → MetaClass M.Carrier) :
    ChoraEvalWith M trPred (envLookupF E i y) h x env cEnv ↔
      ∃ (kv : ℕ) (yv : M.Carrier),
        ChoraEvalTerm M i hi x env = baseObj M (M.natEmbed kv) ∧
        ChoraEvalTerm M y hy x env = baseObj M yv ∧
        EnvLookupSem M (ChoraEvalTerm M E hE x env) kv yv := by
  have h0 : WellScopedChora d 0 (envLookupF E i y) = true :=
    envLookupF_wellScoped hE hi hy
  rw [choraEvalWith_cd_drop M trPred (envLookupF E i y) h0 h x env cEnv]
  exact envLookupF_eval M trPred E i y hE hi hy h0 x env Fin.elim0

theorem origSyntaxSymIdxF_eval_cd {R : ℕ → ℕ → Prop} (r : ChoraRel2.{u} R)
    (M : UniverseModel.{u})
    (trPred : HigherObj M.Carrier → HigherObj M.Carrier → Prop) {d cd : ℕ}
    (i c : ChoraTerm) (hi : WellScopedChoraTerm d i = true)
    (hc : WellScopedChoraTerm d c = true)
    (h : WellScopedChora d cd (origSyntaxSymIdxF.{u} r i c) = true)
    (x : HigherObj M.Carrier) (env : Fin d → HigherObj M.Carrier)
    (cEnv : Fin cd → MetaClass M.Carrier) (iv cv : ℕ)
    (hie : ChoraEvalTerm M i hi x env = baseObj M (M.natEmbed iv))
    (hce : ChoraEvalTerm M c hc x env = baseObj M (M.natEmbed cv)) :
    ChoraEvalWith M trPred (origSyntaxSymIdxF.{u} r i c) h x env cEnv ↔
      ∃ sv : ℕ, R iv sv ∧ cv = origEncode [sv] := by
  have h0 : WellScopedChora d 0 (origSyntaxSymIdxF.{u} r i c) = true :=
    origSyntaxSymIdxF_wellScoped r hi hc
  rw [choraEvalWith_cd_drop M trPred (origSyntaxSymIdxF.{u} r i c) h0 h x env cEnv]
  exact origSyntaxSymIdxF_eval_nat r M trPred i c hi hc h0 x env Fin.elim0 iv cv hie hce

/-! ## Variable clause -/

/-- Evaluation of the variable-clause antecedent at the six-push rule
environment. -/
theorem origSatTermVarExtraF_eval (M : UniverseModel.{u})
    (trPred : HigherObj M.Carrier → HigherObj M.Carrier → Prop) {cd : ℕ}
    (x : HigherObj M.Carrier) (cEnv : Fin cd → MetaClass M.Carrier)
    (A B C D E F : HigherObj M.Carrier)
    (h : WellScopedChora 6 cd
      (origSatTermVarExtraF.{u} (var 5) (var 4) (var 3) (var 2) (var 1) (var 0)) = true) :
    ChoraEvalWith M trPred
        (origSatTermVarExtraF.{u} (var 5) (var 4) (var 3) (var 2) (var 1) (var 0)) h x
        (origRuleEnv A B C D E F Fin.elim0) cEnv ↔
      ∃ (vv : M.Carrier) (ev fv sv : ℕ),
        D = baseObj M vv ∧ E = baseObj M (M.natEmbed ev) ∧
          F = baseObj M (M.natEmbed fv) ∧ OrigSymVarPred ev sv ∧
          fv = origEncode [sv] := by
  unfold origSatTermVarExtraF at h ⊢
  have hB := wf_andF_left h
  have hR1 := wf_andF_right h
  have hE := wf_andF_left hR1
  have hR2 := wf_andF_right hR1
  have hF := wf_andF_left hR2
  have hSym := wf_andF_right hR2
  have v5 := wellScoped_var (d := 6) (k := 5) (by omega)
  have v4 := wellScoped_var (d := 6) (k := 4) (by omega)
  have v3 := wellScoped_var (d := 6) (k := 3) (by omega)
  have v2 := wellScoped_var (d := 6) (k := 2) (by omega)
  have v1 := wellScoped_var (d := 6) (k := 1) (by omega)
  have v0 := wellScoped_var (d := 6) (k := 0) (by omega)
  rw [andF_eval_canon M trPred _ _ h hB hR1 x (origRuleEnv A B C D E F Fin.elim0) cEnv]
  rw [andF_eval_canon M trPred _ _ hR1 hE hR2 x (origRuleEnv A B C D E F Fin.elim0) cEnv]
  rw [andF_eval_canon M trPred _ _ hR2 hF hSym x (origRuleEnv A B C D E F Fin.elim0) cEnv]
  constructor
  · rintro ⟨hbase, hrest⟩
    rcases hrest with ⟨hstdE, hrest⟩
    rcases hrest with ⟨hstdF, hsym⟩
    rcases (baseF_eval_exists M trPred (var 2) hB v2 x (origRuleEnv A B C D E F Fin.elim0) cEnv).1 hbase with ⟨vv, hvv⟩
    rcases (origStdNatF_eval_cd M trPred (var 1) hE v1 x (origRuleEnv A B C D E F Fin.elim0) cEnv).1 hstdE with ⟨ev, hev⟩
    rcases (origStdNatF_eval_cd M trPred (var 0) hF v0 x (origRuleEnv A B C D E F Fin.elim0) cEnv).1 hstdF with ⟨fv, hfv⟩
    have hsymR := (origSyntaxSymIdxF_eval_cd origSymVarR M trPred (var 1) (var 0)
      v1 v0 hSym x (origRuleEnv A B C D E F Fin.elim0) cEnv ev fv hev hfv).1 hsym
    rcases hsymR with ⟨sv, hsv, hcode⟩
    exact ⟨vv, ev, fv, sv, hvv, hev, hfv, hsv, hcode⟩
  · rintro ⟨vv, ev, fv, sv, hD, hE', hF', hsv, hcode⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · exact (baseF_eval_exists M trPred (var 2) hB v2 x (origRuleEnv A B C D E F Fin.elim0) cEnv).2 ⟨vv, hD⟩
    · exact (origStdNatF_eval_cd M trPred (var 1) hE v1 x (origRuleEnv A B C D E F Fin.elim0) cEnv).2 ⟨ev, hE'⟩
    · exact (origStdNatF_eval_cd M trPred (var 0) hF v0 x (origRuleEnv A B C D E F Fin.elim0) cEnv).2 ⟨fv, hF'⟩
    · exact (origSyntaxSymIdxF_eval_cd origSymVarR M trPred (var 1) (var 0)
        v1 v0 hSym x (origRuleEnv A B C D E F Fin.elim0) cEnv ev fv hE' hF').2
        ⟨sv, hsv, hcode⟩

/-- Evaluation of the variable-clause right-hand side. -/
theorem origSatTermVarRhsF_eval (M : UniverseModel.{u})
    (trPred : HigherObj M.Carrier → HigherObj M.Carrier → Prop) {cd : ℕ}
    (x : HigherObj M.Carrier) (cEnv : Fin cd → MetaClass M.Carrier)
    (A B C D E F : HigherObj M.Carrier)
    (h : WellScopedChora 6 cd
      (origSatTermVarRhsF (var 5) (var 4) (var 3) (var 2) (var 1) (var 0)) = true) :
    ChoraEvalWith M trPred
        (origSatTermVarRhsF (var 5) (var 4) (var 3) (var 2) (var 1) (var 0)) h x
        (origRuleEnv A B C D E F Fin.elim0) cEnv ↔
      ∃ (ev : ℕ) (vv : M.Carrier),
        E = baseObj M (M.natEmbed ev) ∧ D = baseObj M vv ∧
          EnvLookupSem M C ev vv := by
  have v3 := wellScoped_var (d := 6) (k := 3) (by omega)
  have v1 := wellScoped_var (d := 6) (k := 1) (by omega)
  have v2 := wellScoped_var (d := 6) (k := 2) (by omega)
  unfold origSatTermVarRhsF at h ⊢
  rw [origEnvLookupF_eval_cd M trPred (var 3) (var 1) (var 2) v3 v1 v2 h x
    (origRuleEnv A B C D E F Fin.elim0) cEnv]
  constructor
  · rintro ⟨ev, vv, hE, hD, hlook⟩
    exact ⟨ev, vv, hE, hD, hlook⟩
  · rintro ⟨ev, vv, hE, hD, hlook⟩
    exact ⟨ev, vv, hE, hD, hlook⟩

/-! ## Constant clause -/

/-- Evaluation of the constant-clause antecedent at the six-push rule
environment. -/
theorem origSatTermConstExtraF_eval (M : UniverseModel.{u})
    (trPred : HigherObj M.Carrier → HigherObj M.Carrier → Prop) {cd : ℕ}
    (x : HigherObj M.Carrier) (cEnv : Fin cd → MetaClass M.Carrier)
    (A B C D E F : HigherObj M.Carrier)
    (h : WellScopedChora 6 cd
      (origSatTermConstExtraF.{u} (var 5) (var 4) (var 3) (var 2) (var 1) (var 0)) = true) :
    ChoraEvalWith M trPred
        (origSatTermConstExtraF.{u} (var 5) (var 4) (var 3) (var 2) (var 1) (var 0)) h x
        (origRuleEnv A B C D E F Fin.elim0) cEnv ↔
      ∃ (vv : M.Carrier) (ev fv sv : ℕ),
        D = baseObj M vv ∧ E = baseObj M (M.natEmbed ev) ∧
          F = baseObj M (M.natEmbed fv) ∧ OrigSymConstPred ev sv ∧
          fv = origEncode [sv] := by
  unfold origSatTermConstExtraF at h ⊢
  have hB := wf_andF_left h
  have hR1 := wf_andF_right h
  have hE := wf_andF_left hR1
  have hR2 := wf_andF_right hR1
  have hF := wf_andF_left hR2
  have hSym := wf_andF_right hR2
  have v5 := wellScoped_var (d := 6) (k := 5) (by omega)
  have v4 := wellScoped_var (d := 6) (k := 4) (by omega)
  have v3 := wellScoped_var (d := 6) (k := 3) (by omega)
  have v2 := wellScoped_var (d := 6) (k := 2) (by omega)
  have v1 := wellScoped_var (d := 6) (k := 1) (by omega)
  have v0 := wellScoped_var (d := 6) (k := 0) (by omega)
  rw [andF_eval_canon M trPred _ _ h hB hR1 x (origRuleEnv A B C D E F Fin.elim0) cEnv]
  rw [andF_eval_canon M trPred _ _ hR1 hE hR2 x (origRuleEnv A B C D E F Fin.elim0) cEnv]
  rw [andF_eval_canon M trPred _ _ hR2 hF hSym x (origRuleEnv A B C D E F Fin.elim0) cEnv]
  constructor
  · rintro ⟨hbase, hrest⟩
    rcases hrest with ⟨hstdE, hrest⟩
    rcases hrest with ⟨hstdF, hsym⟩
    rcases (baseF_eval_exists M trPred (var 2) hB v2 x (origRuleEnv A B C D E F Fin.elim0) cEnv).1 hbase with ⟨vv, hvv⟩
    rcases (origStdNatF_eval_cd M trPred (var 1) hE v1 x (origRuleEnv A B C D E F Fin.elim0) cEnv).1 hstdE with ⟨ev, hev⟩
    rcases (origStdNatF_eval_cd M trPred (var 0) hF v0 x (origRuleEnv A B C D E F Fin.elim0) cEnv).1 hstdF with ⟨fv, hfv⟩
    have hsymR := (origSyntaxSymIdxF_eval_cd origSymConstR M trPred (var 1) (var 0)
      v1 v0 hSym x (origRuleEnv A B C D E F Fin.elim0) cEnv ev fv hev hfv).1 hsym
    rcases hsymR with ⟨sv, hsv, hcode⟩
    exact ⟨vv, ev, fv, sv, hvv, hev, hfv, hsv, hcode⟩
  · rintro ⟨vv, ev, fv, sv, hD, hE', hF', hsv, hcode⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · exact (baseF_eval_exists M trPred (var 2) hB v2 x (origRuleEnv A B C D E F Fin.elim0) cEnv).2 ⟨vv, hD⟩
    · exact (origStdNatF_eval_cd M trPred (var 1) hE v1 x (origRuleEnv A B C D E F Fin.elim0) cEnv).2 ⟨ev, hE'⟩
    · exact (origStdNatF_eval_cd M trPred (var 0) hF v0 x (origRuleEnv A B C D E F Fin.elim0) cEnv).2 ⟨fv, hF'⟩
    · exact (origSyntaxSymIdxF_eval_cd origSymConstR M trPred (var 1) (var 0)
        v1 v0 hSym x (origRuleEnv A B C D E F Fin.elim0) cEnv ev fv hE' hF').2
        ⟨sv, hsv, hcode⟩

/-- Evaluation of the constant-clause right-hand side. -/
theorem origSatTermConstRhsF_eval (M : UniverseModel.{u})
    (trPred : HigherObj M.Carrier → HigherObj M.Carrier → Prop) {cd : ℕ}
    (x : HigherObj M.Carrier) (cEnv : Fin cd → MetaClass M.Carrier)
    (A B C D E F : HigherObj M.Carrier)
    (h : WellScopedChora 6 cd
      (origSatTermConstRhsF (var 5) (var 4) (var 3) (var 2) (var 1) (var 0)) = true) :
    ChoraEvalWith M trPred
        (origSatTermConstRhsF (var 5) (var 4) (var 3) (var 2) (var 1) (var 0)) h x
        (origRuleEnv A B C D E F Fin.elim0) cEnv ↔
      D = baseObj M (M.natEmbed 0) := by
  have v2 := wellScoped_var (d := 6) (k := 2) (by omega)
  unfold origSatTermConstRhsF at h ⊢
  rw [origZeroF_eval_cd M trPred (var 2) h v2 x
    (origRuleEnv A B C D E F Fin.elim0) cEnv]
  constructor
  · intro h0; exact h0
  · intro h0; exact h0
