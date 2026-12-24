/-
Copyright (c) 2026 Project Chora. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Project Chora
-/
module

public import Chora.SeventhDayFormulaAux

/-!
# Evaluation and final wrapper for the Seventh Day formula

The structural definitions live in `Chora.SeventhDayFormulaAux`; this module
supplies the semantic iteration lemmas and the final class-existential formula.
-/

set_option linter.style.longLine false
set_option linter.unusedSimpArgs false
set_option linter.style.multiGoal false
set_option linter.longDeclaration false
@[expose] public section

universe u

/-! ## Evaluation over an arbitrary one-step relation -/

/-- The abstract semantics of one `sdStepAtSF` formula. -/
def SDStepEval (M : UniverseModel.{u})
    (trPred : HigherObj M.Carrier → HigherObj M.Carrier → Prop)
    (R : HigherObj M.Carrier → HigherObj M.Carrier → Prop) : Prop :=
  ∀ {d : ℕ} (n y : ChoraTerm)
    (hn : WellScopedChoraTerm d n = true)
    (hy : WellScopedChoraTerm d y = true)
    (h : WellScopedChora d 1 (sdStepAtSF n y) = true)
    (a : HigherObj M.Carrier) (env : Fin d → HigherObj M.Carrier)
    (cEnv : Fin 1 → MetaClass M.Carrier),
    ChoraEvalWith M trPred (sdStepAtSF n y) h a env cEnv ↔
      R (ChoraEvalTerm M n hn a env) (ChoraEvalTerm M y hy a env)

theorem choraEvalTerm_liftTerm_one_push (M : UniverseModel.{u}) {d : ℕ}
    (t : ChoraTerm) (ht : WellScopedChoraTerm d t = true)
    (y a : HigherObj M.Carrier) (env : Fin d → HigherObj M.Carrier)
    (h : WellScopedChoraTerm (d + 1) (liftTerm 1 t) = true) :
    ChoraEvalTerm M (liftTerm 1 t) h a (choraPushEnv y env) =
      ChoraEvalTerm M t ht a env := by
  rw [choraEvalTerm_liftTerm_succ M 0 t y a env h]
  rw [choraEvalTerm_liftTerm_zero_auto M t _ a env]

/-- Semantic binary relations matching the shape of the iteration formulas. -/
def sdIter2Rel {α : Type u} (R : α → α → Prop) (x y : α) : Prop :=
  ∃ m : α, R x m ∧ R m y

def sdIter3Rel {α : Type u} (R : α → α → Prop) (x y : α) : Prop :=
  ∃ m : α, sdIter2Rel R x m ∧ R m y

def sdIter4Rel {α : Type u} (R : α → α → Prop) (x y : α) : Prop :=
  ∃ m : α, sdIter2Rel R x m ∧ sdIter2Rel R m y

def sdIter7Rel {α : Type u} (R : α → α → Prop) (x y : α) : Prop :=
  ∃ m : α, sdIter4Rel R x m ∧ sdIter3Rel R m y

theorem sdIter2AtSF_eval (M : UniverseModel.{u})
    (trPred : HigherObj M.Carrier → HigherObj M.Carrier → Prop)
    (R : HigherObj M.Carrier → HigherObj M.Carrier → Prop)
    (hstep : SDStepEval M trPred R)
    {d : ℕ} (a b : ChoraTerm)
    (ha : WellScopedChoraTerm d a = true)
    (hb : WellScopedChoraTerm d b = true)
    (h : WellScopedChora d 1 (sdIter2AtSF a b) = true)
    (x : HigherObj M.Carrier) (env : Fin d → HigherObj M.Carrier)
    (cEnv : Fin 1 → MetaClass M.Carrier) :
    ChoraEvalWith M trPred (sdIter2AtSF a b) h x env cEnv ↔
      sdIter2Rel R (ChoraEvalTerm M a ha x env)
        (ChoraEvalTerm M b hb x env) := by
  unfold sdIter2AtSF at *
  rw [existsF_eval M trPred]
  unfold sdIter2Rel
  constructor
  · rintro ⟨m, hm⟩
    have hpair := (andF_eval M trPred _ _ _ x (choraPushEnv m env) cEnv).1 hm
    rcases hpair with ⟨h1, h2⟩
    refine ⟨m, ?_, ?_⟩
    · have hh := (hstep (d := d + 1) (liftTerm 1 a) (var 0)
        (wellScoped_liftTerm 1 ha)
        (wellScoped_var (d := d + 1) (by omega)) _
        x (choraPushEnv m env) cEnv).1 h1
      simpa [choraEvalTerm_liftTerm_one_push M a ha m x env,
        choraEvalTerm_var_zero] using hh
    · have hh := (hstep (d := d + 1) (var 0) (liftTerm 1 b)
        (wellScoped_var (d := d + 1) (by omega))
        (wellScoped_liftTerm 1 hb) _
        x (choraPushEnv m env) cEnv).1 h2
      simpa [choraEvalTerm_var_zero,
        choraEvalTerm_liftTerm_one_push M b hb m x env] using hh
  · rintro ⟨m, hm1, hm2⟩
    refine ⟨m, ?_⟩
    refine (andF_eval M trPred _ _ _ x (choraPushEnv m env) cEnv).2 ⟨?_, ?_⟩
    · exact (hstep (d := d + 1) (liftTerm 1 a) (var 0)
        (wellScoped_liftTerm 1 ha)
        (wellScoped_var (d := d + 1) (by omega)) _
        x (choraPushEnv m env) cEnv).2 (by
          simpa [choraEvalTerm_liftTerm_one_push M a ha m x env,
            choraEvalTerm_var_zero] using hm1)
    · exact (hstep (d := d + 1) (var 0) (liftTerm 1 b)
        (wellScoped_var (d := d + 1) (by omega))
        (wellScoped_liftTerm 1 hb) _
        x (choraPushEnv m env) cEnv).2 (by
          simpa [choraEvalTerm_var_zero,
            choraEvalTerm_liftTerm_one_push M b hb m x env] using hm2)

theorem sdIter3AtSF_eval (M : UniverseModel.{u})
    (trPred : HigherObj M.Carrier → HigherObj M.Carrier → Prop)
    (R : HigherObj M.Carrier → HigherObj M.Carrier → Prop)
    (hstep : SDStepEval M trPred R)
    {d : ℕ} (a b : ChoraTerm)
    (ha : WellScopedChoraTerm d a = true)
    (hb : WellScopedChoraTerm d b = true)
    (h : WellScopedChora d 1 (sdIter3AtSF a b) = true)
    (x : HigherObj M.Carrier) (env : Fin d → HigherObj M.Carrier)
    (cEnv : Fin 1 → MetaClass M.Carrier) :
    ChoraEvalWith M trPred (sdIter3AtSF a b) h x env cEnv ↔
      sdIter3Rel R (ChoraEvalTerm M a ha x env)
        (ChoraEvalTerm M b hb x env) := by
  unfold sdIter3AtSF at *
  rw [existsF_eval M trPred]
  unfold sdIter3Rel
  constructor
  · rintro ⟨m, hm⟩
    have hpair := (andF_eval M trPred _ _ _ x (choraPushEnv m env) cEnv).1 hm
    rcases hpair with ⟨h2, h1⟩
    refine ⟨m, ?_, ?_⟩
    · have hh := (sdIter2AtSF_eval M trPred R hstep (d := d + 1)
        (liftTerm 1 a) (var 0) (wellScoped_liftTerm 1 ha)
        (wellScoped_var (d := d + 1) (by omega)) _
        x (choraPushEnv m env) cEnv).1 h2
      simpa [choraEvalTerm_liftTerm_one_push M a ha m x env,
        choraEvalTerm_var_zero] using hh
    · have hh := (hstep (d := d + 1) (var 0) (liftTerm 1 b)
        (wellScoped_var (d := d + 1) (by omega))
        (wellScoped_liftTerm 1 hb) _
        x (choraPushEnv m env) cEnv).1 h1
      simpa [choraEvalTerm_var_zero,
        choraEvalTerm_liftTerm_one_push M b hb m x env] using hh
  · rintro ⟨m, hm2, hm1⟩
    refine ⟨m, ?_⟩
    refine (andF_eval M trPred _ _ _ x (choraPushEnv m env) cEnv).2 ⟨?_, ?_⟩
    · exact (sdIter2AtSF_eval M trPred R hstep (d := d + 1)
        (liftTerm 1 a) (var 0) (wellScoped_liftTerm 1 ha)
        (wellScoped_var (d := d + 1) (by omega)) _
        x (choraPushEnv m env) cEnv).2 (by
          simpa [choraEvalTerm_liftTerm_one_push M a ha m x env,
            choraEvalTerm_var_zero] using hm2)
    · exact (hstep (d := d + 1) (var 0) (liftTerm 1 b)
        (wellScoped_var (d := d + 1) (by omega))
        (wellScoped_liftTerm 1 hb) _
        x (choraPushEnv m env) cEnv).2 (by
          simpa [choraEvalTerm_var_zero,
            choraEvalTerm_liftTerm_one_push M b hb m x env] using hm1)

theorem sdIter4AtSF_eval (M : UniverseModel.{u})
    (trPred : HigherObj M.Carrier → HigherObj M.Carrier → Prop)
    (R : HigherObj M.Carrier → HigherObj M.Carrier → Prop)
    (hstep : SDStepEval M trPred R)
    {d : ℕ} (a b : ChoraTerm)
    (ha : WellScopedChoraTerm d a = true)
    (hb : WellScopedChoraTerm d b = true)
    (h : WellScopedChora d 1 (sdIter4AtSF a b) = true)
    (x : HigherObj M.Carrier) (env : Fin d → HigherObj M.Carrier)
    (cEnv : Fin 1 → MetaClass M.Carrier) :
    ChoraEvalWith M trPred (sdIter4AtSF a b) h x env cEnv ↔
      sdIter4Rel R (ChoraEvalTerm M a ha x env)
        (ChoraEvalTerm M b hb x env) := by
  unfold sdIter4AtSF at *
  rw [existsF_eval M trPred]
  unfold sdIter4Rel
  constructor
  · rintro ⟨m, hm⟩
    have hpair := (andF_eval M trPred _ _ _ x (choraPushEnv m env) cEnv).1 hm
    rcases hpair with ⟨h2, h1⟩
    refine ⟨m, ?_, ?_⟩
    · have hh := (sdIter2AtSF_eval M trPred R hstep (d := d + 1)
        (liftTerm 1 a) (var 0) (wellScoped_liftTerm 1 ha)
        (wellScoped_var (d := d + 1) (by omega)) _
        x (choraPushEnv m env) cEnv).1 h2
      simpa [choraEvalTerm_liftTerm_one_push M a ha m x env,
        choraEvalTerm_var_zero] using hh
    · have hh := (sdIter2AtSF_eval M trPred R hstep (d := d + 1)
        (var 0) (liftTerm 1 b)
        (wellScoped_var (d := d + 1) (by omega))
        (wellScoped_liftTerm 1 hb) _
        x (choraPushEnv m env) cEnv).1 h1
      simpa [choraEvalTerm_var_zero,
        choraEvalTerm_liftTerm_one_push M b hb m x env] using hh
  · rintro ⟨m, hm2, hm1⟩
    refine ⟨m, ?_⟩
    refine (andF_eval M trPred _ _ _ x (choraPushEnv m env) cEnv).2 ⟨?_, ?_⟩
    · exact (sdIter2AtSF_eval M trPred R hstep (d := d + 1)
        (liftTerm 1 a) (var 0) (wellScoped_liftTerm 1 ha)
        (wellScoped_var (d := d + 1) (by omega)) _
        x (choraPushEnv m env) cEnv).2 (by
          simpa [choraEvalTerm_liftTerm_one_push M a ha m x env,
            choraEvalTerm_var_zero] using hm2)
    · exact (sdIter2AtSF_eval M trPred R hstep (d := d + 1)
        (var 0) (liftTerm 1 b)
        (wellScoped_var (d := d + 1) (by omega))
        (wellScoped_liftTerm 1 hb) _
        x (choraPushEnv m env) cEnv).2 (by
          simpa [choraEvalTerm_var_zero,
            choraEvalTerm_liftTerm_one_push M b hb m x env] using hm1)

theorem sdIter7AtSF_eval (M : UniverseModel.{u})
    (trPred : HigherObj M.Carrier → HigherObj M.Carrier → Prop)
    (R : HigherObj M.Carrier → HigherObj M.Carrier → Prop)
    (hstep : SDStepEval M trPred R)
    {d : ℕ} (a b : ChoraTerm)
    (ha : WellScopedChoraTerm d a = true)
    (hb : WellScopedChoraTerm d b = true)
    (h : WellScopedChora d 1 (sdIter7AtSF a b) = true)
    (x : HigherObj M.Carrier) (env : Fin d → HigherObj M.Carrier)
    (cEnv : Fin 1 → MetaClass M.Carrier) :
    ChoraEvalWith M trPred (sdIter7AtSF a b) h x env cEnv ↔
      sdIter7Rel R (ChoraEvalTerm M a ha x env)
        (ChoraEvalTerm M b hb x env) := by
  unfold sdIter7AtSF at *
  rw [existsF_eval M trPred]
  unfold sdIter7Rel
  constructor
  · rintro ⟨m, hm⟩
    have hpair := (andF_eval M trPred _ _ _ x (choraPushEnv m env) cEnv).1 hm
    rcases hpair with ⟨h2, h1⟩
    refine ⟨m, ?_, ?_⟩
    · have hh := (sdIter4AtSF_eval M trPred R hstep (d := d + 1)
        (liftTerm 1 a) (var 0) (wellScoped_liftTerm 1 ha)
        (wellScoped_var (d := d + 1) (by omega)) _
        x (choraPushEnv m env) cEnv).1 h2
      simpa [choraEvalTerm_liftTerm_one_push M a ha m x env,
        choraEvalTerm_var_zero] using hh
    · have hh := (sdIter3AtSF_eval M trPred R hstep (d := d + 1)
        (var 0) (liftTerm 1 b)
        (wellScoped_var (d := d + 1) (by omega))
        (wellScoped_liftTerm 1 hb) _
        x (choraPushEnv m env) cEnv).1 h1
      simpa [choraEvalTerm_var_zero,
        choraEvalTerm_liftTerm_one_push M b hb m x env] using hh
  · rintro ⟨m, hm2, hm1⟩
    refine ⟨m, ?_⟩
    refine (andF_eval M trPred _ _ _ x (choraPushEnv m env) cEnv).2 ⟨?_, ?_⟩
    · exact (sdIter4AtSF_eval M trPred R hstep (d := d + 1)
        (liftTerm 1 a) (var 0) (wellScoped_liftTerm 1 ha)
        (wellScoped_var (d := d + 1) (by omega)) _
        x (choraPushEnv m env) cEnv).2 (by
          simpa [choraEvalTerm_liftTerm_one_push M a ha m x env,
            choraEvalTerm_var_zero] using hm2)
    · exact (sdIter3AtSF_eval M trPred R hstep (d := d + 1)
        (var 0) (liftTerm 1 b)
        (wellScoped_var (d := d + 1) (by omega))
        (wellScoped_liftTerm 1 hb) _
        x (choraPushEnv m env) cEnv).2 (by
          simpa [choraEvalTerm_var_zero,
            choraEvalTerm_liftTerm_one_push M b hb m x env] using hm1)

/-! ## The iteration from the googol -/

/-- Starting at the googol, perform seven hierarchy steps. -/
def sdIter7FromGoogolSF (y : ChoraTerm) : ChoraFormula :=
  existsF (andF (googolAtF (var 0))
    (sdIter7AtSF (var 0) (liftTerm 1 y)))

theorem sdIter7FromGoogolSF_wellScoped {d : ℕ} {y : ChoraTerm}
    (hy : WellScopedChoraTerm d y = true) :
    WellScopedChora d 1 (sdIter7FromGoogolSF y) = true := by
  unfold sdIter7FromGoogolSF
  apply existsF_wellScoped
  apply andF_wellScoped
  · exact googolAtF_wellScoped_cd
      (wellScoped_var (d := d + 1) (by omega))
  · exact sdIter7AtSF_wellScoped (d := d + 1)
      (wellScoped_var (d := d + 1) (by omega))
      (wellScoped_liftTerm 1 hy)

theorem sdIter7FromGoogolSF_noTr (y : ChoraTerm) :
    noTr (sdIter7FromGoogolSF y) = true := by
  unfold sdIter7FromGoogolSF
  apply existsF_noTr
  apply andF_noTr
  · exact googolAtF_noTr (var 0)
  · exact sdIter7AtSF_noTr (var 0) (liftTerm 1 y)

theorem sdIter7FromGoogolSF_len_le (y : ChoraTerm) :
    (sdIter7FromGoogolSF y).len ≤
      10000000000000 * (encodeChoraTerm y).length +
        100000000000000000000000000000 := by
  have hg := googolAtF_len_le (var 0)
  have hi := sdIter7AtSF_len_le (var 0) (liftTerm 1 y)
  have hv := var_len 0
  have hl := liftTerm_len_le 1 y
  unfold sdIter7FromGoogolSF
  simp only [existsF_len, andF_len] at *
  omega

theorem sdIter7FromGoogolSF_eval (M : UniverseModel.{u})
    (trPred : HigherObj M.Carrier → HigherObj M.Carrier → Prop)
    (R : HigherObj M.Carrier → HigherObj M.Carrier → Prop)
    (hstep : SDStepEval M trPred R)
    {d : ℕ} (y : ChoraTerm) (hy : WellScopedChoraTerm d y = true)
    (h : WellScopedChora d 1 (sdIter7FromGoogolSF y) = true)
    (x : HigherObj M.Carrier) (env : Fin d → HigherObj M.Carrier)
    (cEnv : Fin 1 → MetaClass M.Carrier) :
    ChoraEvalWith M trPred (sdIter7FromGoogolSF y) h x env cEnv ↔
      ∃ z : HigherObj M.Carrier,
        z = baseObj M (M.natEmbed (10 ^ 100)) ∧
          sdIter7Rel R z (ChoraEvalTerm M y hy x env) := by
  unfold sdIter7FromGoogolSF at *
  rw [existsF_eval M trPred]
  constructor
  · rintro ⟨z, hz⟩
    have hpair := (andF_eval M trPred _ _ _ x (choraPushEnv z env) cEnv).1 hz
    rcases hpair with ⟨hg, hi⟩
    refine ⟨z, ?_, ?_⟩
    · have hgE := (googolAtF_eval M trPred (d := d + 1) (cd := 1) (var 0)
        (wellScoped_var (d := d + 1) (by omega)) _
        x (choraPushEnv z env) cEnv).1 hg
      simpa [choraEvalTerm_var_zero] using hgE
    · have hiE := (sdIter7AtSF_eval M trPred R hstep (d := d + 1)
        (var 0) (liftTerm 1 y)
        (wellScoped_var (d := d + 1) (by omega))
        (wellScoped_liftTerm 1 hy) _
        x (choraPushEnv z env) cEnv).1 hi
      simpa [choraEvalTerm_var_zero,
        choraEvalTerm_liftTerm_one_push M y hy z x env] using hiE
  · rintro ⟨z, hzEq, hi⟩
    refine ⟨z, ?_⟩
    refine (andF_eval M trPred _ _ _ x (choraPushEnv z env) cEnv).2 ⟨?_, ?_⟩
    · refine (googolAtF_eval M trPred (d := d + 1) (cd := 1) (var 0)
        (wellScoped_var (d := d + 1) (by omega)) _
        x (choraPushEnv z env) cEnv).2 ?_
      simpa [choraEvalTerm_var_zero] using hzEq
    · refine (sdIter7AtSF_eval M trPred R hstep (d := d + 1)
        (var 0) (liftTerm 1 y)
        (wellScoped_var (d := d + 1) (by omega))
        (wellScoped_liftTerm 1 hy) _
        x (choraPushEnv z env) cEnv).2 ?_
      simpa [choraEvalTerm_var_zero,
        choraEvalTerm_liftTerm_one_push M y hy z x env] using hi

/-! ## The final class-existential wrapper -/
