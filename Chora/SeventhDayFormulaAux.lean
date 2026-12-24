/-
Copyright (c) 2026 Project Chora. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Project Chora
-/
module

public import Chora.Hyper10Formula
public import Chora.MKStepDef

/-!
# The Chora formula for seven iterations of the diagonal MK hierarchy

The googol is expressed using shallow wrappers, and the seven-fold iteration
is split into a balanced tree of binary relations.  All evaluation statements
are relative to an arbitrary truth predicate and an arbitrary binary relation
standing for one hierarchy step.
-/

set_option linter.style.longLine false
set_option linter.unusedSimpArgs false
set_option linter.style.multiGoal false
set_option linter.longDeclaration false
@[expose] public section

universe u

/-! ## Existential packages -/

/-- Two existential binders. -/
def exists2F (φ : ChoraFormula) : ChoraFormula := existsF (existsF φ)

/-- Three existential binders, split as two plus one. -/
def exists3F (φ : ChoraFormula) : ChoraFormula := existsF (exists2F φ)

theorem exists2F_eval (M : UniverseModel.{u})
    (trPred : HigherObj M.Carrier → HigherObj M.Carrier → Prop)
    {d cd : ℕ} (φ : ChoraFormula)
    (h : WellScopedChora d cd (exists2F φ) = true)
    (a : HigherObj M.Carrier) (env : Fin d → HigherObj M.Carrier)
    (cEnv : Fin cd → MetaClass M.Carrier) :
    ChoraEvalWith M trPred (exists2F φ) h a env cEnv ↔
      ∃ y₁ y₂ : HigherObj M.Carrier,
        ChoraEvalWith M trPred φ h a
          (choraPushEnv y₂ (choraPushEnv y₁ env)) cEnv := by
  unfold exists2F
  rw [existsF_eval M trPred (existsF φ) h a env cEnv]
  constructor
  · rintro ⟨y₁, hy₁⟩
    rw [existsF_eval M trPred φ h a (choraPushEnv y₁ env) cEnv] at hy₁
    rcases hy₁ with ⟨y₂, hy₂⟩
    exact ⟨y₁, y₂, hy₂⟩
  · rintro ⟨y₁, y₂, hy₂⟩
    refine ⟨y₁, ?_⟩
    rw [existsF_eval M trPred φ h a (choraPushEnv y₁ env) cEnv]
    exact ⟨y₂, hy₂⟩

theorem exists3F_eval (M : UniverseModel.{u})
    (trPred : HigherObj M.Carrier → HigherObj M.Carrier → Prop)
    {d cd : ℕ} (φ : ChoraFormula)
    (h : WellScopedChora d cd (exists3F φ) = true)
    (a : HigherObj M.Carrier) (env : Fin d → HigherObj M.Carrier)
    (cEnv : Fin cd → MetaClass M.Carrier) :
    ChoraEvalWith M trPred (exists3F φ) h a env cEnv ↔
      ∃ y₁ y₂ y₃ : HigherObj M.Carrier,
        ChoraEvalWith M trPred φ h a
          (choraPushEnv y₃ (choraPushEnv y₂ (choraPushEnv y₁ env))) cEnv := by
  unfold exists3F
  rw [existsF_eval M trPred (exists2F φ) h a env cEnv]
  constructor
  · rintro ⟨y₁, hy₁⟩
    rw [exists2F_eval M trPred φ h a (choraPushEnv y₁ env) cEnv] at hy₁
    rcases hy₁ with ⟨y₂, y₃, hy₃⟩
    exact ⟨y₁, y₂, y₃, hy₃⟩
  · rintro ⟨y₁, y₂, y₃, hy₃⟩
    refine ⟨y₁, ?_⟩
    rw [exists2F_eval M trPred φ h a (choraPushEnv y₁ env) cEnv]
    exact ⟨y₂, y₃, hy₃⟩

/-! ## The googol in an arbitrary output term -/

/-- The body shared by the shallow googol formulas.  The term `z` is read at
depth three, below the three existential binders. -/
def googolInnerF (z : ChoraTerm) : ChoraFormula :=
  andF (constNatF 1 (var 2))
    (andF (constNatF 10 (var 1))
      (andF (hundredF (var 0))
        (hyperGraphF (var 2) (var 1) (var 0) z)))

/-- A formula naming the googol in the term `z`. -/
def googolAtF (z : ChoraTerm) : ChoraFormula :=
  exists3F (googolInnerF (liftTerm 3 z))

theorem googolAtF_x_eq : googolAtF .x = googolFormula := rfl

theorem googolInnerF_wellScoped {d : ℕ} {z : ChoraTerm}
    (hz : WellScopedChoraTerm (d + 3) z = true) :
    WellScopedChora (d + 3) 0 (googolInnerF z) = true := by
  unfold googolInnerF
  apply andF_wellScoped
  · exact constNatF_wellScoped 1
      (wellScoped_var (d := d + 3) (k := 2) (by omega))
  apply andF_wellScoped
  · exact constNatF_wellScoped 10
      (wellScoped_var (d := d + 3) (k := 1) (by omega))
  apply andF_wellScoped
  · exact hundredF_wellScoped
      (wellScoped_var (d := d + 3) (k := 0) (by omega))
  · exact hyperGraphF_wellScoped
      (wellScoped_var (d := d + 3) (k := 2) (by omega))
      (wellScoped_var (d := d + 3) (k := 1) (by omega))
      (wellScoped_var (d := d + 3) (k := 0) (by omega)) hz

theorem googolAtF_wellScoped {d : ℕ} {z : ChoraTerm}
    (hz : WellScopedChoraTerm d z = true) :
    WellScopedChora d 0 (googolAtF z) = true := by
  unfold googolAtF exists3F exists2F
  apply existsF_wellScoped
  apply existsF_wellScoped
  apply existsF_wellScoped
  exact googolInnerF_wellScoped (wellScoped_liftTerm 3 hz)

theorem googolAtF_wellScoped_cd {d cd : ℕ} {z : ChoraTerm}
    (hz : WellScopedChoraTerm d z = true) :
    WellScopedChora d cd (googolAtF z) = true :=
  wellScopedChora_mono_cd (Nat.zero_le cd) (googolAtF_wellScoped hz)

theorem googolInnerF_noTr (z : ChoraTerm) :
    noTr (googolInnerF z) = true := by
  unfold googolInnerF
  exact andF_noTr (constNatF_noTr 1 (var 2))
    (andF_noTr (constNatF_noTr 10 (var 1))
      (andF_noTr (hundredF_noTr (var 0))
        (hyperGraphF_noTr (var 2) (var 1) (var 0) z)))

theorem googolAtF_noTr (z : ChoraTerm) :
    noTr (googolAtF z) = true := by
  unfold googolAtF exists3F exists2F
  exact existsF_noTr (existsF_noTr
    (existsF_noTr (googolInnerF_noTr (liftTerm 3 z))))

theorem googolAtF_len_le (z : ChoraTerm) :
    (googolAtF z).len ≤
      1000000 * (encodeChoraTerm z).length + 100000000 := by
  have hc1 := constNatF_len_le 1 (var 2)
  have hc10 := constNatF_len_le 10 (var 1)
  have hh := hundredF_len_le (var 0)
  have hg := hyperGraphF_len_le (var 2) (var 1) (var 0) (liftTerm 3 z)
  have h2 := var_len 2
  have h1 := var_len 1
  have h0 := var_len 0
  have hl := liftTerm_len_le 3 z
  unfold googolAtF exists3F exists2F googolInnerF
  simp only [existsF_len, andF_len] at *
  omega

/-- The graph conjunct evaluates to the googol output equality. -/
theorem hyperGraphGoogol_eval (M : UniverseModel.{u})
    (trPred : HigherObj M.Carrier → HigherObj M.Carrier → Prop)
    {e : ℕ} {z : ChoraTerm}
    (hz : WellScopedChoraTerm e z = true)
    (hv2 : WellScopedChoraTerm e (var 2) = true)
    (hv1 : WellScopedChoraTerm e (var 1) = true)
    (hv0 : WellScopedChoraTerm e (var 0) = true)
    (h : WellScopedChora e 0 (hyperGraphF (var 2) (var 1) (var 0) z) = true)
    (x : HigherObj M.Carrier) (env : Fin e → HigherObj M.Carrier)
    (h2 : ChoraEvalTerm M (var 2) hv2 x env = baseObj M (M.natEmbed 1))
    (h1 : ChoraEvalTerm M (var 1) hv1 x env = baseObj M (M.natEmbed 10))
    (h0 : ChoraEvalTerm M (var 0) hv0 x env = baseObj M (M.natEmbed 100)) :
    ChoraEvalWith M trPred (hyperGraphF (var 2) (var 1) (var 0) z) h x env Fin.elim0 ↔
      ChoraEvalTerm M z hz x env = baseObj M (M.natEmbed (10 ^ 100)) := by
  rw [hyperGraphF_eval M trPred (var 2) (var 1) (var 0) z hv2 hv1 hv0 hz h x env Fin.elim0]
  constructor
  · rintro ⟨kv, av, bv, rv, hkE, haE, hbE, hzE, hup⟩
    have hkv := (M.natEmbed_inj (baseObj_injective M (h2.symm.trans hkE))).symm
    have hav := (M.natEmbed_inj (baseObj_injective M (h1.symm.trans haE))).symm
    have hbv := (M.natEmbed_inj (baseObj_injective M (h0.symm.trans hbE))).symm
    subst kv; subst av; subst bv
    rw [knuthUp_one_eq_pow] at hup
    rw [hzE, ← hup]
  · intro hzE
    refine ⟨1, 10, 100, 10 ^ 100, h2, h1, h0, hzE, ?_⟩
    rw [knuthUp_one_eq_pow]

theorem googolInnerF_eval (M : UniverseModel.{u})
    (trPred : HigherObj M.Carrier → HigherObj M.Carrier → Prop)
    {d : ℕ} {z : ChoraTerm}
    (hz : WellScopedChoraTerm (d + 3) z = true)
    (h : WellScopedChora (d + 3) 0 (googolInnerF z) = true)
    (x : HigherObj M.Carrier) (env : Fin (d + 3) → HigherObj M.Carrier) :
    ChoraEvalWith M trPred (googolInnerF z) h x env Fin.elim0 ↔
      ChoraEvalTerm M (var 2)
          (wellScoped_var (d := d + 3) (k := 2) (by omega)) x env =
        baseObj M (M.natEmbed 1) ∧
      ChoraEvalTerm M (var 1)
          (wellScoped_var (d := d + 3) (k := 1) (by omega)) x env =
        baseObj M (M.natEmbed 10) ∧
      ChoraEvalTerm M (var 0)
          (wellScoped_var (d := d + 3) (by omega)) x env =
        baseObj M (M.natEmbed 100) ∧
      ChoraEvalTerm M z hz x env = baseObj M (M.natEmbed (10 ^ 100)) := by
  have hv2 : WellScopedChoraTerm (d + 3) (var 2) = true :=
    wellScoped_var (d := d + 3) (k := 2) (by omega)
  have hv1 : WellScopedChoraTerm (d + 3) (var 1) = true :=
    wellScoped_var (d := d + 3) (k := 1) (by omega)
  have hv0 : WellScopedChoraTerm (d + 3) (var 0) = true :=
    wellScoped_var (d := d + 3) (by omega)
  unfold googolInnerF at *
  rw [andF_eval M trPred, andF_eval M trPred, andF_eval M trPred]
  constructor
  · rintro ⟨h1E, h10E, hhE, hgE⟩
    rw [constNatF_eval_auto M trPred] at h1E h10E
    rw [hundredF_eval M trPred (var 0) _ hv0] at hhE
    have h1E' : ChoraEvalTerm M (var 2) hv2 x env = baseObj M (M.natEmbed 1) := by
      simpa only [choraEvalTerm_proof_irrel M (d + 3) (var 2) _ hv2 x env] using h1E
    have h10E' : ChoraEvalTerm M (var 1) hv1 x env = baseObj M (M.natEmbed 10) := by
      simpa only [choraEvalTerm_proof_irrel M (d + 3) (var 1) _ hv1 x env] using h10E
    have hhE' : ChoraEvalTerm M (var 0) hv0 x env = baseObj M (M.natEmbed 100) := by
      simpa only [choraEvalTerm_proof_irrel M (d + 3) (var 0) _ hv0 x env] using hhE
    have hgE' := (hyperGraphGoogol_eval M trPred hz hv2 hv1 hv0 _ x env h1E' h10E' hhE').1 hgE
    exact ⟨h1E', h10E', hhE', hgE'⟩
  · rintro ⟨h1E, h10E, hhE, hzE⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [constNatF_eval_auto M trPred]
      simpa only [choraEvalTerm_proof_irrel M (d + 3) (var 2) _ hv2 x env] using h1E
    · rw [constNatF_eval_auto M trPred]
      simpa only [choraEvalTerm_proof_irrel M (d + 3) (var 1) _ hv1 x env] using h10E
    · rw [hundredF_eval M trPred (var 0) _ hv0]
      simpa only [choraEvalTerm_proof_irrel M (d + 3) (var 0) _ hv0 x env] using hhE
    · exact (hyperGraphGoogol_eval M trPred hz hv2 hv1 hv0 _ x env h1E h10E hhE).2 hzE

theorem googolAtF_eval (M : UniverseModel.{u})
    (trPred : HigherObj M.Carrier → HigherObj M.Carrier → Prop)
    {d cd : ℕ} (z : ChoraTerm)
    (hz : WellScopedChoraTerm d z = true)
    (h : WellScopedChora d cd (googolAtF z) = true)
    (x : HigherObj M.Carrier) (env : Fin d → HigherObj M.Carrier)
    (cEnv : Fin cd → MetaClass M.Carrier) :
    ChoraEvalWith M trPred (googolAtF z) h x env cEnv ↔
      ChoraEvalTerm M z hz x env = baseObj M (M.natEmbed (10 ^ 100)) := by
  have h0 : WellScopedChora d 0 (googolAtF z) = true := googolAtF_wellScoped hz
  rw [choraEvalWith_cd_drop M trPred (googolAtF z) h0 h x env cEnv]
  unfold googolAtF at *
  rw [exists3F_eval M trPred (googolInnerF (liftTerm 3 z)) h0 x env Fin.elim0]
  constructor
  · rintro ⟨y1, y2, y3, hb⟩
    have hb' := (googolInnerF_eval M trPred
      (wellScoped_liftTerm 3 hz) _ x
      (choraPushEnv y3 (choraPushEnv y2 (choraPushEnv y1 env)))).1 hb
    rcases hb' with ⟨_, _, _, hzE⟩
    simpa only [choraEvalTerm_liftTerm_succ, choraEvalTerm_liftTerm_zero_auto,
      choraEvalTerm_proof_irrel M d z _ hz x env] using hzE
  · intro hzE
    refine ⟨baseObj M (M.natEmbed 1), baseObj M (M.natEmbed 10),
      baseObj M (M.natEmbed 100), ?_⟩
    refine (googolInnerF_eval M trPred (wellScoped_liftTerm 3 hz) _ x
      (choraPushEnv (baseObj M (M.natEmbed 100))
        (choraPushEnv (baseObj M (M.natEmbed 10))
          (choraPushEnv (baseObj M (M.natEmbed 1)) env)))).2 ⟨?_, ?_, ?_, ?_⟩
    · simp [choraEvalTerm_var_succ_auto, choraEvalTerm_var_zero]
    · simp [choraEvalTerm_var_succ_auto, choraEvalTerm_var_zero]
    · simp [choraEvalTerm_var_succ_auto, choraEvalTerm_var_zero]
    · simpa only [choraEvalTerm_liftTerm_succ, choraEvalTerm_liftTerm_zero_auto,
        choraEvalTerm_proof_irrel M d z _ hz x env] using hzE

/-- The googol naming lemma in term form. -/
theorem googolAtF_name_termm (M : UniverseModel.{u})
    (trPred : HigherObj M.Carrier → HigherObj M.Carrier → Prop)
    {d cd : ℕ} (z : ChoraTerm)
    (hz : WellScopedChoraTerm d z = true)
    (h : WellScopedChora d cd (googolAtF z) = true)
    (x : HigherObj M.Carrier) (env : Fin d → HigherObj M.Carrier)
    (cEnv : Fin cd → MetaClass M.Carrier) :
    ChoraEvalWith M trPred (googolAtF z) h x env cEnv ↔
      ChoraEvalTerm M z hz x env = baseObj M (M.natEmbed (10 ^ 100)) :=
  googolAtF_eval M trPred z hz h x env cEnv

/-! ## Balanced binary iteration trees -/

/-- Two hierarchy steps from `a` to `b`. -/
def sdIter2AtSF (a b : ChoraTerm) : ChoraFormula :=
  existsF (andF (sdStepAtSF (liftTerm 1 a) (var 0))
    (sdStepAtSF (var 0) (liftTerm 1 b)))

/-- Three hierarchy steps, as two steps followed by one step. -/
def sdIter3AtSF (a b : ChoraTerm) : ChoraFormula :=
  existsF (andF (sdIter2AtSF (liftTerm 1 a) (var 0))
    (sdStepAtSF (var 0) (liftTerm 1 b)))

/-- Four hierarchy steps, as two steps followed by two steps. -/
def sdIter4AtSF (a b : ChoraTerm) : ChoraFormula :=
  existsF (andF (sdIter2AtSF (liftTerm 1 a) (var 0))
    (sdIter2AtSF (var 0) (liftTerm 1 b)))

/-- Seven hierarchy steps, as four steps followed by three steps. -/
def sdIter7AtSF (a b : ChoraTerm) : ChoraFormula :=
  existsF (andF (sdIter4AtSF (liftTerm 1 a) (var 0))
    (sdIter3AtSF (var 0) (liftTerm 1 b)))

theorem sdIter2AtSF_wellScoped {d : ℕ} {a b : ChoraTerm}
    (ha : WellScopedChoraTerm d a = true)
    (hb : WellScopedChoraTerm d b = true) :
    WellScopedChora d 1 (sdIter2AtSF a b) = true := by
  unfold sdIter2AtSF
  apply existsF_wellScoped
  apply andF_wellScoped
  · exact sdStepAtSF_wellScoped (wellScoped_liftTerm 1 ha)
      (wellScoped_var (d := d + 1) (by omega))
  · exact sdStepAtSF_wellScoped (wellScoped_var (d := d + 1) (by omega))
      (wellScoped_liftTerm 1 hb)

theorem sdIter3AtSF_wellScoped {d : ℕ} {a b : ChoraTerm}
    (ha : WellScopedChoraTerm d a = true)
    (hb : WellScopedChoraTerm d b = true) :
    WellScopedChora d 1 (sdIter3AtSF a b) = true := by
  unfold sdIter3AtSF
  apply existsF_wellScoped
  apply andF_wellScoped
  · exact sdIter2AtSF_wellScoped (d := d + 1)
      (wellScoped_liftTerm 1 ha)
      (wellScoped_var (d := d + 1) (by omega))
  · exact sdStepAtSF_wellScoped (wellScoped_var (d := d + 1) (by omega))
      (wellScoped_liftTerm 1 hb)

theorem sdIter4AtSF_wellScoped {d : ℕ} {a b : ChoraTerm}
    (ha : WellScopedChoraTerm d a = true)
    (hb : WellScopedChoraTerm d b = true) :
    WellScopedChora d 1 (sdIter4AtSF a b) = true := by
  unfold sdIter4AtSF
  apply existsF_wellScoped
  apply andF_wellScoped
  · exact sdIter2AtSF_wellScoped (d := d + 1)
      (wellScoped_liftTerm 1 ha)
      (wellScoped_var (d := d + 1) (by omega))
  · exact sdIter2AtSF_wellScoped (d := d + 1)
      (wellScoped_var (d := d + 1) (by omega))
      (wellScoped_liftTerm 1 hb)

theorem sdIter7AtSF_wellScoped {d : ℕ} {a b : ChoraTerm}
    (ha : WellScopedChoraTerm d a = true)
    (hb : WellScopedChoraTerm d b = true) :
    WellScopedChora d 1 (sdIter7AtSF a b) = true := by
  unfold sdIter7AtSF
  apply existsF_wellScoped
  apply andF_wellScoped
  · exact sdIter4AtSF_wellScoped (d := d + 1)
      (wellScoped_liftTerm 1 ha)
      (wellScoped_var (d := d + 1) (by omega))
  · exact sdIter3AtSF_wellScoped (d := d + 1)
      (wellScoped_var (d := d + 1) (by omega))
      (wellScoped_liftTerm 1 hb)

theorem sdIter2AtSF_noTr (a b : ChoraTerm) :
    noTr (sdIter2AtSF a b) = true := by
  unfold sdIter2AtSF
  apply existsF_noTr
  apply andF_noTr
  · exact sdStepAtSF_noTr (liftTerm 1 a) (var 0)
  · exact sdStepAtSF_noTr (var 0) (liftTerm 1 b)

theorem sdIter3AtSF_noTr (a b : ChoraTerm) :
    noTr (sdIter3AtSF a b) = true := by
  unfold sdIter3AtSF
  apply existsF_noTr
  apply andF_noTr
  · exact sdIter2AtSF_noTr (liftTerm 1 a) (var 0)
  · exact sdStepAtSF_noTr (var 0) (liftTerm 1 b)

theorem sdIter4AtSF_noTr (a b : ChoraTerm) :
    noTr (sdIter4AtSF a b) = true := by
  unfold sdIter4AtSF
  apply existsF_noTr
  apply andF_noTr
  · exact sdIter2AtSF_noTr (liftTerm 1 a) (var 0)
  · exact sdIter2AtSF_noTr (var 0) (liftTerm 1 b)

theorem sdIter7AtSF_noTr (a b : ChoraTerm) :
    noTr (sdIter7AtSF a b) = true := by
  unfold sdIter7AtSF
  apply existsF_noTr
  apply andF_noTr
  · exact sdIter4AtSF_noTr (liftTerm 1 a) (var 0)
  · exact sdIter3AtSF_noTr (var 0) (liftTerm 1 b)

theorem sdIter2AtSF_len_le (a b : ChoraTerm) :
    (sdIter2AtSF a b).len ≤
      20000000000000 * (encodeChoraTerm a).length +
        10000000000000 * (encodeChoraTerm b).length +
        100000000000000000000000000 := by
  have h1 := sdStepAtSF_len_le (liftTerm 1 a) (var 0)
  have h2 := sdStepAtSF_len_le (var 0) (liftTerm 1 b)
  have ha := liftTerm_len_le 1 a
  have hb := liftTerm_len_le 1 b
  have hv := var_len 0
  unfold sdIter2AtSF
  simp only [existsF_len, andF_len] at *
  omega

theorem sdIter3AtSF_len_le (a b : ChoraTerm) :
    (sdIter3AtSF a b).len ≤
      20000000000000 * (encodeChoraTerm a).length +
        10000000000000 * (encodeChoraTerm b).length +
        1000000000000000000000000000 := by
  have h1 := sdIter2AtSF_len_le (liftTerm 1 a) (var 0)
  have h2 := sdStepAtSF_len_le (var 0) (liftTerm 1 b)
  have ha := liftTerm_len_le 1 a
  have hb := liftTerm_len_le 1 b
  have hv := var_len 0
  unfold sdIter3AtSF
  simp only [existsF_len, andF_len] at *
  omega

theorem sdIter4AtSF_len_le (a b : ChoraTerm) :
    (sdIter4AtSF a b).len ≤
      20000000000000 * (encodeChoraTerm a).length +
        10000000000000 * (encodeChoraTerm b).length +
        1000000000000000000000000000 := by
  have h1 := sdIter2AtSF_len_le (liftTerm 1 a) (var 0)
  have h2 := sdIter2AtSF_len_le (var 0) (liftTerm 1 b)
  have ha := liftTerm_len_le 1 a
  have hb := liftTerm_len_le 1 b
  have hv := var_len 0
  unfold sdIter4AtSF
  simp only [existsF_len, andF_len] at *
  omega

theorem sdIter7AtSF_len_le (a b : ChoraTerm) :
    (sdIter7AtSF a b).len ≤
      20000000000000 * (encodeChoraTerm a).length +
        10000000000000 * (encodeChoraTerm b).length +
        10000000000000000000000000000 := by
  have h1 := sdIter4AtSF_len_le (liftTerm 1 a) (var 0)
  have h2 := sdIter3AtSF_len_le (var 0) (liftTerm 1 b)
  have ha := liftTerm_len_le 1 a
  have hb := liftTerm_len_le 1 b
  have hv := var_len 0
  unfold sdIter7AtSF
  simp only [existsF_len, andF_len] at *
  omega
