/-
Copyright (c) 2026 Project Chora. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Project Chora
-/
module

public import Chora.NatPairDef
public import Chora.LNGNAstCode
public import Chora.ChoraCDLift
public import Mathlib.Tactic.Linarith

/-!
# Relational combinator barriers for original-language formulas

Each relation packages a Chora formula together with scoping, `noTr`, a linear
length budget, and an evaluation theorem on standard natural numbers.  The
fields are real proof barriers: later modules rewrite through `eval_cd` instead
of unfolding the underlying formula.
-/
set_option linter.style.longLine false
set_option linter.unusedSimpArgs false
set_option linter.style.multiGoal false
set_option linter.style.numericProjections false
set_option linter.longDeclaration false
@[expose] public section

structure ChoraRel1.{u} (R : ℕ → Prop) : Type (u + 1) where
  form : ChoraTerm → ChoraFormula
  ws : ∀ {d : ℕ} {a : ChoraTerm}, WellScopedChoraTerm d a = true → WellScopedChora d 0 (form a) = true
  noTr : ∀ a, noTr (form a) = true
  C : ℕ
  K : ℕ
  len : ∀ a, (form a).len ≤ C * (encodeChoraTerm a).length + K
  eval : ∀ (M : UniverseModel.{u}) (trPred : HigherObj M.Carrier → HigherObj M.Carrier → Prop)
    {d : ℕ} (a : ChoraTerm) (ha : WellScopedChoraTerm d a = true)
    (x : HigherObj M.Carrier) (env : Fin d → HigherObj M.Carrier) (v : ℕ),
    (ChoraEvalTerm M a ha x env = baseObj M (M.natEmbed v)) →
    (ChoraEvalWith M trPred (form a) (ws ha) x env Fin.elim0 ↔ R v)

structure ChoraRel2.{u} (R : ℕ → ℕ → Prop) : Type (u + 1) where
  form : ChoraTerm → ChoraTerm → ChoraFormula
  ws : ∀ {d : ℕ} {a b : ChoraTerm}, WellScopedChoraTerm d a = true → WellScopedChoraTerm d b = true →
    WellScopedChora d 0 (form a b) = true
  noTr : ∀ a b, noTr (form a b) = true
  C : ℕ
  K : ℕ
  len : ∀ a b, (form a b).len ≤ C * ((encodeChoraTerm a).length + (encodeChoraTerm b).length) + K
  eval : ∀ (M : UniverseModel.{u}) (trPred : HigherObj M.Carrier → HigherObj M.Carrier → Prop)
    {d : ℕ} (a b : ChoraTerm) (ha : WellScopedChoraTerm d a = true) (hb : WellScopedChoraTerm d b = true)
    (x : HigherObj M.Carrier) (env : Fin d → HigherObj M.Carrier) (v w : ℕ),
    (ChoraEvalTerm M a ha x env = baseObj M (M.natEmbed v)) →
    (ChoraEvalTerm M b hb x env = baseObj M (M.natEmbed w)) →
    (ChoraEvalWith M trPred (form a b) (ws ha hb) x env Fin.elim0 ↔ R v w)

structure ChoraRel3.{u} (R : ℕ → ℕ → ℕ → Prop) : Type (u + 1) where
  form : ChoraTerm → ChoraTerm → ChoraTerm → ChoraFormula
  ws : ∀ {d : ℕ} {a b c : ChoraTerm}, WellScopedChoraTerm d a = true → WellScopedChoraTerm d b = true →
    WellScopedChoraTerm d c = true → WellScopedChora d 0 (form a b c) = true
  noTr : ∀ a b c, noTr (form a b c) = true
  C : ℕ
  K : ℕ
  len : ∀ a b c, (form a b c).len ≤ C * ((encodeChoraTerm a).length + (encodeChoraTerm b).length + (encodeChoraTerm c).length) + K
  eval : ∀ (M : UniverseModel.{u}) (trPred : HigherObj M.Carrier → HigherObj M.Carrier → Prop)
    {d : ℕ} (a b c : ChoraTerm) (ha : WellScopedChoraTerm d a = true) (hb : WellScopedChoraTerm d b = true)
    (hc : WellScopedChoraTerm d c = true)
    (x : HigherObj M.Carrier) (env : Fin d → HigherObj M.Carrier) (v w z : ℕ),
    (ChoraEvalTerm M a ha x env = baseObj M (M.natEmbed v)) →
    (ChoraEvalTerm M b hb x env = baseObj M (M.natEmbed w)) →
    (ChoraEvalTerm M c hc x env = baseObj M (M.natEmbed z)) →
    (ChoraEvalWith M trPred (form a b c) (ws ha hb hc) x env Fin.elim0 ↔ R v w z)

structure ChoraRel4.{u} (R : ℕ → ℕ → ℕ → ℕ → Prop) : Type (u + 1) where
  form : ChoraTerm → ChoraTerm → ChoraTerm → ChoraTerm → ChoraFormula
  ws : ∀ {d : ℕ} {a b c e : ChoraTerm}, WellScopedChoraTerm d a = true → WellScopedChoraTerm d b = true →
    WellScopedChoraTerm d c = true → WellScopedChoraTerm d e = true → WellScopedChora d 0 (form a b c e) = true
  noTr : ∀ a b c e, noTr (form a b c e) = true
  C : ℕ
  K : ℕ
  len : ∀ a b c e, (form a b c e).len ≤ C * ((encodeChoraTerm a).length + (encodeChoraTerm b).length + (encodeChoraTerm c).length + (encodeChoraTerm e).length) + K
  eval : ∀ (M : UniverseModel.{u}) (trPred : HigherObj M.Carrier → HigherObj M.Carrier → Prop)
    {d : ℕ} (a b c e : ChoraTerm) (ha : WellScopedChoraTerm d a = true) (hb : WellScopedChoraTerm d b = true)
    (hc : WellScopedChoraTerm d c = true) (he : WellScopedChoraTerm d e = true)
    (x : HigherObj M.Carrier) (env : Fin d → HigherObj M.Carrier) (v w z q : ℕ),
    (ChoraEvalTerm M a ha x env = baseObj M (M.natEmbed v)) →
    (ChoraEvalTerm M b hb x env = baseObj M (M.natEmbed w)) →
    (ChoraEvalTerm M c hc x env = baseObj M (M.natEmbed z)) →
    (ChoraEvalTerm M e he x env = baseObj M (M.natEmbed q)) →
    (ChoraEvalWith M trPred (form a b c e) (ws ha hb hc he) x env Fin.elim0 ↔ R v w z q)

theorem ChoraRel1.eval_cd {R : ℕ → Prop} (r : ChoraRel1.{u} R) (M : UniverseModel.{u})
    (trPred : HigherObj M.Carrier → HigherObj M.Carrier → Prop) {d cd : ℕ} (a : ChoraTerm)
    (ha : WellScopedChoraTerm d a = true) {h : WellScopedChora d cd (r.form a) = true}
    (x : HigherObj M.Carrier) (env : Fin d → HigherObj M.Carrier) (cEnv : Fin cd → MetaClass M.Carrier) (v : ℕ)
    (hv : ChoraEvalTerm M a ha x env = baseObj M (M.natEmbed v)) :
    ChoraEvalWith M trPred (r.form a) h x env cEnv ↔ R v := by
  rw [choraEvalWith_cd_drop M trPred (r.form a) (r.ws ha) h x env cEnv]
  exact r.eval M trPred a ha x env v hv

theorem ChoraRel2.eval_cd {R : ℕ → ℕ → Prop} (r : ChoraRel2.{u} R) (M : UniverseModel.{u})
    (trPred : HigherObj M.Carrier → HigherObj M.Carrier → Prop) {d cd : ℕ} (a b : ChoraTerm)
    (ha : WellScopedChoraTerm d a = true) (hb : WellScopedChoraTerm d b = true)
    {h : WellScopedChora d cd (r.form a b) = true} (x : HigherObj M.Carrier)
    (env : Fin d → HigherObj M.Carrier) (cEnv : Fin cd → MetaClass M.Carrier) (v w : ℕ)
    (hv : ChoraEvalTerm M a ha x env = baseObj M (M.natEmbed v))
    (hw : ChoraEvalTerm M b hb x env = baseObj M (M.natEmbed w)) :
    ChoraEvalWith M trPred (r.form a b) h x env cEnv ↔ R v w := by
  rw [choraEvalWith_cd_drop M trPred (r.form a b) (r.ws ha hb) h x env cEnv]
  exact r.eval M trPred a b ha hb x env v w hv hw

theorem ChoraRel3.eval_cd {R : ℕ → ℕ → ℕ → Prop} (r : ChoraRel3.{u} R) (M : UniverseModel.{u})
    (trPred : HigherObj M.Carrier → HigherObj M.Carrier → Prop) {d cd : ℕ} (a b c : ChoraTerm)
    (ha : WellScopedChoraTerm d a = true) (hb : WellScopedChoraTerm d b = true) (hc : WellScopedChoraTerm d c = true)
    {h : WellScopedChora d cd (r.form a b c) = true} (x : HigherObj M.Carrier)
    (env : Fin d → HigherObj M.Carrier) (cEnv : Fin cd → MetaClass M.Carrier) (v w z : ℕ)
    (hv : ChoraEvalTerm M a ha x env = baseObj M (M.natEmbed v))
    (hw : ChoraEvalTerm M b hb x env = baseObj M (M.natEmbed w))
    (hz : ChoraEvalTerm M c hc x env = baseObj M (M.natEmbed z)) :
    ChoraEvalWith M trPred (r.form a b c) h x env cEnv ↔ R v w z := by
  rw [choraEvalWith_cd_drop M trPred (r.form a b c) (r.ws ha hb hc) h x env cEnv]
  exact r.eval M trPred a b c ha hb hc x env v w z hv hw hz

theorem ChoraRel4.eval_cd {R : ℕ → ℕ → ℕ → ℕ → Prop} (r : ChoraRel4.{u} R) (M : UniverseModel.{u})
    (trPred : HigherObj M.Carrier → HigherObj M.Carrier → Prop) {d cd : ℕ} (a b c e : ChoraTerm)
    (ha : WellScopedChoraTerm d a = true) (hb : WellScopedChoraTerm d b = true)
    (hc : WellScopedChoraTerm d c = true) (he : WellScopedChoraTerm d e = true)
    {h : WellScopedChora d cd (r.form a b c e) = true} (x : HigherObj M.Carrier)
    (env : Fin d → HigherObj M.Carrier) (cEnv : Fin cd → MetaClass M.Carrier) (v w z q : ℕ)
    (hv : ChoraEvalTerm M a ha x env = baseObj M (M.natEmbed v))
    (hw : ChoraEvalTerm M b hb x env = baseObj M (M.natEmbed w))
    (hz : ChoraEvalTerm M c hc x env = baseObj M (M.natEmbed z))
    (hq : ChoraEvalTerm M e he x env = baseObj M (M.natEmbed q)) :
    ChoraEvalWith M trPred (r.form a b c e) h x env cEnv ↔ R v w z q := by
  rw [choraEvalWith_cd_drop M trPred (r.form a b c e) (r.ws ha hb hc he) h x env cEnv]
  exact r.eval M trPred a b c e ha hb hc he x env v w z q hv hw hz hq

theorem stdNatF_eval_of_nat (M : UniverseModel.{u})
    (trPred : HigherObj M.Carrier → HigherObj M.Carrier → Prop) {d : ℕ} {t : ChoraTerm}
    (ht : WellScopedChoraTerm d t = true) {h : WellScopedChora d 0 (stdNatF t) = true}
    (x : HigherObj M.Carrier) (env : Fin d → HigherObj M.Carrier) (cEnv : Fin 0 → MetaClass M.Carrier)
    {v : ℕ} (hv : ChoraEvalTerm M t ht x env = baseObj M (M.natEmbed v)) :
    ChoraEvalWith M trPred (stdNatF t) h x env cEnv := by
  rw [stdNatF_eval_auto M trPred t h x env cEnv]
  refine ⟨v, ?_⟩
  simpa [choraEvalTerm_proof_irrel M d t _ ht] using hv

theorem stdNatF_eval_of_nat_iff (M : UniverseModel.{u})
    (trPred : HigherObj M.Carrier → HigherObj M.Carrier → Prop) {d : ℕ} {t : ChoraTerm}
    (ht : WellScopedChoraTerm d t = true) {h : WellScopedChora d 0 (stdNatF t) = true}
    (x : HigherObj M.Carrier) (env : Fin d → HigherObj M.Carrier) (cEnv : Fin 0 → MetaClass M.Carrier)
    {v : ℕ} (hv : ChoraEvalTerm M t ht x env = baseObj M (M.natEmbed v)) :
    ChoraEvalWith M trPred (stdNatF t) h x env cEnv ↔ True :=
  ⟨fun _ => trivial, fun _ => stdNatF_eval_of_nat M trPred ht x env cEnv hv⟩

theorem relExNatF_eval (M : UniverseModel.{u})
    (trPred : HigherObj M.Carrier → HigherObj M.Carrier → Prop) {d : ℕ} (φ : ChoraFormula)
    (hφ : WellScopedChora (d + 1) 0 φ = true)
    (h : WellScopedChora d 0 (existsF (andF (stdNatF (var 0)) φ)) = true)
    (x : HigherObj M.Carrier) (env : Fin d → HigherObj M.Carrier) (cEnv : Fin 0 → MetaClass M.Carrier) :
    ChoraEvalWith M trPred (existsF (andF (stdNatF (var 0)) φ)) h x env cEnv ↔
      ∃ n : ℕ, ChoraEvalWith M trPred φ hφ x (choraPushEnv (baseObj M (M.natEmbed n)) env) cEnv := by
  rw [existsF_eval M trPred _ h x env cEnv]
  constructor
  · rintro ⟨y, hy⟩
    have hb : WellScopedChora (d + 1) 0 (andF (stdNatF (var 0)) φ) = true := h
    rcases (andF_eval M trPred (stdNatF (var 0)) φ hb x (choraPushEnv y env) cEnv).1 hy with ⟨hs, hq⟩
    rcases (stdNatF_eval_auto M trPred (var 0) ((Bool.and_eq_true _ _).mp hb).1 x (choraPushEnv y env) cEnv).1 hs with ⟨n, hn⟩
    have hyEq : y = baseObj M (M.natEmbed n) := by simpa [choraEvalTerm_var_zero] using hn
    subst hyEq
    exact ⟨n, (choraEvalWith_proof_irrel M trPred φ _ hφ x _ cEnv).1 hq⟩
  · rintro ⟨n, hn⟩
    refine ⟨baseObj M (M.natEmbed n), ?_⟩
    have hb : WellScopedChora (d + 1) 0 (andF (stdNatF (var 0)) φ) = true := h
    rw [andF_eval M trPred (stdNatF (var 0)) φ hb]
    constructor
    · rw [stdNatF_eval_auto M trPred (var 0) ((Bool.and_eq_true _ _).mp hb).1]
      exact ⟨n, by simp [choraEvalTerm_var_zero]⟩
    · exact (choraEvalWith_proof_irrel M trPred φ _ hφ x _ cEnv).2 hn

theorem relAllNatF_eval (M : UniverseModel.{u})
    (trPred : HigherObj M.Carrier → HigherObj M.Carrier → Prop) {d : ℕ} (φ : ChoraFormula)
    (hφ : WellScopedChora (d + 1) 0 φ = true)
    (h : WellScopedChora d 0 (forallF (impF (stdNatF (var 0)) φ)) = true)
    (x : HigherObj M.Carrier) (env : Fin d → HigherObj M.Carrier) (cEnv : Fin 0 → MetaClass M.Carrier) :
    ChoraEvalWith M trPred (forallF (impF (stdNatF (var 0)) φ)) h x env cEnv ↔
      ∀ n : ℕ, ChoraEvalWith M trPred φ hφ x (choraPushEnv (baseObj M (M.natEmbed n)) env) cEnv := by
  rw [forallF_eval M trPred _ h x env cEnv]
  constructor
  · intro hh n
    have hb : WellScopedChora (d + 1) 0 (impF (stdNatF (var 0)) φ) = true := h
    have hparts : WellScopedChora (d + 1) 0 (stdNatF (var 0)) = true ∧
        WellScopedChora (d + 1) 0 (notF φ) = true := by
      simpa [impF, andF, notF, WellScopedChora] using hb
    have hstdws : WellScopedChora (d + 1) 0 (stdNatF (var 0)) = true := hparts.1
    have hi := (impF_eval M trPred (stdNatF (var 0)) φ hb x (choraPushEnv (baseObj M (M.natEmbed n)) env) cEnv).1 (hh _)
    have hs : ChoraEvalWith M trPred (stdNatF (var 0)) hstdws x
        (choraPushEnv (baseObj M (M.natEmbed n)) env) cEnv := by
      rw [stdNatF_eval_auto M trPred (var 0) hstdws]
      exact ⟨n, by simp [choraEvalTerm_var_zero]⟩
    exact (choraEvalWith_proof_irrel M trPred φ _ hφ x _ cEnv).1 (hi hs)
  · intro hh y
    have hb : WellScopedChora (d + 1) 0 (impF (stdNatF (var 0)) φ) = true := h
    have hparts : WellScopedChora (d + 1) 0 (stdNatF (var 0)) = true ∧
        WellScopedChora (d + 1) 0 (notF φ) = true := by
      simpa [impF, andF, notF, WellScopedChora] using hb
    have hstdws : WellScopedChora (d + 1) 0 (stdNatF (var 0)) = true := hparts.1
    rw [impF_eval M trPred (stdNatF (var 0)) φ hb]
    intro hs
    rcases (stdNatF_eval_auto M trPred (var 0) hstdws x (choraPushEnv y env) cEnv).1 hs with ⟨n, hn⟩
    have hyEq : y = baseObj M (M.natEmbed n) := by simpa [choraEvalTerm_var_zero] using hn
    subst hyEq
    exact (choraEvalWith_proof_irrel M trPred φ _ hφ x _ cEnv).2 (hh n)

def rel1GuardStdNat {R : ℕ → Prop} (r : ChoraRel1.{u} R) : ChoraRel1.{u} R where
  form a := andF (stdNatF a) (r.form a)
  ws {d} {a} ha := andF_wellScoped (stdNatF_wellScoped ha) (r.ws ha)
  noTr a := by simp [andF, noTr, stdNatF_noTr, r.noTr a]
  C := r.C + 100
  K := r.K + 10000
  len a := by
    have h1 := stdNatF_len_le a
    have h2 := r.len a
    simp only [andF_len]
    rw [Nat.add_mul]
    omega
  eval M tr {d} a ha x env v hv := by
    rw [andF_eval]
    constructor
    · rintro ⟨_, hr⟩
      exact (r.eval M tr a ha x env v hv).1
        ((choraEvalWith_proof_irrel M tr (r.form a) _ (r.ws ha) x env Fin.elim0).1 hr)
    · intro hR
      exact ⟨stdNatF_eval_of_nat M tr ha x env Fin.elim0 hv,
        (r.eval M tr a ha x env v hv).2 hR⟩

theorem rel1GuardStdNat_eval_uncond {R : ℕ → Prop} (r : ChoraRel1.{u} R) (M : UniverseModel.{u})
    (trPred : HigherObj M.Carrier → HigherObj M.Carrier → Prop) {d : ℕ} (a : ChoraTerm)
    (ha : WellScopedChoraTerm d a = true) (h : WellScopedChora d 0 ((rel1GuardStdNat r).form a) = true)
    (x : HigherObj M.Carrier) (env : Fin d → HigherObj M.Carrier) (cEnv : Fin 0 → MetaClass M.Carrier) :
    ChoraEvalWith M trPred ((rel1GuardStdNat r).form a) h x env cEnv ↔
      ∃ v : ℕ, ChoraEvalTerm M a ha x env = baseObj M (M.natEmbed v) ∧ R v := by
  have hparts : WellScopedChora d 0 (stdNatF a) = true ∧ WellScopedChora d 0 (r.form a) = true := by
    simpa [rel1GuardStdNat, andF, WellScopedChora] using h
  change ChoraEvalWith M trPred (andF (stdNatF a) (r.form a)) h x env cEnv ↔ _
  rw [andF_eval M trPred (stdNatF a) (r.form a) h x env cEnv]
  constructor
  · rintro ⟨hstd, hr⟩
    rcases (stdNatF_eval_auto M trPred a hparts.1 x env cEnv).1 hstd with ⟨v, hv0⟩
    have hv : ChoraEvalTerm M a ha x env = baseObj M (M.natEmbed v) := by
      simpa [choraEvalTerm_proof_irrel M d a _ ha] using hv0
    exact ⟨v, hv, (r.eval_cd M trPred a ha x env cEnv v hv).1 hr⟩
  · rintro ⟨v, hv, hR⟩
    exact ⟨stdNatF_eval_of_nat M trPred ha x env cEnv hv,
      (r.eval_cd M trPred a ha x env cEnv v hv).2 hR⟩

def rel2GuardStdNat {R : ℕ → ℕ → Prop} (r : ChoraRel2.{u} R) : ChoraRel2.{u} R where
  form a b := andF (stdNatF a) (andF (stdNatF b) (r.form a b))
  ws {d} {a} {b} ha hb := andF_wellScoped (stdNatF_wellScoped ha)
    (andF_wellScoped (stdNatF_wellScoped hb) (r.ws ha hb))
  noTr a b := by simp [andF, noTr, stdNatF_noTr, r.noTr a b]
  C := r.C + 200
  K := r.K + 20000
  len a b := by
    have h1 := stdNatF_len_le a
    have h2 := stdNatF_len_le b
    have h3 := r.len a b
    simp only [andF_len]
    rw [Nat.add_mul]
    omega
  eval M tr {d} a b ha hb x env v w hv hw := by
    rw [andF_eval, andF_eval]
    constructor
    · rintro ⟨_, _, hr⟩
      exact (r.eval M tr a b ha hb x env v w hv hw).1
        ((choraEvalWith_proof_irrel M tr (r.form a b) _ (r.ws ha hb) x env Fin.elim0).1 hr)
    · intro hR
      exact ⟨stdNatF_eval_of_nat M tr ha x env Fin.elim0 hv,
        stdNatF_eval_of_nat M tr hb x env Fin.elim0 hw,
        (r.eval M tr a b ha hb x env v w hv hw).2 hR⟩

theorem rel2GuardStdNat_eval_uncond {R : ℕ → ℕ → Prop} (r : ChoraRel2.{u} R) (M : UniverseModel.{u})
    (trPred : HigherObj M.Carrier → HigherObj M.Carrier → Prop) {d : ℕ} (a b : ChoraTerm)
    (ha : WellScopedChoraTerm d a = true) (hb : WellScopedChoraTerm d b = true)
    (h : WellScopedChora d 0 ((rel2GuardStdNat r).form a b) = true)
    (x : HigherObj M.Carrier) (env : Fin d → HigherObj M.Carrier) (cEnv : Fin 0 → MetaClass M.Carrier) :
    ChoraEvalWith M trPred ((rel2GuardStdNat r).form a b) h x env cEnv ↔
      ∃ v w : ℕ, ChoraEvalTerm M a ha x env = baseObj M (M.natEmbed v) ∧
        ChoraEvalTerm M b hb x env = baseObj M (M.natEmbed w) ∧ R v w := by
  have hparts : WellScopedChora d 0 (stdNatF a) = true ∧
      WellScopedChora d 0 (andF (stdNatF b) (r.form a b)) = true := by
    simpa [rel2GuardStdNat, andF, WellScopedChora] using h
  have hinner : WellScopedChora d 0 (stdNatF b) = true ∧ WellScopedChora d 0 (r.form a b) = true := by
    simpa [andF, WellScopedChora] using hparts.2
  change ChoraEvalWith M trPred (andF (stdNatF a) (andF (stdNatF b) (r.form a b))) h x env cEnv ↔ _
  rw [andF_eval M trPred (stdNatF a) _ h x env cEnv]
  constructor
  · rintro ⟨hsa, hr⟩
    rw [andF_eval] at hr
    rcases hr with ⟨hsb, hrab⟩
    rcases (stdNatF_eval_auto M trPred a hparts.1 x env cEnv).1 hsa with ⟨v, hv0⟩
    rcases (stdNatF_eval_auto M trPred b hinner.1 x env cEnv).1 hsb with ⟨w, hw0⟩
    have hv : ChoraEvalTerm M a ha x env = baseObj M (M.natEmbed v) := by
      simpa [choraEvalTerm_proof_irrel M d a _ ha] using hv0
    have hw : ChoraEvalTerm M b hb x env = baseObj M (M.natEmbed w) := by
      simpa [choraEvalTerm_proof_irrel M d b _ hb] using hw0
    exact ⟨v, w, hv, hw, (r.eval_cd M trPred a b ha hb x env cEnv v w hv hw).1 hrab⟩
  · rintro ⟨v, w, hv, hw, hR⟩
    refine ⟨stdNatF_eval_of_nat M trPred ha x env cEnv hv, ?_⟩
    rw [andF_eval]
    exact ⟨stdNatF_eval_of_nat M trPred hb x env cEnv hw,
      (r.eval_cd M trPred a b ha hb x env cEnv v w hv hw).2 hR⟩

def rel3GuardStdNat {R : ℕ → ℕ → ℕ → Prop} (r : ChoraRel3.{u} R) : ChoraRel3.{u} R where
  form a b c := andF (stdNatF a) (andF (stdNatF b) (andF (stdNatF c) (r.form a b c)))
  ws {d} {a} {b} {c} ha hb hc := andF_wellScoped (stdNatF_wellScoped ha)
    (andF_wellScoped (stdNatF_wellScoped hb)
      (andF_wellScoped (stdNatF_wellScoped hc) (r.ws ha hb hc)))
  noTr a b c := by simp [andF, noTr, stdNatF_noTr, r.noTr a b c]
  C := r.C + 500
  K := r.K + 50000
  len a b c := by
    have h1 := stdNatF_len_le a
    have h2 := stdNatF_len_le b
    have h3 := stdNatF_len_le c
    have h4 := r.len a b c
    simp only [andF_len]
    rw [Nat.add_mul]
    omega
  eval M tr {d} a b c ha hb hc x env v w z hv hw hz := by
    rw [andF_eval, andF_eval, andF_eval]
    constructor
    · rintro ⟨_, _, _, hr⟩
      exact (r.eval M tr a b c ha hb hc x env v w z hv hw hz).1
        ((choraEvalWith_proof_irrel M tr (r.form a b c) _ (r.ws ha hb hc) x env Fin.elim0).1 hr)
    · intro hR
      exact ⟨stdNatF_eval_of_nat M tr ha x env Fin.elim0 hv,
        stdNatF_eval_of_nat M tr hb x env Fin.elim0 hw,
        stdNatF_eval_of_nat M tr hc x env Fin.elim0 hz,
        (r.eval M tr a b c ha hb hc x env v w z hv hw hz).2 hR⟩

def relFalse1.{u} : ChoraRel1.{u} (fun _ : ℕ => False) where
  form a := notF (.e a a)
  ws ha := notF_wellScoped (eqF_wellScoped ha ha)
  noTr a := rfl
  C := 3
  K := 10
  len a := by simp only [notF_len, eqF_len]; omega
  eval M tr {d} a ha x env v hv := by
    rw [notF_eval]
    simp [ChoraEvalWith]

def relFalse2.{u} : ChoraRel2.{u} (fun _ _ : ℕ => False) where
  form a _ := notF (.e a a)
  ws ha _ := notF_wellScoped (eqF_wellScoped ha ha)
  noTr a _ := rfl
  C := 3
  K := 10
  len a b := by simp only [notF_len, eqF_len]; omega
  eval M tr {d} a b ha hb x env v w hv hw := by
    rw [notF_eval]
    simp [ChoraEvalWith]

def relFalse3.{u} : ChoraRel3.{u} (fun _ _ _ : ℕ => False) where
  form a _ _ := notF (.e a a)
  ws ha _ _ := notF_wellScoped (eqF_wellScoped ha ha)
  noTr a _ _ := rfl
  C := 3
  K := 10
  len a b c := by simp only [notF_len, eqF_len]; omega
  eval M tr {d} a b c ha hb hc x env v w z hv hw hz := by
    rw [notF_eval]
    simp [ChoraEvalWith]

def relEq.{u} : ChoraRel2.{u} (fun a b : ℕ => a = b) where
  form a b := andF (stdNatF a) (andF (stdNatF b) (.e a b))
  ws ha hb := andF_wellScoped (stdNatF_wellScoped ha)
    (andF_wellScoped (stdNatF_wellScoped hb) (eqF_wellScoped ha hb))
  noTr a b := by simp [andF, noTr, stdNatF_noTr]
  C := 100
  K := 10000
  len a b := by
    have h1 := stdNatF_len_le a
    have h2 := stdNatF_len_le b
    simp only [andF_len, eqF_len]
    omega
  eval M tr {d} a b ha hb x env v w hv hw := by
    rw [andF_eval, andF_eval]
    simp only [stdNatF_eval_of_nat_iff M tr ha x env Fin.elim0 hv,
      stdNatF_eval_of_nat_iff M tr hb x env Fin.elim0 hw, true_and]
    simp [ChoraEvalWith, hv, hw, choraEvalTerm_proof_irrel M d a _ ha,
      choraEvalTerm_proof_irrel M d b _ hb]
    exact ⟨fun h => M.natEmbed_inj (baseObj_injective M h), fun h => by rw [h]⟩

def relLt.{u} : ChoraRel2.{u} (fun a b : ℕ => a < b) where
  form a b := andF (stdNatF a) (andF (stdNatF b) (.m a b))
  ws ha hb := andF_wellScoped (stdNatF_wellScoped ha)
    (andF_wellScoped (stdNatF_wellScoped hb) (natLtF_wellScoped ha hb))
  noTr a b := by simp [andF, noTr, stdNatF_noTr]
  C := 100
  K := 10000
  len a b := by
    have h1 := stdNatF_len_le a
    have h2 := stdNatF_len_le b
    have h3 := memF_len a b
    simp only [andF_len]
    omega
  eval M tr {d} a b ha hb x env v w hv hw := by
    rw [andF_eval, andF_eval]
    simp only [stdNatF_eval_of_nat_iff M tr ha x env Fin.elim0 hv,
      stdNatF_eval_of_nat_iff M tr hb x env Fin.elim0 hw, true_and]
    simp [ChoraEvalWith, hv, hw, choraEvalTerm_proof_irrel M d a _ ha,
      choraEvalTerm_proof_irrel M d b _ hb, baseObj, higherMem, natEmbed_mem_iff]

def relLe.{u} : ChoraRel2.{u} (fun a b : ℕ => a ≤ b) where
  form a b := andF (stdNatF a) (andF (stdNatF b) (natLeF a b))
  ws ha hb := andF_wellScoped (stdNatF_wellScoped ha)
    (andF_wellScoped (stdNatF_wellScoped hb) (natLeF_wellScoped ha hb))
  noTr a b := by simp [andF, noTr, stdNatF_noTr, natLeF_noTr]
  C := 100
  K := 10000
  len a b := by
    have h1 := stdNatF_len_le a
    have h2 := stdNatF_len_le b
    have h3 := natLeF_len_le a b
    simp only [andF_len]
    omega
  eval M tr {d} a b ha hb x env v w hv hw := by
    rw [andF_eval, andF_eval]
    simp only [stdNatF_eval_of_nat_iff M tr ha x env Fin.elim0 hv,
      stdNatF_eval_of_nat_iff M tr hb x env Fin.elim0 hw, true_and]
    exact (choraEvalWith_proof_irrel M tr (natLeF a b) _ (natLeF_wellScoped ha hb) x env Fin.elim0).trans
      (natLeF_eval_nat M tr a b (natLeF_wellScoped ha hb) ha hb x env Fin.elim0 v w hv hw)

def relZero.{u} : ChoraRel1.{u} (fun a : ℕ => a = 0) where
  form a := zeroF a
  ws ha := zeroF_wellScoped ha
  noTr a := zeroF_noTr a
  C := 10
  K := 200
  len a := by have h := zeroF_len_le a; omega
  eval M tr {d} a ha x env v hv := by
    rw [zeroF_eval M tr a (zeroF_wellScoped ha) ha x env Fin.elim0]
    constructor
    · intro h; rw [hv] at h
      exact M.natEmbed_inj (baseObj_injective M h)
    · intro h; rw [hv, h]

def relConst.{u} (k : ℕ) : ChoraRel1.{u} (fun a : ℕ => a = k) where
  form a := constNatF k a
  ws ha := constNatF_wellScoped k ha
  noTr a := constNatF_noTr k a
  C := 10
  K := 400 * k + 200
  len a := by have h := constNatF_len_le k a; omega
  eval M tr {d} a ha x env v hv := by
    rw [constNatF_eval M tr k a (constNatF_wellScoped k ha) ha x env Fin.elim0]
    constructor
    · intro h; rw [hv] at h
      exact M.natEmbed_inj (baseObj_injective M h)
    · intro h; rw [hv, h]

def relSucc.{u} : ChoraRel2.{u} (fun a b : ℕ => b = a + 1) where
  form a b := succF a b
  ws ha hb := succF_wellScoped ha hb
  noTr a b := succF_noTr a b
  C := 10
  K := 300
  len a b := by
    have h := succF_len_le a b
    omega
  eval M tr {d} a b ha hb x env v w hv hw := by
    rw [succF_eval_nat_left M tr a b (succF_wellScoped ha hb) ha hb x env Fin.elim0 v hv]
    constructor
    · intro h; rw [hw] at h
      exact M.natEmbed_inj (baseObj_injective M h)
    · intro h; rw [hw, h]

def relAdd.{u} : ChoraRel3.{u} (fun a b c : ℕ => a + b = c) where
  form a b c := addF a b c
  ws ha hb hc := addF_wellScoped ha hb hc
  noTr a b c := addF_noTr a b c
  C := 300
  K := 30000
  len a b c := by
    have h := addF_len_le a b c
    omega
  eval M tr {d} a b c ha hb hc x env v w z hv hw hz := by
    rw [addF_eval_nat M tr a b c ha hb hc (addF_wellScoped ha hb hc) x env Fin.elim0 v w z hv hw hz]

def relMul.{u} : ChoraRel3.{u} (fun a b c : ℕ => a * b = c) where
  form a b c := mulF a b c
  ws ha hb hc := mulF_wellScoped ha hb hc
  noTr a b c := mulF_noTr a b c
  C := 500
  K := 50000
  len a b c := by
    have h := mulF_len_le a b c
    omega
  eval M tr {d} a b c ha hb hc x env v w z hv hw hz := by
    rw [mulF_eval_nat M tr a b c ha hb hc (mulF_wellScoped ha hb hc) x env Fin.elim0 v w z hv hw hz]

def relPair.{u} : ChoraRel3.{u} (fun a b c : ℕ => Nat.pair a b = c) where
  form a b c := natPairF a b c
  ws ha hb hc := natPairF_wellScoped ha hb hc
  noTr a b c := natPairF_noTr a b c
  C := 5000
  K := 500000
  len a b c := by
    have h := natPairF_len_le a b c
    omega
  eval M tr {d} a b c ha hb hc x env v w z hv hw hz := by
    rw [natPairF_eval_nat M tr a b c ha hb hc (natPairF_wellScoped ha hb hc) x env Fin.elim0 v w z hv hw hz]

def relExNatF (φ : ChoraFormula) : ChoraFormula :=
  existsF (andF (stdNatF (var 0)) φ)

def relAllNatF (φ : ChoraFormula) : ChoraFormula :=
  forallF (impF (stdNatF (var 0)) φ)

theorem relExNatFBodyWS {d : ℕ} {φ : ChoraFormula}
    (h : WellScopedChora d 0 (relExNatF φ) = true) : WellScopedChora (d + 1) 0 φ = true := by
  have hh : WellScopedChora (d + 1) 0 (andF (stdNatF (var 0)) φ) = true := by
    simpa [relExNatF, existsF, WellScopedChora] using h
  exact ((Bool.and_eq_true _ _).mp hh).2

theorem relExNatF_eval_auto (M : UniverseModel.{u})
    (trPred : HigherObj M.Carrier → HigherObj M.Carrier → Prop) {d : ℕ} (φ : ChoraFormula)
    (h : WellScopedChora d 0 (relExNatF φ) = true)
    (x : HigherObj M.Carrier) (env : Fin d → HigherObj M.Carrier) (cEnv : Fin 0 → MetaClass M.Carrier) :
    ChoraEvalWith M trPred (relExNatF φ) h x env cEnv ↔
      ∃ n : ℕ, ChoraEvalWith M trPred φ (relExNatFBodyWS h) x
        (choraPushEnv (baseObj M (M.natEmbed n)) env) cEnv := by
  have h' : WellScopedChora d 0 (existsF (andF (stdNatF (var 0)) φ)) = true := by
    simpa [relExNatF] using h
  change ChoraEvalWith M trPred (existsF (andF (stdNatF (var 0)) φ)) h' x env cEnv ↔ _
  rw [relExNatF_eval M trPred φ (relExNatFBodyWS h) h' x env cEnv]

theorem relExNatF_wellScoped {d : ℕ} {φ : ChoraFormula}
    (hφ : WellScopedChora (d + 1) 0 φ = true) : WellScopedChora d 0 (relExNatF φ) = true := by
  unfold relExNatF
  apply existsF_wellScoped
  apply andF_wellScoped
  · exact stdNatF_wellScoped (wellScoped_var (d := d + 1) (by omega))
  · exact hφ

theorem relAllNatF_wellScoped {d : ℕ} {φ : ChoraFormula}
    (hφ : WellScopedChora (d + 1) 0 φ = true) : WellScopedChora d 0 (relAllNatF φ) = true := by
  unfold relAllNatF
  apply forallF_wellScoped
  apply impF_wellScoped
  · exact stdNatF_wellScoped (wellScoped_var (d := d + 1) (by omega))
  · exact hφ

theorem relExNatF_noTr (φ : ChoraFormula) (hφ : noTr φ = true) : noTr (relExNatF φ) = true := by
  simp [relExNatF, existsF, andF, noTr, stdNatF_noTr, hφ]

theorem relAllNatF_noTr (φ : ChoraFormula) (hφ : noTr φ = true) : noTr (relAllNatF φ) = true := by
  simp [relAllNatF, forallF, impF, noTr, stdNatF_noTr, hφ]

theorem relExNatF_len_le (φ : ChoraFormula) : (relExNatF φ).len ≤ φ.len + 2000 := by
  have h := stdNatF_len_le (var 0)
  rw [var_len 0] at h
  simp only [relExNatF, existsF_len, andF_len]
  omega

theorem relAllNatF_len_le (φ : ChoraFormula) : (relAllNatF φ).len ≤ φ.len + 2000 := by
  have h := stdNatF_len_le (var 0)
  rw [var_len 0] at h
  simp only [relAllNatF, forallF_len, impF_len]
  omega

def rel1And {R₁ R₂ : ℕ → Prop} (r₁ : ChoraRel1.{u} R₁) (r₂ : ChoraRel1.{u} R₂) :
    ChoraRel1.{u} (fun a => R₁ a ∧ R₂ a) where
  form a := andF (r₁.form a) (r₂.form a)
  ws ha := andF_wellScoped (r₁.ws ha) (r₂.ws ha)
  noTr a := by simp [andF, noTr, r₁.noTr a, r₂.noTr a]
  C := r₁.C + r₂.C + 1000
  K := r₁.K + r₂.K + 100000
  len a := by
    have h1 := r₁.len a; have h2 := r₂.len a
    simp only [andF_len]
    rw [Nat.add_mul, Nat.add_mul]
    omega
  eval M tr {d} a ha x env v hv := by
    rw [andF_eval]
    exact and_congr (r₁.eval_cd M tr a ha x env Fin.elim0 v hv) (r₂.eval_cd M tr a ha x env Fin.elim0 v hv)

def rel1Or {R₁ R₂ : ℕ → Prop} (r₁ : ChoraRel1.{u} R₁) (r₂ : ChoraRel1.{u} R₂) :
    ChoraRel1.{u} (fun a => R₁ a ∨ R₂ a) where
  form a := orF (r₁.form a) (r₂.form a)
  ws ha := orF_wellScoped (r₁.ws ha) (r₂.ws ha)
  noTr a := by simp [orF, noTr, r₁.noTr a, r₂.noTr a]
  C := r₁.C + r₂.C + 1000
  K := r₁.K + r₂.K + 100000
  len a := by
    have h1 := r₁.len a; have h2 := r₂.len a
    simp only [orF_len]
    rw [Nat.add_mul, Nat.add_mul]
    omega
  eval M tr {d} a ha x env v hv := by
    rw [orF_eval]
    exact or_congr (r₁.eval_cd M tr a ha x env Fin.elim0 v hv) (r₂.eval_cd M tr a ha x env Fin.elim0 v hv)

def rel1Not {R : ℕ → Prop} (r : ChoraRel1.{u} R) : ChoraRel1.{u} (fun a => ¬ R a) where
  form a := notF (r.form a)
  ws ha := notF_wellScoped (r.ws ha)
  noTr a := by simp [notF, noTr, r.noTr a]
  C := r.C + 10
  K := r.K + 1000
  len a := by
    have h := r.len a
    simp only [notF_len]
    rw [Nat.add_mul]
    omega
  eval M tr {d} a ha x env v hv := by
    rw [notF_eval]
    exact not_congr (r.eval_cd M tr a ha x env Fin.elim0 v hv)

def rel1Imp {R₁ R₂ : ℕ → Prop} (r₁ : ChoraRel1.{u} R₁) (r₂ : ChoraRel1.{u} R₂) :
    ChoraRel1.{u} (fun a => R₁ a → R₂ a) where
  form a := impF (r₁.form a) (r₂.form a)
  ws ha := impF_wellScoped (r₁.ws ha) (r₂.ws ha)
  noTr a := by simp [impF, noTr, r₁.noTr a, r₂.noTr a]
  C := r₁.C + r₂.C + 1000
  K := r₁.K + r₂.K + 100000
  len a := by
    have h1 := r₁.len a; have h2 := r₂.len a
    simp only [impF_len]
    rw [Nat.add_mul, Nat.add_mul]
    omega
  eval M tr {d} a ha x env v hv := by
    rw [impF_eval]
    constructor
    · intro h h1
      exact (r₂.eval_cd M tr a ha x env Fin.elim0 v hv).1 (h ((r₁.eval_cd M tr a ha x env Fin.elim0 v hv).2 h1))
    · intro h h1
      exact (r₂.eval_cd M tr a ha x env Fin.elim0 v hv).2 (h ((r₁.eval_cd M tr a ha x env Fin.elim0 v hv).1 h1))

def rel1Iff {R₁ R₂ : ℕ → Prop} (r : ChoraRel1.{u} R₁) (hiff : ∀ a, R₁ a ↔ R₂ a) : ChoraRel1.{u} R₂ :=
  { r with eval := fun M tr {_d} a ha x env v hv => (r.eval M tr a ha x env v hv).trans (hiff v) }

def rel2And {R₁ R₂ : ℕ → ℕ → Prop} (r₁ : ChoraRel2.{u} R₁) (r₂ : ChoraRel2.{u} R₂) :
    ChoraRel2.{u} (fun a b => R₁ a b ∧ R₂ a b) where
  form a b := andF (r₁.form a b) (r₂.form a b)
  ws ha hb := andF_wellScoped (r₁.ws ha hb) (r₂.ws ha hb)
  noTr a b := by simp [andF, noTr, r₁.noTr a b, r₂.noTr a b]
  C := r₁.C + r₂.C + 1000
  K := r₁.K + r₂.K + 100000
  len a b := by
    have h1 := r₁.len a b; have h2 := r₂.len a b
    simp only [andF_len]
    rw [Nat.add_mul, Nat.add_mul]
    omega
  eval M tr {d} a b ha hb x env v w hv hw := by
    rw [andF_eval]
    exact and_congr (r₁.eval_cd M tr a b ha hb x env Fin.elim0 v w hv hw)
      (r₂.eval_cd M tr a b ha hb x env Fin.elim0 v w hv hw)

def rel2Or {R₁ R₂ : ℕ → ℕ → Prop} (r₁ : ChoraRel2.{u} R₁) (r₂ : ChoraRel2.{u} R₂) :
    ChoraRel2.{u} (fun a b => R₁ a b ∨ R₂ a b) where
  form a b := orF (r₁.form a b) (r₂.form a b)
  ws ha hb := orF_wellScoped (r₁.ws ha hb) (r₂.ws ha hb)
  noTr a b := by simp [orF, noTr, r₁.noTr a b, r₂.noTr a b]
  C := r₁.C + r₂.C + 1000
  K := r₁.K + r₂.K + 100000
  len a b := by
    have h1 := r₁.len a b; have h2 := r₂.len a b
    simp only [orF_len]
    rw [Nat.add_mul, Nat.add_mul]
    omega
  eval M tr {d} a b ha hb x env v w hv hw := by
    rw [orF_eval]
    exact or_congr (r₁.eval_cd M tr a b ha hb x env Fin.elim0 v w hv hw)
      (r₂.eval_cd M tr a b ha hb x env Fin.elim0 v w hv hw)

def rel2Not {R : ℕ → ℕ → Prop} (r : ChoraRel2.{u} R) : ChoraRel2.{u} (fun a b => ¬ R a b) where
  form a b := notF (r.form a b)
  ws ha hb := notF_wellScoped (r.ws ha hb)
  noTr a b := by simp [notF, noTr, r.noTr a b]
  C := r.C + 10
  K := r.K + 1000
  len a b := by
    have h := r.len a b
    simp only [notF_len]
    rw [Nat.add_mul]
    omega
  eval M tr {d} a b ha hb x env v w hv hw := by
    rw [notF_eval]
    exact not_congr (r.eval_cd M tr a b ha hb x env Fin.elim0 v w hv hw)

def rel2Imp {R₁ R₂ : ℕ → ℕ → Prop} (r₁ : ChoraRel2.{u} R₁) (r₂ : ChoraRel2.{u} R₂) :
    ChoraRel2.{u} (fun a b => R₁ a b → R₂ a b) where
  form a b := impF (r₁.form a b) (r₂.form a b)
  ws ha hb := impF_wellScoped (r₁.ws ha hb) (r₂.ws ha hb)
  noTr a b := by simp [impF, noTr, r₁.noTr a b, r₂.noTr a b]
  C := r₁.C + r₂.C + 1000
  K := r₁.K + r₂.K + 100000
  len a b := by
    have h1 := r₁.len a b; have h2 := r₂.len a b
    simp only [impF_len]
    rw [Nat.add_mul, Nat.add_mul]
    omega
  eval M tr {d} a b ha hb x env v w hv hw := by
    rw [impF_eval]
    constructor
    · intro h h1
      exact (r₂.eval_cd M tr a b ha hb x env Fin.elim0 v w hv hw).1
        (h ((r₁.eval_cd M tr a b ha hb x env Fin.elim0 v w hv hw).2 h1))
    · intro h h1
      exact (r₂.eval_cd M tr a b ha hb x env Fin.elim0 v w hv hw).2
        (h ((r₁.eval_cd M tr a b ha hb x env Fin.elim0 v w hv hw).1 h1))

def rel2Iff {R₁ R₂ : ℕ → ℕ → Prop} (r : ChoraRel2.{u} R₁) (hiff : ∀ a b, R₁ a b ↔ R₂ a b) : ChoraRel2.{u} R₂ :=
  { r with eval := fun M tr {_d} a b ha hb x env v w hv hw =>
      (r.eval M tr a b ha hb x env v w hv hw).trans (hiff v w) }

def rel3And {R₁ R₂ : ℕ → ℕ → ℕ → Prop} (r₁ : ChoraRel3.{u} R₁) (r₂ : ChoraRel3.{u} R₂) :
    ChoraRel3.{u} (fun a b c => R₁ a b c ∧ R₂ a b c) where
  form a b c := andF (r₁.form a b c) (r₂.form a b c)
  ws ha hb hc := andF_wellScoped (r₁.ws ha hb hc) (r₂.ws ha hb hc)
  noTr a b c := by simp [andF, noTr, r₁.noTr a b c, r₂.noTr a b c]
  C := r₁.C + r₂.C + 1000
  K := r₁.K + r₂.K + 100000
  len a b c := by
    have h1 := r₁.len a b c; have h2 := r₂.len a b c
    simp only [andF_len]
    rw [Nat.add_mul, Nat.add_mul]
    omega
  eval M tr {d} a b c ha hb hc x env v w z hv hw hz := by
    rw [andF_eval]
    exact and_congr (r₁.eval_cd M tr a b c ha hb hc x env Fin.elim0 v w z hv hw hz)
      (r₂.eval_cd M tr a b c ha hb hc x env Fin.elim0 v w z hv hw hz)

def rel3Or {R₁ R₂ : ℕ → ℕ → ℕ → Prop} (r₁ : ChoraRel3.{u} R₁) (r₂ : ChoraRel3.{u} R₂) :
    ChoraRel3.{u} (fun a b c => R₁ a b c ∨ R₂ a b c) where
  form a b c := orF (r₁.form a b c) (r₂.form a b c)
  ws ha hb hc := orF_wellScoped (r₁.ws ha hb hc) (r₂.ws ha hb hc)
  noTr a b c := by simp [orF, noTr, r₁.noTr a b c, r₂.noTr a b c]
  C := r₁.C + r₂.C + 1000
  K := r₁.K + r₂.K + 100000
  len a b c := by
    have h1 := r₁.len a b c; have h2 := r₂.len a b c
    simp only [orF_len]
    rw [Nat.add_mul, Nat.add_mul]
    omega
  eval M tr {d} a b c ha hb hc x env v w z hv hw hz := by
    rw [orF_eval]
    exact or_congr (r₁.eval_cd M tr a b c ha hb hc x env Fin.elim0 v w z hv hw hz)
      (r₂.eval_cd M tr a b c ha hb hc x env Fin.elim0 v w z hv hw hz)

def rel3Not {R : ℕ → ℕ → ℕ → Prop} (r : ChoraRel3.{u} R) : ChoraRel3.{u} (fun a b c => ¬ R a b c) where
  form a b c := notF (r.form a b c)
  ws ha hb hc := notF_wellScoped (r.ws ha hb hc)
  noTr a b c := by simp [notF, noTr, r.noTr a b c]
  C := r.C + 10
  K := r.K + 1000
  len a b c := by
    have h := r.len a b c
    simp only [notF_len]
    rw [Nat.add_mul]
    omega
  eval M tr {d} a b c ha hb hc x env v w z hv hw hz := by
    rw [notF_eval]
    exact not_congr (r.eval_cd M tr a b c ha hb hc x env Fin.elim0 v w z hv hw hz)

def rel3Imp {R₁ R₂ : ℕ → ℕ → ℕ → Prop} (r₁ : ChoraRel3.{u} R₁) (r₂ : ChoraRel3.{u} R₂) :
    ChoraRel3.{u} (fun a b c => R₁ a b c → R₂ a b c) where
  form a b c := impF (r₁.form a b c) (r₂.form a b c)
  ws ha hb hc := impF_wellScoped (r₁.ws ha hb hc) (r₂.ws ha hb hc)
  noTr a b c := by simp [impF, noTr, r₁.noTr a b c, r₂.noTr a b c]
  C := r₁.C + r₂.C + 1000
  K := r₁.K + r₂.K + 100000
  len a b c := by
    have h1 := r₁.len a b c; have h2 := r₂.len a b c
    simp only [impF_len]
    rw [Nat.add_mul, Nat.add_mul]
    omega
  eval M tr {d} a b c ha hb hc x env v w z hv hw hz := by
    rw [impF_eval]
    constructor
    · intro h h1
      exact (r₂.eval_cd M tr a b c ha hb hc x env Fin.elim0 v w z hv hw hz).1
        (h ((r₁.eval_cd M tr a b c ha hb hc x env Fin.elim0 v w z hv hw hz).2 h1))
    · intro h h1
      exact (r₂.eval_cd M tr a b c ha hb hc x env Fin.elim0 v w z hv hw hz).2
        (h ((r₁.eval_cd M tr a b c ha hb hc x env Fin.elim0 v w z hv hw hz).1 h1))

def rel3Iff {R₁ R₂ : ℕ → ℕ → ℕ → Prop} (r : ChoraRel3.{u} R₁) (hiff : ∀ a b c, R₁ a b c ↔ R₂ a b c) : ChoraRel3.{u} R₂ :=
  { r with eval := fun M tr {_d} a b c ha hb hc x env v w z hv hw hz =>
      (r.eval M tr a b c ha hb hc x env v w z hv hw hz).trans (hiff v w z) }

theorem eval_lift1 (M : UniverseModel.{u}) {d : ℕ} (t : ChoraTerm)
    (h : WellScopedChoraTerm (d + 1) (liftTerm 1 t) = true) (y a : HigherObj M.Carrier)
    (env : Fin d → HigherObj M.Carrier) (ht : WellScopedChoraTerm d t = true) :
    ChoraEvalTerm M (liftTerm 1 t) h a (choraPushEnv y env) = ChoraEvalTerm M t ht a env := by
  have hz := choraEvalTerm_liftTerm_succ M 0 t y a env h
  have h0 := wellScoped_of_liftTerm_succ (d := d) 0 h
  rw [hz, choraEvalTerm_liftTerm_zero_auto M t h0 a env]

theorem eval_lift2 (M : UniverseModel.{u}) {d : ℕ} (t : ChoraTerm)
    (h : WellScopedChoraTerm (d + 2) (liftTerm 2 t) = true) (y₂ y₁ a : HigherObj M.Carrier)
    (env : Fin d → HigherObj M.Carrier) (ht : WellScopedChoraTerm d t = true) :
    ChoraEvalTerm M (liftTerm 2 t) h a (choraPushEnv y₂ (choraPushEnv y₁ env)) = ChoraEvalTerm M t ht a env := by
  rw [choraEvalTerm_liftTerm_succ M 1 t y₂ a (choraPushEnv y₁ env) h]
  exact eval_lift1 M t (wellScoped_of_liftTerm_succ (d := d + 1) 1 h) y₁ a env ht

theorem lenCombine2 (L₁ L₂ C₁ C₂ K₁ K₂ A B : ℕ)
    (h1 : L₁ ≤ C₁ + K₁) (h2 : L₂ ≤ C₂ + K₂) (hC1 : C₁ ≤ A) (hC2 : C₂ ≤ B) :
    L₁ + L₂ + 1 + 2000 ≤ A + B + (K₁ * 100 + K₂ * 100 + 300000) := by omega

theorem lenCombineForall2 (L₁ L₂ C₁ C₂ K₁ K₂ A B : ℕ)
    (h1 : L₁ ≤ C₁ + K₁) (h2 : L₂ ≤ C₂ + K₂) (hC1 : C₁ ≤ A) (hC2 : C₂ ≤ B) :
    L₁ + L₂ + 3 + 2000 ≤ A + B + (K₁ * 100 + K₂ * 100 + 500000) := by omega

def rel2Swap {R : ℕ → ℕ → Prop} (r : ChoraRel2.{u} R) : ChoraRel2.{u} (fun a b => R b a) where
  form a b := r.form b a
  ws ha hb := r.ws hb ha
  noTr a b := r.noTr b a
  C := r.C
  K := r.K
  len a b := by
    have h := r.len b a
    rw [Nat.add_comm (encodeChoraTerm b).length (encodeChoraTerm a).length] at h
    exact h
  eval M tr {d} a b ha hb x env v w hv hw := by
    exact r.eval_cd M tr b a hb ha x env Fin.elim0 w v hw hv

def rel2Of3ConstLeft {R : ℕ → ℕ → Prop} (r : ChoraRel2.{u} R) :
    ChoraRel3.{u} (fun _ b c => R b c) where
  form _ b c := r.form b c
  ws _ hb hc := r.ws hb hc
  noTr _ b c := r.noTr b c
  C := r.C
  K := r.K
  len a b c := by
    have h := r.len b c
    have hm : (encodeChoraTerm b).length + (encodeChoraTerm c).length ≤
        (encodeChoraTerm a).length + (encodeChoraTerm b).length + (encodeChoraTerm c).length := by omega
    exact le_trans h (Nat.add_le_add_right (Nat.mul_le_mul_left r.C hm) r.K)
  eval M tr {d} _ b c _ hb hc x env _ w z _ hw hz := by
    exact r.eval_cd M tr b c hb hc x env Fin.elim0 w z hw hz

def rel2Of3ConstMid {R : ℕ → ℕ → Prop} (r : ChoraRel2.{u} R) :
    ChoraRel3.{u} (fun a _ c => R a c) where
  form a _ c := r.form a c
  ws ha _ hc := r.ws ha hc
  noTr a _ c := r.noTr a c
  C := r.C
  K := r.K
  len a b c := by
    have h := r.len a c
    have hm : (encodeChoraTerm a).length + (encodeChoraTerm c).length ≤
        (encodeChoraTerm a).length + (encodeChoraTerm b).length + (encodeChoraTerm c).length := by omega
    exact le_trans h (Nat.add_le_add_right (Nat.mul_le_mul_left r.C hm) r.K)
  eval M tr {d} a _ c ha _ hc x env v _ z hv _ hz := by
    exact r.eval_cd M tr a c ha hc x env Fin.elim0 v z hv hz

def rel2Of3ConstRight {R : ℕ → ℕ → Prop} (r : ChoraRel2.{u} R) :
    ChoraRel3.{u} (fun a b _ => R a b) where
  form a b _ := r.form a b
  ws ha hb _ := r.ws ha hb
  noTr a b _ := r.noTr a b
  C := r.C
  K := r.K
  len a b c := by
    have h := r.len a b
    have hm : (encodeChoraTerm a).length + (encodeChoraTerm b).length ≤
        (encodeChoraTerm a).length + (encodeChoraTerm b).length + (encodeChoraTerm c).length := by omega
    exact le_trans h (Nat.add_le_add_right (Nat.mul_le_mul_left r.C hm) r.K)
  eval M tr {d} a b _ ha hb _ x env v w _ hv hw _ := by
    exact r.eval_cd M tr a b ha hb x env Fin.elim0 v w hv hw

def rel1Of2Right {R : ℕ → Prop} (r : ChoraRel1.{u} R) : ChoraRel2.{u} (fun _ b => R b) where
  form _ b := r.form b
  ws _ hb := r.ws hb
  noTr _ b := r.noTr b
  C := r.C
  K := r.K
  len a b := by
    have h := r.len b
    have hm : (encodeChoraTerm b).length ≤ (encodeChoraTerm a).length + (encodeChoraTerm b).length := by omega
    exact le_trans h (Nat.add_le_add_right (Nat.mul_le_mul_left r.C hm) r.K)
  eval M tr {d} _ b _ hb x env _ w _ hw := by
    exact r.eval_cd M tr b hb x env Fin.elim0 w hw

def rel1Of3Right {R : ℕ → Prop} (r : ChoraRel1.{u} R) : ChoraRel3.{u} (fun _ _ c => R c) where
  form _ _ c := r.form c
  ws _ _ hc := r.ws hc
  noTr _ _ c := r.noTr c
  C := r.C
  K := r.K
  len a b c := by
    have h := r.len c
    have hm : (encodeChoraTerm c).length ≤
        (encodeChoraTerm a).length + (encodeChoraTerm b).length + (encodeChoraTerm c).length := by omega
    exact le_trans h (Nat.add_le_add_right (Nat.mul_le_mul_left r.C hm) r.K)
  eval M tr {d} _ _ c _ _ hc x env _ _ z _ _ hz := by
    exact r.eval_cd M tr c hc x env Fin.elim0 z hz

def relExists2to1 {R : ℕ → ℕ → Prop} (r : ChoraRel2.{u} R) :
    ChoraRel1.{u} (fun a => ∃ b, R a b) where
  form a := relExNatF (r.form (liftTerm 1 a) (var 0))
  ws {d} {a} ha := relExNatF_wellScoped
    (r.ws (wellScoped_liftTerm 1 ha) (wellScoped_var (d := d + 1) (by omega)))
  noTr a := relExNatF_noTr _ (r.noTr (liftTerm 1 a) (var 0))
  C := r.C * 100
  K := r.K * 100 + 100000
  len a := by
    have hl := relExNatF_len_le (r.form (liftTerm 1 a) (var 0))
    have h := r.len (liftTerm 1 a) (var 0)
    have hC : r.C * ((encodeChoraTerm (liftTerm 1 a)).length + (encodeChoraTerm (var 0)).length) ≤
        (r.C * 100) * (encodeChoraTerm a).length := by
      rw [Nat.mul_assoc]
      apply Nat.mul_le_mul_left
      have h1 := liftTerm_len_le 1 a
      have h2 := var_len 0
      have h3 := one_le_encodeChoraTerm_len a
      omega
    have hle : r.C * ((encodeChoraTerm (liftTerm 1 a)).length + (encodeChoraTerm (var 0)).length) +
        (r.K + 2000) ≤ (r.C * 100) * (encodeChoraTerm a).length + (r.K * 100 + 100000) := by
      have hK : r.K + 2000 ≤ r.K * 100 + 100000 := by omega
      exact Nat.add_le_add hC hK
    have hstep := Nat.add_le_add_right h 2000
    rw [Nat.add_assoc] at hstep
    exact Nat.le_trans hl (Nat.le_trans hstep hle)
  eval M tr {d} a ha x env v hv := by
    have hla : WellScopedChoraTerm (d + 1) (liftTerm 1 a) = true := wellScoped_liftTerm 1 ha
    have hv0 : WellScopedChoraTerm (d + 1) (var 0) = true := wellScoped_var (d := d + 1) (by omega)
    have hφ : WellScopedChora (d + 1) 0 (r.form (liftTerm 1 a) (var 0)) = true := r.ws hla hv0
    have hform : WellScopedChora d 0 (relExNatF (r.form (liftTerm 1 a) (var 0))) = true :=
      relExNatF_wellScoped hφ
    dsimp only [relExNatF] at hform ⊢
    rw [relExNatF_eval M tr _ hφ hform x env Fin.elim0]
    constructor
    · rintro ⟨n, hn⟩
      have hv1 : ChoraEvalTerm M (liftTerm 1 a) hla x (choraPushEnv (baseObj M (M.natEmbed n)) env) =
          baseObj M (M.natEmbed v) := by rw [eval_lift1 M a hla (baseObj M (M.natEmbed n)) x env ha, hv]
      have hn0 : ChoraEvalTerm M (var 0) hv0 x (choraPushEnv (baseObj M (M.natEmbed n)) env) =
          baseObj M (M.natEmbed n) := choraEvalTerm_var_zero M (baseObj M (M.natEmbed n)) x env hv0
      exact ⟨n, (r.eval_cd M tr (liftTerm 1 a) (var 0) hla hv0 x (choraPushEnv (baseObj M (M.natEmbed n)) env)
        Fin.elim0 v n hv1 hn0).1 hn⟩
    · rintro ⟨n, hR⟩
      refine ⟨n, ?_⟩
      have hv1 : ChoraEvalTerm M (liftTerm 1 a) hla x (choraPushEnv (baseObj M (M.natEmbed n)) env) =
          baseObj M (M.natEmbed v) := by rw [eval_lift1 M a hla (baseObj M (M.natEmbed n)) x env ha, hv]
      have hn0 : ChoraEvalTerm M (var 0) hv0 x (choraPushEnv (baseObj M (M.natEmbed n)) env) =
          baseObj M (M.natEmbed n) := choraEvalTerm_var_zero M (baseObj M (M.natEmbed n)) x env hv0
      exact (r.eval_cd M tr (liftTerm 1 a) (var 0) hla hv0 x (choraPushEnv (baseObj M (M.natEmbed n)) env)
        Fin.elim0 v n hv1 hn0).2 hR

def relExists3to2 {R : ℕ → ℕ → ℕ → Prop} (r : ChoraRel3.{u} R) :
    ChoraRel2.{u} (fun a b => ∃ c, R a b c) where
  form a b := relExNatF (r.form (liftTerm 1 a) (liftTerm 1 b) (var 0))
  ws {d} {a} {b} ha hb := relExNatF_wellScoped
    (r.ws (wellScoped_liftTerm 1 ha) (wellScoped_liftTerm 1 hb) (wellScoped_var (d := d + 1) (by omega)))
  noTr a b := relExNatF_noTr _ (r.noTr (liftTerm 1 a) (liftTerm 1 b) (var 0))
  C := r.C * 100
  K := r.K * 100 + 200000
  len a b := by
    have hl := relExNatF_len_le (r.form (liftTerm 1 a) (liftTerm 1 b) (var 0))
    have h := r.len (liftTerm 1 a) (liftTerm 1 b) (var 0)
    have hC : r.C * ((encodeChoraTerm (liftTerm 1 a)).length + (encodeChoraTerm (liftTerm 1 b)).length +
        (encodeChoraTerm (var 0)).length) ≤ (r.C * 100) *
        ((encodeChoraTerm a).length + (encodeChoraTerm b).length) := by
      rw [Nat.mul_assoc]
      apply Nat.mul_le_mul_left
      have h1 := liftTerm_len_le 1 a
      have h2 := liftTerm_len_le 1 b
      have h3 := var_len 0
      have h4 := one_le_encodeChoraTerm_len a
      have h5 := one_le_encodeChoraTerm_len b
      omega
    have hK : r.K + 2000 ≤ r.K * 100 + 200000 := by omega
    have hle : r.C * ((encodeChoraTerm (liftTerm 1 a)).length + (encodeChoraTerm (liftTerm 1 b)).length +
        (encodeChoraTerm (var 0)).length) + (r.K + 2000) ≤ (r.C * 100) *
        ((encodeChoraTerm a).length + (encodeChoraTerm b).length) + (r.K * 100 + 200000) :=
      Nat.add_le_add hC hK
    have hstep := Nat.add_le_add_right h 2000
    rw [Nat.add_assoc] at hstep
    exact Nat.le_trans hl (Nat.le_trans hstep hle)
  eval M tr {d} a b ha hb x env v w hv hw := by
    have hla : WellScopedChoraTerm (d + 1) (liftTerm 1 a) = true := wellScoped_liftTerm 1 ha
    have hlb : WellScopedChoraTerm (d + 1) (liftTerm 1 b) = true := wellScoped_liftTerm 1 hb
    have hv0 : WellScopedChoraTerm (d + 1) (var 0) = true := wellScoped_var (d := d + 1) (by omega)
    have hφ : WellScopedChora (d + 1) 0 (r.form (liftTerm 1 a) (liftTerm 1 b) (var 0)) = true := r.ws hla hlb hv0
    have hform : WellScopedChora d 0 (relExNatF (r.form (liftTerm 1 a) (liftTerm 1 b) (var 0))) = true :=
      relExNatF_wellScoped hφ
    dsimp only [relExNatF] at hform ⊢
    rw [relExNatF_eval M tr _ hφ hform x env Fin.elim0]
    constructor
    · rintro ⟨n, hn⟩
      have hva : ChoraEvalTerm M (liftTerm 1 a) hla x (choraPushEnv (baseObj M (M.natEmbed n)) env) =
          baseObj M (M.natEmbed v) := by rw [eval_lift1 M a hla (baseObj M (M.natEmbed n)) x env ha, hv]
      have hvb : ChoraEvalTerm M (liftTerm 1 b) hlb x (choraPushEnv (baseObj M (M.natEmbed n)) env) =
          baseObj M (M.natEmbed w) := by rw [eval_lift1 M b hlb (baseObj M (M.natEmbed n)) x env hb, hw]
      have hn0 : ChoraEvalTerm M (var 0) hv0 x (choraPushEnv (baseObj M (M.natEmbed n)) env) =
          baseObj M (M.natEmbed n) := choraEvalTerm_var_zero M (baseObj M (M.natEmbed n)) x env hv0
      exact ⟨n, (r.eval_cd M tr (liftTerm 1 a) (liftTerm 1 b) (var 0) hla hlb hv0 x
        (choraPushEnv (baseObj M (M.natEmbed n)) env) Fin.elim0 v w n hva hvb hn0).1 hn⟩
    · rintro ⟨n, hR⟩
      refine ⟨n, ?_⟩
      have hva : ChoraEvalTerm M (liftTerm 1 a) hla x (choraPushEnv (baseObj M (M.natEmbed n)) env) =
          baseObj M (M.natEmbed v) := by rw [eval_lift1 M a hla (baseObj M (M.natEmbed n)) x env ha, hv]
      have hvb : ChoraEvalTerm M (liftTerm 1 b) hlb x (choraPushEnv (baseObj M (M.natEmbed n)) env) =
          baseObj M (M.natEmbed w) := by rw [eval_lift1 M b hlb (baseObj M (M.natEmbed n)) x env hb, hw]
      have hn0 : ChoraEvalTerm M (var 0) hv0 x (choraPushEnv (baseObj M (M.natEmbed n)) env) =
          baseObj M (M.natEmbed n) := choraEvalTerm_var_zero M (baseObj M (M.natEmbed n)) x env hv0
      exact (r.eval_cd M tr (liftTerm 1 a) (liftTerm 1 b) (var 0) hla hlb hv0 x
        (choraPushEnv (baseObj M (M.natEmbed n)) env) Fin.elim0 v w n hva hvb hn0).2 hR

def relExists4to3 {R : ℕ → ℕ → ℕ → ℕ → Prop} (r : ChoraRel4.{u} R) :
    ChoraRel3.{u} (fun a b c => ∃ e, R a b c e) where
  form a b c := relExNatF (r.form (liftTerm 1 a) (liftTerm 1 b) (liftTerm 1 c) (var 0))
  ws {d} {a} {b} {c} ha hb hc := relExNatF_wellScoped
    (r.ws (wellScoped_liftTerm 1 ha) (wellScoped_liftTerm 1 hb) (wellScoped_liftTerm 1 hc)
      (wellScoped_var (d := d + 1) (by omega)))
  noTr a b c := relExNatF_noTr _ (r.noTr (liftTerm 1 a) (liftTerm 1 b) (liftTerm 1 c) (var 0))
  C := r.C * 100
  K := r.K * 100 + 300000
  len a b c := by
    have hl := relExNatF_len_le (r.form (liftTerm 1 a) (liftTerm 1 b) (liftTerm 1 c) (var 0))
    have h := r.len (liftTerm 1 a) (liftTerm 1 b) (liftTerm 1 c) (var 0)
    have hC : r.C * ((encodeChoraTerm (liftTerm 1 a)).length + (encodeChoraTerm (liftTerm 1 b)).length +
        (encodeChoraTerm (liftTerm 1 c)).length + (encodeChoraTerm (var 0)).length) ≤ (r.C * 100) *
        ((encodeChoraTerm a).length + (encodeChoraTerm b).length + (encodeChoraTerm c).length) := by
      rw [Nat.mul_assoc]
      apply Nat.mul_le_mul_left
      have h1 := liftTerm_len_le 1 a
      have h2 := liftTerm_len_le 1 b
      have h3 := liftTerm_len_le 1 c
      have h4 := var_len 0
      have h5 := one_le_encodeChoraTerm_len a
      have h6 := one_le_encodeChoraTerm_len b
      have h7 := one_le_encodeChoraTerm_len c
      omega
    have hK : r.K + 2000 ≤ r.K * 100 + 300000 := by omega
    have hle : r.C * ((encodeChoraTerm (liftTerm 1 a)).length + (encodeChoraTerm (liftTerm 1 b)).length +
        (encodeChoraTerm (liftTerm 1 c)).length + (encodeChoraTerm (var 0)).length) + (r.K + 2000) ≤
        (r.C * 100) * ((encodeChoraTerm a).length + (encodeChoraTerm b).length +
        (encodeChoraTerm c).length) + (r.K * 100 + 300000) := Nat.add_le_add hC hK
    have hstep := Nat.add_le_add_right h 2000
    rw [Nat.add_assoc] at hstep
    exact Nat.le_trans hl (Nat.le_trans hstep hle)
  eval M tr {d} a b c ha hb hc x env v w z hv hw hz := by
    have hla : WellScopedChoraTerm (d + 1) (liftTerm 1 a) = true := wellScoped_liftTerm 1 ha
    have hlb : WellScopedChoraTerm (d + 1) (liftTerm 1 b) = true := wellScoped_liftTerm 1 hb
    have hlc : WellScopedChoraTerm (d + 1) (liftTerm 1 c) = true := wellScoped_liftTerm 1 hc
    have hv0 : WellScopedChoraTerm (d + 1) (var 0) = true := wellScoped_var (d := d + 1) (by omega)
    have hφ : WellScopedChora (d + 1) 0 (r.form (liftTerm 1 a) (liftTerm 1 b) (liftTerm 1 c) (var 0)) = true :=
      r.ws hla hlb hlc hv0
    have hform : WellScopedChora d 0 (relExNatF (r.form (liftTerm 1 a) (liftTerm 1 b) (liftTerm 1 c) (var 0))) = true :=
      relExNatF_wellScoped hφ
    dsimp only [relExNatF] at hform ⊢
    rw [relExNatF_eval M tr _ hφ hform x env Fin.elim0]
    constructor
    · rintro ⟨n, hn⟩
      have hva : ChoraEvalTerm M (liftTerm 1 a) hla x (choraPushEnv (baseObj M (M.natEmbed n)) env) =
          baseObj M (M.natEmbed v) := by rw [eval_lift1 M a hla (baseObj M (M.natEmbed n)) x env ha, hv]
      have hvb : ChoraEvalTerm M (liftTerm 1 b) hlb x (choraPushEnv (baseObj M (M.natEmbed n)) env) =
          baseObj M (M.natEmbed w) := by rw [eval_lift1 M b hlb (baseObj M (M.natEmbed n)) x env hb, hw]
      have hvc : ChoraEvalTerm M (liftTerm 1 c) hlc x (choraPushEnv (baseObj M (M.natEmbed n)) env) =
          baseObj M (M.natEmbed z) := by rw [eval_lift1 M c hlc (baseObj M (M.natEmbed n)) x env hc, hz]
      have hn0 : ChoraEvalTerm M (var 0) hv0 x (choraPushEnv (baseObj M (M.natEmbed n)) env) =
          baseObj M (M.natEmbed n) := choraEvalTerm_var_zero M (baseObj M (M.natEmbed n)) x env hv0
      exact ⟨n, (r.eval_cd M tr (liftTerm 1 a) (liftTerm 1 b) (liftTerm 1 c) (var 0) hla hlb hlc hv0 x
        (choraPushEnv (baseObj M (M.natEmbed n)) env) Fin.elim0 v w z n hva hvb hvc hn0).1 hn⟩
    · rintro ⟨n, hR⟩
      refine ⟨n, ?_⟩
      have hva : ChoraEvalTerm M (liftTerm 1 a) hla x (choraPushEnv (baseObj M (M.natEmbed n)) env) =
          baseObj M (M.natEmbed v) := by rw [eval_lift1 M a hla (baseObj M (M.natEmbed n)) x env ha, hv]
      have hvb : ChoraEvalTerm M (liftTerm 1 b) hlb x (choraPushEnv (baseObj M (M.natEmbed n)) env) =
          baseObj M (M.natEmbed w) := by rw [eval_lift1 M b hlb (baseObj M (M.natEmbed n)) x env hb, hw]
      have hvc : ChoraEvalTerm M (liftTerm 1 c) hlc x (choraPushEnv (baseObj M (M.natEmbed n)) env) =
          baseObj M (M.natEmbed z) := by rw [eval_lift1 M c hlc (baseObj M (M.natEmbed n)) x env hc, hz]
      have hn0 : ChoraEvalTerm M (var 0) hv0 x (choraPushEnv (baseObj M (M.natEmbed n)) env) =
          baseObj M (M.natEmbed n) := choraEvalTerm_var_zero M (baseObj M (M.natEmbed n)) x env hv0
      exact (r.eval_cd M tr (liftTerm 1 a) (liftTerm 1 b) (liftTerm 1 c) (var 0) hla hlb hlc hv0 x
        (choraPushEnv (baseObj M (M.natEmbed n)) env) Fin.elim0 v w z n hva hvb hvc hn0).2 hR

def relComp2 {R₁ R₂ : ℕ → ℕ → Prop} (r₁ : ChoraRel2.{u} R₁) (r₂ : ChoraRel2.{u} R₂) :
    ChoraRel2.{u} (fun a c => ∃ b, R₁ a b ∧ R₂ b c) where
  form a c := relExNatF (andF (r₁.form (liftTerm 1 a) (var 0)) (r₂.form (var 0) (liftTerm 1 c)))
  ws {d} {a} {c} ha hc := relExNatF_wellScoped
    (andF_wellScoped
      (r₁.ws (wellScoped_liftTerm 1 ha) (wellScoped_var (d := d + 1) (by omega)))
      (r₂.ws (wellScoped_var (d := d + 1) (by omega)) (wellScoped_liftTerm 1 hc)))
  noTr a c := relExNatF_noTr _
    (andF_noTr (r₁.noTr (liftTerm 1 a) (var 0)) (r₂.noTr (var 0) (liftTerm 1 c)))
  C := r₁.C * 100 + r₂.C * 100
  K := r₁.K * 100 + r₂.K * 100 + 300000
  len a c := by
    have hl := relExNatF_len_le (andF (r₁.form (liftTerm 1 a) (var 0)) (r₂.form (var 0) (liftTerm 1 c)))
    have h1 := r₁.len (liftTerm 1 a) (var 0)
    have h2 := r₂.len (var 0) (liftTerm 1 c)
    have hla := liftTerm_len_le 1 a
    have hlc := liftTerm_len_le 1 c
    have hv := var_len 0
    have ha1 := one_le_encodeChoraTerm_len a
    have hc1 := one_le_encodeChoraTerm_len c
    have hC1 : r₁.C * ((encodeChoraTerm (liftTerm 1 a)).length + (encodeChoraTerm (var 0)).length) ≤
        (r₁.C * 100) * ((encodeChoraTerm a).length + (encodeChoraTerm c).length) := by
      rw [Nat.mul_assoc]
      apply Nat.mul_le_mul_left
      omega
    have hC2 : r₂.C * ((encodeChoraTerm (var 0)).length + (encodeChoraTerm (liftTerm 1 c)).length) ≤
        (r₂.C * 100) * ((encodeChoraTerm a).length + (encodeChoraTerm c).length) := by
      rw [Nat.mul_assoc]
      apply Nat.mul_le_mul_left
      omega
    have hbl := andF_len (r₁.form (liftTerm 1 a) (var 0)) (r₂.form (var 0) (liftTerm 1 c))
    rw [hbl] at hl
    rw [Nat.add_mul]
    have hcomb := lenCombine2 (r₁.form (liftTerm 1 a) (var 0)).len
      (r₂.form (var 0) (liftTerm 1 c)).len
      (r₁.C * ((encodeChoraTerm (liftTerm 1 a)).length + (encodeChoraTerm (var 0)).length))
      (r₂.C * ((encodeChoraTerm (var 0)).length + (encodeChoraTerm (liftTerm 1 c)).length))
      r₁.K r₂.K ((r₁.C * 100) * ((encodeChoraTerm a).length + (encodeChoraTerm c).length))
      ((r₂.C * 100) * ((encodeChoraTerm a).length + (encodeChoraTerm c).length)) h1 h2 hC1 hC2
    exact Nat.le_trans hl hcomb
  eval M tr {d} a c ha hc x env v z hv hz := by
    have hla : WellScopedChoraTerm (d + 1) (liftTerm 1 a) = true := wellScoped_liftTerm 1 ha
    have hlc : WellScopedChoraTerm (d + 1) (liftTerm 1 c) = true := wellScoped_liftTerm 1 hc
    have hv0 : WellScopedChoraTerm (d + 1) (var 0) = true := wellScoped_var (d := d + 1) (by omega)
    have h1ws : WellScopedChora (d + 1) 0 (r₁.form (liftTerm 1 a) (var 0)) = true := r₁.ws hla hv0
    have h2ws : WellScopedChora (d + 1) 0 (r₂.form (var 0) (liftTerm 1 c)) = true := r₂.ws hv0 hlc
    have hφ : WellScopedChora (d + 1) 0 (andF (r₁.form (liftTerm 1 a) (var 0)) (r₂.form (var 0) (liftTerm 1 c))) = true :=
      andF_wellScoped h1ws h2ws
    have hform : WellScopedChora d 0 (relExNatF (andF (r₁.form (liftTerm 1 a) (var 0)) (r₂.form (var 0) (liftTerm 1 c)))) = true :=
      relExNatF_wellScoped hφ
    dsimp only [relExNatF] at hform ⊢
    rw [relExNatF_eval M tr _ hφ hform x env Fin.elim0]
    constructor
    · rintro ⟨b, hb⟩
      rw [andF_eval] at hb
      have hva : ChoraEvalTerm M (liftTerm 1 a) hla x (choraPushEnv (baseObj M (M.natEmbed b)) env) =
          baseObj M (M.natEmbed v) := by rw [eval_lift1 M a hla (baseObj M (M.natEmbed b)) x env ha, hv]
      have hb0 : ChoraEvalTerm M (var 0) hv0 x (choraPushEnv (baseObj M (M.natEmbed b)) env) =
          baseObj M (M.natEmbed b) := choraEvalTerm_var_zero M (baseObj M (M.natEmbed b)) x env hv0
      have hvc : ChoraEvalTerm M (liftTerm 1 c) hlc x (choraPushEnv (baseObj M (M.natEmbed b)) env) =
          baseObj M (M.natEmbed z) := by rw [eval_lift1 M c hlc (baseObj M (M.natEmbed b)) x env hc, hz]
      exact ⟨b, (r₁.eval_cd M tr (liftTerm 1 a) (var 0) hla hv0 x
          (choraPushEnv (baseObj M (M.natEmbed b)) env) Fin.elim0 v b hva hb0).1 hb.1,
        (r₂.eval_cd M tr (var 0) (liftTerm 1 c) hv0 hlc x
          (choraPushEnv (baseObj M (M.natEmbed b)) env) Fin.elim0 b z hb0 hvc).1 hb.2⟩
    · rintro ⟨b, h1R, h2R⟩
      refine ⟨b, ?_⟩
      rw [andF_eval]
      have hva : ChoraEvalTerm M (liftTerm 1 a) hla x (choraPushEnv (baseObj M (M.natEmbed b)) env) =
          baseObj M (M.natEmbed v) := by rw [eval_lift1 M a hla (baseObj M (M.natEmbed b)) x env ha, hv]
      have hb0 : ChoraEvalTerm M (var 0) hv0 x (choraPushEnv (baseObj M (M.natEmbed b)) env) =
          baseObj M (M.natEmbed b) := choraEvalTerm_var_zero M (baseObj M (M.natEmbed b)) x env hv0
      have hvc : ChoraEvalTerm M (liftTerm 1 c) hlc x (choraPushEnv (baseObj M (M.natEmbed b)) env) =
          baseObj M (M.natEmbed z) := by rw [eval_lift1 M c hlc (baseObj M (M.natEmbed b)) x env hc, hz]
      exact ⟨(r₁.eval_cd M tr (liftTerm 1 a) (var 0) hla hv0 x
          (choraPushEnv (baseObj M (M.natEmbed b)) env) Fin.elim0 v b hva hb0).2 h1R,
        (r₂.eval_cd M tr (var 0) (liftTerm 1 c) hv0 hlc x
          (choraPushEnv (baseObj M (M.natEmbed b)) env) Fin.elim0 b z hb0 hvc).2 h2R⟩

def relForall3to2 {P Q : ℕ → ℕ → ℕ → Prop} (p : ChoraRel3.{u} P) (q : ChoraRel3.{u} Q) :
    ChoraRel2.{u} (fun a b => ∀ c : ℕ, P a b c → Q a b c) where
  form a b := relAllNatF (impF (p.form (liftTerm 1 a) (liftTerm 1 b) (var 0))
    (q.form (liftTerm 1 a) (liftTerm 1 b) (var 0)))
  ws {d} {a} {b} ha hb := relAllNatF_wellScoped
    (impF_wellScoped
      (p.ws (wellScoped_liftTerm 1 ha) (wellScoped_liftTerm 1 hb) (wellScoped_var (d := d + 1) (by omega)))
      (q.ws (wellScoped_liftTerm 1 ha) (wellScoped_liftTerm 1 hb) (wellScoped_var (d := d + 1) (by omega))))
  noTr a b := relAllNatF_noTr _
    (impF_noTr (p.noTr (liftTerm 1 a) (liftTerm 1 b) (var 0))
      (q.noTr (liftTerm 1 a) (liftTerm 1 b) (var 0)))
  C := p.C * 100 + q.C * 100
  K := p.K * 100 + q.K * 100 + 500000
  len a b := by
    let S : ℕ := (encodeChoraTerm a).length + (encodeChoraTerm b).length
    have hla := liftTerm_len_le 1 a
    have hlb := liftTerm_len_le 1 b
    have hv := var_len 0
    have ha1 := one_le_encodeChoraTerm_len a
    have hb1 := one_le_encodeChoraTerm_len b
    have hp := p.len (liftTerm 1 a) (liftTerm 1 b) (var 0)
    have hq := q.len (liftTerm 1 a) (liftTerm 1 b) (var 0)
    have hCp : p.C * ((encodeChoraTerm (liftTerm 1 a)).length + (encodeChoraTerm (liftTerm 1 b)).length +
        (encodeChoraTerm (var 0)).length) ≤ (p.C * 100) * S := by
      rw [Nat.mul_assoc]
      apply Nat.mul_le_mul_left
      dsimp only [S]
      omega
    have hCq : q.C * ((encodeChoraTerm (liftTerm 1 a)).length + (encodeChoraTerm (liftTerm 1 b)).length +
        (encodeChoraTerm (var 0)).length) ≤ (q.C * 100) * S := by
      rw [Nat.mul_assoc]
      apply Nat.mul_le_mul_left
      dsimp only [S]
      omega
    have hbody := impF_len (p.form (liftTerm 1 a) (liftTerm 1 b) (var 0))
      (q.form (liftTerm 1 a) (liftTerm 1 b) (var 0))
    have hl := relAllNatF_len_le (impF (p.form (liftTerm 1 a) (liftTerm 1 b) (var 0))
      (q.form (liftTerm 1 a) (liftTerm 1 b) (var 0)))
    rw [hbody] at hl
    rw [Nat.add_mul]
    have hcomb := lenCombineForall2 (p.form (liftTerm 1 a) (liftTerm 1 b) (var 0)).len
      (q.form (liftTerm 1 a) (liftTerm 1 b) (var 0)).len
      (p.C * ((encodeChoraTerm (liftTerm 1 a)).length + (encodeChoraTerm (liftTerm 1 b)).length +
        (encodeChoraTerm (var 0)).length))
      (q.C * ((encodeChoraTerm (liftTerm 1 a)).length + (encodeChoraTerm (liftTerm 1 b)).length +
        (encodeChoraTerm (var 0)).length))
      p.K q.K ((p.C * 100) * S) ((q.C * 100) * S) hp hq hCp hCq
    exact Nat.le_trans hl hcomb
  eval M tr {d} a b ha hb x env v w hv hw := by
    have hla : WellScopedChoraTerm (d + 1) (liftTerm 1 a) = true := wellScoped_liftTerm 1 ha
    have hlb : WellScopedChoraTerm (d + 1) (liftTerm 1 b) = true := wellScoped_liftTerm 1 hb
    have hv0 : WellScopedChoraTerm (d + 1) (var 0) = true := wellScoped_var (d := d + 1) (by omega)
    have hpws : WellScopedChora (d + 1) 0 (p.form (liftTerm 1 a) (liftTerm 1 b) (var 0)) = true := p.ws hla hlb hv0
    have hqws : WellScopedChora (d + 1) 0 (q.form (liftTerm 1 a) (liftTerm 1 b) (var 0)) = true := q.ws hla hlb hv0
    have hφws : WellScopedChora (d + 1) 0 (impF (p.form (liftTerm 1 a) (liftTerm 1 b) (var 0))
      (q.form (liftTerm 1 a) (liftTerm 1 b) (var 0))) = true := impF_wellScoped hpws hqws
    have hform : WellScopedChora d 0 (relAllNatF (impF (p.form (liftTerm 1 a) (liftTerm 1 b) (var 0))
      (q.form (liftTerm 1 a) (liftTerm 1 b) (var 0)))) = true := relAllNatF_wellScoped hφws
    dsimp only [relAllNatF] at hform ⊢
    rw [relAllNatF_eval M tr _ hφws hform x env Fin.elim0]
    constructor
    · intro h n hP
      have hn0 : ChoraEvalTerm M (var 0) hv0 x (choraPushEnv (baseObj M (M.natEmbed n)) env) =
          baseObj M (M.natEmbed n) := choraEvalTerm_var_zero M (baseObj M (M.natEmbed n)) x env hv0
      have hva : ChoraEvalTerm M (liftTerm 1 a) hla x (choraPushEnv (baseObj M (M.natEmbed n)) env) =
          baseObj M (M.natEmbed v) := by rw [eval_lift1 M a hla (baseObj M (M.natEmbed n)) x env ha, hv]
      have hvb : ChoraEvalTerm M (liftTerm 1 b) hlb x (choraPushEnv (baseObj M (M.natEmbed n)) env) =
          baseObj M (M.natEmbed w) := by rw [eval_lift1 M b hlb (baseObj M (M.natEmbed n)) x env hb, hw]
      have hP' : ChoraEvalWith M tr (p.form (liftTerm 1 a) (liftTerm 1 b) (var 0)) hpws x
          (choraPushEnv (baseObj M (M.natEmbed n)) env) Fin.elim0 :=
        (p.eval_cd M tr (liftTerm 1 a) (liftTerm 1 b) (var 0) hla hlb hv0 x
          (choraPushEnv (baseObj M (M.natEmbed n)) env) Fin.elim0 v w n hva hvb hn0).2 hP
      have hi := (impF_eval M tr (p.form (liftTerm 1 a) (liftTerm 1 b) (var 0))
        (q.form (liftTerm 1 a) (liftTerm 1 b) (var 0)) hφws x
        (choraPushEnv (baseObj M (M.natEmbed n)) env) Fin.elim0).1 (h n)
      exact (q.eval_cd M tr (liftTerm 1 a) (liftTerm 1 b) (var 0) hla hlb hv0 x
        (choraPushEnv (baseObj M (M.natEmbed n)) env) Fin.elim0 v w n hva hvb hn0).1 (hi hP')
    · intro h n
      have hn0 : ChoraEvalTerm M (var 0) hv0 x (choraPushEnv (baseObj M (M.natEmbed n)) env) =
          baseObj M (M.natEmbed n) := choraEvalTerm_var_zero M (baseObj M (M.natEmbed n)) x env hv0
      have hva : ChoraEvalTerm M (liftTerm 1 a) hla x (choraPushEnv (baseObj M (M.natEmbed n)) env) =
          baseObj M (M.natEmbed v) := by rw [eval_lift1 M a hla (baseObj M (M.natEmbed n)) x env ha, hv]
      have hvb : ChoraEvalTerm M (liftTerm 1 b) hlb x (choraPushEnv (baseObj M (M.natEmbed n)) env) =
          baseObj M (M.natEmbed w) := by rw [eval_lift1 M b hlb (baseObj M (M.natEmbed n)) x env hb, hw]
      rw [impF_eval M tr (p.form (liftTerm 1 a) (liftTerm 1 b) (var 0))
        (q.form (liftTerm 1 a) (liftTerm 1 b) (var 0)) hφws]
      intro hP'
      exact (q.eval_cd M tr (liftTerm 1 a) (liftTerm 1 b) (var 0) hla hlb hv0 x
        (choraPushEnv (baseObj M (M.natEmbed n)) env) Fin.elim0 v w n hva hvb hn0).2
        (h n ((p.eval_cd M tr (liftTerm 1 a) (liftTerm 1 b) (var 0) hla hlb hv0 x
          (choraPushEnv (baseObj M (M.natEmbed n)) env) Fin.elim0 v w n hva hvb hn0).1 hP'))

def relForallLt2 {R : ℕ → ℕ → ℕ → Prop} (p : ChoraRel3.{u} R) :
    ChoraRel2.{u} (fun a b => ∀ c : ℕ, c < b → R a b c) where
  form a b := relAllNatF (impF (relLt.{u}.form (var 0) (liftTerm 1 b))
    (p.form (liftTerm 1 a) (liftTerm 1 b) (var 0)))
  ws {d} {a} {b} ha hb := relAllNatF_wellScoped
    (impF_wellScoped
      (relLt.{u}.ws (wellScoped_var (d := d + 1) (by omega)) (wellScoped_liftTerm 1 hb))
      (p.ws (wellScoped_liftTerm 1 ha) (wellScoped_liftTerm 1 hb) (wellScoped_var (d := d + 1) (by omega))))
  noTr a b := relAllNatF_noTr _ (impF_noTr (relLt.{u}.noTr _ _) (p.noTr _ _ _))
  C := 100000 + p.C * 100
  K := relLt.{u}.K * 100 + p.K * 100 + 500000
  len a b := by
    let S : ℕ := (encodeChoraTerm a).length + (encodeChoraTerm b).length
    have hla := liftTerm_len_le 1 a
    have hlb := liftTerm_len_le 1 b
    have hv := var_len 0
    have ha1 := one_le_encodeChoraTerm_len a
    have hb1 := one_le_encodeChoraTerm_len b
    have hp := p.len (liftTerm 1 a) (liftTerm 1 b) (var 0)
    have hlt := relLt.{u}.len (var 0) (liftTerm 1 b)
    have hCp : p.C * ((encodeChoraTerm (liftTerm 1 a)).length + (encodeChoraTerm (liftTerm 1 b)).length +
        (encodeChoraTerm (var 0)).length) ≤ (p.C * 100) * S := by
      rw [Nat.mul_assoc]
      apply Nat.mul_le_mul_left
      dsimp only [S]
      omega
    have hClt : relLt.{u}.C * ((encodeChoraTerm (var 0)).length + (encodeChoraTerm (liftTerm 1 b)).length) ≤
        100000 * S := by
      have hc : relLt.{u}.C = 100 := rfl
      rw [hc]
      dsimp only [S]
      omega
    have hbody := impF_len (relLt.{u}.form (var 0) (liftTerm 1 b))
      (p.form (liftTerm 1 a) (liftTerm 1 b) (var 0))
    have hl := relAllNatF_len_le (impF (relLt.{u}.form (var 0) (liftTerm 1 b))
      (p.form (liftTerm 1 a) (liftTerm 1 b) (var 0)))
    rw [hbody] at hl
    rw [Nat.add_mul]
    have hcomb := lenCombineForall2 (relLt.{u}.form (var 0) (liftTerm 1 b)).len
      (p.form (liftTerm 1 a) (liftTerm 1 b) (var 0)).len
      (relLt.{u}.C * ((encodeChoraTerm (var 0)).length + (encodeChoraTerm (liftTerm 1 b)).length))
      (p.C * ((encodeChoraTerm (liftTerm 1 a)).length + (encodeChoraTerm (liftTerm 1 b)).length +
        (encodeChoraTerm (var 0)).length))
      relLt.{u}.K p.K (100000 * S) ((p.C * 100) * S) hlt hp hClt hCp
    exact Nat.le_trans hl hcomb
  eval M tr {d} a b ha hb x env v w hv hw := by
    have hla : WellScopedChoraTerm (d + 1) (liftTerm 1 a) = true := wellScoped_liftTerm 1 ha
    have hlb : WellScopedChoraTerm (d + 1) (liftTerm 1 b) = true := wellScoped_liftTerm 1 hb
    have hv0 : WellScopedChoraTerm (d + 1) (var 0) = true := wellScoped_var (d := d + 1) (by omega)
    have hlws : WellScopedChora (d + 1) 0 (relLt.{u}.form (var 0) (liftTerm 1 b)) = true := relLt.{u}.ws hv0 hlb
    have hpws : WellScopedChora (d + 1) 0 (p.form (liftTerm 1 a) (liftTerm 1 b) (var 0)) = true := p.ws hla hlb hv0
    have hφws : WellScopedChora (d + 1) 0 (impF (relLt.{u}.form (var 0) (liftTerm 1 b))
      (p.form (liftTerm 1 a) (liftTerm 1 b) (var 0))) = true := impF_wellScoped hlws hpws
    have hform : WellScopedChora d 0 (relAllNatF (impF (relLt.{u}.form (var 0) (liftTerm 1 b))
      (p.form (liftTerm 1 a) (liftTerm 1 b) (var 0)))) = true := relAllNatF_wellScoped hφws
    dsimp only [relAllNatF] at hform ⊢
    rw [relAllNatF_eval M tr _ hφws hform x env Fin.elim0]
    constructor
    · intro h n hlt
      have hn0 : ChoraEvalTerm M (var 0) hv0 x (choraPushEnv (baseObj M (M.natEmbed n)) env) =
          baseObj M (M.natEmbed n) := choraEvalTerm_var_zero M (baseObj M (M.natEmbed n)) x env hv0
      have hva : ChoraEvalTerm M (liftTerm 1 a) hla x (choraPushEnv (baseObj M (M.natEmbed n)) env) =
          baseObj M (M.natEmbed v) := by rw [eval_lift1 M a hla (baseObj M (M.natEmbed n)) x env ha, hv]
      have hvb : ChoraEvalTerm M (liftTerm 1 b) hlb x (choraPushEnv (baseObj M (M.natEmbed n)) env) =
          baseObj M (M.natEmbed w) := by rw [eval_lift1 M b hlb (baseObj M (M.natEmbed n)) x env hb, hw]
      have hlt' : ChoraEvalWith M tr (relLt.{u}.form (var 0) (liftTerm 1 b)) hlws x
          (choraPushEnv (baseObj M (M.natEmbed n)) env) Fin.elim0 :=
        (relLt.{u}.eval_cd M tr (var 0) (liftTerm 1 b) hv0 hlb x
          (choraPushEnv (baseObj M (M.natEmbed n)) env) Fin.elim0 n w hn0 hvb).2 hlt
      have hi := (impF_eval M tr (relLt.{u}.form (var 0) (liftTerm 1 b))
        (p.form (liftTerm 1 a) (liftTerm 1 b) (var 0)) hφws x
        (choraPushEnv (baseObj M (M.natEmbed n)) env) Fin.elim0).1 (h n)
      exact (p.eval_cd M tr (liftTerm 1 a) (liftTerm 1 b) (var 0) hla hlb hv0 x
        (choraPushEnv (baseObj M (M.natEmbed n)) env) Fin.elim0 v w n hva hvb hn0).1 (hi hlt')
    · intro h n
      have hn0 : ChoraEvalTerm M (var 0) hv0 x (choraPushEnv (baseObj M (M.natEmbed n)) env) =
          baseObj M (M.natEmbed n) := choraEvalTerm_var_zero M (baseObj M (M.natEmbed n)) x env hv0
      have hva : ChoraEvalTerm M (liftTerm 1 a) hla x (choraPushEnv (baseObj M (M.natEmbed n)) env) =
          baseObj M (M.natEmbed v) := by rw [eval_lift1 M a hla (baseObj M (M.natEmbed n)) x env ha, hv]
      have hvb : ChoraEvalTerm M (liftTerm 1 b) hlb x (choraPushEnv (baseObj M (M.natEmbed n)) env) =
          baseObj M (M.natEmbed w) := by rw [eval_lift1 M b hlb (baseObj M (M.natEmbed n)) x env hb, hw]
      rw [impF_eval M tr (relLt.{u}.form (var 0) (liftTerm 1 b))
        (p.form (liftTerm 1 a) (liftTerm 1 b) (var 0)) hφws]
      intro hlt'
      have hlt : n < w := (relLt.{u}.eval_cd M tr (var 0) (liftTerm 1 b) hv0 hlb x
        (choraPushEnv (baseObj M (M.natEmbed n)) env) Fin.elim0 n w hn0 hvb).1 hlt'
      exact (p.eval_cd M tr (liftTerm 1 a) (liftTerm 1 b) (var 0) hla hlb hv0 x
        (choraPushEnv (baseObj M (M.natEmbed n)) env) Fin.elim0 v w n hva hvb hn0).2 (h n hlt)

inductive MinClos012 (Base : ℕ → Prop) (Step1 : ℕ → ℕ → Prop)
    (Step2 : ℕ → ℕ → ℕ → Prop) : ℕ → Prop
  | base {u} : Base u → MinClos012 Base Step1 Step2 u
  | step1 {u w} : MinClos012 Base Step1 Step2 u → Step1 u w →
      MinClos012 Base Step1 Step2 w
  | step2 {u v w} : MinClos012 Base Step1 Step2 u → MinClos012 Base Step1 Step2 v →
      Step2 u v w → MinClos012 Base Step1 Step2 w

def closed0F {R : ℕ → Prop} (r0 : ChoraRel1.{u} R) (G : ChoraTerm) : ChoraFormula :=
  relAllNatF (impF (r0.form (var 0)) (.m (var 0) (liftTerm 1 G)))

def closed1InnerF {R : ℕ → ℕ → Prop} (r1 : ChoraRel2.{u} R) (G u : ChoraTerm) : ChoraFormula :=
  relAllNatF (impF (r1.form (liftTerm 1 u) (var 0))
    (impF (.m (liftTerm 1 u) (liftTerm 1 G)) (.m (var 0) (liftTerm 1 G))))

def closed1F {R : ℕ → ℕ → Prop} (r1 : ChoraRel2.{u} R) (G : ChoraTerm) : ChoraFormula :=
  relAllNatF (closed1InnerF r1 (liftTerm 1 G) (var 0))

def closed2InnerF {R : ℕ → ℕ → ℕ → Prop} (r2 : ChoraRel3.{u} R) (G u v : ChoraTerm) : ChoraFormula :=
  relAllNatF (impF (r2.form (liftTerm 1 u) (liftTerm 1 v) (var 0))
    (impF (.m (liftTerm 1 u) (liftTerm 1 G))
      (impF (.m (liftTerm 1 v) (liftTerm 1 G)) (.m (var 0) (liftTerm 1 G)))))

def closed2MidF {R : ℕ → ℕ → ℕ → Prop} (r2 : ChoraRel3.{u} R) (G u : ChoraTerm) : ChoraFormula :=
  relAllNatF (closed2InnerF r2 (liftTerm 1 G) (liftTerm 1 u) (var 0))

def closed2F {R : ℕ → ℕ → ℕ → Prop} (r2 : ChoraRel3.{u} R) (G : ChoraTerm) : ChoraFormula :=
  relAllNatF (closed2MidF r2 (liftTerm 1 G) (var 0))

theorem closed0F_wellScoped {R : ℕ → Prop} {d : ℕ} {G : ChoraTerm} (r0 : ChoraRel1.{u} R)
    (hG : WellScopedChoraTerm d G = true) : WellScopedChora d 0 (closed0F r0 G) = true := by
  unfold closed0F
  apply relAllNatF_wellScoped
  apply impF_wellScoped
  · exact r0.ws (wellScoped_var (d := d + 1) (by omega))
  · exact memF_wellScoped (wellScoped_var (d := d + 1) (by omega)) (wellScoped_liftTerm 1 hG)

theorem closed1InnerF_wellScoped {R : ℕ → ℕ → Prop} {d : ℕ} {G u : ChoraTerm}
    (r1 : ChoraRel2.{u} R) (hG : WellScopedChoraTerm d G = true)
    (hu : WellScopedChoraTerm d u = true) :
    WellScopedChora d 0 (closed1InnerF r1 G u) = true := by
  unfold closed1InnerF
  apply relAllNatF_wellScoped
  apply impF_wellScoped
  · exact r1.ws (wellScoped_liftTerm 1 hu) (wellScoped_var (d := d + 1) (by omega))
  · apply impF_wellScoped
    · exact memF_wellScoped (wellScoped_liftTerm 1 hu) (wellScoped_liftTerm 1 hG)
    · exact memF_wellScoped (wellScoped_var (d := d + 1) (by omega)) (wellScoped_liftTerm 1 hG)

theorem closed1F_wellScoped {R : ℕ → ℕ → Prop} {d : ℕ} {G : ChoraTerm} (r1 : ChoraRel2.{u} R)
    (hG : WellScopedChoraTerm d G = true) : WellScopedChora d 0 (closed1F r1 G) = true := by
  unfold closed1F
  apply relAllNatF_wellScoped
  exact closed1InnerF_wellScoped r1 (wellScoped_liftTerm 1 hG)
    (wellScoped_var (d := d + 1) (by omega))

theorem closed2InnerF_wellScoped {R : ℕ → ℕ → ℕ → Prop} {d : ℕ} {G u v : ChoraTerm}
    (r2 : ChoraRel3.{u} R) (hG : WellScopedChoraTerm d G = true)
    (hu : WellScopedChoraTerm d u = true) (hv : WellScopedChoraTerm d v = true) :
    WellScopedChora d 0 (closed2InnerF r2 G u v) = true := by
  unfold closed2InnerF
  apply relAllNatF_wellScoped
  apply impF_wellScoped
  · exact r2.ws (wellScoped_liftTerm 1 hu) (wellScoped_liftTerm 1 hv)
      (wellScoped_var (d := d + 1) (by omega))
  · apply impF_wellScoped
    · exact memF_wellScoped (wellScoped_liftTerm 1 hu) (wellScoped_liftTerm 1 hG)
    · apply impF_wellScoped
      · exact memF_wellScoped (wellScoped_liftTerm 1 hv) (wellScoped_liftTerm 1 hG)
      · exact memF_wellScoped (wellScoped_var (d := d + 1) (by omega)) (wellScoped_liftTerm 1 hG)

theorem closed2MidF_wellScoped {R : ℕ → ℕ → ℕ → Prop} {d : ℕ} {G u : ChoraTerm}
    (r2 : ChoraRel3.{u} R) (hG : WellScopedChoraTerm d G = true)
    (hu : WellScopedChoraTerm d u = true) :
    WellScopedChora d 0 (closed2MidF r2 G u) = true := by
  unfold closed2MidF
  apply relAllNatF_wellScoped
  exact closed2InnerF_wellScoped r2 (wellScoped_liftTerm 1 hG) (wellScoped_liftTerm 1 hu)
    (wellScoped_var (d := d + 1) (by omega))

theorem closed2F_wellScoped {R : ℕ → ℕ → ℕ → Prop} {d : ℕ} {G : ChoraTerm}
    (r2 : ChoraRel3.{u} R) (hG : WellScopedChoraTerm d G = true) :
    WellScopedChora d 0 (closed2F r2 G) = true := by
  unfold closed2F
  apply relAllNatF_wellScoped
  exact closed2MidF_wellScoped r2 (wellScoped_liftTerm 1 hG)
    (wellScoped_var (d := d + 1) (by omega))

theorem closed0F_noTr {R : ℕ → Prop} (r0 : ChoraRel1.{u} R) (G : ChoraTerm) :
    noTr (closed0F r0 G) = true := by
  unfold closed0F
  exact relAllNatF_noTr _ (impF_noTr (r0.noTr (var 0)) (by rfl))

theorem closed1InnerF_noTr {R : ℕ → ℕ → Prop} (r1 : ChoraRel2.{u} R) (G u : ChoraTerm) :
    noTr (closed1InnerF r1 G u) = true := by
  unfold closed1InnerF
  exact relAllNatF_noTr _ (impF_noTr (r1.noTr (liftTerm 1 u) (var 0))
    (impF_noTr (by rfl) (by rfl)))

theorem closed1F_noTr {R : ℕ → ℕ → Prop} (r1 : ChoraRel2.{u} R) (G : ChoraTerm) :
    noTr (closed1F r1 G) = true := by
  unfold closed1F
  exact relAllNatF_noTr _ (closed1InnerF_noTr r1 (liftTerm 1 G) (var 0))

theorem closed2InnerF_noTr {R : ℕ → ℕ → ℕ → Prop} (r2 : ChoraRel3.{u} R) (G u v : ChoraTerm) :
    noTr (closed2InnerF r2 G u v) = true := by
  unfold closed2InnerF
  exact relAllNatF_noTr _ (impF_noTr (r2.noTr (liftTerm 1 u) (liftTerm 1 v) (var 0))
    (impF_noTr (by rfl) (impF_noTr (by rfl) (by rfl))))

theorem closed2MidF_noTr {R : ℕ → ℕ → ℕ → Prop} (r2 : ChoraRel3.{u} R) (G u : ChoraTerm) :
    noTr (closed2MidF r2 G u) = true := by
  unfold closed2MidF
  exact relAllNatF_noTr _ (closed2InnerF_noTr r2 (liftTerm 1 G) (liftTerm 1 u) (var 0))

theorem closed2F_noTr {R : ℕ → ℕ → ℕ → Prop} (r2 : ChoraRel3.{u} R) (G : ChoraTerm) :
    noTr (closed2F r2 G) = true := by
  unfold closed2F
  exact relAllNatF_noTr _ (closed2MidF_noTr r2 (liftTerm 1 G) (var 0))

theorem relAllNatF_body_wellScoped {d : ℕ} {φ : ChoraFormula}
    (h : WellScopedChora d 0 (relAllNatF φ) = true) : WellScopedChora (d + 1) 0 φ = true := by
  have hh : WellScopedChora (d + 1) 0 (stdNatF (var 0)) = true ∧
      WellScopedChora (d + 1) 0 φ = true := by
    simpa [relAllNatF, forallF, impF, andF, notF, WellScopedChora] using h
  exact hh.2

theorem closed0F_eval {R : ℕ → Prop} (r0 : ChoraRel1.{u} R) (M : UniverseModel.{u})
    (trPred : HigherObj M.Carrier → HigherObj M.Carrier → Prop) {d : ℕ} (G : ChoraTerm)
    (hG : WellScopedChoraTerm d G = true) {h : WellScopedChora d 0 (closed0F r0 G) = true}
    (x : HigherObj M.Carrier) (env : Fin d → HigherObj M.Carrier) :
    ChoraEvalWith M trPred (closed0F r0 G) h x env Fin.elim0 ↔
      ∀ n : ℕ, R n → higherMem M (baseObj M (M.natEmbed n)) (ChoraEvalTerm M G hG x env) := by
  let φ : ChoraFormula := impF (r0.form (var 0)) (.m (var 0) (liftTerm 1 G))
  have hφ : WellScopedChora (d + 1) 0 φ = true := by
    unfold closed0F at h
    exact relAllNatF_body_wellScoped h
  have hform : WellScopedChora d 0 (forallF (impF (stdNatF (var 0)) φ)) = true := by
    simpa [closed0F, relAllNatF, φ] using h
  change ChoraEvalWith M trPred (forallF (impF (stdNatF (var 0)) φ)) hform x env Fin.elim0 ↔ _
  rw [relAllNatF_eval M trPred φ hφ hform x env Fin.elim0]
  constructor
  · intro hh n hn
    have hn0 : ChoraEvalTerm M (var 0) (wellScoped_var (d := d + 1) (by omega)) x
        (choraPushEnv (baseObj M (M.natEmbed n)) env) = baseObj M (M.natEmbed n) :=
      choraEvalTerm_var_zero M (baseObj M (M.natEmbed n)) x env (wellScoped_var (d := d + 1) (by omega))
    have hant : ChoraEvalWith M trPred (r0.form (var 0)) ((Bool.and_eq_true _ _).mp hφ).1 x
        (choraPushEnv (baseObj M (M.natEmbed n)) env) Fin.elim0 :=
      (r0.eval_cd M trPred (var 0) (wellScoped_var (d := d + 1) (by omega)) x
        (choraPushEnv (baseObj M (M.natEmbed n)) env) Fin.elim0 n hn0).2 hn
    have hconcl : ChoraEvalWith M trPred (.m (var 0) (liftTerm 1 G)) ((Bool.and_eq_true _ _).mp hφ).2 x
        (choraPushEnv (baseObj M (M.natEmbed n)) env) Fin.elim0 :=
      ((impF_eval M trPred (r0.form (var 0)) (.m (var 0) (liftTerm 1 G)) hφ x
        (choraPushEnv (baseObj M (M.natEmbed n)) env) Fin.elim0).1 (hh n)) hant
    change higherMem M (ChoraEvalTerm M (var 0) _ x (choraPushEnv (baseObj M (M.natEmbed n)) env))
      (ChoraEvalTerm M (liftTerm 1 G) _ x (choraPushEnv (baseObj M (M.natEmbed n)) env)) at hconcl
    simpa [hn0, choraEvalTerm_proof_irrel M (d + 1) (var 0) _ (wellScoped_var (d := d + 1) (by omega)),
      eval_lift1 M G (wellScoped_liftTerm 1 hG) (baseObj M (M.natEmbed n)) x env hG] using hconcl
  · intro hR n
    rw [impF_eval M trPred (r0.form (var 0)) (.m (var 0) (liftTerm 1 G)) hφ]
    intro hant
    have hn0 : ChoraEvalTerm M (var 0) (wellScoped_var (d := d + 1) (by omega)) x
        (choraPushEnv (baseObj M (M.natEmbed n)) env) = baseObj M (M.natEmbed n) :=
      choraEvalTerm_var_zero M (baseObj M (M.natEmbed n)) x env (wellScoped_var (d := d + 1) (by omega))
    have hn : R n := (r0.eval_cd M trPred (var 0) (wellScoped_var (d := d + 1) (by omega)) x
      (choraPushEnv (baseObj M (M.natEmbed n)) env) Fin.elim0 n hn0).1 hant
    have hmem := hR n hn
    change higherMem M (ChoraEvalTerm M (var 0) _ x (choraPushEnv (baseObj M (M.natEmbed n)) env))
      (ChoraEvalTerm M (liftTerm 1 G) _ x (choraPushEnv (baseObj M (M.natEmbed n)) env))
    simpa [hn0, choraEvalTerm_proof_irrel M (d + 1) (var 0) _ (wellScoped_var (d := d + 1) (by omega)),
      eval_lift1 M G (wellScoped_liftTerm 1 hG) (baseObj M (M.natEmbed n)) x env hG] using hmem

theorem closed1InnerF_eval {R : ℕ → ℕ → Prop} (r1 : ChoraRel2.{u} R) (M : UniverseModel.{u})
    (trPred : HigherObj M.Carrier → HigherObj M.Carrier → Prop) {d : ℕ} (G u : ChoraTerm)
    (hG : WellScopedChoraTerm d G = true) (hu : WellScopedChoraTerm d u = true)
    (h : WellScopedChora d 0 (closed1InnerF r1 G u) = true)
    (x : HigherObj M.Carrier) (env : Fin d → HigherObj M.Carrier) {uv : ℕ}
    (huv : ChoraEvalTerm M u hu x env = baseObj M (M.natEmbed uv)) :
    ChoraEvalWith M trPred (closed1InnerF r1 G u) h x env Fin.elim0 ↔
      ∀ n : ℕ, R uv n →
        higherMem M (baseObj M (M.natEmbed uv)) (ChoraEvalTerm M G hG x env) →
        higherMem M (baseObj M (M.natEmbed n)) (ChoraEvalTerm M G hG x env) := by
  let φ : ChoraFormula := impF (r1.form (liftTerm 1 u) (var 0))
    (impF (.m (liftTerm 1 u) (liftTerm 1 G)) (.m (var 0) (liftTerm 1 G)))
  have hφ : WellScopedChora (d + 1) 0 φ = true := by
    unfold closed1InnerF at h
    exact relAllNatF_body_wellScoped h
  have hform : WellScopedChora d 0 (forallF (impF (stdNatF (var 0)) φ)) = true := by
    simpa [closed1InnerF, relAllNatF, φ] using h
  change ChoraEvalWith M trPred (forallF (impF (stdNatF (var 0)) φ)) hform x env Fin.elim0 ↔ _
  rw [relAllNatF_eval M trPred φ hφ hform x env Fin.elim0]
  constructor
  · intro hh n hn hmem
    have hn0 : ChoraEvalTerm M (var 0) (wellScoped_var (d := d + 1) (by omega)) x
        (choraPushEnv (baseObj M (M.natEmbed n)) env) = baseObj M (M.natEmbed n) :=
      choraEvalTerm_var_zero M (baseObj M (M.natEmbed n)) x env (wellScoped_var (d := d + 1) (by omega))
    have hvu : ChoraEvalTerm M (liftTerm 1 u) (wellScoped_liftTerm 1 hu) x
        (choraPushEnv (baseObj M (M.natEmbed n)) env) = baseObj M (M.natEmbed uv) := by
      rw [eval_lift1 M u (wellScoped_liftTerm 1 hu) (baseObj M (M.natEmbed n)) x env hu, huv]
    have hA : ChoraEvalWith M trPred (r1.form (liftTerm 1 u) (var 0))
        ((Bool.and_eq_true _ _).mp hφ).1 x (choraPushEnv (baseObj M (M.natEmbed n)) env) Fin.elim0 :=
      (r1.eval_cd M trPred (liftTerm 1 u) (var 0) (wellScoped_liftTerm 1 hu)
        (wellScoped_var (d := d + 1) (by omega)) x (choraPushEnv (baseObj M (M.natEmbed n)) env)
        Fin.elim0 uv n hvu hn0).2 hn
    have hB := ((impF_eval M trPred (r1.form (liftTerm 1 u) (var 0)) _
      hφ x (choraPushEnv (baseObj M (M.natEmbed n)) env) Fin.elim0).1 (hh n)) hA
    have hmemAnte : ChoraEvalWith M trPred (.m (liftTerm 1 u) (liftTerm 1 G))
        ((Bool.and_eq_true _ _).mp (show WellScopedChora (d + 1) 0
          (impF (.m (liftTerm 1 u) (liftTerm 1 G)) (.m (var 0) (liftTerm 1 G))) = true from
          ((Bool.and_eq_true _ _).mp hφ).2)).1 x
        (choraPushEnv (baseObj M (M.natEmbed n)) env) Fin.elim0 := by
      change higherMem M (ChoraEvalTerm M (liftTerm 1 u) _ x (choraPushEnv (baseObj M (M.natEmbed n)) env))
        (ChoraEvalTerm M (liftTerm 1 G) _ x (choraPushEnv (baseObj M (M.natEmbed n)) env))
      simpa [hvu, choraEvalTerm_proof_irrel M (d + 1) (liftTerm 1 u) _ (wellScoped_liftTerm 1 hu),
        eval_lift1 M G (wellScoped_liftTerm 1 hG) (baseObj M (M.natEmbed n)) x env hG] using hmem
    have hconcl := ((impF_eval M trPred (.m (liftTerm 1 u) (liftTerm 1 G))
      (.m (var 0) (liftTerm 1 G)) _ x (choraPushEnv (baseObj M (M.natEmbed n)) env) Fin.elim0).1 hB) hmemAnte
    change higherMem M (ChoraEvalTerm M (var 0) _ x (choraPushEnv (baseObj M (M.natEmbed n)) env))
      (ChoraEvalTerm M (liftTerm 1 G) _ x (choraPushEnv (baseObj M (M.natEmbed n)) env)) at hconcl
    simpa [hn0, choraEvalTerm_proof_irrel M (d + 1) (var 0) _ (wellScoped_var (d := d + 1) (by omega)),
      eval_lift1 M G (wellScoped_liftTerm 1 hG) (baseObj M (M.natEmbed n)) x env hG] using hconcl
  · intro hR n
    have hn0 : ChoraEvalTerm M (var 0) (wellScoped_var (d := d + 1) (by omega)) x
        (choraPushEnv (baseObj M (M.natEmbed n)) env) = baseObj M (M.natEmbed n) :=
      choraEvalTerm_var_zero M (baseObj M (M.natEmbed n)) x env (wellScoped_var (d := d + 1) (by omega))
    have hvu : ChoraEvalTerm M (liftTerm 1 u) (wellScoped_liftTerm 1 hu) x
        (choraPushEnv (baseObj M (M.natEmbed n)) env) = baseObj M (M.natEmbed uv) := by
      rw [eval_lift1 M u (wellScoped_liftTerm 1 hu) (baseObj M (M.natEmbed n)) x env hu, huv]
    rw [impF_eval M trPred (r1.form (liftTerm 1 u) (var 0)) _ hφ]
    intro hA
    have hn : R uv n := (r1.eval_cd M trPred (liftTerm 1 u) (var 0) (wellScoped_liftTerm 1 hu)
      (wellScoped_var (d := d + 1) (by omega)) x (choraPushEnv (baseObj M (M.natEmbed n)) env)
      Fin.elim0 uv n hvu hn0).1 hA
    have hBws : WellScopedChora (d + 1) 0
        (impF (.m (liftTerm 1 u) (liftTerm 1 G)) (.m (var 0) (liftTerm 1 G))) = true :=
      ((Bool.and_eq_true _ _).mp hφ).2
    rw [impF_eval M trPred (.m (liftTerm 1 u) (liftTerm 1 G)) (.m (var 0) (liftTerm 1 G)) hBws]
    intro hmemAnte
    have hmem0 : higherMem M (baseObj M (M.natEmbed uv)) (ChoraEvalTerm M G hG x env) := by
      change higherMem M (ChoraEvalTerm M (liftTerm 1 u) _ x (choraPushEnv (baseObj M (M.natEmbed n)) env))
        (ChoraEvalTerm M (liftTerm 1 G) _ x (choraPushEnv (baseObj M (M.natEmbed n)) env)) at hmemAnte
      simpa [hvu, choraEvalTerm_proof_irrel M (d + 1) (liftTerm 1 u) _ (wellScoped_liftTerm 1 hu),
        eval_lift1 M G (wellScoped_liftTerm 1 hG) (baseObj M (M.natEmbed n)) x env hG] using hmemAnte
    change higherMem M (ChoraEvalTerm M (var 0) _ x (choraPushEnv (baseObj M (M.natEmbed n)) env))
      (ChoraEvalTerm M (liftTerm 1 G) _ x (choraPushEnv (baseObj M (M.natEmbed n)) env))
    simpa [hn0, choraEvalTerm_proof_irrel M (d + 1) (var 0) _ (wellScoped_var (d := d + 1) (by omega)),
      eval_lift1 M G (wellScoped_liftTerm 1 hG) (baseObj M (M.natEmbed n)) x env hG] using hR n hn hmem0

theorem closed1F_eval {R : ℕ → ℕ → Prop} (r1 : ChoraRel2.{u} R) (M : UniverseModel.{u})
    (trPred : HigherObj M.Carrier → HigherObj M.Carrier → Prop) {d : ℕ} (G : ChoraTerm)
    (hG : WellScopedChoraTerm d G = true) {h : WellScopedChora d 0 (closed1F r1 G) = true}
    (x : HigherObj M.Carrier) (env : Fin d → HigherObj M.Carrier) :
    ChoraEvalWith M trPred (closed1F r1 G) h x env Fin.elim0 ↔
      ∀ uv wv : ℕ, R uv wv →
        higherMem M (baseObj M (M.natEmbed uv)) (ChoraEvalTerm M G hG x env) →
        higherMem M (baseObj M (M.natEmbed wv)) (ChoraEvalTerm M G hG x env) := by
  let φ : ChoraFormula := closed1InnerF r1 (liftTerm 1 G) (var 0)
  have hφ : WellScopedChora (d + 1) 0 φ = true := by
    unfold closed1F at h
    exact relAllNatF_body_wellScoped h
  have hform : WellScopedChora d 0 (forallF (impF (stdNatF (var 0)) φ)) = true := by
    simpa [closed1F, relAllNatF, φ] using h
  change ChoraEvalWith M trPred (forallF (impF (stdNatF (var 0)) φ)) hform x env Fin.elim0 ↔ _
  rw [relAllNatF_eval M trPred φ hφ hform x env Fin.elim0]
  have hGp : WellScopedChoraTerm (d + 1) (liftTerm 1 G) = true := wellScoped_liftTerm 1 hG
  have hv0 : WellScopedChoraTerm (d + 1) (var 0) = true := wellScoped_var (d := d + 1) (by omega)
  constructor
  · intro hh uv wv hR hmem
    have huve : ChoraEvalTerm M (var 0) hv0 x (choraPushEnv (baseObj M (M.natEmbed uv)) env) =
        baseObj M (M.natEmbed uv) := choraEvalTerm_var_zero M (baseObj M (M.natEmbed uv)) x env hv0
    have hgpEval : ChoraEvalTerm M (liftTerm 1 G) hGp x (choraPushEnv (baseObj M (M.natEmbed uv)) env) =
        ChoraEvalTerm M G hG x env := eval_lift1 M G hGp (baseObj M (M.natEmbed uv)) x env hG
    have hmem' : higherMem M (baseObj M (M.natEmbed uv))
        (ChoraEvalTerm M (liftTerm 1 G) hGp x (choraPushEnv (baseObj M (M.natEmbed uv)) env)) := by
      simpa [hgpEval] using hmem
    have hout := (closed1InnerF_eval r1 M trPred (liftTerm 1 G) (var 0) hGp hv0 hφ x
      (choraPushEnv (baseObj M (M.natEmbed uv)) env) huve).1 (hh uv) wv hR hmem'
    simpa [hgpEval] using hout
  · intro hR uv
    have huve : ChoraEvalTerm M (var 0) hv0 x (choraPushEnv (baseObj M (M.natEmbed uv)) env) =
        baseObj M (M.natEmbed uv) := choraEvalTerm_var_zero M (baseObj M (M.natEmbed uv)) x env hv0
    have hgpEval : ChoraEvalTerm M (liftTerm 1 G) hGp x (choraPushEnv (baseObj M (M.natEmbed uv)) env) =
        ChoraEvalTerm M G hG x env := eval_lift1 M G hGp (baseObj M (M.natEmbed uv)) x env hG
    refine (closed1InnerF_eval r1 M trPred (liftTerm 1 G) (var 0) hGp hv0 hφ x
      (choraPushEnv (baseObj M (M.natEmbed uv)) env) huve).2 ?_
    intro wv hRuv hmem'
    have hmem : higherMem M (baseObj M (M.natEmbed uv)) (ChoraEvalTerm M G hG x env) := by
      simpa [hgpEval] using hmem'
    have hout := hR uv wv hRuv hmem
    simpa [hgpEval] using hout

theorem closed2InnerF_eval {R : ℕ → ℕ → ℕ → Prop} (r2 : ChoraRel3.{u} R) (M : UniverseModel.{u})
    (trPred : HigherObj M.Carrier → HigherObj M.Carrier → Prop) {d : ℕ} (G u v : ChoraTerm)
    (hG : WellScopedChoraTerm d G = true) (hu : WellScopedChoraTerm d u = true)
    (hv : WellScopedChoraTerm d v = true)
    (h : WellScopedChora d 0 (closed2InnerF r2 G u v) = true)
    (x : HigherObj M.Carrier) (env : Fin d → HigherObj M.Carrier) {uv vv : ℕ}
    (huv : ChoraEvalTerm M u hu x env = baseObj M (M.natEmbed uv))
    (hvv : ChoraEvalTerm M v hv x env = baseObj M (M.natEmbed vv)) :
    ChoraEvalWith M trPred (closed2InnerF r2 G u v) h x env Fin.elim0 ↔
      ∀ n : ℕ, R uv vv n →
        higherMem M (baseObj M (M.natEmbed uv)) (ChoraEvalTerm M G hG x env) →
        higherMem M (baseObj M (M.natEmbed vv)) (ChoraEvalTerm M G hG x env) →
        higherMem M (baseObj M (M.natEmbed n)) (ChoraEvalTerm M G hG x env) := by
  let φ : ChoraFormula := impF (r2.form (liftTerm 1 u) (liftTerm 1 v) (var 0))
    (impF (.m (liftTerm 1 u) (liftTerm 1 G))
      (impF (.m (liftTerm 1 v) (liftTerm 1 G)) (.m (var 0) (liftTerm 1 G))))
  have hφ : WellScopedChora (d + 1) 0 φ = true := by
    unfold closed2InnerF at h
    exact relAllNatF_body_wellScoped h
  have hform : WellScopedChora d 0 (forallF (impF (stdNatF (var 0)) φ)) = true := by
    simpa [closed2InnerF, relAllNatF, φ] using h
  change ChoraEvalWith M trPred (forallF (impF (stdNatF (var 0)) φ)) hform x env Fin.elim0 ↔ _
  rw [relAllNatF_eval M trPred φ hφ hform x env Fin.elim0]
  have hv0 : WellScopedChoraTerm (d + 1) (var 0) = true := wellScoped_var (d := d + 1) (by omega)
  have hGp : WellScopedChoraTerm (d + 1) (liftTerm 1 G) = true := wellScoped_liftTerm 1 hG
  have hup : WellScopedChoraTerm (d + 1) (liftTerm 1 u) = true := wellScoped_liftTerm 1 hu
  have hvp : WellScopedChoraTerm (d + 1) (liftTerm 1 v) = true := wellScoped_liftTerm 1 hv
  have hBws : WellScopedChora (d + 1) 0
      (impF (.m (liftTerm 1 u) (liftTerm 1 G))
        (impF (.m (liftTerm 1 v) (liftTerm 1 G)) (.m (var 0) (liftTerm 1 G)))) = true :=
    ((Bool.and_eq_true _ _).mp hφ).2
  have hCws : WellScopedChora (d + 1) 0
      (impF (.m (liftTerm 1 v) (liftTerm 1 G)) (.m (var 0) (liftTerm 1 G))) = true :=
    ((Bool.and_eq_true _ _).mp hBws).2
  constructor
  · intro hh n hn hmu hmv
    have hn0 : ChoraEvalTerm M (var 0) hv0 x (choraPushEnv (baseObj M (M.natEmbed n)) env) =
        baseObj M (M.natEmbed n) := choraEvalTerm_var_zero M (baseObj M (M.natEmbed n)) x env hv0
    have hue : ChoraEvalTerm M (liftTerm 1 u) hup x (choraPushEnv (baseObj M (M.natEmbed n)) env) =
        baseObj M (M.natEmbed uv) := by
      rw [eval_lift1 M u hup (baseObj M (M.natEmbed n)) x env hu, huv]
    have hve : ChoraEvalTerm M (liftTerm 1 v) hvp x (choraPushEnv (baseObj M (M.natEmbed n)) env) =
        baseObj M (M.natEmbed vv) := by
      rw [eval_lift1 M v hvp (baseObj M (M.natEmbed n)) x env hv, hvv]
    have hA : ChoraEvalWith M trPred (r2.form (liftTerm 1 u) (liftTerm 1 v) (var 0))
        ((Bool.and_eq_true _ _).mp hφ).1 x (choraPushEnv (baseObj M (M.natEmbed n)) env) Fin.elim0 :=
      (r2.eval_cd M trPred (liftTerm 1 u) (liftTerm 1 v) (var 0) hup hvp hv0 x
        (choraPushEnv (baseObj M (M.natEmbed n)) env) Fin.elim0 uv vv n hue hve hn0).2 hn
    have hB := ((impF_eval M trPred (r2.form (liftTerm 1 u) (liftTerm 1 v) (var 0)) _ hφ x
      (choraPushEnv (baseObj M (M.natEmbed n)) env) Fin.elim0).1 (hh n)) hA
    have hmemU : ChoraEvalWith M trPred (.m (liftTerm 1 u) (liftTerm 1 G))
        ((Bool.and_eq_true _ _).mp hBws).1 x (choraPushEnv (baseObj M (M.natEmbed n)) env) Fin.elim0 := by
      change higherMem M (ChoraEvalTerm M (liftTerm 1 u) _ x (choraPushEnv (baseObj M (M.natEmbed n)) env))
        (ChoraEvalTerm M (liftTerm 1 G) _ x (choraPushEnv (baseObj M (M.natEmbed n)) env))
      simpa [hue, choraEvalTerm_proof_irrel M (d + 1) (liftTerm 1 u) _ hup,
        eval_lift1 M G hGp (baseObj M (M.natEmbed n)) x env hG] using hmu
    have hB2 := ((impF_eval M trPred (.m (liftTerm 1 u) (liftTerm 1 G)) _
      hBws x (choraPushEnv (baseObj M (M.natEmbed n)) env) Fin.elim0).1 hB) hmemU
    have hmemV : ChoraEvalWith M trPred (.m (liftTerm 1 v) (liftTerm 1 G))
        ((Bool.and_eq_true _ _).mp hCws).1 x (choraPushEnv (baseObj M (M.natEmbed n)) env) Fin.elim0 := by
      change higherMem M (ChoraEvalTerm M (liftTerm 1 v) _ x (choraPushEnv (baseObj M (M.natEmbed n)) env))
        (ChoraEvalTerm M (liftTerm 1 G) _ x (choraPushEnv (baseObj M (M.natEmbed n)) env))
      simpa [hve, choraEvalTerm_proof_irrel M (d + 1) (liftTerm 1 v) _ hvp,
        eval_lift1 M G hGp (baseObj M (M.natEmbed n)) x env hG] using hmv
    have hconcl := ((impF_eval M trPred (.m (liftTerm 1 v) (liftTerm 1 G))
      (.m (var 0) (liftTerm 1 G)) hCws x (choraPushEnv (baseObj M (M.natEmbed n)) env) Fin.elim0).1 hB2) hmemV
    change higherMem M (ChoraEvalTerm M (var 0) _ x (choraPushEnv (baseObj M (M.natEmbed n)) env))
      (ChoraEvalTerm M (liftTerm 1 G) _ x (choraPushEnv (baseObj M (M.natEmbed n)) env)) at hconcl
    simpa [hn0, choraEvalTerm_proof_irrel M (d + 1) (var 0) _ hv0,
      eval_lift1 M G hGp (baseObj M (M.natEmbed n)) x env hG] using hconcl
  · intro hR n
    have hn0 : ChoraEvalTerm M (var 0) hv0 x (choraPushEnv (baseObj M (M.natEmbed n)) env) =
        baseObj M (M.natEmbed n) := choraEvalTerm_var_zero M (baseObj M (M.natEmbed n)) x env hv0
    have hue : ChoraEvalTerm M (liftTerm 1 u) hup x (choraPushEnv (baseObj M (M.natEmbed n)) env) =
        baseObj M (M.natEmbed uv) := by
      rw [eval_lift1 M u hup (baseObj M (M.natEmbed n)) x env hu, huv]
    have hve : ChoraEvalTerm M (liftTerm 1 v) hvp x (choraPushEnv (baseObj M (M.natEmbed n)) env) =
        baseObj M (M.natEmbed vv) := by
      rw [eval_lift1 M v hvp (baseObj M (M.natEmbed n)) x env hv, hvv]
    rw [impF_eval M trPred (r2.form (liftTerm 1 u) (liftTerm 1 v) (var 0)) _ hφ]
    intro hA
    have hn : R uv vv n := (r2.eval_cd M trPred (liftTerm 1 u) (liftTerm 1 v) (var 0) hup hvp hv0 x
      (choraPushEnv (baseObj M (M.natEmbed n)) env) Fin.elim0 uv vv n hue hve hn0).1 hA
    rw [impF_eval M trPred (.m (liftTerm 1 u) (liftTerm 1 G)) _ hBws]
    intro hmemU
    have hmu : higherMem M (baseObj M (M.natEmbed uv)) (ChoraEvalTerm M G hG x env) := by
      change higherMem M (ChoraEvalTerm M (liftTerm 1 u) _ x (choraPushEnv (baseObj M (M.natEmbed n)) env))
        (ChoraEvalTerm M (liftTerm 1 G) _ x (choraPushEnv (baseObj M (M.natEmbed n)) env)) at hmemU
      simpa [hue, choraEvalTerm_proof_irrel M (d + 1) (liftTerm 1 u) _ hup,
        eval_lift1 M G hGp (baseObj M (M.natEmbed n)) x env hG] using hmemU
    rw [impF_eval M trPred (.m (liftTerm 1 v) (liftTerm 1 G)) (.m (var 0) (liftTerm 1 G)) hCws]
    intro hmemV
    have hmv : higherMem M (baseObj M (M.natEmbed vv)) (ChoraEvalTerm M G hG x env) := by
      change higherMem M (ChoraEvalTerm M (liftTerm 1 v) _ x (choraPushEnv (baseObj M (M.natEmbed n)) env))
        (ChoraEvalTerm M (liftTerm 1 G) _ x (choraPushEnv (baseObj M (M.natEmbed n)) env)) at hmemV
      simpa [hve, choraEvalTerm_proof_irrel M (d + 1) (liftTerm 1 v) _ hvp,
        eval_lift1 M G hGp (baseObj M (M.natEmbed n)) x env hG] using hmemV
    change higherMem M (ChoraEvalTerm M (var 0) _ x (choraPushEnv (baseObj M (M.natEmbed n)) env))
      (ChoraEvalTerm M (liftTerm 1 G) _ x (choraPushEnv (baseObj M (M.natEmbed n)) env))
    simpa [hn0, choraEvalTerm_proof_irrel M (d + 1) (var 0) _ hv0,
      eval_lift1 M G hGp (baseObj M (M.natEmbed n)) x env hG] using hR n hn hmu hmv

theorem closed2MidF_eval {R : ℕ → ℕ → ℕ → Prop} (r2 : ChoraRel3.{u} R) (M : UniverseModel.{u})
    (trPred : HigherObj M.Carrier → HigherObj M.Carrier → Prop) {d : ℕ} (G u : ChoraTerm)
    (hG : WellScopedChoraTerm d G = true) (hu : WellScopedChoraTerm d u = true)
    (h : WellScopedChora d 0 (closed2MidF r2 G u) = true)
    (x : HigherObj M.Carrier) (env : Fin d → HigherObj M.Carrier) {uv : ℕ}
    (huv : ChoraEvalTerm M u hu x env = baseObj M (M.natEmbed uv)) :
    ChoraEvalWith M trPred (closed2MidF r2 G u) h x env Fin.elim0 ↔
      ∀ vv n : ℕ, R uv vv n →
        higherMem M (baseObj M (M.natEmbed uv)) (ChoraEvalTerm M G hG x env) →
        higherMem M (baseObj M (M.natEmbed vv)) (ChoraEvalTerm M G hG x env) →
        higherMem M (baseObj M (M.natEmbed n)) (ChoraEvalTerm M G hG x env) := by
  let φ : ChoraFormula := closed2InnerF r2 (liftTerm 1 G) (liftTerm 1 u) (var 0)
  have hφ : WellScopedChora (d + 1) 0 φ = true := by
    unfold closed2MidF at h
    exact relAllNatF_body_wellScoped h
  have hform : WellScopedChora d 0 (forallF (impF (stdNatF (var 0)) φ)) = true := by
    simpa [closed2MidF, relAllNatF, φ] using h
  change ChoraEvalWith M trPred (forallF (impF (stdNatF (var 0)) φ)) hform x env Fin.elim0 ↔ _
  rw [relAllNatF_eval M trPred φ hφ hform x env Fin.elim0]
  have hGp : WellScopedChoraTerm (d + 1) (liftTerm 1 G) = true := wellScoped_liftTerm 1 hG
  have hup : WellScopedChoraTerm (d + 1) (liftTerm 1 u) = true := wellScoped_liftTerm 1 hu
  have hv0 : WellScopedChoraTerm (d + 1) (var 0) = true := wellScoped_var (d := d + 1) (by omega)
  constructor
  · intro hh vv n hR hmu hmv
    have hue : ChoraEvalTerm M (liftTerm 1 u) hup x (choraPushEnv (baseObj M (M.natEmbed vv)) env) =
        baseObj M (M.natEmbed uv) := by
      rw [eval_lift1 M u hup (baseObj M (M.natEmbed vv)) x env hu, huv]
    have hve : ChoraEvalTerm M (var 0) hv0 x (choraPushEnv (baseObj M (M.natEmbed vv)) env) =
        baseObj M (M.natEmbed vv) := choraEvalTerm_var_zero M (baseObj M (M.natEmbed vv)) x env hv0
    have hGpE : ChoraEvalTerm M (liftTerm 1 G) hGp x (choraPushEnv (baseObj M (M.natEmbed vv)) env) =
        ChoraEvalTerm M G hG x env := eval_lift1 M G hGp (baseObj M (M.natEmbed vv)) x env hG
    have hmu' : higherMem M (baseObj M (M.natEmbed uv))
        (ChoraEvalTerm M (liftTerm 1 G) hGp x (choraPushEnv (baseObj M (M.natEmbed vv)) env)) := by
      simpa [hGpE] using hmu
    have hmv' : higherMem M (baseObj M (M.natEmbed vv))
        (ChoraEvalTerm M (liftTerm 1 G) hGp x (choraPushEnv (baseObj M (M.natEmbed vv)) env)) := by
      simpa [hGpE] using hmv
    have hout := (closed2InnerF_eval r2 M trPred (liftTerm 1 G) (liftTerm 1 u) (var 0) hGp hup hv0 hφ x
      (choraPushEnv (baseObj M (M.natEmbed vv)) env) hue hve).1 (hh vv) n hR hmu' hmv'
    simpa [hGpE] using hout
  · intro hR vv
    have hue : ChoraEvalTerm M (liftTerm 1 u) hup x (choraPushEnv (baseObj M (M.natEmbed vv)) env) =
        baseObj M (M.natEmbed uv) := by
      rw [eval_lift1 M u hup (baseObj M (M.natEmbed vv)) x env hu, huv]
    have hve : ChoraEvalTerm M (var 0) hv0 x (choraPushEnv (baseObj M (M.natEmbed vv)) env) =
        baseObj M (M.natEmbed vv) := choraEvalTerm_var_zero M (baseObj M (M.natEmbed vv)) x env hv0
    have hGpE : ChoraEvalTerm M (liftTerm 1 G) hGp x (choraPushEnv (baseObj M (M.natEmbed vv)) env) =
        ChoraEvalTerm M G hG x env := eval_lift1 M G hGp (baseObj M (M.natEmbed vv)) x env hG
    refine (closed2InnerF_eval r2 M trPred (liftTerm 1 G) (liftTerm 1 u) (var 0) hGp hup hv0 hφ x
      (choraPushEnv (baseObj M (M.natEmbed vv)) env) hue hve).2 ?_
    intro n hn hmu' hmv'
    have hmu : higherMem M (baseObj M (M.natEmbed uv)) (ChoraEvalTerm M G hG x env) := by
      simpa [hGpE] using hmu'
    have hmv : higherMem M (baseObj M (M.natEmbed vv)) (ChoraEvalTerm M G hG x env) := by
      simpa [hGpE] using hmv'
    simpa [hGpE] using hR vv n hn hmu hmv

theorem closed2F_eval {R : ℕ → ℕ → ℕ → Prop} (r2 : ChoraRel3.{u} R) (M : UniverseModel.{u})
    (trPred : HigherObj M.Carrier → HigherObj M.Carrier → Prop) {d : ℕ} (G : ChoraTerm)
    (hG : WellScopedChoraTerm d G = true) {h : WellScopedChora d 0 (closed2F r2 G) = true}
    (x : HigherObj M.Carrier) (env : Fin d → HigherObj M.Carrier) :
    ChoraEvalWith M trPred (closed2F r2 G) h x env Fin.elim0 ↔
      ∀ uv vv wv : ℕ, R uv vv wv →
        higherMem M (baseObj M (M.natEmbed uv)) (ChoraEvalTerm M G hG x env) →
        higherMem M (baseObj M (M.natEmbed vv)) (ChoraEvalTerm M G hG x env) →
        higherMem M (baseObj M (M.natEmbed wv)) (ChoraEvalTerm M G hG x env) := by
  let φ : ChoraFormula := closed2MidF r2 (liftTerm 1 G) (var 0)
  have hφ : WellScopedChora (d + 1) 0 φ = true := by
    unfold closed2F at h
    exact relAllNatF_body_wellScoped h
  have hform : WellScopedChora d 0 (forallF (impF (stdNatF (var 0)) φ)) = true := by
    simpa [closed2F, relAllNatF, φ] using h
  change ChoraEvalWith M trPred (forallF (impF (stdNatF (var 0)) φ)) hform x env Fin.elim0 ↔ _
  rw [relAllNatF_eval M trPred φ hφ hform x env Fin.elim0]
  have hGp : WellScopedChoraTerm (d + 1) (liftTerm 1 G) = true := wellScoped_liftTerm 1 hG
  have hv0 : WellScopedChoraTerm (d + 1) (var 0) = true := wellScoped_var (d := d + 1) (by omega)
  constructor
  · intro hh uv vv wv hR hmu hmv
    have huve : ChoraEvalTerm M (var 0) hv0 x (choraPushEnv (baseObj M (M.natEmbed uv)) env) =
        baseObj M (M.natEmbed uv) := choraEvalTerm_var_zero M (baseObj M (M.natEmbed uv)) x env hv0
    have hGpE : ChoraEvalTerm M (liftTerm 1 G) hGp x (choraPushEnv (baseObj M (M.natEmbed uv)) env) =
        ChoraEvalTerm M G hG x env := eval_lift1 M G hGp (baseObj M (M.natEmbed uv)) x env hG
    have hmu' : higherMem M (baseObj M (M.natEmbed uv))
        (ChoraEvalTerm M (liftTerm 1 G) hGp x (choraPushEnv (baseObj M (M.natEmbed uv)) env)) := by
      simpa [hGpE] using hmu
    have hmv' : higherMem M (baseObj M (M.natEmbed vv))
        (ChoraEvalTerm M (liftTerm 1 G) hGp x (choraPushEnv (baseObj M (M.natEmbed uv)) env)) := by
      simpa [hGpE] using hmv
    have hout := (closed2MidF_eval r2 M trPred (liftTerm 1 G) (var 0) hGp hv0 hφ x
      (choraPushEnv (baseObj M (M.natEmbed uv)) env) huve).1 (hh uv) vv wv hR hmu' hmv'
    simpa [hGpE] using hout
  · intro hR uv
    have huve : ChoraEvalTerm M (var 0) hv0 x (choraPushEnv (baseObj M (M.natEmbed uv)) env) =
        baseObj M (M.natEmbed uv) := choraEvalTerm_var_zero M (baseObj M (M.natEmbed uv)) x env hv0
    have hGpE : ChoraEvalTerm M (liftTerm 1 G) hGp x (choraPushEnv (baseObj M (M.natEmbed uv)) env) =
        ChoraEvalTerm M G hG x env := eval_lift1 M G hGp (baseObj M (M.natEmbed uv)) x env hG
    refine (closed2MidF_eval r2 M trPred (liftTerm 1 G) (var 0) hGp hv0 hφ x
      (choraPushEnv (baseObj M (M.natEmbed uv)) env) huve).2 ?_
    intro vv wv hRuv hmu' hmv'
    have hmu : higherMem M (baseObj M (M.natEmbed uv)) (ChoraEvalTerm M G hG x env) := by
      simpa [hGpE] using hmu'
    have hmv : higherMem M (baseObj M (M.natEmbed vv)) (ChoraEvalTerm M G hG x env) := by
      simpa [hGpE] using hmv'
    simpa [hGpE] using hR uv vv wv hRuv hmu hmv

def relPairIn1 {R : ℕ → Prop} (r : ChoraRel1.{u} R) :
    ChoraRel2.{u} (fun a b => R (Nat.pair a b)) where
  form a b := relExNatF (andF (natPairF (liftTerm 1 a) (liftTerm 1 b) (var 0)) (r.form (var 0)))
  ws {d} {a} {b} ha hb := relExNatF_wellScoped
    (andF_wellScoped
      (natPairF_wellScoped (wellScoped_liftTerm 1 ha) (wellScoped_liftTerm 1 hb)
        (wellScoped_var (d := d + 1) (by omega)))
      (r.ws (wellScoped_var (d := d + 1) (by omega))))
  noTr a b := relExNatF_noTr _ (andF_noTr (natPairF_noTr _ _ _) (r.noTr (var 0)))
  C := 1000000 + r.C * 100
  K := r.K * 100 + 5000000
  len a b := by
    have hl := relExNatF_len_le (andF (natPairF (liftTerm 1 a) (liftTerm 1 b) (var 0)) (r.form (var 0)))
    have hnp := natPairF_len_le (liftTerm 1 a) (liftTerm 1 b) (var 0)
    have hr := r.len (var 0)
    have hbl := andF_len (natPairF (liftTerm 1 a) (liftTerm 1 b) (var 0)) (r.form (var 0))
    rw [hbl] at hl
    have hla := liftTerm_len_le 1 a
    have hlb := liftTerm_len_le 1 b
    have hv := var_len 0
    have ha1 := one_le_encodeChoraTerm_len a
    have hb1 := one_le_encodeChoraTerm_len b
    rw [Nat.add_mul]
    nlinarith
  eval M tr {d} a b ha hb x env v w hv hw := by
    have hla : WellScopedChoraTerm (d + 1) (liftTerm 1 a) = true := wellScoped_liftTerm 1 ha
    have hlb : WellScopedChoraTerm (d + 1) (liftTerm 1 b) = true := wellScoped_liftTerm 1 hb
    have hv0 : WellScopedChoraTerm (d + 1) (var 0) = true := wellScoped_var (d := d + 1) (by omega)
    have hnpws : WellScopedChora (d + 1) 0 (natPairF (liftTerm 1 a) (liftTerm 1 b) (var 0)) = true :=
      natPairF_wellScoped hla hlb hv0
    have hrws : WellScopedChora (d + 1) 0 (r.form (var 0)) = true := r.ws hv0
    have hφ : WellScopedChora (d + 1) 0 (andF (natPairF (liftTerm 1 a) (liftTerm 1 b) (var 0)) (r.form (var 0))) = true :=
      andF_wellScoped hnpws hrws
    have hform : WellScopedChora d 0 (relExNatF (andF (natPairF (liftTerm 1 a) (liftTerm 1 b) (var 0)) (r.form (var 0)))) = true :=
      relExNatF_wellScoped hφ
    dsimp only [relExNatF] at hform ⊢
    rw [relExNatF_eval M tr _ hφ hform x env Fin.elim0]
    constructor
    · rintro ⟨n, hn⟩
      rw [andF_eval] at hn
      have hva : ChoraEvalTerm M (liftTerm 1 a) hla x (choraPushEnv (baseObj M (M.natEmbed n)) env) =
          baseObj M (M.natEmbed v) := by rw [eval_lift1 M a hla (baseObj M (M.natEmbed n)) x env ha, hv]
      have hvb : ChoraEvalTerm M (liftTerm 1 b) hlb x (choraPushEnv (baseObj M (M.natEmbed n)) env) =
          baseObj M (M.natEmbed w) := by rw [eval_lift1 M b hlb (baseObj M (M.natEmbed n)) x env hb, hw]
      have hn0 : ChoraEvalTerm M (var 0) hv0 x (choraPushEnv (baseObj M (M.natEmbed n)) env) =
          baseObj M (M.natEmbed n) := choraEvalTerm_var_zero M (baseObj M (M.natEmbed n)) x env hv0
      have hpair : Nat.pair v w = n :=
        (natPairF_eval_nat M tr (liftTerm 1 a) (liftTerm 1 b) (var 0) hla hlb hv0 hnpws x
          (choraPushEnv (baseObj M (M.natEmbed n)) env) Fin.elim0 v w n hva hvb hn0).1 hn.1
      have hR := (r.eval_cd M tr (var 0) hv0 x (choraPushEnv (baseObj M (M.natEmbed n)) env)
        Fin.elim0 n hn0).1 hn.2
      rw [← hpair] at hR
      exact hR
    · intro hR
      refine ⟨Nat.pair v w, ?_⟩
      rw [andF_eval]
      have hva : ChoraEvalTerm M (liftTerm 1 a) hla x (choraPushEnv (baseObj M (M.natEmbed (Nat.pair v w))) env) =
          baseObj M (M.natEmbed v) := by rw [eval_lift1 M a hla (baseObj M (M.natEmbed (Nat.pair v w))) x env ha, hv]
      have hvb : ChoraEvalTerm M (liftTerm 1 b) hlb x (choraPushEnv (baseObj M (M.natEmbed (Nat.pair v w))) env) =
          baseObj M (M.natEmbed w) := by rw [eval_lift1 M b hlb (baseObj M (M.natEmbed (Nat.pair v w))) x env hb, hw]
      have hn0 : ChoraEvalTerm M (var 0) hv0 x (choraPushEnv (baseObj M (M.natEmbed (Nat.pair v w))) env) =
          baseObj M (M.natEmbed (Nat.pair v w)) := choraEvalTerm_var_zero M (baseObj M (M.natEmbed (Nat.pair v w))) x env hv0
      constructor
      · exact (natPairF_eval_nat M tr (liftTerm 1 a) (liftTerm 1 b) (var 0) hla hlb hv0 hnpws x
          (choraPushEnv (baseObj M (M.natEmbed (Nat.pair v w))) env) Fin.elim0 v w (Nat.pair v w) hva hvb hn0).2 rfl
      · exact (r.eval_cd M tr (var 0) hv0 x (choraPushEnv (baseObj M (M.natEmbed (Nat.pair v w))) env)
          Fin.elim0 (Nat.pair v w) hn0).2 hR

def relMinClosure012 {Base : ℕ → Prop} {Step1 : ℕ → ℕ → Prop} {Step2 : ℕ → ℕ → ℕ → Prop}
    (r0 : ChoraRel1.{u} Base) (r1 : ChoraRel2.{u} Step1) (r2 : ChoraRel3.{u} Step2) :
    ChoraRel1.{u} (MinClos012 Base Step1 Step2) where
  form t := forallF (impF
    (andF (closed0F r0 (var 0)) (andF (closed1F r1 (var 0)) (closed2F r2 (var 0))))
    (.m (liftTerm 1 t) (var 0)))
  ws {d} {t} ht := forallF_wellScoped (impF_wellScoped
    (andF_wellScoped (closed0F_wellScoped r0 (wellScoped_var (d := d + 1) (by omega)))
      (andF_wellScoped (closed1F_wellScoped r1 (wellScoped_var (d := d + 1) (by omega)))
        (closed2F_wellScoped r2 (wellScoped_var (d := d + 1) (by omega)))))
    (memF_wellScoped (wellScoped_liftTerm 1 ht) (wellScoped_var (d := d + 1) (by omega))))
  noTr t := by
    apply forallF_noTr
    apply impF_noTr
    · apply andF_noTr
      · exact closed0F_noTr r0 _
      · apply andF_noTr
        · exact closed1F_noTr r1 _
        · exact closed2F_noTr r2 _
    · rfl
  C := 100
  K := (closed0F r0 (var 0)).len + (closed1F r1 (var 0)).len + (closed2F r2 (var 0)).len + 100000
  len t := by
    have hmem := memF_len (liftTerm 1 t) (var 0)
    have hl := liftTerm_len_le 1 t
    have hv := var_len 0
    simp only [forallF_len, impF_len, andF_len, hmem]
    nlinarith
  eval M tr {d} t ha x env v hv := by
    let Ante : ChoraFormula := andF (closed0F r0 (var 0)) (andF (closed1F r1 (var 0)) (closed2F r2 (var 0)))
    let Mconcl : ChoraFormula := .m (liftTerm 1 t) (var 0)
    have hGws : WellScopedChoraTerm (d + 1) (var 0) = true := wellScoped_var (d := d + 1) (by omega)
    have hAnteWS0 : WellScopedChora (d + 1) 0 Ante = true :=
      andF_wellScoped (closed0F_wellScoped r0 hGws)
        (andF_wellScoped (closed1F_wellScoped r1 hGws) (closed2F_wellScoped r2 hGws))
    have himpws : WellScopedChora (d + 1) 0 (impF Ante Mconcl) = true :=
      impF_wellScoped hAnteWS0 (memF_wellScoped (wellScoped_liftTerm 1 ha) hGws)
    have hform : WellScopedChora d 0 (forallF (impF Ante Mconcl)) = true := forallF_wellScoped himpws
    rw [choraEvalWith_proof_irrel M tr (forallF (impF Ante Mconcl)) _ hform x env Fin.elim0]
    rw [forallF_eval M tr (impF Ante Mconcl) hform x env Fin.elim0]
    constructor
    · intro h
      let P : M.Carrier → Prop := fun z => ∃ n : ℕ, z = M.natEmbed n ∧ MinClos012 Base Step1 Step2 n
      let T : HigherObj M.Carrier := ⟨1, ⟨0, P⟩⟩
      have hmemT : ∀ n : ℕ, higherMem M (baseObj M (M.natEmbed n)) T ↔ MinClos012 Base Step1 Step2 n := by
        intro n
        change higherMem M ⟨0, M.natEmbed n⟩ ⟨0 + 1, ⟨0, P⟩⟩ ↔ _
        rw [higherMem_lift]
        constructor
        · rintro ⟨m, hm, hcl⟩
          have hmn : m = n := M.natEmbed_inj hm.symm
          subst hmn
          exact hcl
        · intro hcl
          exact ⟨n, rfl, hcl⟩
      have c0 : ∀ n : ℕ, Base n → higherMem M (baseObj M (M.natEmbed n)) T :=
        fun n hn => (hmemT n).2 (MinClos012.base hn)
      have c1 : ∀ u w : ℕ, Step1 u w → higherMem M (baseObj M (M.natEmbed u)) T →
          higherMem M (baseObj M (M.natEmbed w)) T :=
        fun u w hs hmu => (hmemT w).2 (MinClos012.step1 ((hmemT u).1 hmu) hs)
      have c2 : ∀ u w z : ℕ, Step2 u w z → higherMem M (baseObj M (M.natEmbed u)) T →
          higherMem M (baseObj M (M.natEmbed w)) T → higherMem M (baseObj M (M.natEmbed z)) T :=
        fun u w z hs hmu hmw => (hmemT z).2 (MinClos012.step2 ((hmemT u).1 hmu) ((hmemT w).1 hmw) hs)
      have hvarT : ChoraEvalTerm M (var 0) hGws x (choraPushEnv T env) = T :=
        choraEvalTerm_var_zero M T x env hGws
      have hAnteWS : WellScopedChora (d + 1) 0 Ante = true := ((Bool.and_eq_true _ _).mp himpws).1
      have hA1 : WellScopedChora (d + 1) 0 (andF (closed1F r1 (var 0)) (closed2F r2 (var 0))) = true :=
        ((Bool.and_eq_true _ _).mp hAnteWS).2
      have hC1 : WellScopedChora (d + 1) 0 (closed1F r1 (var 0)) = true := ((Bool.and_eq_true _ _).mp hA1).1
      have hC2 : WellScopedChora (d + 1) 0 (closed2F r2 (var 0)) = true := ((Bool.and_eq_true _ _).mp hA1).2
      have hC0 : WellScopedChora (d + 1) 0 (closed0F r0 (var 0)) = true := ((Bool.and_eq_true _ _).mp hAnteWS).1
      have hT0 : ChoraEvalWith M tr (closed0F r0 (var 0)) hC0 x (choraPushEnv T env) Fin.elim0 := by
        refine (closed0F_eval r0 M tr (var 0) hGws x (choraPushEnv T env)).2 ?_
        intro n hn
        simpa [hvarT] using c0 n hn
      have hT1 : ChoraEvalWith M tr (closed1F r1 (var 0)) hC1 x (choraPushEnv T env) Fin.elim0 := by
        refine (closed1F_eval r1 M tr (var 0) hGws x (choraPushEnv T env)).2 ?_
        intro u w hs hmu
        simpa [hvarT] using c1 u w hs (by simpa [hvarT] using hmu)
      have hT2 : ChoraEvalWith M tr (closed2F r2 (var 0)) hC2 x (choraPushEnv T env) Fin.elim0 := by
        refine (closed2F_eval r2 M tr (var 0) hGws x (choraPushEnv T env)).2 ?_
        intro u w z hs hmu hmw
        simpa [hvarT] using c2 u w z hs (by simpa [hvarT] using hmu) (by simpa [hvarT] using hmw)
      have hAnte : ChoraEvalWith M tr Ante hAnteWS x (choraPushEnv T env) Fin.elim0 := by
        change ChoraEvalWith M tr (andF (closed0F r0 (var 0))
          (andF (closed1F r1 (var 0)) (closed2F r2 (var 0)))) hAnteWS x (choraPushEnv T env) Fin.elim0
        rw [andF_eval, andF_eval]
        exact ⟨hT0, hT1, hT2⟩
      have hTimp : ChoraEvalWith M tr (impF Ante Mconcl) himpws x (choraPushEnv T env) Fin.elim0 := by
        have ht := h T
        exact (choraEvalWith_proof_irrel M tr (impF Ante Mconcl) _ himpws x
          (choraPushEnv T env) Fin.elim0).1 ht
      have hmemE := ((impF_eval M tr Ante Mconcl himpws x (choraPushEnv T env) Fin.elim0).1 hTimp) hAnte
      change higherMem M (ChoraEvalTerm M (liftTerm 1 t) _ x (choraPushEnv T env))
        (ChoraEvalTerm M (var 0) _ x (choraPushEnv T env)) at hmemE
      have hmem : higherMem M (baseObj M (M.natEmbed v)) T := by
        simpa [hvarT, eval_lift1 M t (wellScoped_liftTerm 1 ha) T x env ha, hv] using hmemE
      exact (hmemT v).1 hmem
    · intro hcl T
      change ChoraEvalWith M tr (impF Ante Mconcl) himpws x (choraPushEnv T env) Fin.elim0
      rw [impF_eval M tr Ante Mconcl himpws]
      intro hAnte
      have hAnteWS : WellScopedChora (d + 1) 0 Ante = true := ((Bool.and_eq_true _ _).mp himpws).1
      change ChoraEvalWith M tr Ante hAnteWS x (choraPushEnv T env) Fin.elim0 at hAnte
      rw [andF_eval] at hAnte
      rcases hAnte with ⟨h0, hrest⟩
      rw [andF_eval] at hrest
      rcases hrest with ⟨h1, h2⟩
      have hvarT : ChoraEvalTerm M (var 0) hGws x (choraPushEnv T env) = T :=
        choraEvalTerm_var_zero M T x env hGws
      have c0 : ∀ n : ℕ, Base n → higherMem M (baseObj M (M.natEmbed n)) T := by
        intro n hn
        have := (closed0F_eval r0 M tr (var 0) hGws x (choraPushEnv T env)).1 h0 n hn
        simpa [hvarT] using this
      have c1 : ∀ u w : ℕ, Step1 u w → higherMem M (baseObj M (M.natEmbed u)) T →
          higherMem M (baseObj M (M.natEmbed w)) T := by
        intro u w hs hmu
        have hmu' : higherMem M (baseObj M (M.natEmbed u)) (ChoraEvalTerm M (var 0) hGws x (choraPushEnv T env)) := by
          simpa [hvarT] using hmu
        have hout := (closed1F_eval r1 M tr (var 0) hGws x (choraPushEnv T env)).1 h1 u w hs hmu'
        simpa [hvarT] using hout
      have c2 : ∀ u w z : ℕ, Step2 u w z → higherMem M (baseObj M (M.natEmbed u)) T →
          higherMem M (baseObj M (M.natEmbed w)) T → higherMem M (baseObj M (M.natEmbed z)) T := by
        intro u w z hs hmu hmw
        have hmu' : higherMem M (baseObj M (M.natEmbed u)) (ChoraEvalTerm M (var 0) hGws x (choraPushEnv T env)) := by
          simpa [hvarT] using hmu
        have hmw' : higherMem M (baseObj M (M.natEmbed w)) (ChoraEvalTerm M (var 0) hGws x (choraPushEnv T env)) := by
          simpa [hvarT] using hmw
        have hout := (closed2F_eval r2 M tr (var 0) hGws x (choraPushEnv T env)).1 h2 u w z hs hmu' hmw'
        simpa [hvarT] using hout
      have hmem : higherMem M (baseObj M (M.natEmbed v)) T := by
        have hall : ∀ n : ℕ, MinClos012 Base Step1 Step2 n →
            higherMem M (baseObj M (M.natEmbed n)) T := by
          intro n hn
          refine MinClos012.rec (motive := fun n _ =>
            higherMem M (baseObj M (M.natEmbed n)) T) ?_ ?_ ?_ hn
          · intro u hb
            exact c0 u hb
          · intro u w hprev hs ih
            exact c1 u w hs ih
          · intro u v w hprev1 hprev2 hs ih1 ih2
            exact c2 u v w hs ih1 ih2
        exact hall v hcl
      change higherMem M (ChoraEvalTerm M (liftTerm 1 t) _ x (choraPushEnv T env))
        (ChoraEvalTerm M (var 0) _ x (choraPushEnv T env))
      simpa [hvarT, eval_lift1 M t (wellScoped_liftTerm 1 ha) T x env ha, hv] using hmem
