/-
Copyright (c) 2026 Project Chora. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Project Chora
-/
module

public import Chora.CNFOrdDefLt

/-!
# Object-language normality: rules and structural lemmas

Normality closure rules (V0, V1, V2), the semantic closure predicate, and
the first two rule-evaluation lemmas.
-/

set_option linter.style.longLine false
set_option linter.unusedSimpArgs false
set_option linter.style.multiGoal false
set_option linter.constructorNameAsVariable false
@[expose] public section

universe u

/-! ### Internal normality of CNF trees -/

namespace PreCNF

/-- The Stage 0 normality predicate, under its blueprint name. -/
def valid (x : PreCNF) : Bool := x.IsNF

end PreCNF

def preCnfValidRule0F (S : ChoraTerm) : ChoraFormula :=
  forallF (impF (zeroF (var 0)) (.m (var 0) (liftTerm 1 S)))

def preCnfValidRule1F (S : ChoraTerm) : ChoraFormula :=
  forallF (forallF (forallF (impF
    (andF (stdNatF (var 2)) (andF (.m (var 2) (liftTerm 3 S))
      (andF (zeroF (var 1)) (taggedCodeF_pair (var 2) (var 1) (var 0)))))
    (.m (var 0) (liftTerm 3 S)))))

def preCnfValidRule2F (S : ChoraTerm) : ChoraFormula :=
  forallF (forallF (forallF (forallF (forallF (impF
    (andF (stdNatF (var 4)) (andF (.m (var 4) (liftTerm 5 S))
      (andF (stdNatF (var 3)) (andF (.m (var 3) (liftTerm 5 S))
        (andF (taggedCodeF_pair (var 2) (var 1) (var 3))
          (andF (notF (preCnfLtF (var 4) (var 2)))
            (taggedCodeF_pair (var 4) (var 3) (var 0))))))))
    (.m (var 0) (liftTerm 5 S)))))))

def preCnfValidBodyF (S : ChoraTerm) : ChoraFormula :=
  andF (preCnfValidRule0F S) (andF (preCnfValidRule1F S) (preCnfValidRule2F S))

/-- Object-language internal normality: the least set closed under V0, V1, V2. -/
def preCnfValidF (x : ChoraTerm) : ChoraFormula :=
  andF (stdNatF x) (forallF (impF (preCnfValidBodyF (var 0))
    (.m (liftTerm 1 x) (var 0))))

def PreCnfValidClosed (M : UniverseModel.{u}) (S : HigherObj M.Carrier) : Prop :=
  (∀ z : ℕ, z = 0 → higherMem M (baseObj M (M.natEmbed z)) S) ∧
  (∀ a z0 x : ℕ, z0 = 0 → 1 + Nat.pair a z0 = x →
      higherMem M (baseObj M (M.natEmbed a)) S →
      higherMem M (baseObj M (M.natEmbed x)) S) ∧
  (∀ a b c d x : ℕ, 1 + Nat.pair a b = x → 1 + Nat.pair c d = b →
      ¬ (PreCNF.decode a).lt (PreCNF.decode c) = true →
      higherMem M (baseObj M (M.natEmbed a)) S →
      higherMem M (baseObj M (M.natEmbed b)) S →
      higherMem M (baseObj M (M.natEmbed x)) S)

private theorem preCnfValidRule0F_wellScoped {d : ℕ} {S : ChoraTerm}
    (hS : WellScopedChoraTerm d S = true) :
    WellScopedChora d 0 (preCnfValidRule0F S) = true := by
  unfold preCnfValidRule0F
  apply forallF_wellScoped
  apply impF_wellScoped
  · exact zeroF_wellScoped (wellScoped_var (d := d + 1) (by omega))
  · exact memF_wellScoped (wellScoped_var (d := d + 1) (by omega))
      (wellScoped_liftTerm 1 hS)

private theorem preCnfValidRule1F_wellScoped {d : ℕ} {S : ChoraTerm}
    (hS : WellScopedChoraTerm d S = true) :
    WellScopedChora d 0 (preCnfValidRule1F S) = true := by
  unfold preCnfValidRule1F
  apply forallF_wellScoped; apply forallF_wellScoped; apply forallF_wellScoped
  apply impF_wellScoped
  · apply andF_wellScoped
    · exact stdNatF_wellScoped (wellScoped_var (d := d + 3) (k := 2) (by omega))
    apply andF_wellScoped
    · exact memF_wellScoped (wellScoped_var (d := d + 3) (k := 2) (by omega))
        (wellScoped_liftTerm 3 hS)
    apply andF_wellScoped
    · exact zeroF_wellScoped (wellScoped_var (d := d + 3) (k := 1) (by omega))
    · exact taggedCodeF_pair_wellScoped
        (wellScoped_var (d := d + 3) (k := 2) (by omega))
        (wellScoped_var (d := d + 3) (k := 1) (by omega))
        (wellScoped_var (d := d + 3) (k := 0) (by omega))
  · exact memF_wellScoped (wellScoped_var (d := d + 3) (k := 0) (by omega))
      (wellScoped_liftTerm 3 hS)

private theorem preCnfValidRule2F_wellScoped {d : ℕ} {S : ChoraTerm}
    (hS : WellScopedChoraTerm d S = true) :
    WellScopedChora d 0 (preCnfValidRule2F S) = true := by
  unfold preCnfValidRule2F
  apply forallF_wellScoped; apply forallF_wellScoped; apply forallF_wellScoped
  apply forallF_wellScoped; apply forallF_wellScoped
  apply impF_wellScoped
  · apply andF_wellScoped
    · exact stdNatF_wellScoped (wellScoped_var (d := d + 5) (k := 4) (by omega))
    apply andF_wellScoped
    · exact memF_wellScoped (wellScoped_var (d := d + 5) (k := 4) (by omega))
        (wellScoped_liftTerm 5 hS)
    apply andF_wellScoped
    · exact stdNatF_wellScoped (wellScoped_var (d := d + 5) (k := 3) (by omega))
    apply andF_wellScoped
    · exact memF_wellScoped (wellScoped_var (d := d + 5) (k := 3) (by omega))
        (wellScoped_liftTerm 5 hS)
    apply andF_wellScoped
    · exact taggedCodeF_pair_wellScoped
        (wellScoped_var (d := d + 5) (k := 2) (by omega))
        (wellScoped_var (d := d + 5) (k := 1) (by omega))
        (wellScoped_var (d := d + 5) (k := 3) (by omega))
    apply andF_wellScoped
    · exact notF_wellScoped (preCnfLtF_wellScoped
        (wellScoped_var (d := d + 5) (k := 4) (by omega))
        (wellScoped_var (d := d + 5) (k := 2) (by omega)))
    · exact taggedCodeF_pair_wellScoped
        (wellScoped_var (d := d + 5) (k := 4) (by omega))
        (wellScoped_var (d := d + 5) (k := 3) (by omega))
        (wellScoped_var (d := d + 5) (k := 0) (by omega))
  · exact memF_wellScoped (wellScoped_var (d := d + 5) (k := 0) (by omega))
      (wellScoped_liftTerm 5 hS)

private theorem preCnfValidRule0F_noTr (S : ChoraTerm) :
    noTr (preCnfValidRule0F S) = true := by
  simp [preCnfValidRule0F, forallF, impF, noTr, zeroF_noTr]

private theorem preCnfValidRule1F_noTr (S : ChoraTerm) :
    noTr (preCnfValidRule1F S) = true := by
  simp [preCnfValidRule1F, forallF, impF, andF, noTr, stdNatF_noTr,
    zeroF_noTr, taggedCodeF_pair_noTr]

private theorem preCnfValidRule2F_noTr (S : ChoraTerm) :
    noTr (preCnfValidRule2F S) = true := by
  simp [preCnfValidRule2F, forallF, impF, andF, noTr, stdNatF_noTr,
    taggedCodeF_pair_noTr, preCnfLtF_noTr, notF]

private theorem preCnfValidRule0F_len_le (S : ChoraTerm) :
    (preCnfValidRule0F S).len ≤ 1000000 * ((encodeChoraTerm S).length + 1) := by
  have hz := zeroF_len_le (var 0)
  have hm := memF_len (var 0) (liftTerm 1 S)
  have hl := liftTerm_len_le 1 S
  have h0 := var_len 0
  simp only [preCnfValidRule0F, forallF_len, impF_len]
  omega

private theorem preCnfValidRule1F_len_le (S : ChoraTerm) :
    (preCnfValidRule1F S).len ≤ 20000000 * ((encodeChoraTerm S).length + 1) := by
  have hs := stdNatF_len_le (var 2)
  have hm := memF_len (var 2) (liftTerm 3 S)
  have hz := zeroF_len_le (var 1)
  have ht := taggedCodeF_pair_len_le (var 2) (var 1) (var 0)
  have hm2 := memF_len (var 0) (liftTerm 3 S)
  have hl := liftTerm_len_le 3 S
  have h0 := var_len 0; have h1 := var_len 1; have h2 := var_len 2
  simp only [preCnfValidRule1F, forallF_len, impF_len, andF_len]
  omega

private theorem preCnfValidRule2F_len_le (S : ChoraTerm) :
    (preCnfValidRule2F S).len ≤ 11200000000 + 1000000 * (encodeChoraTerm S).length := by
  have hs4 := stdNatF_len_le (var 4)
  have hm4 := memF_len (var 4) (liftTerm 5 S)
  have hs3 := stdNatF_len_le (var 3)
  have hm3 := memF_len (var 3) (liftTerm 5 S)
  have ht1 := taggedCodeF_pair_len_le (var 2) (var 1) (var 3)
  have hlt := preCnfLtF_len_le (var 4) (var 2)
  have hnot := notF_len (preCnfLtF (var 4) (var 2))
  have ht2 := taggedCodeF_pair_len_le (var 4) (var 3) (var 0)
  have hm2 := memF_len (var 0) (liftTerm 5 S)
  have hl := liftTerm_len_le 5 S
  have h0 := var_len 0; have h1 := var_len 1; have h2 := var_len 2
  have h3 := var_len 3; have h4 := var_len 4
  simp only [preCnfValidRule2F, forallF_len, impF_len, andF_len, hnot]
  omega

private theorem preCnfValidBodyF_wellScoped {d : ℕ} {S : ChoraTerm}
    (hS : WellScopedChoraTerm d S = true) :
    WellScopedChora d 0 (preCnfValidBodyF S) = true := by
  unfold preCnfValidBodyF
  apply andF_wellScoped
  · exact preCnfValidRule0F_wellScoped hS
  apply andF_wellScoped
  · exact preCnfValidRule1F_wellScoped hS
  · exact preCnfValidRule2F_wellScoped hS

private theorem preCnfValidBodyF_noTr (S : ChoraTerm) :
    noTr (preCnfValidBodyF S) = true := by
  simp [preCnfValidBodyF, andF, noTr, preCnfValidRule0F_noTr,
    preCnfValidRule1F_noTr, preCnfValidRule2F_noTr]

private theorem preCnfValidBodyF_len_le (S : ChoraTerm) :
    (preCnfValidBodyF S).len ≤ 11300000000 + 30000000 * (encodeChoraTerm S).length := by
  have h0 := preCnfValidRule0F_len_le S
  have h1 := preCnfValidRule1F_len_le S
  have h2 := preCnfValidRule2F_len_le S
  simp only [preCnfValidBodyF, andF_len]
  omega

theorem preCnfValidF_wellScoped {d : ℕ} {x : ChoraTerm}
    (hx : WellScopedChoraTerm d x = true) :
    WellScopedChora d 0 (preCnfValidF x) = true := by
  unfold preCnfValidF
  apply andF_wellScoped
  · exact stdNatF_wellScoped hx
  apply forallF_wellScoped
  apply impF_wellScoped
  · exact preCnfValidBodyF_wellScoped (wellScoped_var (d := d + 1) (by omega))
  · exact memF_wellScoped (wellScoped_liftTerm 1 hx)
      (wellScoped_var (d := d + 1) (by omega))

theorem preCnfValidF_noTr (x : ChoraTerm) : noTr (preCnfValidF x) = true := by
  simp [preCnfValidF, andF, forallF, impF, noTr, stdNatF_noTr,
    preCnfValidBodyF_noTr]

theorem preCnfValidF_len_le (x : ChoraTerm) :
    (preCnfValidF x).len ≤ 11400000000 + 1000000 * (encodeChoraTerm x).length := by
  have hs := stdNatF_len_le x
  have hb := preCnfValidBodyF_len_le (var 0)
  have hm := memF_len (liftTerm 1 x) (var 0)
  have hl := liftTerm_len_le 1 x
  have h0 := var_len 0
  simp only [preCnfValidF, andF_len, forallF_len, impF_len, hb]
  omega

theorem preCnfValidRule0F_eval (M : UniverseModel.{u})
    (trPred : HigherObj M.Carrier → HigherObj M.Carrier → Prop) {d : ℕ}
    (S : ChoraTerm) (hS : WellScopedChoraTerm d S = true)
    (h : WellScopedChora d 0 (preCnfValidRule0F S) = true)
    (pt : HigherObj M.Carrier) (env : Fin d → HigherObj M.Carrier)
    (cEnv : Fin 0 → MetaClass M.Carrier) :
    ChoraEvalWith M trPred (preCnfValidRule0F S) h pt env cEnv ↔
      ∀ z : ℕ, z = 0 →
        higherMem M (baseObj M (M.natEmbed z)) (ChoraEvalTerm M S hS pt env) := by
  let body : ChoraFormula := impF (zeroF (var 0)) (.m (var 0) (liftTerm 1 S))
  have h' : WellScopedChora d 0 (forallF body) = true := by
    simpa only [preCnfValidRule0F, body] using h
  rw [choraEvalWith_proof_irrel M trPred (preCnfValidRule0F S) h h' pt env cEnv]
  delta preCnfValidRule0F
  have h1 : WellScopedChora (d + 1) 0 body = true := h'
  change ChoraEvalWith M trPred (forallF body) h' pt env cEnv ↔ _
  rw [forallF_eval_canon2 M trPred body h' h1]
  simp only [body, impF_eval M trPred, zeroF_eval_auto M trPred (var 0),
    choraEvalTerm_var_zero, choraEvalTerm_liftTerm_succ,
    choraEvalTerm_liftTerm_zero_auto]
  simp only [ChoraEvalWith, choraEvalTerm_var_zero,
    choraEvalTerm_liftTerm_succ, choraEvalTerm_liftTerm_zero_auto]
  constructor
  · intro H z hz
    subst hz
    exact H (baseObj M (M.natEmbed 0)) rfl
  · intro H y hy
    rw [hy]
    exact H 0 rfl

theorem preCnfValidRule1F_eval (M : UniverseModel.{u})
    (trPred : HigherObj M.Carrier → HigherObj M.Carrier → Prop) {d : ℕ}
    (S : ChoraTerm) (hS : WellScopedChoraTerm d S = true)
    (h : WellScopedChora d 0 (preCnfValidRule1F S) = true)
    (pt : HigherObj M.Carrier) (env : Fin d → HigherObj M.Carrier)
    (cEnv : Fin 0 → MetaClass M.Carrier) :
    ChoraEvalWith M trPred (preCnfValidRule1F S) h pt env cEnv ↔
      ∀ a z0 x : ℕ, z0 = 0 → 1 + Nat.pair a z0 = x →
        higherMem M (baseObj M (M.natEmbed a)) (ChoraEvalTerm M S hS pt env) →
        higherMem M (baseObj M (M.natEmbed x)) (ChoraEvalTerm M S hS pt env) := by
  let body : ChoraFormula := impF
    (andF (stdNatF (var 2)) (andF (.m (var 2) (liftTerm 3 S))
      (andF (zeroF (var 1)) (taggedCodeF_pair (var 2) (var 1) (var 0)))))
    (.m (var 0) (liftTerm 3 S))
  have h' : WellScopedChora d 0 (forallF (forallF (forallF body))) = true := by
    simpa only [preCnfValidRule1F, body] using h
  rw [choraEvalWith_proof_irrel M trPred (preCnfValidRule1F S) h h' pt env cEnv]
  delta preCnfValidRule1F
  have h1 : WellScopedChora (d + 1) 0 (forallF (forallF body)) = true := h'
  have h2 : WellScopedChora (d + 2) 0 (forallF body) = true := h1
  have h3 : WellScopedChora (d + 3) 0 body = true := h2
  change ChoraEvalWith M trPred (forallF (forallF (forallF body))) h' pt env cEnv ↔ _
  simp only [forallF_eval_canon2 M trPred (forallF (forallF body)) h' h1,
    forallF_eval_canon2 M trPred (forallF body) h1 h2,
    forallF_eval_canon2 M trPred body h2 h3]
  simp only [body, impF_eval M trPred, andF_eval M trPred,
    stdNatF_eval_auto M trPred (var 2), zeroF_eval_auto M trPred (var 1),
    taggedCodeF_pair_eval_exists M trPred (var 2) (var 1) (var 0)
      (wellScoped_var (d := d + 3) (k := 2) (by omega))
      (wellScoped_var (d := d + 3) (k := 1) (by omega))
      (wellScoped_var (d := d + 3) (k := 0) (by omega)),
    choraEvalTerm_var_zero, choraEvalTerm_var_succ_auto,
    choraEvalTerm_liftTerm_succ, choraEvalTerm_liftTerm_zero_auto]
  simp only [ChoraEvalWith, choraEvalTerm_var_zero, choraEvalTerm_var_succ_auto,
    choraEvalTerm_liftTerm_succ, choraEvalTerm_liftTerm_zero_auto]
  constructor
  · intro H a z0 x hz hx hma
    subst hz
    refine H (baseObj M (M.natEmbed a)) (baseObj M (M.natEmbed 0))
      (baseObj M (M.natEmbed x)) ⟨⟨a, rfl⟩, hma, rfl, ⟨a, 0, x, rfl, rfl, rfl, hx.symm⟩⟩
  · intro H y y1 y2 hante
    rcases hante with ⟨hstd, hmem, hy1, htag⟩
    rcases hstd with ⟨k, hk⟩
    rcases htag with ⟨av, bv, rv, hav, hbv, hy2, hrv⟩
    have hk_eq : k = av := M.natEmbed_inj (baseObj_injective M (hk.symm.trans hav))
    have hbv0 : bv = 0 := M.natEmbed_inj (baseObj_injective M (hbv.symm.trans hy1))
    subst hbv0
    have hmem' : higherMem M (baseObj M (M.natEmbed av))
        (ChoraEvalTerm M S hS pt env) := by
      simpa [hk, hk_eq] using hmem
    have hres := H av 0 rv rfl hrv.symm hmem'
    rw [hy2]
    exact hres
