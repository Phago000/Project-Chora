/-
Copyright (c) 2026 Project Chora. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Project Chora
-/
module

public import Chora.LNGNAstCode

/-!
# Well-formed LNGN formulas with exact encoded length

The five structural closure rules for equality, membership, negation,
conjunction and universal quantification are coded by a closed `Order1`
relation, together with the plug-in closed-length bound formula.
-/

set_option linter.style.longLine false
set_option linter.unusedSimpArgs false
set_option linter.style.multiGoal false
@[expose] public section

universe u

/-- Construct `1 + pair tag (pair a b)`. -/
def lngnPairCodeF (tag : ℕ) (a b res : ChoraTerm) : ChoraFormula :=
  existsF (andF (natPairF (liftTerm 1 a) (liftTerm 1 b) (var 0))
    (taggedCodeF tag (var 0) (liftTerm 1 res)))

/-- Equality constructor rule. -/
def lngnFormRuleEF (S : ChoraTerm) : ChoraFormula :=
  forallF (forallF (forallF (forallF (forallF
    (impF (andF (wLngnTermF (var 4) (var 2) (var 1))
      (wLngnTermF (var 3) (var 2) (var 0)))
      (existsF (existsF (existsF
        (andF (lngnPairCodeF 0 (var 7) (var 6) (var 2))
          (andF (addF (var 4) (var 3) (var 1))
            (andF (succF (var 1) (var 0))
              (lngnTripleMemF (var 2) (var 5) (var 0) (liftTerm 8 S)))))))))))))

/-- Membership constructor rule. -/
def lngnFormRuleMF (S : ChoraTerm) : ChoraFormula :=
  forallF (forallF (forallF (forallF (forallF
    (impF (andF (wLngnTermF (var 4) (var 2) (var 1))
      (wLngnTermF (var 3) (var 2) (var 0)))
      (existsF (existsF (existsF
        (andF (lngnPairCodeF 1 (var 7) (var 6) (var 2))
          (andF (addF (var 4) (var 3) (var 1))
            (andF (succF (var 1) (var 0))
              (lngnTripleMemF (var 2) (var 5) (var 0) (liftTerm 8 S)))))))))))))

/-- Negation rule. -/
def lngnFormRuleNF (S : ChoraTerm) : ChoraFormula :=
  forallF (forallF (forallF
    (impF (lngnTripleMemF (var 2) (var 1) (var 0) (liftTerm 3 S))
      (existsF (existsF
        (andF (taggedCodeF 2 (var 4) (var 1))
          (andF (succF (var 2) (var 0))
            (lngnTripleMemF (var 1) (var 3) (var 0) (liftTerm 5 S)))))))))

/-- Conjunction rule. -/
def lngnFormRuleCF (S : ChoraTerm) : ChoraFormula :=
  forallF (forallF (forallF (forallF (forallF
    (impF (andF (lngnTripleMemF (var 4) (var 2) (var 1) (liftTerm 5 S))
      (lngnTripleMemF (var 3) (var 2) (var 0) (liftTerm 5 S)))
      (existsF (existsF (existsF
        (andF (lngnPairCodeF 3 (var 7) (var 6) (var 2))
          (andF (addF (var 4) (var 3) (var 1))
            (andF (succF (var 1) (var 0))
              (lngnTripleMemF (var 2) (var 5) (var 0) (liftTerm 8 S)))))))))))))

/-- Universal-quantifier rule. -/
def lngnFormRuleQF (S : ChoraTerm) : ChoraFormula :=
  forallF (forallF (forallF
    (impF
      (existsF (andF (stdNatF (var 2))
        (andF (succF (var 2) (var 0))
          (lngnTripleMemF (var 3) (var 0) (var 1) (liftTerm 4 S)))))
      (existsF (existsF
        (andF (taggedCodeF 4 (var 4) (var 1))
          (andF (succF (var 2) (var 0))
            (lngnTripleMemF (var 1) (var 3) (var 0) (liftTerm 5 S)))))))))

/-- The least closed relation of well-scoped LNGN formulas with exact lengths. -/
def wLngnFormF (c d l : ChoraTerm) : ChoraFormula :=
  andF (stdNatF c) (andF (stdNatF d) (andF (stdNatF l)
    (forallF (impF
      (andF (lngnFormRuleEF (var 0))
        (andF (lngnFormRuleMF (var 0))
          (andF (lngnFormRuleNF (var 0))
            (andF (lngnFormRuleCF (var 0)) (lngnFormRuleQF (var 0))))))
      (existsF (andF (code3F (liftTerm 2 c) (liftTerm 2 d) (liftTerm 2 l) (var 0))
        (.m (var 0) (var 1))))))))

/-- The plug-in closed LNGN formula length bound. -/
def lngnClosedLenLeF (c n : ChoraTerm) : ChoraFormula :=
  andF (stdNatF c) (andF (stdNatF n)
    (existsF (existsF (andF (zeroF (var 1))
      (andF (stdNatF (var 0))
        (andF (natLeF (var 0) (liftTerm 2 n))
          (wLngnFormF (liftTerm 2 c) (var 1) (var 0))))))))

/-- Semantic closure rule for equality constructors. -/
def LngnFormClosedE (M : UniverseModel.{u}) (S : HigherObj M.Carrier) : Prop :=
  ∀ (c1 c2 d l1 l2 : ℕ),
    (∃ t1 : LNGNTerm, WellScopedTerm d t1 = true ∧ c1 = lngnAstTerm t1 ∧
      l1 = (encodeTerm t1).length) →
    (∃ t2 : LNGNTerm, WellScopedTerm d t2 = true ∧ c2 = lngnAstTerm t2 ∧
      l2 = (encodeTerm t2).length) →
    higherMem M (baseObj M (M.natEmbed
      (code3 (1 + Nat.pair 0 (Nat.pair c1 c2)) d (l1 + l2 + 1)))) S

def LngnFormClosedM (M : UniverseModel.{u}) (S : HigherObj M.Carrier) : Prop :=
  ∀ (c1 c2 d l1 l2 : ℕ),
    (∃ t1 : LNGNTerm, WellScopedTerm d t1 = true ∧ c1 = lngnAstTerm t1 ∧
      l1 = (encodeTerm t1).length) →
    (∃ t2 : LNGNTerm, WellScopedTerm d t2 = true ∧ c2 = lngnAstTerm t2 ∧
      l2 = (encodeTerm t2).length) →
    higherMem M (baseObj M (M.natEmbed
      (code3 (1 + Nat.pair 1 (Nat.pair c1 c2)) d (l1 + l2 + 1)))) S

def LngnFormClosedN (M : UniverseModel.{u}) (S : HigherObj M.Carrier) : Prop :=
  ∀ c d l : ℕ, higherMem M (baseObj M (M.natEmbed (code3 c d l))) S →
    higherMem M (baseObj M (M.natEmbed (code3 (1 + Nat.pair 2 c) d (l + 1)))) S

def LngnFormClosedC (M : UniverseModel.{u}) (S : HigherObj M.Carrier) : Prop :=
  ∀ c1 c2 d l1 l2 : ℕ,
    higherMem M (baseObj M (M.natEmbed (code3 c1 d l1))) S →
    higherMem M (baseObj M (M.natEmbed (code3 c2 d l2))) S →
    higherMem M (baseObj M (M.natEmbed
      (code3 (1 + Nat.pair 3 (Nat.pair c1 c2)) d (l1 + l2 + 1)))) S

def LngnFormClosedQ (M : UniverseModel.{u}) (S : HigherObj M.Carrier) : Prop :=
  ∀ c d l : ℕ,
    higherMem M (baseObj M (M.natEmbed (code3 c (d + 1) l))) S →
    higherMem M (baseObj M (M.natEmbed (code3 (1 + Nat.pair 4 c) d (l + 1)))) S

def LngnFormClosed (M : UniverseModel.{u}) (S : HigherObj M.Carrier) : Prop :=
  LngnFormClosedE M S ∧ LngnFormClosedM M S ∧ LngnFormClosedN M S ∧
    LngnFormClosedC M S ∧ LngnFormClosedQ M S

private theorem lngnPairCodeF_wellScoped {d : ℕ} {tag : ℕ} {a b res : ChoraTerm}
    (ha : WellScopedChoraTerm d a = true) (hb : WellScopedChoraTerm d b = true)
    (hr : WellScopedChoraTerm d res = true) :
    WellScopedChora d 0 (lngnPairCodeF tag a b res) = true := by
  unfold lngnPairCodeF
  apply existsF_wellScoped
  apply andF_wellScoped
  · exact natPairF_wellScoped (wellScoped_liftTerm 1 ha) (wellScoped_liftTerm 1 hb)
      (wellScoped_var (d := d + 1) (by omega))
  · exact taggedCodeF_wellScoped (tag := tag) (wellScoped_var (d := d + 1) (by omega))
      (wellScoped_liftTerm 1 hr)

private theorem lngnPairCodeF_noTr (tag : ℕ) (a b res : ChoraTerm) :
    noTr (lngnPairCodeF tag a b res) = true := by
  simp [lngnPairCodeF, existsF, andF, noTr, natPairF_noTr, taggedCodeF_noTr]

private theorem lngnPairCodeF_len_le (tag : ℕ) (a b res : ChoraTerm) :
    (lngnPairCodeF tag a b res).len ≤ 1000000 *
      ((encodeChoraTerm a).length + (encodeChoraTerm b).length +
        (encodeChoraTerm res).length) + 1000 * tag + 20000000 := by
  have hn := natPairF_len_le (liftTerm 1 a) (liftTerm 1 b) (var 0)
  have ht := taggedCodeF_len_le tag (var 0) (liftTerm 1 res)
  have ha := liftTerm_len_le 1 a; have hb := liftTerm_len_le 1 b
  have hr := liftTerm_len_le 1 res; have h0 := var_len 0
  simp only [lngnPairCodeF, existsF_len, andF_len]
  omega

private theorem lngnPairCodeF_eval (M : UniverseModel.{u})
    (trPred : HigherObj M.Carrier → HigherObj M.Carrier → Prop) {d : ℕ} (tag : ℕ)
    (a b res : ChoraTerm) (ha : WellScopedChoraTerm d a = true)
    (hb : WellScopedChoraTerm d b = true) (hr : WellScopedChoraTerm d res = true)
    (h : WellScopedChora d 0 (lngnPairCodeF tag a b res) = true)
    (x : HigherObj M.Carrier) (env : Fin d → HigherObj M.Carrier)
    (cEnv : Fin 0 → MetaClass M.Carrier) :
    ChoraEvalWith M trPred (lngnPairCodeF tag a b res) h x env cEnv ↔
      ∃ av bv rv : ℕ,
        ChoraEvalTerm M a ha x env = baseObj M (M.natEmbed av) ∧
        ChoraEvalTerm M b hb x env = baseObj M (M.natEmbed bv) ∧
        ChoraEvalTerm M res hr x env = baseObj M (M.natEmbed rv) ∧
        rv = 1 + Nat.pair tag (Nat.pair av bv) := by
  have h' : WellScopedChora d 0
      (existsF (andF (natPairF (liftTerm 1 a) (liftTerm 1 b) (var 0))
        (taggedCodeF tag (var 0) (liftTerm 1 res)))) = true := by
    simpa only [lngnPairCodeF] using h
  rw [choraEvalWith_proof_irrel M trPred (lngnPairCodeF tag a b res) h h' x env cEnv]
  unfold lngnPairCodeF
  have hBody : WellScopedChora (d + 1) 0
      (andF (natPairF (liftTerm 1 a) (liftTerm 1 b) (var 0))
        (taggedCodeF tag (var 0) (liftTerm 1 res))) = true := wf_existsF_body h'
  rw [existsF_eval_canon M trPred _ h' hBody x env cEnv]
  have hA : WellScopedChora (d + 1) 0
      (natPairF (liftTerm 1 a) (liftTerm 1 b) (var 0)) = true := wf_andF_left hBody
  have hB : WellScopedChora (d + 1) 0
      (taggedCodeF tag (var 0) (liftTerm 1 res)) = true := wf_andF_right hBody
  simp only [andF_eval_canon M trPred _ _ hBody hA hB]
  simp only [natPairF_eval M trPred (liftTerm 1 a) (liftTerm 1 b) (var 0)
      (wellScoped_liftTerm 1 ha) (wellScoped_liftTerm 1 hb)
      (wellScoped_var (d := d + 1) (by omega)) hA,
    taggedCodeF_eval M trPred tag (var 0) (liftTerm 1 res)
      (wellScoped_var (d := d + 1) (by omega)) (wellScoped_liftTerm 1 hr) hB]
  simp only [choraEvalTerm_var_zero, choraEvalTerm_liftTerm_succ,
    choraEvalTerm_liftTerm_zero_auto,
    choraEvalTerm_proof_irrel M d a _ ha, choraEvalTerm_proof_irrel M d b _ hb,
    choraEvalTerm_proof_irrel M d res _ hr]
  constructor
  · rintro ⟨y, ⟨av, bv, q, ha', hb', hyq, hpq⟩, ⟨pv, rv, hyv, hr', hrv⟩⟩
    have hq : q = pv := M.natEmbed_inj (baseObj_injective M (hyq.symm.trans hyv))
    exact ⟨av, bv, rv, ha', hb', hr', by simpa [hpq, hq] using hrv⟩
  · rintro ⟨av, bv, rv, ha', hb', hr', hrv⟩
    refine ⟨baseObj M (M.natEmbed (Nat.pair av bv)), ?_, ?_⟩
    · exact ⟨av, bv, Nat.pair av bv, ha', hb', rfl, rfl⟩
    · exact ⟨Nat.pair av bv, rv, rfl, hr', hrv⟩

private theorem lngnFormRuleEF_wellScoped {d : ℕ} {S : ChoraTerm}
    (hS : WellScopedChoraTerm d S = true) :
    WellScopedChora d 0 (lngnFormRuleEF S) = true := by
  unfold lngnFormRuleEF
  apply forallF_wellScoped; apply forallF_wellScoped; apply forallF_wellScoped
  apply forallF_wellScoped; apply forallF_wellScoped
  apply impF_wellScoped
  · apply andF_wellScoped
    · exact wLngnTermF_wellScoped (wellScoped_var (d := d + 5) (k := 4) (by omega))
        (wellScoped_var (d := d + 5) (k := 2) (by omega))
        (wellScoped_var (d := d + 5) (k := 1) (by omega))
    · exact wLngnTermF_wellScoped (wellScoped_var (d := d + 5) (k := 3) (by omega))
        (wellScoped_var (d := d + 5) (k := 2) (by omega))
        (wellScoped_var (d := d + 5) (by omega))
  · apply existsF_wellScoped; apply existsF_wellScoped; apply existsF_wellScoped
    apply andF_wellScoped
    · exact lngnPairCodeF_wellScoped (tag := 0)
        (wellScoped_var (d := d + 8) (k := 7) (by omega))
        (wellScoped_var (d := d + 8) (k := 6) (by omega))
        (wellScoped_var (d := d + 8) (k := 2) (by omega))
    apply andF_wellScoped
    · exact addF_wellScoped (wellScoped_var (d := d + 8) (k := 4) (by omega))
        (wellScoped_var (d := d + 8) (k := 3) (by omega))
        (wellScoped_var (d := d + 8) (k := 1) (by omega))
    apply andF_wellScoped
    · exact succF_wellScoped (wellScoped_var (d := d + 8) (k := 1) (by omega))
        (wellScoped_var (d := d + 8) (by omega))
    · exact lngnTripleMemF_wellScoped (wellScoped_var (d := d + 8) (k := 2) (by omega))
        (wellScoped_var (d := d + 8) (k := 5) (by omega))
        (wellScoped_var (d := d + 8) (by omega)) (wellScoped_liftTerm 8 hS)

private theorem lngnFormRuleEF_noTr (S : ChoraTerm) :
    noTr (lngnFormRuleEF S) = true := by
  simp [lngnFormRuleEF, forallF, impF, andF, existsF, noTr, wLngnTermF_noTr,
    lngnPairCodeF_noTr, addF_noTr, succF_noTr, lngnTripleMemF_noTr]

private theorem lngnFormRuleEF_len_le (S : ChoraTerm) :
    (lngnFormRuleEF S).len ≤ 100000000 * (encodeChoraTerm S).length + 10000000000 := by
  have h1 := wLngnTermF_len_le (var 4) (var 2) (var 1)
  have h2 := wLngnTermF_len_le (var 3) (var 2) (var 0)
  have h3 := lngnPairCodeF_len_le 0 (var 7) (var 6) (var 2)
  have h4 := addF_len_le (var 4) (var 3) (var 1)
  have h5 := succF_len_le (var 1) (var 0)
  have h6 := lngnTripleMemF_len_le (var 2) (var 5) (var 0) (liftTerm 8 S)
  have hS := liftTerm_len_le 8 S
  have v0 := var_len 0; have v1 := var_len 1; have v2 := var_len 2
  have v3 := var_len 3; have v4 := var_len 4; have v5 := var_len 5
  have v6 := var_len 6; have v7 := var_len 7
  simp only [lngnFormRuleEF, forallF_len, impF_len, andF_len, existsF_len]
  omega

private theorem lngnFormRuleMF_wellScoped {d : ℕ} {S : ChoraTerm}
    (hS : WellScopedChoraTerm d S = true) :
    WellScopedChora d 0 (lngnFormRuleMF S) = true := by
  unfold lngnFormRuleMF
  apply forallF_wellScoped; apply forallF_wellScoped; apply forallF_wellScoped
  apply forallF_wellScoped; apply forallF_wellScoped
  apply impF_wellScoped
  · apply andF_wellScoped
    · exact wLngnTermF_wellScoped (wellScoped_var (d := d + 5) (k := 4) (by omega))
        (wellScoped_var (d := d + 5) (k := 2) (by omega))
        (wellScoped_var (d := d + 5) (k := 1) (by omega))
    · exact wLngnTermF_wellScoped (wellScoped_var (d := d + 5) (k := 3) (by omega))
        (wellScoped_var (d := d + 5) (k := 2) (by omega))
        (wellScoped_var (d := d + 5) (by omega))
  · apply existsF_wellScoped; apply existsF_wellScoped; apply existsF_wellScoped
    apply andF_wellScoped
    · exact lngnPairCodeF_wellScoped (tag := 1)
        (wellScoped_var (d := d + 8) (k := 7) (by omega))
        (wellScoped_var (d := d + 8) (k := 6) (by omega))
        (wellScoped_var (d := d + 8) (k := 2) (by omega))
    apply andF_wellScoped
    · exact addF_wellScoped (wellScoped_var (d := d + 8) (k := 4) (by omega))
        (wellScoped_var (d := d + 8) (k := 3) (by omega))
        (wellScoped_var (d := d + 8) (k := 1) (by omega))
    apply andF_wellScoped
    · exact succF_wellScoped (wellScoped_var (d := d + 8) (k := 1) (by omega))
        (wellScoped_var (d := d + 8) (by omega))
    · exact lngnTripleMemF_wellScoped (wellScoped_var (d := d + 8) (k := 2) (by omega))
        (wellScoped_var (d := d + 8) (k := 5) (by omega))
        (wellScoped_var (d := d + 8) (by omega)) (wellScoped_liftTerm 8 hS)

private theorem lngnFormRuleMF_noTr (S : ChoraTerm) :
    noTr (lngnFormRuleMF S) = true := by
  simp [lngnFormRuleMF, forallF, impF, andF, existsF, noTr, wLngnTermF_noTr,
    lngnPairCodeF_noTr, addF_noTr, succF_noTr, lngnTripleMemF_noTr]

private theorem lngnFormRuleMF_len_le (S : ChoraTerm) :
    (lngnFormRuleMF S).len ≤ 100000000 * (encodeChoraTerm S).length + 10000000000 := by
  have h1 := wLngnTermF_len_le (var 4) (var 2) (var 1)
  have h2 := wLngnTermF_len_le (var 3) (var 2) (var 0)
  have h3 := lngnPairCodeF_len_le 1 (var 7) (var 6) (var 2)
  have h4 := addF_len_le (var 4) (var 3) (var 1)
  have h5 := succF_len_le (var 1) (var 0)
  have h6 := lngnTripleMemF_len_le (var 2) (var 5) (var 0) (liftTerm 8 S)
  have hS := liftTerm_len_le 8 S
  have v0 := var_len 0; have v1 := var_len 1; have v2 := var_len 2
  have v3 := var_len 3; have v4 := var_len 4; have v5 := var_len 5
  have v6 := var_len 6; have v7 := var_len 7
  simp only [lngnFormRuleMF, forallF_len, impF_len, andF_len, existsF_len]
  omega

private theorem lngnFormRuleNF_wellScoped {d : ℕ} {S : ChoraTerm}
    (hS : WellScopedChoraTerm d S = true) :
    WellScopedChora d 0 (lngnFormRuleNF S) = true := by
  unfold lngnFormRuleNF
  apply forallF_wellScoped; apply forallF_wellScoped; apply forallF_wellScoped
  apply impF_wellScoped
  · exact lngnTripleMemF_wellScoped (wellScoped_var (d := d + 3) (k := 2) (by omega))
      (wellScoped_var (d := d + 3) (k := 1) (by omega))
      (wellScoped_var (d := d + 3) (by omega)) (wellScoped_liftTerm 3 hS)
  apply existsF_wellScoped; apply existsF_wellScoped
  apply andF_wellScoped
  · exact taggedCodeF_wellScoped (tag := 2)
      (wellScoped_var (d := d + 5) (k := 4) (by omega))
      (wellScoped_var (d := d + 5) (k := 1) (by omega))
  apply andF_wellScoped
  · exact succF_wellScoped (wellScoped_var (d := d + 5) (k := 2) (by omega))
      (wellScoped_var (d := d + 5) (by omega))
  · exact lngnTripleMemF_wellScoped (wellScoped_var (d := d + 5) (k := 1) (by omega))
      (wellScoped_var (d := d + 5) (k := 3) (by omega))
      (wellScoped_var (d := d + 5) (by omega)) (wellScoped_liftTerm 5 hS)

private theorem lngnFormRuleNF_noTr (S : ChoraTerm) :
    noTr (lngnFormRuleNF S) = true := by
  simp [lngnFormRuleNF, forallF, impF, andF, existsF, noTr,
    lngnTripleMemF_noTr, taggedCodeF_noTr, succF_noTr]

private theorem lngnFormRuleNF_len_le (S : ChoraTerm) :
    (lngnFormRuleNF S).len ≤ 10000000 * (encodeChoraTerm S).length + 100000000 := by
  have h1 := lngnTripleMemF_len_le (var 2) (var 1) (var 0) (liftTerm 3 S)
  have h2 := taggedCodeF_len_le 2 (var 4) (var 1)
  have h3 := succF_len_le (var 2) (var 0)
  have h4 := lngnTripleMemF_len_le (var 1) (var 3) (var 0) (liftTerm 5 S)
  have hS3 := liftTerm_len_le 3 S; have hS5 := liftTerm_len_le 5 S
  have v0 := var_len 0; have v1 := var_len 1; have v2 := var_len 2
  have v3 := var_len 3; have v4 := var_len 4
  simp only [lngnFormRuleNF, forallF_len, impF_len, andF_len, existsF_len]
  omega

private theorem lngnFormRuleCF_wellScoped {d : ℕ} {S : ChoraTerm}
    (hS : WellScopedChoraTerm d S = true) :
    WellScopedChora d 0 (lngnFormRuleCF S) = true := by
  unfold lngnFormRuleCF
  apply forallF_wellScoped; apply forallF_wellScoped; apply forallF_wellScoped
  apply forallF_wellScoped; apply forallF_wellScoped
  apply impF_wellScoped
  · apply andF_wellScoped
    · exact lngnTripleMemF_wellScoped (wellScoped_var (d := d + 5) (k := 4) (by omega))
        (wellScoped_var (d := d + 5) (k := 2) (by omega))
        (wellScoped_var (d := d + 5) (k := 1) (by omega)) (wellScoped_liftTerm 5 hS)
    · exact lngnTripleMemF_wellScoped (wellScoped_var (d := d + 5) (k := 3) (by omega))
        (wellScoped_var (d := d + 5) (k := 2) (by omega))
        (wellScoped_var (d := d + 5) (by omega)) (wellScoped_liftTerm 5 hS)
  apply existsF_wellScoped; apply existsF_wellScoped; apply existsF_wellScoped
  apply andF_wellScoped
  · exact lngnPairCodeF_wellScoped (tag := 3)
      (wellScoped_var (d := d + 8) (k := 7) (by omega))
      (wellScoped_var (d := d + 8) (k := 6) (by omega))
      (wellScoped_var (d := d + 8) (k := 2) (by omega))
  apply andF_wellScoped
  · exact addF_wellScoped (wellScoped_var (d := d + 8) (k := 4) (by omega))
      (wellScoped_var (d := d + 8) (k := 3) (by omega))
      (wellScoped_var (d := d + 8) (k := 1) (by omega))
  apply andF_wellScoped
  · exact succF_wellScoped (wellScoped_var (d := d + 8) (k := 1) (by omega))
      (wellScoped_var (d := d + 8) (by omega))
  · exact lngnTripleMemF_wellScoped (wellScoped_var (d := d + 8) (k := 2) (by omega))
      (wellScoped_var (d := d + 8) (k := 5) (by omega))
      (wellScoped_var (d := d + 8) (by omega)) (wellScoped_liftTerm 8 hS)

private theorem lngnFormRuleCF_noTr (S : ChoraTerm) :
    noTr (lngnFormRuleCF S) = true := by
  simp [lngnFormRuleCF, forallF, impF, andF, existsF, noTr,
    lngnTripleMemF_noTr, lngnPairCodeF_noTr, addF_noTr, succF_noTr]

private theorem lngnFormRuleCF_len_le (S : ChoraTerm) :
    (lngnFormRuleCF S).len ≤ 100000000 * (encodeChoraTerm S).length + 10000000000 := by
  have h1 := lngnTripleMemF_len_le (var 4) (var 2) (var 1) (liftTerm 5 S)
  have h2 := lngnTripleMemF_len_le (var 3) (var 2) (var 0) (liftTerm 5 S)
  have h3 := lngnPairCodeF_len_le 3 (var 7) (var 6) (var 2)
  have h4 := addF_len_le (var 4) (var 3) (var 1)
  have h5 := succF_len_le (var 1) (var 0)
  have h6 := lngnTripleMemF_len_le (var 2) (var 5) (var 0) (liftTerm 8 S)
  have hS5 := liftTerm_len_le 5 S; have hS8 := liftTerm_len_le 8 S
  have v0 := var_len 0; have v1 := var_len 1; have v2 := var_len 2
  have v3 := var_len 3; have v4 := var_len 4; have v5 := var_len 5
  have v6 := var_len 6; have v7 := var_len 7
  simp only [lngnFormRuleCF, forallF_len, impF_len, andF_len, existsF_len]
  omega

private theorem lngnFormRuleQF_wellScoped {d : ℕ} {S : ChoraTerm}
    (hS : WellScopedChoraTerm d S = true) :
    WellScopedChora d 0 (lngnFormRuleQF S) = true := by
  unfold lngnFormRuleQF
  apply forallF_wellScoped; apply forallF_wellScoped; apply forallF_wellScoped
  apply impF_wellScoped
  · apply existsF_wellScoped
    apply andF_wellScoped
    · exact stdNatF_wellScoped (wellScoped_var (d := d + 4) (k := 2) (by omega))
    apply andF_wellScoped
    · exact succF_wellScoped (wellScoped_var (d := d + 4) (k := 2) (by omega))
        (wellScoped_var (d := d + 4) (by omega))
    · exact lngnTripleMemF_wellScoped (wellScoped_var (d := d + 4) (k := 3) (by omega))
        (wellScoped_var (d := d + 4) (by omega))
        (wellScoped_var (d := d + 4) (k := 1) (by omega)) (wellScoped_liftTerm 4 hS)
  apply existsF_wellScoped; apply existsF_wellScoped
  apply andF_wellScoped
  · exact taggedCodeF_wellScoped (tag := 4)
      (wellScoped_var (d := d + 5) (k := 4) (by omega))
      (wellScoped_var (d := d + 5) (k := 1) (by omega))
  apply andF_wellScoped
  · exact succF_wellScoped (wellScoped_var (d := d + 5) (k := 2) (by omega))
      (wellScoped_var (d := d + 5) (by omega))
  · exact lngnTripleMemF_wellScoped (wellScoped_var (d := d + 5) (k := 1) (by omega))
      (wellScoped_var (d := d + 5) (k := 3) (by omega))
      (wellScoped_var (d := d + 5) (by omega)) (wellScoped_liftTerm 5 hS)

private theorem lngnFormRuleQF_noTr (S : ChoraTerm) :
    noTr (lngnFormRuleQF S) = true := by
  simp [lngnFormRuleQF, forallF, impF, andF, existsF, noTr,
    stdNatF_noTr, succF_noTr, lngnTripleMemF_noTr, taggedCodeF_noTr]

private theorem lngnFormRuleQF_len_le (S : ChoraTerm) :
    (lngnFormRuleQF S).len ≤ 10000000 * (encodeChoraTerm S).length + 100000000 := by
  have h1 := succF_len_le (var 2) (var 0)
  have hstd := stdNatF_len_le (var 2)
  have h2 := lngnTripleMemF_len_le (var 3) (var 0) (var 1) (liftTerm 4 S)
  have h3 := taggedCodeF_len_le 4 (var 4) (var 1)
  have h4 := succF_len_le (var 2) (var 0)
  have h5 := lngnTripleMemF_len_le (var 1) (var 3) (var 0) (liftTerm 5 S)
  have hS4 := liftTerm_len_le 4 S; have hS5 := liftTerm_len_le 5 S
  have v0 := var_len 0; have v1 := var_len 1; have v2 := var_len 2
  have v3 := var_len 3; have v4 := var_len 4
  simp only [lngnFormRuleQF, forallF_len, impF_len, andF_len, existsF_len]
  omega

theorem wLngnFormF_wellScoped {d : ℕ} {c d0 l : ChoraTerm}
    (hc : WellScopedChoraTerm d c = true) (hd : WellScopedChoraTerm d d0 = true)
    (hl : WellScopedChoraTerm d l = true) :
    WellScopedChora d 0 (wLngnFormF c d0 l) = true := by
  unfold wLngnFormF
  apply andF_wellScoped
  · exact stdNatF_wellScoped hc
  apply andF_wellScoped
  · exact stdNatF_wellScoped hd
  apply andF_wellScoped
  · exact stdNatF_wellScoped hl
  apply forallF_wellScoped
  apply impF_wellScoped
  · apply andF_wellScoped
    · exact lngnFormRuleEF_wellScoped (wellScoped_var (d := d + 1) (by omega))
    apply andF_wellScoped
    · exact lngnFormRuleMF_wellScoped (wellScoped_var (d := d + 1) (by omega))
    apply andF_wellScoped
    · exact lngnFormRuleNF_wellScoped (wellScoped_var (d := d + 1) (by omega))
    apply andF_wellScoped
    · exact lngnFormRuleCF_wellScoped (wellScoped_var (d := d + 1) (by omega))
    · exact lngnFormRuleQF_wellScoped (wellScoped_var (d := d + 1) (by omega))
  apply existsF_wellScoped
  apply andF_wellScoped
  · exact code3F_wellScoped (wellScoped_liftTerm 2 hc) (wellScoped_liftTerm 2 hd)
      (wellScoped_liftTerm 2 hl) (wellScoped_var (d := d + 2) (by omega))
  · exact memF_wellScoped (wellScoped_var (d := d + 2) (by omega))
      (wellScoped_var (d := d + 2) (k := 1) (by omega))

theorem wLngnFormF_noTr (c d l : ChoraTerm) : noTr (wLngnFormF c d l) = true := by
  simp [wLngnFormF, andF, forallF, impF, existsF, noTr, stdNatF_noTr,
    lngnFormRuleEF_noTr, lngnFormRuleMF_noTr, lngnFormRuleNF_noTr,
    lngnFormRuleCF_noTr, lngnFormRuleQF_noTr, code3F_noTr]

theorem wLngnFormF_len_le (c d l : ChoraTerm) :
    (wLngnFormF c d l).len ≤ 100000000 *
      ((encodeChoraTerm c).length + (encodeChoraTerm d).length +
        (encodeChoraTerm l).length) + 40000000000 := by
  have hsc := stdNatF_len_le c; have hsd := stdNatF_len_le d; have hsl := stdNatF_len_le l
  have hrE := lngnFormRuleEF_len_le (var 0)
  have hrM := lngnFormRuleMF_len_le (var 0)
  have hrN := lngnFormRuleNF_len_le (var 0)
  have hrC := lngnFormRuleCF_len_le (var 0)
  have hrQ := lngnFormRuleQF_len_le (var 0)
  have hcode := code3F_len_le (liftTerm 2 c) (liftTerm 2 d) (liftTerm 2 l) (var 0)
  have hm := memF_len (var 0) (var 1)
  have hlc := liftTerm_len_le 2 c; have hld := liftTerm_len_le 2 d
  have hll := liftTerm_len_le 2 l
  have hv0 := var_len 0; have hv1 := var_len 1
  simp only [wLngnFormF, andF_len, forallF_len, impF_len, existsF_len]
  omega

theorem lngnClosedLenLeF_wellScoped {d : ℕ} {c n : ChoraTerm}
    (hc : WellScopedChoraTerm d c = true) (hn : WellScopedChoraTerm d n = true) :
    WellScopedChora d 0 (lngnClosedLenLeF c n) = true := by
  unfold lngnClosedLenLeF
  apply andF_wellScoped
  · exact stdNatF_wellScoped hc
  apply andF_wellScoped
  · exact stdNatF_wellScoped hn
  apply existsF_wellScoped; apply existsF_wellScoped
  apply andF_wellScoped
  · exact zeroF_wellScoped (wellScoped_var (d := d + 2) (k := 1) (by omega))
  apply andF_wellScoped
  · exact stdNatF_wellScoped (wellScoped_var (d := d + 2) (by omega))
  apply andF_wellScoped
  · exact natLeF_wellScoped (wellScoped_var (d := d + 2) (by omega))
      (wellScoped_liftTerm 2 hn)
  · exact wLngnFormF_wellScoped (wellScoped_liftTerm 2 hc)
      (wellScoped_var (d := d + 2) (k := 1) (by omega))
      (wellScoped_var (d := d + 2) (by omega))

theorem lngnClosedLenLeF_noTr (c n : ChoraTerm) :
    noTr (lngnClosedLenLeF c n) = true := by
  simp [lngnClosedLenLeF, andF, existsF, noTr, stdNatF_noTr, zeroF_noTr,
    natLeF_noTr, wLngnFormF_noTr]

private theorem sh_code3F_len_le (a b c r : ChoraTerm) :
    (code3F a b c r).len ≤ 6000 * ((encodeChoraTerm a).length +
      (encodeChoraTerm b).length + (encodeChoraTerm c).length +
      (encodeChoraTerm r).length) + 1100000 := by
  have h1 := natPairF_len_le (liftTerm 1 b) (liftTerm 1 c) (var 0)
  have h2 := natPairF_len_le (liftTerm 1 a) (var 0) (liftTerm 1 r)
  have ha := liftTerm_len_le 1 a
  have hb := liftTerm_len_le 1 b
  have hc := liftTerm_len_le 1 c
  have hr := liftTerm_len_le 1 r
  have h0 := var_len 0
  simp only [code3F, existsF_len, andF_len]
  omega

private theorem sh_taggedCodeF_len_le (tag : ℕ) (payload res : ChoraTerm) :
    (taggedCodeF tag payload res).len ≤ 6000 * ((encodeChoraTerm payload).length +
      (encodeChoraTerm res).length) + 1000 * tag + 600000 := by
  have hc := constNatF_len_le tag (var 1)
  have hp := natPairF_len_le (var 1) (liftTerm 2 payload) (var 0)
  have hs := succF_len_le (var 0) (liftTerm 2 res)
  have h0 := var_len 0
  have h1 := var_len 1
  have hlp := liftTerm_len_le 2 payload
  have hlr := liftTerm_len_le 2 res
  simp only [taggedCodeF, existsF_len, andF_len]
  omega

private theorem sh_lngnTripleMemF_len_le (a b c S : ChoraTerm) :
    (lngnTripleMemF a b c S).len ≤ 7000 *
      ((encodeChoraTerm a).length + (encodeChoraTerm b).length +
        (encodeChoraTerm c).length + (encodeChoraTerm S).length) + 1200000 := by
  have hc := sh_code3F_len_le (liftTerm 1 a) (liftTerm 1 b) (liftTerm 1 c) (var 0)
  have hm := memF_len (var 0) (liftTerm 1 S)
  have ha := liftTerm_len_le 1 a
  have hb := liftTerm_len_le 1 b
  have hcc := liftTerm_len_le 1 c
  have hS := liftTerm_len_le 1 S
  have h0 := var_len 0
  simp only [lngnTripleMemF, existsF_len, andF_len]
  omega

private theorem sh_lngnTermRuleXF_len_le (S : ChoraTerm) :
    (lngnTermRuleXF S).len ≤ 8000 * (encodeChoraTerm S).length + 2000000 := by
  have hstd := stdNatF_len_le (var 0)
  have hz := zeroF_len_le (var 1)
  have ht := sh_taggedCodeF_len_le 0 (var 1) (var 2)
  have hc := constNatF_len_le 1 (var 0)
  have hm := sh_lngnTripleMemF_len_le (var 2) (var 3) (var 0) (liftTerm 4 S)
  have hS := liftTerm_len_le 4 S
  have h0 := var_len 0; have h1 := var_len 1; have h2 := var_len 2; have h3 := var_len 3
  simp only [lngnTermRuleXF, forallF_len, impF_len, existsF_len, andF_len]
  omega

private theorem sh_lngnTermRuleBF_len_le (S : ChoraTerm) :
    (lngnTermRuleBF S).len ≤ 8000 * (encodeChoraTerm S).length + 2000000 := by
  have hstd1 := stdNatF_len_le (var 1); have hstd0 := stdNatF_len_le (var 0)
  have hlt := natLtF_len (var 1) (var 0)
  have ht := sh_taggedCodeF_len_le 1 (var 4) (var 2)
  have hs1 := succF_len_le (var 4) (var 0)
  have hs2 := succF_len_le (var 0) (var 1)
  have hm := sh_lngnTripleMemF_len_le (var 2) (var 3) (var 1) (liftTerm 5 S)
  have hS := liftTerm_len_le 5 S
  have h0 := var_len 0; have h1 := var_len 1; have h2 := var_len 2
  have h3 := var_len 3; have h4 := var_len 4
  simp only [lngnTermRuleBF, forallF_len, impF_len, existsF_len, andF_len]
  omega

private theorem sh_lngnTermRuleUF_len_le (S : ChoraTerm) :
    (lngnTermRuleUF S).len ≤ 15000 * (encodeChoraTerm S).length + 3500000 := by
  have hm := sh_lngnTripleMemF_len_le (var 2) (var 1) (var 0) (liftTerm 3 S)
  have ht := sh_taggedCodeF_len_le 2 (var 4) (var 1)
  have hs := succF_len_le (var 2) (var 0)
  have hm2 := sh_lngnTripleMemF_len_le (var 1) (var 3) (var 0) (liftTerm 5 S)
  have hS3 := liftTerm_len_le 3 S
  have hS := liftTerm_len_le 5 S
  have h0 := var_len 0; have h1 := var_len 1; have h2 := var_len 2
  have h3 := var_len 3; have h4 := var_len 4
  simp only [lngnTermRuleUF, forallF_len, impF_len, existsF_len, andF_len]
  omega

private theorem sh_lngnTermRuleHF_len_le (S : ChoraTerm) :
    (lngnTermRuleHF S).len ≤ 15000 * (encodeChoraTerm S).length + 3500000 := by
  have hm := sh_lngnTripleMemF_len_le (var 2) (var 1) (var 0) (liftTerm 3 S)
  have ht := sh_taggedCodeF_len_le 3 (var 4) (var 1)
  have hs := succF_len_le (var 2) (var 0)
  have hm2 := sh_lngnTripleMemF_len_le (var 1) (var 3) (var 0) (liftTerm 5 S)
  have hS3 := liftTerm_len_le 3 S
  have hS := liftTerm_len_le 5 S
  have h0 := var_len 0; have h1 := var_len 1; have h2 := var_len 2
  have h3 := var_len 3; have h4 := var_len 4
  simp only [lngnTermRuleHF, forallF_len, impF_len, existsF_len, andF_len]
  omega

private theorem sh_wLngnTermF_len_le (c d l : ChoraTerm) :
    (wLngnTermF c d l).len ≤ 10000 *
      ((encodeChoraTerm c).length + (encodeChoraTerm d).length +
        (encodeChoraTerm l).length) + 12300000 := by
  have hsc := stdNatF_len_le c; have hsd := stdNatF_len_le d; have hsl := stdNatF_len_le l
  have hrx := sh_lngnTermRuleXF_len_le (var 0)
  have hrb := sh_lngnTermRuleBF_len_le (var 0)
  have hru := sh_lngnTermRuleUF_len_le (var 0)
  have hrh := sh_lngnTermRuleHF_len_le (var 0)
  have hcode := sh_code3F_len_le (liftTerm 2 c) (liftTerm 2 d) (liftTerm 2 l) (var 0)
  have hm := memF_len (var 0) (var 1)
  have hlc := liftTerm_len_le 2 c; have hld := liftTerm_len_le 2 d
  have hll := liftTerm_len_le 2 l
  have h0 := var_len 0; have h1 := var_len 1
  simp only [wLngnTermF, andF_len, forallF_len, impF_len, existsF_len]
  omega

private theorem sh_lngnPairCodeF_len_le (tag : ℕ) (a b res : ChoraTerm) :
    (lngnPairCodeF tag a b res).len ≤ 7000 *
      ((encodeChoraTerm a).length + (encodeChoraTerm b).length +
        (encodeChoraTerm res).length) + 1000 * tag + 1200000 := by
  have hn := natPairF_len_le (liftTerm 1 a) (liftTerm 1 b) (var 0)
  have ht := sh_taggedCodeF_len_le tag (var 0) (liftTerm 1 res)
  have ha := liftTerm_len_le 1 a; have hb := liftTerm_len_le 1 b
  have hr := liftTerm_len_le 1 res; have h0 := var_len 0
  simp only [lngnPairCodeF, existsF_len, andF_len]
  omega

private theorem sh_lngnFormRuleEF_len_le (S : ChoraTerm) :
    (lngnFormRuleEF S).len ≤ 10000 * (encodeChoraTerm S).length + 28000000 := by
  have h1 := sh_wLngnTermF_len_le (var 4) (var 2) (var 1)
  have h2 := sh_wLngnTermF_len_le (var 3) (var 2) (var 0)
  have h3 := sh_lngnPairCodeF_len_le 0 (var 7) (var 6) (var 2)
  have h4 := addF_len_le (var 4) (var 3) (var 1)
  have h5 := succF_len_le (var 1) (var 0)
  have h6 := sh_lngnTripleMemF_len_le (var 2) (var 5) (var 0) (liftTerm 8 S)
  have hS := liftTerm_len_le 8 S
  have v0 := var_len 0; have v1 := var_len 1; have v2 := var_len 2
  have v3 := var_len 3; have v4 := var_len 4; have v5 := var_len 5
  have v6 := var_len 6; have v7 := var_len 7
  simp only [lngnFormRuleEF, forallF_len, impF_len, andF_len, existsF_len]
  omega

private theorem sh_lngnFormRuleMF_len_le (S : ChoraTerm) :
    (lngnFormRuleMF S).len ≤ 10000 * (encodeChoraTerm S).length + 28000000 := by
  have h1 := sh_wLngnTermF_len_le (var 4) (var 2) (var 1)
  have h2 := sh_wLngnTermF_len_le (var 3) (var 2) (var 0)
  have h3 := sh_lngnPairCodeF_len_le 1 (var 7) (var 6) (var 2)
  have h4 := addF_len_le (var 4) (var 3) (var 1)
  have h5 := succF_len_le (var 1) (var 0)
  have h6 := sh_lngnTripleMemF_len_le (var 2) (var 5) (var 0) (liftTerm 8 S)
  have hS := liftTerm_len_le 8 S
  have v0 := var_len 0; have v1 := var_len 1; have v2 := var_len 2
  have v3 := var_len 3; have v4 := var_len 4; have v5 := var_len 5
  have v6 := var_len 6; have v7 := var_len 7
  simp only [lngnFormRuleMF, forallF_len, impF_len, andF_len, existsF_len]
  omega

private theorem sh_lngnFormRuleNF_len_le (S : ChoraTerm) :
    (lngnFormRuleNF S).len ≤ 20000 * (encodeChoraTerm S).length + 3250000 := by
  have h1 := sh_lngnTripleMemF_len_le (var 2) (var 1) (var 0) (liftTerm 3 S)
  have h2 := sh_taggedCodeF_len_le 2 (var 4) (var 1)
  have h3 := succF_len_le (var 2) (var 0)
  have h4 := sh_lngnTripleMemF_len_le (var 1) (var 3) (var 0) (liftTerm 5 S)
  have hS3 := liftTerm_len_le 3 S; have hS5 := liftTerm_len_le 5 S
  have v0 := var_len 0; have v1 := var_len 1; have v2 := var_len 2
  have v3 := var_len 3; have v4 := var_len 4
  simp only [lngnFormRuleNF, forallF_len, impF_len, andF_len, existsF_len]
  omega

private theorem sh_lngnFormRuleCF_len_le (S : ChoraTerm) :
    (lngnFormRuleCF S).len ≤ 25000 * (encodeChoraTerm S).length + 28000000 := by
  have h1 := sh_lngnTripleMemF_len_le (var 4) (var 2) (var 1) (liftTerm 5 S)
  have h2 := sh_lngnTripleMemF_len_le (var 3) (var 2) (var 0) (liftTerm 5 S)
  have h3 := sh_lngnPairCodeF_len_le 3 (var 7) (var 6) (var 2)
  have h4 := addF_len_le (var 4) (var 3) (var 1)
  have h5 := succF_len_le (var 1) (var 0)
  have h6 := sh_lngnTripleMemF_len_le (var 2) (var 5) (var 0) (liftTerm 8 S)
  have hS5 := liftTerm_len_le 5 S; have hS8 := liftTerm_len_le 8 S
  have v0 := var_len 0; have v1 := var_len 1; have v2 := var_len 2
  have v3 := var_len 3; have v4 := var_len 4; have v5 := var_len 5
  have v6 := var_len 6; have v7 := var_len 7
  simp only [lngnFormRuleCF, forallF_len, impF_len, andF_len, existsF_len]
  omega

private theorem sh_lngnFormRuleQF_len_le (S : ChoraTerm) :
    (lngnFormRuleQF S).len ≤ 20000 * (encodeChoraTerm S).length + 3300000 := by
  have h1 := succF_len_le (var 2) (var 0)
  have hstd := stdNatF_len_le (var 2)
  have h2 := sh_lngnTripleMemF_len_le (var 3) (var 0) (var 1) (liftTerm 4 S)
  have h3 := sh_taggedCodeF_len_le 4 (var 4) (var 1)
  have h4 := succF_len_le (var 2) (var 0)
  have h5 := sh_lngnTripleMemF_len_le (var 1) (var 3) (var 0) (liftTerm 5 S)
  have hS4 := liftTerm_len_le 4 S; have hS5 := liftTerm_len_le 5 S
  have v0 := var_len 0; have v1 := var_len 1; have v2 := var_len 2
  have v3 := var_len 3; have v4 := var_len 4
  simp only [lngnFormRuleQF, forallF_len, impF_len, andF_len, existsF_len]
  omega

private theorem sh_wLngnFormF_len_le (c d l : ChoraTerm) :
    (wLngnFormF c d l).len ≤ 100000 *
      ((encodeChoraTerm c).length + (encodeChoraTerm d).length +
        (encodeChoraTerm l).length) + 92500000 := by
  have hsc := stdNatF_len_le c; have hsd := stdNatF_len_le d; have hsl := stdNatF_len_le l
  have hrE := sh_lngnFormRuleEF_len_le (var 0)
  have hrM := sh_lngnFormRuleMF_len_le (var 0)
  have hrN := sh_lngnFormRuleNF_len_le (var 0)
  have hrC := sh_lngnFormRuleCF_len_le (var 0)
  have hrQ := sh_lngnFormRuleQF_len_le (var 0)
  have hcode := sh_code3F_len_le (liftTerm 2 c) (liftTerm 2 d) (liftTerm 2 l) (var 0)
  have hm := memF_len (var 0) (var 1)
  have hlc := liftTerm_len_le 2 c; have hld := liftTerm_len_le 2 d
  have hll := liftTerm_len_le 2 l
  have hv0 := var_len 0; have hv1 := var_len 1
  simp only [wLngnFormF, andF_len, forallF_len, impF_len, existsF_len]
  omega


private theorem sh_lngnClosedLenLeF_len_le (c n : ChoraTerm) :
    (lngnClosedLenLeF c n).len ≤ 1000000 *
      ((encodeChoraTerm c).length + (encodeChoraTerm n).length) + 93500000 := by
  have hsc := stdNatF_len_le c; have hsn := stdNatF_len_le n
  have hz := zeroF_len_le (var 1)
  have hl := stdNatF_len_le (var 0)
  have hle := natLeF_len_le (var 0) (liftTerm 2 n)
  have hwf := sh_wLngnFormF_len_le (liftTerm 2 c) (var 1) (var 0)
  have hc := liftTerm_len_le 2 c; have hn := liftTerm_len_le 2 n
  have v0 := var_len 0; have v1 := var_len 1
  simp only [lngnClosedLenLeF, andF_len, existsF_len]
  omega

theorem lngnClosedLenLeF_len_le (c n : ChoraTerm) :
    (lngnClosedLenLeF c n).len ≤ 1000000 *
      ((encodeChoraTerm c).length + (encodeChoraTerm n).length) + 93500000 :=
  sh_lngnClosedLenLeF_len_le c n

private theorem lngnFormRuleNF_eval (M : UniverseModel.{u})
    (trPred : HigherObj M.Carrier → HigherObj M.Carrier → Prop) {d : ℕ} (S : ChoraTerm)
    (hS : WellScopedChoraTerm d S = true)
    (h : WellScopedChora d 0 (lngnFormRuleNF S) = true)
    (x : HigherObj M.Carrier) (env : Fin d → HigherObj M.Carrier)
    (cEnv : Fin 0 → MetaClass M.Carrier) :
    ChoraEvalWith M trPred (lngnFormRuleNF S) h x env cEnv ↔
      LngnFormClosedN M (ChoraEvalTerm M S hS x env) := by
  exact lngnTermRuleTagF_eval 2 M trPred S hS h x env cEnv

/-- Value-level reading of the antecedent of the universal-quantifier rule. -/
private def LngnFormAntQ (M : UniverseModel.{u}) (S : HigherObj M.Carrier)
    (c d0 l : HigherObj M.Carrier) : Prop :=
  ∃ y : HigherObj M.Carrier,
    (∃ k : ℕ, d0 = baseObj M (M.natEmbed k)) ∧
    (d0.1 = 0 ∧ y.1 = 0 ∧
      ∀ z : HigherObj M.Carrier, higherMem M z y ↔ higherMem M z d0 ∨ z = d0) ∧
    ∃ av bv cv code : ℕ, c = baseObj M (M.natEmbed av) ∧
      y = baseObj M (M.natEmbed bv) ∧ l = baseObj M (M.natEmbed cv) ∧
      code3 av bv cv = code ∧ higherMem M (baseObj M (M.natEmbed code)) S

/-- Value-level reading of the consequent of the universal-quantifier rule. -/
private def LngnFormStepQ (M : UniverseModel.{u}) (S : HigherObj M.Carrier)
    (c d0 l : HigherObj M.Carrier) : Prop :=
  ∃ x4 x5 : HigherObj M.Carrier,
    (∃ pv rv : ℕ, c = baseObj M (M.natEmbed pv) ∧
      x4 = baseObj M (M.natEmbed rv) ∧ rv = 1 + Nat.pair 4 pv) ∧
    (l.1 = 0 ∧ x5.1 = 0 ∧
      ∀ z : HigherObj M.Carrier,
        higherMem M z x5 ↔ higherMem M z l ∨ z = l) ∧
    ∃ av bv cv code : ℕ, x4 = baseObj M (M.natEmbed av) ∧
      d0 = baseObj M (M.natEmbed bv) ∧ x5 = baseObj M (M.natEmbed cv) ∧
      code3 av bv cv = code ∧ higherMem M (baseObj M (M.natEmbed code)) S

private theorem lngnFormAntQ_eval (M : UniverseModel.{u})
    (trPred : HigherObj M.Carrier → HigherObj M.Carrier → Prop) {d : ℕ}
    (S : ChoraTerm) (hS : WellScopedChoraTerm d S = true)
    (c d0 l : HigherObj M.Carrier) (x : HigherObj M.Carrier)
    (env : Fin d → HigherObj M.Carrier) (cEnv : Fin 0 → MetaClass M.Carrier)
    (h : WellScopedChora (d + 3) 0
      (existsF (andF (stdNatF (var 2))
        (andF (succF (var 2) (var 0))
          (lngnTripleMemF (var 3) (var 0) (var 1) (liftTerm 4 S))))) = true) :
    ChoraEvalWith M trPred
      (existsF (andF (stdNatF (var 2))
        (andF (succF (var 2) (var 0))
          (lngnTripleMemF (var 3) (var 0) (var 1) (liftTerm 4 S)))))
      h x (choraPushEnv l (choraPushEnv d0 (choraPushEnv c env))) cEnv ↔
        LngnFormAntQ M (ChoraEvalTerm M S hS x env) c d0 l := by
  have h1 : WellScopedChora (d + 4) 0
      (andF (stdNatF (var 2))
        (andF (succF (var 2) (var 0))
          (lngnTripleMemF (var 3) (var 0) (var 1) (liftTerm 4 S)))) = true :=
    wf_existsF_body h
  have hA : WellScopedChora (d + 4) 0 (stdNatF (var 2)) = true := wf_andF_left h1
  have hBC : WellScopedChora (d + 4) 0
      (andF (succF (var 2) (var 0))
        (lngnTripleMemF (var 3) (var 0) (var 1) (liftTerm 4 S))) = true :=
    wf_andF_right h1
  have hB : WellScopedChora (d + 4) 0 (succF (var 2) (var 0)) = true := wf_andF_left hBC
  have hC : WellScopedChora (d + 4) 0
      (lngnTripleMemF (var 3) (var 0) (var 1) (liftTerm 4 S)) = true :=
    wf_andF_right hBC
  simp only [existsF_eval_canon M trPred _ h h1]
  simp only [andF_eval_canon M trPred _ _ h1 hA hBC]
  simp only [andF_eval_canon M trPred _ _ hBC hB hC]
  simp only [stdNatF_eval M trPred (var 2) hA
      (wellScoped_var (d := d + 4) (k := 2) (by omega)),
    succF_eval M trPred (var 2) (var 0) hB
      (wellScoped_var (d := d + 4) (k := 2) (by omega))
      (wellScoped_var (d := d + 4) (by omega)),
    lngnTripleMemF_eval M trPred (var 3) (var 0) (var 1) (liftTerm 4 S)
      (wellScoped_var (d := d + 4) (k := 3) (by omega))
      (wellScoped_var (d := d + 4) (by omega))
      (wellScoped_var (d := d + 4) (k := 1) (by omega))
      (wellScoped_liftTerm 4 hS) hC]
  simp only [choraEvalTerm_var_zero, choraEvalTerm_var_succ_auto,
    choraEvalTerm_liftTerm_succ, choraEvalTerm_liftTerm_zero_auto,
    choraEvalTerm_proof_irrel M d S _ hS]
  rfl

private theorem lngnFormStepQ_eval (M : UniverseModel.{u})
    (trPred : HigherObj M.Carrier → HigherObj M.Carrier → Prop) {d : ℕ}
    (S : ChoraTerm) (hS : WellScopedChoraTerm d S = true)
    (c d0 l : HigherObj M.Carrier) (x : HigherObj M.Carrier)
    (env : Fin d → HigherObj M.Carrier) (cEnv : Fin 0 → MetaClass M.Carrier)
    (h : WellScopedChora (d + 3) 0
      (existsF (existsF
        (andF (taggedCodeF 4 (var 4) (var 1))
          (andF (succF (var 2) (var 0))
            (lngnTripleMemF (var 1) (var 3) (var 0) (liftTerm 5 S)))))) = true) :
    ChoraEvalWith M trPred
      (existsF (existsF
        (andF (taggedCodeF 4 (var 4) (var 1))
          (andF (succF (var 2) (var 0))
            (lngnTripleMemF (var 1) (var 3) (var 0) (liftTerm 5 S))))))
      h x (choraPushEnv l (choraPushEnv d0 (choraPushEnv c env))) cEnv ↔
        LngnFormStepQ M (ChoraEvalTerm M S hS x env) c d0 l := by
  have h1 : WellScopedChora (d + 4) 0
      (existsF (andF (taggedCodeF 4 (var 4) (var 1))
        (andF (succF (var 2) (var 0))
          (lngnTripleMemF (var 1) (var 3) (var 0) (liftTerm 5 S))))) = true :=
    wf_existsF_body h
  have h2 : WellScopedChora (d + 5) 0
      (andF (taggedCodeF 4 (var 4) (var 1))
        (andF (succF (var 2) (var 0))
          (lngnTripleMemF (var 1) (var 3) (var 0) (liftTerm 5 S)))) = true :=
    wf_existsF_body h1
  have hA : WellScopedChora (d + 5) 0 (taggedCodeF 4 (var 4) (var 1)) = true :=
    wf_andF_left h2
  have hBC : WellScopedChora (d + 5) 0
      (andF (succF (var 2) (var 0))
        (lngnTripleMemF (var 1) (var 3) (var 0) (liftTerm 5 S))) = true :=
    wf_andF_right h2
  have hB : WellScopedChora (d + 5) 0 (succF (var 2) (var 0)) = true := wf_andF_left hBC
  have hC : WellScopedChora (d + 5) 0
      (lngnTripleMemF (var 1) (var 3) (var 0) (liftTerm 5 S)) = true :=
    wf_andF_right hBC
  simp only [existsF_eval_canon M trPred _ h h1]
  simp only [existsF_eval_canon M trPred _ h1 h2]
  simp only [andF_eval_canon M trPred _ _ h2 hA hBC]
  simp only [andF_eval_canon M trPred _ _ hBC hB hC]
  simp only [taggedCodeF_eval M trPred 4 (var 4) (var 1)
      (wellScoped_var (d := d + 5) (k := 4) (by omega))
      (wellScoped_var (d := d + 5) (k := 1) (by omega)) hA,
    succF_eval M trPred (var 2) (var 0) hB
      (wellScoped_var (d := d + 5) (k := 2) (by omega))
      (wellScoped_var (d := d + 5) (by omega)),
    lngnTripleMemF_eval M trPred (var 1) (var 3) (var 0) (liftTerm 5 S)
      (wellScoped_var (d := d + 5) (k := 1) (by omega))
      (wellScoped_var (d := d + 5) (k := 3) (by omega))
      (wellScoped_var (d := d + 5) (by omega))
      (wellScoped_liftTerm 5 hS) hC]
  simp only [choraEvalTerm_var_zero, choraEvalTerm_var_succ_auto,
    choraEvalTerm_liftTerm_succ, choraEvalTerm_liftTerm_zero_auto,
    choraEvalTerm_proof_irrel M d S _ hS]
  rfl

private theorem lngnFormRuleQF_eval (M : UniverseModel.{u})
    (trPred : HigherObj M.Carrier → HigherObj M.Carrier → Prop) {d : ℕ} (S : ChoraTerm)
    (hS : WellScopedChoraTerm d S = true)
    (h : WellScopedChora d 0 (lngnFormRuleQF S) = true)
    (x : HigherObj M.Carrier) (env : Fin d → HigherObj M.Carrier)
    (cEnv : Fin 0 → MetaClass M.Carrier) :
    ChoraEvalWith M trPred (lngnFormRuleQF S) h x env cEnv ↔
      LngnFormClosedQ M (ChoraEvalTerm M S hS x env) := by
  have hExp : WellScopedChora d 0 (lngnFormRuleQF S) = true := h
  unfold lngnFormRuleQF at hExp
  rw [choraEvalWith_proof_irrel M trPred (lngnFormRuleQF S) h hExp x env cEnv]
  unfold lngnFormRuleQF
  have hB1 : WellScopedChora (d + 1) 0
      (forallF (forallF
        (impF
          (existsF (andF (stdNatF (var 2))
            (andF (succF (var 2) (var 0))
              (lngnTripleMemF (var 3) (var 0) (var 1) (liftTerm 4 S)))))
          (existsF (existsF
            (andF (taggedCodeF 4 (var 4) (var 1))
              (andF (succF (var 2) (var 0))
                (lngnTripleMemF (var 1) (var 3) (var 0) (liftTerm 5 S))))))))) = true :=
    wf_forallF_body hExp
  have hB2 : WellScopedChora (d + 2) 0
      (forallF
        (impF
          (existsF (andF (stdNatF (var 2))
            (andF (succF (var 2) (var 0))
              (lngnTripleMemF (var 3) (var 0) (var 1) (liftTerm 4 S)))))
          (existsF (existsF
            (andF (taggedCodeF 4 (var 4) (var 1))
              (andF (succF (var 2) (var 0))
                (lngnTripleMemF (var 1) (var 3) (var 0) (liftTerm 5 S)))))))) = true :=
    wf_forallF_body hB1
  have hB3 : WellScopedChora (d + 3) 0
      (impF
        (existsF (andF (stdNatF (var 2))
          (andF (succF (var 2) (var 0))
            (lngnTripleMemF (var 3) (var 0) (var 1) (liftTerm 4 S)))))
        (existsF (existsF
          (andF (taggedCodeF 4 (var 4) (var 1))
            (andF (succF (var 2) (var 0))
              (lngnTripleMemF (var 1) (var 3) (var 0) (liftTerm 5 S))))))) = true :=
    wf_forallF_body hB2
  rw [forallF_eval_canon M trPred _ hExp hB1 x env cEnv]
  simp only [forallF_eval_canon M trPred _ hB1 hB2]
  simp only [forallF_eval_canon M trPred _ hB2 hB3]
  have hAnt : WellScopedChora (d + 3) 0
      (existsF (andF (stdNatF (var 2))
        (andF (succF (var 2) (var 0))
          (lngnTripleMemF (var 3) (var 0) (var 1) (liftTerm 4 S))))) = true :=
    wf_impF_left hB3
  have hCons : WellScopedChora (d + 3) 0
      (existsF (existsF
        (andF (taggedCodeF 4 (var 4) (var 1))
          (andF (succF (var 2) (var 0))
            (lngnTripleMemF (var 1) (var 3) (var 0) (liftTerm 5 S)))))) = true :=
    wf_impF_right hB3
  simp only [impF_eval_canon M trPred _ _ hB3 hAnt hCons]
  simp only [lngnFormAntQ_eval M trPred (d := d) S hS _ _ _ x _ cEnv hAnt]
  simp only [lngnFormStepQ_eval M trPred (d := d) S hS _ _ _ x _ cEnv hCons]
  constructor
  · intro H c d0 l hmemIn
    have hant : LngnFormAntQ M (ChoraEvalTerm M S hS x env)
        (baseObj M (M.natEmbed c)) (baseObj M (M.natEmbed d0))
        (baseObj M (M.natEmbed l)) :=
      ⟨baseObj M (M.natEmbed (d0 + 1)), ⟨d0, rfl⟩, succCond_base M d0,
        c, d0 + 1, l, code3 c (d0 + 1) l, rfl, rfl, rfl, rfl, hmemIn⟩
    have hstep := H (baseObj M (M.natEmbed c)) (baseObj M (M.natEmbed d0))
      (baseObj M (M.natEmbed l)) hant
    rcases hstep with ⟨x4, x5, ⟨pv, rv, hc, hx4, hrv⟩, hsuccL,
      ⟨av, bv, cv, code, hx4av, hbd, hx5cv, hcode, hmemS⟩⟩
    have hpv : pv = c := (M.natEmbed_inj (baseObj_injective M hc)).symm
    have hav : av = rv :=
      M.natEmbed_inj (baseObj_injective M (hx4av.symm.trans hx4))
    have hbv : bv = d0 := M.natEmbed_inj (baseObj_injective M hbd.symm)
    have hx5 : x5 = baseObj M (M.natEmbed (l + 1)) :=
      succObj_eq_of_base_left M (k := l) rfl hsuccL
    have hcv : cv = l + 1 :=
      M.natEmbed_inj (baseObj_injective M (hx5cv.symm.trans hx5))
    have hcode' : code3 (1 + Nat.pair 4 c) d0 (l + 1) = code := by
      rw [← hcode, hav, hrv, hpv, hbv, hcv]
    rw [hcode']
    exact hmemS
  · intro H c d0 l hant
    rcases hant with ⟨y, ⟨k, hd0⟩, hsucc, ⟨av, bv, cv, code, hc, hy, hl, hcode, hmem⟩⟩
    have hyk : y = baseObj M (M.natEmbed (k + 1)) :=
      succObj_eq_of_base_left M (k := k) hd0 hsucc
    have hbv : bv = k + 1 :=
      M.natEmbed_inj (baseObj_injective M (hy.symm.trans hyk))
    have hcode' : code3 av (k + 1) cv = code := by
      rw [← hbv]
      exact hcode
    have hmem' : higherMem M (baseObj M (M.natEmbed (code3 av (k + 1) cv)))
        (ChoraEvalTerm M S hS x env) := by
      rw [hcode']
      exact hmem
    have hclosed := H av k cv hmem'
    refine ⟨baseObj M (M.natEmbed (1 + Nat.pair 4 av)),
      baseObj M (M.natEmbed (cv + 1)), ?_, ?_, ?_⟩
    · exact ⟨av, 1 + Nat.pair 4 av, hc, rfl, rfl⟩
    · rw [hl]
      exact succCond_base M cv
    · exact ⟨1 + Nat.pair 4 av, k, cv + 1,
        code3 (1 + Nat.pair 4 av) k (cv + 1), rfl, hd0, rfl, rfl, hclosed⟩

/-- Value-level reading of the constructor rules for equality, membership and
conjunction. -/
private def LngnFormStepTag (tag : ℕ) (M : UniverseModel.{u}) (S : HigherObj M.Carrier)
    (c1 c2 d0 l1 l2 : HigherObj M.Carrier) : Prop :=
  ∃ x1 x2 x3 : HigherObj M.Carrier,
    (∃ av bv rv : ℕ, c1 = baseObj M (M.natEmbed av) ∧
      c2 = baseObj M (M.natEmbed bv) ∧ x1 = baseObj M (M.natEmbed rv) ∧
      rv = 1 + Nat.pair tag (Nat.pair av bv)) ∧
    (∃ m n p : ℕ, l1 = baseObj M (M.natEmbed m) ∧
      l2 = baseObj M (M.natEmbed n) ∧ x2 = baseObj M (M.natEmbed p) ∧
      m + n = p) ∧
    (x2.1 = 0 ∧ x3.1 = 0 ∧
      ∀ z : HigherObj M.Carrier,
        higherMem M z x3 ↔ higherMem M z x2 ∨ z = x2) ∧
    ∃ av bv cv code : ℕ, x1 = baseObj M (M.natEmbed av) ∧
      d0 = baseObj M (M.natEmbed bv) ∧ x3 = baseObj M (M.natEmbed cv) ∧
      code3 av bv cv = code ∧ higherMem M (baseObj M (M.natEmbed code)) S

private theorem lngnFormStepTag_eval (tag : ℕ) (M : UniverseModel.{u})
    (trPred : HigherObj M.Carrier → HigherObj M.Carrier → Prop) {d : ℕ}
    (S : ChoraTerm) (hS : WellScopedChoraTerm d S = true)
    (c1 c2 d0 l1 l2 : HigherObj M.Carrier) (x : HigherObj M.Carrier)
    (env : Fin d → HigherObj M.Carrier) (cEnv : Fin 0 → MetaClass M.Carrier)
    (h : WellScopedChora (d + 5) 0
      (existsF (existsF (existsF
        (andF (lngnPairCodeF tag (var 7) (var 6) (var 2))
          (andF (addF (var 4) (var 3) (var 1))
            (andF (succF (var 1) (var 0))
              (lngnTripleMemF (var 2) (var 5) (var 0) (liftTerm 8 S)))))))) = true) :
    ChoraEvalWith M trPred
      (existsF (existsF (existsF
        (andF (lngnPairCodeF tag (var 7) (var 6) (var 2))
          (andF (addF (var 4) (var 3) (var 1))
            (andF (succF (var 1) (var 0))
              (lngnTripleMemF (var 2) (var 5) (var 0) (liftTerm 8 S))))))))
      h x (choraPushEnv l2 (choraPushEnv l1 (choraPushEnv d0 (choraPushEnv c2 (choraPushEnv c1 env))))) cEnv ↔
        LngnFormStepTag tag M (ChoraEvalTerm M S hS x env) c1 c2 d0 l1 l2 := by
  have h1 : WellScopedChora (d + 6) 0
      (existsF (existsF
        (andF (lngnPairCodeF tag (var 7) (var 6) (var 2))
          (andF (addF (var 4) (var 3) (var 1))
            (andF (succF (var 1) (var 0))
              (lngnTripleMemF (var 2) (var 5) (var 0) (liftTerm 8 S))))))) = true :=
    wf_existsF_body h
  have h2 : WellScopedChora (d + 7) 0
      (existsF
        (andF (lngnPairCodeF tag (var 7) (var 6) (var 2))
          (andF (addF (var 4) (var 3) (var 1))
            (andF (succF (var 1) (var 0))
              (lngnTripleMemF (var 2) (var 5) (var 0) (liftTerm 8 S)))))) = true :=
    wf_existsF_body h1
  have h3 : WellScopedChora (d + 8) 0
      (andF (lngnPairCodeF tag (var 7) (var 6) (var 2))
        (andF (addF (var 4) (var 3) (var 1))
          (andF (succF (var 1) (var 0))
            (lngnTripleMemF (var 2) (var 5) (var 0) (liftTerm 8 S))))) = true :=
    wf_existsF_body h2
  have hp : WellScopedChora (d + 8) 0
      (lngnPairCodeF tag (var 7) (var 6) (var 2)) = true := wf_andF_left h3
  have hr1 : WellScopedChora (d + 8) 0
      (andF (addF (var 4) (var 3) (var 1))
        (andF (succF (var 1) (var 0))
          (lngnTripleMemF (var 2) (var 5) (var 0) (liftTerm 8 S)))) = true := wf_andF_right h3
  have ha : WellScopedChora (d + 8) 0
      (addF (var 4) (var 3) (var 1)) = true := wf_andF_left hr1
  have hr2 : WellScopedChora (d + 8) 0
      (andF (succF (var 1) (var 0))
        (lngnTripleMemF (var 2) (var 5) (var 0) (liftTerm 8 S))) = true := wf_andF_right hr1
  have hs : WellScopedChora (d + 8) 0 (succF (var 1) (var 0)) = true := wf_andF_left hr2
  have ht : WellScopedChora (d + 8) 0
      (lngnTripleMemF (var 2) (var 5) (var 0) (liftTerm 8 S)) = true := wf_andF_right hr2
  simp only [existsF_eval_canon M trPred _ h h1]
  simp only [existsF_eval_canon M trPred _ h1 h2]
  simp only [existsF_eval_canon M trPred _ h2 h3]
  simp only [andF_eval_canon M trPred _ _ h3 hp hr1]
  simp only [andF_eval_canon M trPred _ _ hr1 ha hr2]
  simp only [andF_eval_canon M trPred _ _ hr2 hs ht]
  simp only [lngnPairCodeF_eval M trPred tag (var 7) (var 6) (var 2)
      (wellScoped_var (d := d + 8) (k := 7) (by omega))
      (wellScoped_var (d := d + 8) (k := 6) (by omega))
      (wellScoped_var (d := d + 8) (k := 2) (by omega)) hp,
    addF_eval M trPred (var 4) (var 3) (var 1)
      (wellScoped_var (d := d + 8) (k := 4) (by omega))
      (wellScoped_var (d := d + 8) (k := 3) (by omega))
      (wellScoped_var (d := d + 8) (k := 1) (by omega)) ha,
    succF_eval M trPred (var 1) (var 0) hs
      (wellScoped_var (d := d + 8) (k := 1) (by omega))
      (wellScoped_var (d := d + 8) (by omega)),
    lngnTripleMemF_eval M trPred (var 2) (var 5) (var 0) (liftTerm 8 S)
      (wellScoped_var (d := d + 8) (k := 2) (by omega))
      (wellScoped_var (d := d + 8) (k := 5) (by omega))
      (wellScoped_var (d := d + 8) (by omega))
      (wellScoped_liftTerm 8 hS) ht]
  simp only [choraEvalTerm_var_zero, choraEvalTerm_var_succ_auto,
    choraEvalTerm_liftTerm_succ, choraEvalTerm_liftTerm_zero_auto,
    choraEvalTerm_proof_irrel M d S _ hS]
  rfl

/-- A well-scoped term at depth `d`, with its natural code and encoded length. -/
private def LngnFormTermAt (d c l : ℕ) : Prop :=
  ∃ t : LNGNTerm, WellScopedTerm d t = true ∧ c = lngnAstTerm t ∧
    l = (encodeTerm t).length

/-- Semantic closure for the shared equality/membership constructor shape. -/
private def LngnFormClosedTag (tag : ℕ) (M : UniverseModel.{u})
    (S : HigherObj M.Carrier) : Prop :=
  ∀ (c1 c2 d l1 l2 : ℕ), LngnFormTermAt d c1 l1 → LngnFormTermAt d c2 l2 →
    higherMem M (baseObj M (M.natEmbed
      (code3 (1 + Nat.pair tag (Nat.pair c1 c2)) d (l1 + l2 + 1)))) S

/-- Common equality/membership constructor rule, parameterized by the pair tag. -/
private def lngnFormAtomRuleF (tag : ℕ) (S : ChoraTerm) : ChoraFormula :=
  forallF (forallF (forallF (forallF (forallF
    (impF (andF (wLngnTermF (var 4) (var 2) (var 1))
      (wLngnTermF (var 3) (var 2) (var 0)))
      (existsF (existsF (existsF
        (andF (lngnPairCodeF tag (var 7) (var 6) (var 2))
          (andF (addF (var 4) (var 3) (var 1))
            (andF (succF (var 1) (var 0))
              (lngnTripleMemF (var 2) (var 5) (var 0) (liftTerm 8 S)))))))))))))

/-- Semantic reading of one `wLngnTermF` occurrence at a fixed higher value. -/
private def LngnFormTermSem (M : UniverseModel.{u})
    (a c d0 : HigherObj M.Carrier) : Prop :=
  ∃ cv dv lv : ℕ, a = baseObj M (M.natEmbed cv) ∧
    c = baseObj M (M.natEmbed dv) ∧ d0 = baseObj M (M.natEmbed lv) ∧
    ∃ t : LNGNTerm, WellScopedTerm dv t = true ∧ cv = lngnAstTerm t ∧
      lv = (encodeTerm t).length

/-- Semantic reading of the antecedent of the equality/membership rules. -/
private def LngnFormAntEM (M : UniverseModel.{u})
    (a b c d0 e : HigherObj M.Carrier) : Prop :=
  LngnFormTermSem M a c d0 ∧ LngnFormTermSem M b c e

private theorem lngnFormAntEM_eval (M : UniverseModel.{u})
    (trPred : HigherObj M.Carrier → HigherObj M.Carrier → Prop) {d : ℕ}
    (S : ChoraTerm) (_hS : WellScopedChoraTerm d S = true)
    (a b c d0 e : HigherObj M.Carrier) (x : HigherObj M.Carrier)
    (env : Fin d → HigherObj M.Carrier) (cEnv : Fin 0 → MetaClass M.Carrier)
    (h : WellScopedChora (d + 5) 0
      (andF (wLngnTermF (var 4) (var 2) (var 1))
        (wLngnTermF (var 3) (var 2) (var 0))) = true) :
    ChoraEvalWith M trPred
      (andF (wLngnTermF (var 4) (var 2) (var 1))
        (wLngnTermF (var 3) (var 2) (var 0)))
      h x (choraPushEnv e (choraPushEnv d0 (choraPushEnv c (choraPushEnv b (choraPushEnv a env))))) cEnv ↔
        LngnFormAntEM M a b c d0 e := by
  have h1 : WellScopedChora (d + 5) 0 (wLngnTermF (var 4) (var 2) (var 1)) = true :=
    wf_andF_left h
  have h2 : WellScopedChora (d + 5) 0 (wLngnTermF (var 3) (var 2) (var 0)) = true :=
    wf_andF_right h
  simp only [andF_eval_canon M trPred _ _ h h1 h2]
  simp only [wLngnTermF_eval M trPred (var 4) (var 2) (var 1)
      (wellScoped_var (d := d + 5) (k := 4) (by omega))
      (wellScoped_var (d := d + 5) (k := 2) (by omega))
      (wellScoped_var (d := d + 5) (k := 1) (by omega)) h1,
    wLngnTermF_eval M trPred (var 3) (var 2) (var 0)
      (wellScoped_var (d := d + 5) (k := 3) (by omega))
      (wellScoped_var (d := d + 5) (k := 2) (by omega))
      (wellScoped_var (d := d + 5) (by omega)) h2]
  simp only [choraEvalTerm_var_zero, choraEvalTerm_var_succ_auto]
  rfl

private theorem lngnFormAtomRuleF_eval (tag : ℕ) (M : UniverseModel.{u})
    (trPred : HigherObj M.Carrier → HigherObj M.Carrier → Prop) {d : ℕ}
    (S : ChoraTerm) (hS : WellScopedChoraTerm d S = true)
    (h : WellScopedChora d 0 (lngnFormAtomRuleF tag S) = true)
    (x : HigherObj M.Carrier) (env : Fin d → HigherObj M.Carrier)
    (cEnv : Fin 0 → MetaClass M.Carrier) :
    ChoraEvalWith M trPred (lngnFormAtomRuleF tag S) h x env cEnv ↔
      LngnFormClosedTag tag M (ChoraEvalTerm M S hS x env) := by
  have hExp : WellScopedChora d 0 (lngnFormAtomRuleF tag S) = true := h
  unfold lngnFormAtomRuleF at hExp
  rw [choraEvalWith_proof_irrel M trPred (lngnFormAtomRuleF tag S) h hExp x env cEnv]
  unfold lngnFormAtomRuleF
  have hB1 : WellScopedChora (d + 1) 0
      (forallF (forallF (forallF (forallF
        (impF (andF (wLngnTermF (var 4) (var 2) (var 1))
          (wLngnTermF (var 3) (var 2) (var 0)))
          (existsF (existsF (existsF
            (andF (lngnPairCodeF tag (var 7) (var 6) (var 2))
              (andF (addF (var 4) (var 3) (var 1))
                (andF (succF (var 1) (var 0))
                  (lngnTripleMemF (var 2) (var 5) (var 0) (liftTerm 8 S))))))))))))) = true :=
    wf_forallF_body hExp
  have hB2 : WellScopedChora (d + 2) 0
      (forallF (forallF (forallF
        (impF (andF (wLngnTermF (var 4) (var 2) (var 1))
          (wLngnTermF (var 3) (var 2) (var 0)))
          (existsF (existsF (existsF
            (andF (lngnPairCodeF tag (var 7) (var 6) (var 2))
              (andF (addF (var 4) (var 3) (var 1))
                (andF (succF (var 1) (var 0))
                  (lngnTripleMemF (var 2) (var 5) (var 0) (liftTerm 8 S)))))))))))) = true :=
    wf_forallF_body hB1
  have hB3 : WellScopedChora (d + 3) 0
      (forallF (forallF
        (impF (andF (wLngnTermF (var 4) (var 2) (var 1))
          (wLngnTermF (var 3) (var 2) (var 0)))
          (existsF (existsF (existsF
            (andF (lngnPairCodeF tag (var 7) (var 6) (var 2))
              (andF (addF (var 4) (var 3) (var 1))
                (andF (succF (var 1) (var 0))
                  (lngnTripleMemF (var 2) (var 5) (var 0) (liftTerm 8 S))))))))))) = true :=
    wf_forallF_body hB2
  have hB4 : WellScopedChora (d + 4) 0
      (forallF
        (impF (andF (wLngnTermF (var 4) (var 2) (var 1))
          (wLngnTermF (var 3) (var 2) (var 0)))
          (existsF (existsF (existsF
            (andF (lngnPairCodeF tag (var 7) (var 6) (var 2))
              (andF (addF (var 4) (var 3) (var 1))
                (andF (succF (var 1) (var 0))
                  (lngnTripleMemF (var 2) (var 5) (var 0) (liftTerm 8 S)))))))))) = true :=
    wf_forallF_body hB3
  have hB5 : WellScopedChora (d + 5) 0
      (impF (andF (wLngnTermF (var 4) (var 2) (var 1))
        (wLngnTermF (var 3) (var 2) (var 0)))
        (existsF (existsF (existsF
          (andF (lngnPairCodeF tag (var 7) (var 6) (var 2))
            (andF (addF (var 4) (var 3) (var 1))
              (andF (succF (var 1) (var 0))
                (lngnTripleMemF (var 2) (var 5) (var 0) (liftTerm 8 S))))))))) = true :=
    wf_forallF_body hB4
  rw [forallF_eval_canon M trPred _ hExp hB1 x env cEnv]
  simp only [forallF_eval_canon M trPred _ hB1 hB2]
  simp only [forallF_eval_canon M trPred _ hB2 hB3]
  simp only [forallF_eval_canon M trPred _ hB3 hB4]
  simp only [forallF_eval_canon M trPred _ hB4 hB5]
  have hAnt : WellScopedChora (d + 5) 0
      (andF (wLngnTermF (var 4) (var 2) (var 1))
        (wLngnTermF (var 3) (var 2) (var 0))) = true :=
    wf_impF_left hB5
  have hCons : WellScopedChora (d + 5) 0
      (existsF (existsF (existsF
        (andF (lngnPairCodeF tag (var 7) (var 6) (var 2))
          (andF (addF (var 4) (var 3) (var 1))
            (andF (succF (var 1) (var 0))
              (lngnTripleMemF (var 2) (var 5) (var 0) (liftTerm 8 S)))))))) = true :=
    wf_impF_right hB5
  simp only [impF_eval_canon M trPred _ _ hB5 hAnt hCons]
  simp only [lngnFormAntEM_eval M trPred (d := d) S hS _ _ _ _ _ x _ cEnv hAnt]
  simp only [lngnFormStepTag_eval tag M trPred (d := d) S hS _ _ _ _ _ x _ cEnv hCons]
  constructor
  · intro H c1 c2 d0 l1 l2 ht1 ht2
    rcases ht1 with ⟨t1, hws1, hc1, hl1⟩
    rcases ht2 with ⟨t2, hws2, hc2, hl2⟩
    have hant : LngnFormAntEM M (baseObj M (M.natEmbed c1)) (baseObj M (M.natEmbed c2))
        (baseObj M (M.natEmbed d0)) (baseObj M (M.natEmbed l1))
        (baseObj M (M.natEmbed l2)) :=
      ⟨⟨c1, d0, l1, rfl, rfl, rfl, t1, hws1, hc1, hl1⟩,
        ⟨c2, d0, l2, rfl, rfl, rfl, t2, hws2, hc2, hl2⟩⟩
    have hstep := H (baseObj M (M.natEmbed c1)) (baseObj M (M.natEmbed c2))
      (baseObj M (M.natEmbed d0)) (baseObj M (M.natEmbed l1))
      (baseObj M (M.natEmbed l2)) hant
    rcases hstep with ⟨x1, x2, x3, ⟨av, bv, rv, hc1E, hc2E, hx1, hrv⟩,
      ⟨m, n, p, hl1E, hl2E, hx2, hsum⟩, hsucc,
      ⟨av', bv', cv', code, hx1av, hd0E, hx3cv, hcode, hmem⟩⟩
    have hav : av = c1 := (M.natEmbed_inj (baseObj_injective M hc1E)).symm
    have hbv : bv = c2 := (M.natEmbed_inj (baseObj_injective M hc2E)).symm
    have hm' : m = l1 := (M.natEmbed_inj (baseObj_injective M hl1E)).symm
    have hn' : n = l2 := (M.natEmbed_inj (baseObj_injective M hl2E)).symm
    have hp' : p = l1 + l2 := by
      rw [← hm', ← hn']
      exact hsum.symm
    have hab : av' = rv :=
      M.natEmbed_inj (baseObj_injective M (hx1av.symm.trans hx1))
    have hbv' : bv' = d0 := M.natEmbed_inj (baseObj_injective M hd0E.symm)
    have hx3 : x3 = baseObj M (M.natEmbed (p + 1)) :=
      succObj_eq_of_base_left M (k := p) hx2 hsucc
    have hcv' : cv' = p + 1 :=
      M.natEmbed_inj (baseObj_injective M (hx3cv.symm.trans hx3))
    have hcode' : code3 (1 + Nat.pair tag (Nat.pair c1 c2)) d0 (l1 + l2 + 1) = code := by
      rw [← hcode, hab, hrv, hav, hbv, hbv', hcv', hp']
    rw [hcode']
    exact hmem
  · intro H a b c d0 e hant
    rcases hant with
      ⟨⟨cv1, dv1, lv1, ha1, hc1, hd01, t1, hws1, hcv1, hlv1⟩,
        ⟨cv2, dv2, lv2, hb2, hc2, he2, t2, hws2, hcv2, hlv2⟩⟩
    have hdv : dv1 = dv2 :=
      M.natEmbed_inj (baseObj_injective M (hc1.symm.trans hc2))
    have hws2' : WellScopedTerm dv1 t2 = true := by
      rw [hdv]
      exact hws2
    have hclosed := H cv1 cv2 dv1 lv1 lv2 ⟨t1, hws1, hcv1, hlv1⟩
      ⟨t2, hws2', hcv2, hlv2⟩
    refine ⟨baseObj M (M.natEmbed (1 + Nat.pair tag (Nat.pair cv1 cv2))),
      baseObj M (M.natEmbed (lv1 + lv2)),
      baseObj M (M.natEmbed (lv1 + lv2 + 1)), ?_, ?_, ?_, ?_⟩
    · exact ⟨cv1, cv2, 1 + Nat.pair tag (Nat.pair cv1 cv2), ha1, hb2, rfl, rfl⟩
    · exact ⟨lv1, lv2, lv1 + lv2, hd01, he2, rfl, rfl⟩
    · exact succCond_base M (lv1 + lv2)
    · exact ⟨1 + Nat.pair tag (Nat.pair cv1 cv2), dv1, lv1 + lv2 + 1,
        code3 (1 + Nat.pair tag (Nat.pair cv1 cv2)) dv1 (lv1 + lv2 + 1),
        rfl, hc1, rfl, rfl, hclosed⟩

private theorem lngnFormRuleEF_eval (M : UniverseModel.{u})
    (trPred : HigherObj M.Carrier → HigherObj M.Carrier → Prop) {d : ℕ} (S : ChoraTerm)
    (hS : WellScopedChoraTerm d S = true)
    (h : WellScopedChora d 0 (lngnFormRuleEF S) = true)
    (x : HigherObj M.Carrier) (env : Fin d → HigherObj M.Carrier)
    (cEnv : Fin 0 → MetaClass M.Carrier) :
    ChoraEvalWith M trPred (lngnFormRuleEF S) h x env cEnv ↔
      LngnFormClosedE M (ChoraEvalTerm M S hS x env) := by
  exact lngnFormAtomRuleF_eval 0 M trPred S hS h x env cEnv

private theorem lngnFormRuleMF_eval (M : UniverseModel.{u})
    (trPred : HigherObj M.Carrier → HigherObj M.Carrier → Prop) {d : ℕ} (S : ChoraTerm)
    (hS : WellScopedChoraTerm d S = true)
    (h : WellScopedChora d 0 (lngnFormRuleMF S) = true)
    (x : HigherObj M.Carrier) (env : Fin d → HigherObj M.Carrier)
    (cEnv : Fin 0 → MetaClass M.Carrier) :
    ChoraEvalWith M trPred (lngnFormRuleMF S) h x env cEnv ↔
      LngnFormClosedM M (ChoraEvalTerm M S hS x env) := by
  exact lngnFormAtomRuleF_eval 1 M trPred S hS h x env cEnv

/-- Semantic reading of one `lngnTripleMemF` occurrence at fixed higher values. -/
private def LngnFormTripleSem (M : UniverseModel.{u}) (S : HigherObj M.Carrier)
    (a c d0 : HigherObj M.Carrier) : Prop :=
  ∃ av bv cv code : ℕ, a = baseObj M (M.natEmbed av) ∧
    c = baseObj M (M.natEmbed bv) ∧ d0 = baseObj M (M.natEmbed cv) ∧
    code3 av bv cv = code ∧ higherMem M (baseObj M (M.natEmbed code)) S

/-- Semantic reading of the antecedent of the conjunction rule. -/
private def LngnFormAntC (M : UniverseModel.{u}) (S : HigherObj M.Carrier)
    (a b c d0 e : HigherObj M.Carrier) : Prop :=
  LngnFormTripleSem M S a c d0 ∧ LngnFormTripleSem M S b c e

private theorem lngnFormAntC_eval (M : UniverseModel.{u})
    (trPred : HigherObj M.Carrier → HigherObj M.Carrier → Prop) {d : ℕ}
    (S : ChoraTerm) (hS : WellScopedChoraTerm d S = true)
    (a b c d0 e : HigherObj M.Carrier) (x : HigherObj M.Carrier)
    (env : Fin d → HigherObj M.Carrier) (cEnv : Fin 0 → MetaClass M.Carrier)
    (h : WellScopedChora (d + 5) 0
      (andF (lngnTripleMemF (var 4) (var 2) (var 1) (liftTerm 5 S))
        (lngnTripleMemF (var 3) (var 2) (var 0) (liftTerm 5 S))) = true) :
    ChoraEvalWith M trPred
      (andF (lngnTripleMemF (var 4) (var 2) (var 1) (liftTerm 5 S))
        (lngnTripleMemF (var 3) (var 2) (var 0) (liftTerm 5 S)))
      h x (choraPushEnv e (choraPushEnv d0 (choraPushEnv c (choraPushEnv b (choraPushEnv a env))))) cEnv ↔
        LngnFormAntC M (ChoraEvalTerm M S hS x env) a b c d0 e := by
  have h1 : WellScopedChora (d + 5) 0
      (lngnTripleMemF (var 4) (var 2) (var 1) (liftTerm 5 S)) = true :=
    wf_andF_left h
  have h2 : WellScopedChora (d + 5) 0
      (lngnTripleMemF (var 3) (var 2) (var 0) (liftTerm 5 S)) = true :=
    wf_andF_right h
  simp only [andF_eval_canon M trPred _ _ h h1 h2]
  simp only [lngnTripleMemF_eval M trPred (var 4) (var 2) (var 1) (liftTerm 5 S)
      (wellScoped_var (d := d + 5) (k := 4) (by omega))
      (wellScoped_var (d := d + 5) (k := 2) (by omega))
      (wellScoped_var (d := d + 5) (k := 1) (by omega))
      (wellScoped_liftTerm 5 hS) h1,
    lngnTripleMemF_eval M trPred (var 3) (var 2) (var 0) (liftTerm 5 S)
      (wellScoped_var (d := d + 5) (k := 3) (by omega))
      (wellScoped_var (d := d + 5) (k := 2) (by omega))
      (wellScoped_var (d := d + 5) (by omega))
      (wellScoped_liftTerm 5 hS) h2]
  simp only [choraEvalTerm_var_zero, choraEvalTerm_var_succ_auto,
    choraEvalTerm_liftTerm_succ, choraEvalTerm_liftTerm_zero_auto,
    choraEvalTerm_proof_irrel M d S _ hS]
  rfl

private theorem lngnFormRuleCF_eval (M : UniverseModel.{u})
    (trPred : HigherObj M.Carrier → HigherObj M.Carrier → Prop) {d : ℕ}
    (S : ChoraTerm) (hS : WellScopedChoraTerm d S = true)
    (h : WellScopedChora d 0 (lngnFormRuleCF S) = true)
    (x : HigherObj M.Carrier) (env : Fin d → HigherObj M.Carrier)
    (cEnv : Fin 0 → MetaClass M.Carrier) :
    ChoraEvalWith M trPred (lngnFormRuleCF S) h x env cEnv ↔
      LngnFormClosedC M (ChoraEvalTerm M S hS x env) := by
  have hExp : WellScopedChora d 0 (lngnFormRuleCF S) = true := h
  unfold lngnFormRuleCF at hExp
  rw [choraEvalWith_proof_irrel M trPred (lngnFormRuleCF S) h hExp x env cEnv]
  unfold lngnFormRuleCF
  have hB1 : WellScopedChora (d + 1) 0
      (forallF (forallF (forallF (forallF
        (impF (andF (lngnTripleMemF (var 4) (var 2) (var 1) (liftTerm 5 S))
          (lngnTripleMemF (var 3) (var 2) (var 0) (liftTerm 5 S)))
          (existsF (existsF (existsF
            (andF (lngnPairCodeF 3 (var 7) (var 6) (var 2))
              (andF (addF (var 4) (var 3) (var 1))
                (andF (succF (var 1) (var 0))
                  (lngnTripleMemF (var 2) (var 5) (var 0) (liftTerm 8 S))))))))))))) = true :=
    wf_forallF_body hExp
  have hB2 : WellScopedChora (d + 2) 0
      (forallF (forallF (forallF
        (impF (andF (lngnTripleMemF (var 4) (var 2) (var 1) (liftTerm 5 S))
          (lngnTripleMemF (var 3) (var 2) (var 0) (liftTerm 5 S)))
          (existsF (existsF (existsF
            (andF (lngnPairCodeF 3 (var 7) (var 6) (var 2))
              (andF (addF (var 4) (var 3) (var 1))
                (andF (succF (var 1) (var 0))
                  (lngnTripleMemF (var 2) (var 5) (var 0) (liftTerm 8 S)))))))))))) = true :=
    wf_forallF_body hB1
  have hB3 : WellScopedChora (d + 3) 0
      (forallF (forallF
        (impF (andF (lngnTripleMemF (var 4) (var 2) (var 1) (liftTerm 5 S))
          (lngnTripleMemF (var 3) (var 2) (var 0) (liftTerm 5 S)))
          (existsF (existsF (existsF
            (andF (lngnPairCodeF 3 (var 7) (var 6) (var 2))
              (andF (addF (var 4) (var 3) (var 1))
                (andF (succF (var 1) (var 0))
                  (lngnTripleMemF (var 2) (var 5) (var 0) (liftTerm 8 S))))))))))) = true :=
    wf_forallF_body hB2
  have hB4 : WellScopedChora (d + 4) 0
      (forallF
        (impF (andF (lngnTripleMemF (var 4) (var 2) (var 1) (liftTerm 5 S))
          (lngnTripleMemF (var 3) (var 2) (var 0) (liftTerm 5 S)))
          (existsF (existsF (existsF
            (andF (lngnPairCodeF 3 (var 7) (var 6) (var 2))
              (andF (addF (var 4) (var 3) (var 1))
                (andF (succF (var 1) (var 0))
                  (lngnTripleMemF (var 2) (var 5) (var 0) (liftTerm 8 S)))))))))) = true :=
    wf_forallF_body hB3
  have hB5 : WellScopedChora (d + 5) 0
      (impF (andF (lngnTripleMemF (var 4) (var 2) (var 1) (liftTerm 5 S))
        (lngnTripleMemF (var 3) (var 2) (var 0) (liftTerm 5 S)))
        (existsF (existsF (existsF
          (andF (lngnPairCodeF 3 (var 7) (var 6) (var 2))
            (andF (addF (var 4) (var 3) (var 1))
              (andF (succF (var 1) (var 0))
                (lngnTripleMemF (var 2) (var 5) (var 0) (liftTerm 8 S))))))))) = true :=
    wf_forallF_body hB4
  rw [forallF_eval_canon M trPred _ hExp hB1 x env cEnv]
  simp only [forallF_eval_canon M trPred _ hB1 hB2]
  simp only [forallF_eval_canon M trPred _ hB2 hB3]
  simp only [forallF_eval_canon M trPred _ hB3 hB4]
  simp only [forallF_eval_canon M trPred _ hB4 hB5]
  have hAnt : WellScopedChora (d + 5) 0
      (andF (lngnTripleMemF (var 4) (var 2) (var 1) (liftTerm 5 S))
        (lngnTripleMemF (var 3) (var 2) (var 0) (liftTerm 5 S))) = true :=
    wf_impF_left hB5
  have hCons : WellScopedChora (d + 5) 0
      (existsF (existsF (existsF
        (andF (lngnPairCodeF 3 (var 7) (var 6) (var 2))
          (andF (addF (var 4) (var 3) (var 1))
            (andF (succF (var 1) (var 0))
              (lngnTripleMemF (var 2) (var 5) (var 0) (liftTerm 8 S)))))))) = true :=
    wf_impF_right hB5
  simp only [impF_eval_canon M trPred _ _ hB5 hAnt hCons]
  simp only [lngnFormAntC_eval M trPred (d := d) S hS _ _ _ _ _ x _ cEnv hAnt]
  simp only [lngnFormStepTag_eval 3 M trPred (d := d) S hS _ _ _ _ _ x _ cEnv hCons]
  constructor
  · intro H c1 c2 d0 l1 l2 hmem1 hmem2
    have hant : LngnFormAntC M (ChoraEvalTerm M S hS x env)
        (baseObj M (M.natEmbed c1)) (baseObj M (M.natEmbed c2))
        (baseObj M (M.natEmbed d0)) (baseObj M (M.natEmbed l1))
        (baseObj M (M.natEmbed l2)) :=
      ⟨⟨c1, d0, l1, code3 c1 d0 l1, rfl, rfl, rfl, rfl, hmem1⟩,
        ⟨c2, d0, l2, code3 c2 d0 l2, rfl, rfl, rfl, rfl, hmem2⟩⟩
    have hstep := H (baseObj M (M.natEmbed c1)) (baseObj M (M.natEmbed c2))
      (baseObj M (M.natEmbed d0)) (baseObj M (M.natEmbed l1))
      (baseObj M (M.natEmbed l2)) hant
    rcases hstep with ⟨x1, x2, x3, ⟨av, bv, rv, hc1E, hc2E, hx1, hrv⟩,
      ⟨m, n, p, hl1E, hl2E, hx2, hsum⟩, hsucc,
      ⟨av', bv', cv', code, hx1av, hd0E, hx3cv, hcode, hmem⟩⟩
    have hav : av = c1 := (M.natEmbed_inj (baseObj_injective M hc1E)).symm
    have hbv : bv = c2 := (M.natEmbed_inj (baseObj_injective M hc2E)).symm
    have hm' : m = l1 := (M.natEmbed_inj (baseObj_injective M hl1E)).symm
    have hn' : n = l2 := (M.natEmbed_inj (baseObj_injective M hl2E)).symm
    have hp' : p = l1 + l2 := by
      rw [← hm', ← hn']
      exact hsum.symm
    have hab : av' = rv :=
      M.natEmbed_inj (baseObj_injective M (hx1av.symm.trans hx1))
    have hbv' : bv' = d0 := M.natEmbed_inj (baseObj_injective M hd0E.symm)
    have hx3 : x3 = baseObj M (M.natEmbed (p + 1)) :=
      succObj_eq_of_base_left M (k := p) hx2 hsucc
    have hcv' : cv' = p + 1 :=
      M.natEmbed_inj (baseObj_injective M (hx3cv.symm.trans hx3))
    have hcode' : code3 (1 + Nat.pair 3 (Nat.pair c1 c2)) d0 (l1 + l2 + 1) = code := by
      rw [← hcode, hab, hrv, hav, hbv, hbv', hcv', hp']
    rw [hcode']
    exact hmem
  · intro H a b c d0 e hant
    rcases hant with
      ⟨⟨av1, bv1, cv1, code1, ha1, hc1, hd01, hcode1, hmem1⟩,
        ⟨av2, bv2, cv2, code2, hb2, hc2, he2, hcode2, hmem2⟩⟩
    have hbv_eq : bv2 = bv1 :=
      (M.natEmbed_inj (baseObj_injective M (hc1.symm.trans hc2))).symm
    have hmem1' : higherMem M (baseObj M (M.natEmbed (code3 av1 bv1 cv1)))
        (ChoraEvalTerm M S hS x env) := by
      rw [hcode1]
      exact hmem1
    have hmem2' : higherMem M (baseObj M (M.natEmbed (code3 av2 bv1 cv2)))
        (ChoraEvalTerm M S hS x env) := by
      rw [← hbv_eq, hcode2]
      exact hmem2
    have hclosed := H av1 av2 bv1 cv1 cv2 hmem1' hmem2'
    refine ⟨baseObj M (M.natEmbed (1 + Nat.pair 3 (Nat.pair av1 av2))),
      baseObj M (M.natEmbed (cv1 + cv2)),
      baseObj M (M.natEmbed (cv1 + cv2 + 1)), ?_, ?_, ?_, ?_⟩
    · exact ⟨av1, av2, 1 + Nat.pair 3 (Nat.pair av1 av2), ha1, hb2, rfl, rfl⟩
    · exact ⟨cv1, cv2, cv1 + cv2, hd01, he2, rfl, rfl⟩
    · exact succCond_base M (cv1 + cv2)
    · exact ⟨1 + Nat.pair 3 (Nat.pair av1 av2), bv1, cv1 + cv2 + 1,
        code3 (1 + Nat.pair 3 (Nat.pair av1 av2)) bv1 (cv1 + cv2 + 1),
        rfl, hc1, rfl, rfl, hclosed⟩

private theorem wLngnFormForall_eval (M : UniverseModel.{u})
    (trPred : HigherObj M.Carrier → HigherObj M.Carrier → Prop) {d : ℕ}
    (c d0 l : ChoraTerm)
    (hc : WellScopedChoraTerm d c = true) (hd : WellScopedChoraTerm d d0 = true)
    (hl : WellScopedChoraTerm d l = true)
    (h : WellScopedChora d 0
      (forallF (impF
        (andF (lngnFormRuleEF (var 0))
          (andF (lngnFormRuleMF (var 0))
            (andF (lngnFormRuleNF (var 0))
              (andF (lngnFormRuleCF (var 0)) (lngnFormRuleQF (var 0))))))
        (existsF (andF (code3F (liftTerm 2 c) (liftTerm 2 d0) (liftTerm 2 l) (var 0))
          (.m (var 0) (var 1)))))) = true)
    (x : HigherObj M.Carrier) (env : Fin d → HigherObj M.Carrier)
    (cEnv : Fin 0 → MetaClass M.Carrier) :
    ChoraEvalWith M trPred
      (forallF (impF
        (andF (lngnFormRuleEF (var 0))
          (andF (lngnFormRuleMF (var 0))
            (andF (lngnFormRuleNF (var 0))
              (andF (lngnFormRuleCF (var 0)) (lngnFormRuleQF (var 0))))))
        (existsF (andF (code3F (liftTerm 2 c) (liftTerm 2 d0) (liftTerm 2 l) (var 0))
          (.m (var 0) (var 1)))))) h x env cEnv ↔
      ∀ S : HigherObj M.Carrier,
        LngnFormClosed M S →
          ∃ av bv cv : ℕ,
            ChoraEvalTerm M c hc x env = baseObj M (M.natEmbed av) ∧
            ChoraEvalTerm M d0 hd x env = baseObj M (M.natEmbed bv) ∧
            ChoraEvalTerm M l hl x env = baseObj M (M.natEmbed cv) ∧
            higherMem M (baseObj M (M.natEmbed (code3 av bv cv))) S := by
  have hBody : WellScopedChora (d + 1) 0
      (impF
        (andF (lngnFormRuleEF (var 0))
          (andF (lngnFormRuleMF (var 0))
            (andF (lngnFormRuleNF (var 0))
              (andF (lngnFormRuleCF (var 0)) (lngnFormRuleQF (var 0))))))
        (existsF (andF (code3F (liftTerm 2 c) (liftTerm 2 d0) (liftTerm 2 l) (var 0))
          (.m (var 0) (var 1))))) = true := h
  have hCon : WellScopedChora (d + 1) 0
      (existsF (andF (code3F (liftTerm 2 c) (liftTerm 2 d0) (liftTerm 2 l) (var 0))
        (.m (var 0) (var 1)))) = true := by
    apply existsF_wellScoped
    apply andF_wellScoped
    · exact code3F_wellScoped (wellScoped_liftTerm 2 hc) (wellScoped_liftTerm 2 hd)
        (wellScoped_liftTerm 2 hl) (wellScoped_var (d := d + 2) (by omega))
    · exact memF_wellScoped (wellScoped_var (d := d + 2) (by omega))
        (wellScoped_var (d := d + 2) (k := 1) (by omega))
  have hAnd : WellScopedChora (d + 2) 0
      (andF (code3F (liftTerm 2 c) (liftTerm 2 d0) (liftTerm 2 l) (var 0))
        (.m (var 0) (var 1))) = true := hCon
  rw [forallF_eval M trPred]
  change (∀ S : HigherObj M.Carrier, ChoraEvalWith M trPred
    (impF
      (andF (lngnFormRuleEF (var 0))
        (andF (lngnFormRuleMF (var 0))
          (andF (lngnFormRuleNF (var 0))
            (andF (lngnFormRuleCF (var 0)) (lngnFormRuleQF (var 0))))))
      (existsF (andF (code3F (liftTerm 2 c) (liftTerm 2 d0) (liftTerm 2 l) (var 0))
        (.m (var 0) (var 1))))) hBody x (choraPushEnv S env) cEnv) ↔ _
  simp only [impF_eval M trPred, andF_eval M trPred, existsF_eval M trPred,
    lngnFormRuleEF_eval M trPred (d := d + 1) (var 0)
      (wellScoped_var (d := d + 1) (by omega)) _,
    lngnFormRuleMF_eval M trPred (d := d + 1) (var 0)
      (wellScoped_var (d := d + 1) (by omega)) _,
    lngnFormRuleNF_eval M trPred (d := d + 1) (var 0)
      (wellScoped_var (d := d + 1) (by omega)) _,
    lngnFormRuleCF_eval M trPred (d := d + 1) (var 0)
      (wellScoped_var (d := d + 1) (by omega)) _,
    lngnFormRuleQF_eval M trPred (d := d + 1) (var 0)
      (wellScoped_var (d := d + 1) (by omega)) _,
    code3F_eval M trPred (liftTerm 2 c) (liftTerm 2 d0) (liftTerm 2 l) (var 0)
      (wellScoped_liftTerm 2 hc) (wellScoped_liftTerm 2 hd) (wellScoped_liftTerm 2 hl)
      (wellScoped_var (d := d + 2) (by omega)) _,
    ChoraEvalWith, choraEvalTerm_var_zero, choraEvalTerm_var_succ_auto,
    choraEvalTerm_liftTerm_succ, choraEvalTerm_liftTerm_zero_auto,
    choraEvalTerm_proof_irrel M d c _ hc, choraEvalTerm_proof_irrel M d d0 _ hd,
    choraEvalTerm_proof_irrel M d l _ hl]
  change (∀ S : HigherObj M.Carrier,
    LngnFormClosedE M S ∧ LngnFormClosedM M S ∧ LngnFormClosedN M S ∧
      LngnFormClosedC M S ∧ LngnFormClosedQ M S →
      ChoraEvalWith M trPred
        (existsF (andF (code3F (liftTerm 2 c) (liftTerm 2 d0) (liftTerm 2 l) (var 0))
          (.m (var 0) (var 1)))) hCon x (choraPushEnv S env) cEnv) ↔ _
  simp only [existsF_eval M trPred, andF_eval M trPred,
    code3F_eval M trPred (liftTerm 2 c) (liftTerm 2 d0) (liftTerm 2 l) (var 0)
      (wellScoped_liftTerm 2 hc) (wellScoped_liftTerm 2 hd) (wellScoped_liftTerm 2 hl)
      (wellScoped_var (d := d + 2) (by omega)) _,
    ChoraEvalWith, choraEvalTerm_var_zero, choraEvalTerm_var_succ_auto,
    choraEvalTerm_liftTerm_succ, choraEvalTerm_liftTerm_zero_auto,
    choraEvalTerm_proof_irrel M d c _ hc, choraEvalTerm_proof_irrel M d d0 _ hd,
    choraEvalTerm_proof_irrel M d l _ hl]
  change (∀ S : HigherObj M.Carrier,
    LngnFormClosedE M S ∧ LngnFormClosedM M S ∧ LngnFormClosedN M S ∧
      LngnFormClosedC M S ∧ LngnFormClosedQ M S →
      ∃ y : HigherObj M.Carrier,
        ChoraEvalWith M trPred
          (andF (code3F (liftTerm 2 c) (liftTerm 2 d0) (liftTerm 2 l) (var 0))
            (.m (var 0) (var 1))) hAnd x (choraPushEnv y (choraPushEnv S env)) cEnv) ↔ _
  simp only [andF_eval M trPred,
    code3F_eval M trPred (liftTerm 2 c) (liftTerm 2 d0) (liftTerm 2 l) (var 0)
      (wellScoped_liftTerm 2 hc) (wellScoped_liftTerm 2 hd) (wellScoped_liftTerm 2 hl)
      (wellScoped_var (d := d + 2) (by omega)) _,
    ChoraEvalWith, choraEvalTerm_var_zero, choraEvalTerm_var_succ_auto,
    choraEvalTerm_liftTerm_succ, choraEvalTerm_liftTerm_zero_auto,
    choraEvalTerm_proof_irrel M d c _ hc, choraEvalTerm_proof_irrel M d d0 _ hd,
    choraEvalTerm_proof_irrel M d l _ hl]
  constructor
  · intro H S hClosed
    rcases H S hClosed with ⟨y, ⟨av, bv, cv, rv, hc', hd', hl', hy, hcode⟩, hmem⟩
    exact ⟨av, bv, cv, hc', hd', hl', by simpa [hy, hcode] using hmem⟩
  · intro H S hClosed
    rcases H S hClosed with ⟨av, bv, cv, hc', hd', hl', hmem⟩
    refine ⟨baseObj M (M.natEmbed (code3 av bv cv)), ?_, hmem⟩
    exact ⟨av, bv, cv, code3 av bv cv, hc', hd', hl', rfl, rfl⟩

private def goodLngnFormS (M : UniverseModel.{u}) : HigherObj M.Carrier :=
  ⟨1, ⟨0, fun n => ∃ code : ℕ, n = M.natEmbed code ∧
    ∃ (φ : LNGNFormula) (dv : ℕ), WellScoped dv φ = true ∧
      code = code3 (lngnAst φ) dv φ.len⟩⟩

private theorem goodLngnFormS_mem_iff (M : UniverseModel.{u}) (code : ℕ) :
    higherMem M (baseObj M (M.natEmbed code)) (goodLngnFormS M) ↔
      ∃ (φ : LNGNFormula) (dv : ℕ), WellScoped dv φ = true ∧
        code = code3 (lngnAst φ) dv φ.len := by
  unfold goodLngnFormS
  simp only [baseObj]
  rw [higherMem_lift M (m := 0) (x := M.natEmbed code)]
  constructor
  · rintro ⟨c', hc', φ, dv, hws, hcode⟩
    have hcc : c' = code := (M.natEmbed_inj hc').symm
    subst hcc
    exact ⟨φ, dv, hws, hcode⟩
  · rintro ⟨φ, dv, hws, hcode⟩
    exact ⟨code, rfl, φ, dv, hws, hcode⟩

private theorem goodLngnFormS_closed (M : UniverseModel.{u}) :
    LngnFormClosed M (goodLngnFormS M) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro c1 c2 d l1 l2 h1 h2
    rcases h1 with ⟨t1, hws1, hc1, hl1⟩
    rcases h2 with ⟨t2, hws2, hc2, hl2⟩
    rw [goodLngnFormS_mem_iff]
    refine ⟨.e t1 t2, d, ?_, ?_⟩
    · simp [WellScoped, hws1, hws2]
    · rw [hc1, hc2, hl1, hl2]
      simp [lngnAst, lngnLen_e]
  · intro c1 c2 d l1 l2 h1 h2
    rcases h1 with ⟨t1, hws1, hc1, hl1⟩
    rcases h2 with ⟨t2, hws2, hc2, hl2⟩
    rw [goodLngnFormS_mem_iff]
    refine ⟨.m t1 t2, d, ?_, ?_⟩
    · simp [WellScoped, hws1, hws2]
    · rw [hc1, hc2, hl1, hl2]
      simp [lngnAst, lngnLen_m]
  · intro c d l hmem
    rw [goodLngnFormS_mem_iff] at hmem ⊢
    rcases hmem with ⟨φ, dv, hws, hcode⟩
    rcases code3_injective hcode with ⟨hc, hd, hl⟩
    refine ⟨.n φ, dv, ?_, ?_⟩
    · simpa [WellScoped] using hws
    · rw [hc, hd, hl]
      simp [lngnAst, lngnLen_n]
  · intro c1 c2 d l1 l2 hmem1 hmem2
    rw [goodLngnFormS_mem_iff] at hmem1 hmem2 ⊢
    rcases hmem1 with ⟨φ1, dv1, hws1, hcode1⟩
    rcases hmem2 with ⟨φ2, dv2, hws2, hcode2⟩
    rcases code3_injective hcode1 with ⟨hc1, hd1, hl1⟩
    rcases code3_injective hcode2 with ⟨hc2, hd2, hl2⟩
    have hws1' : WellScoped d φ1 = true := by
      rw [hd1]
      exact hws1
    have hws2' : WellScoped d φ2 = true := by
      rw [hd2]
      exact hws2
    refine ⟨.c φ1 φ2, d, ?_, ?_⟩
    · simp [WellScoped, hws1', hws2']
    · rw [hc1, hc2, hl1, hl2]
      simp [lngnAst, lngnLen_c]
  · intro c d l hmem
    rw [goodLngnFormS_mem_iff] at hmem ⊢
    rcases hmem with ⟨φ, dv, hws, hcode⟩
    rcases code3_injective hcode with ⟨hc, hd, hl⟩
    have hws' : WellScoped (d + 1) φ = true := by
      rw [hd]
      exact hws
    refine ⟨.q φ, d, ?_, ?_⟩
    · simpa [WellScoped] using hws'
    · rw [hc, hl]
      simp [lngnAst, lngnLen_q]

private theorem lngnForm_closed_mem (M : UniverseModel.{u})
    (S : HigherObj M.Carrier) (hS : LngnFormClosed M S) :
    ∀ (φ : LNGNFormula) (dv : ℕ), WellScoped dv φ = true →
      higherMem M (baseObj M (M.natEmbed
        (code3 (lngnAst φ) dv φ.len))) S := by
  intro φ
  induction φ with
  | e t1 t2 =>
      intro dv hws
      have hws1 : WellScopedTerm dv t1 = true :=
        ((Bool.and_eq_true _ _).mp hws).1
      have hws2 : WellScopedTerm dv t2 = true :=
        ((Bool.and_eq_true _ _).mp hws).2
      have h := hS.1 (lngnAstTerm t1) (lngnAstTerm t2) dv
        (encodeTerm t1).length (encodeTerm t2).length
        ⟨t1, hws1, rfl, rfl⟩ ⟨t2, hws2, rfl, rfl⟩
      simpa [lngnAst, lngnLen_e] using h
  | m t1 t2 =>
      intro dv hws
      have hws1 : WellScopedTerm dv t1 = true :=
        ((Bool.and_eq_true _ _).mp hws).1
      have hws2 : WellScopedTerm dv t2 = true :=
        ((Bool.and_eq_true _ _).mp hws).2
      have h := hS.2.1 (lngnAstTerm t1) (lngnAstTerm t2) dv
        (encodeTerm t1).length (encodeTerm t2).length
        ⟨t1, hws1, rfl, rfl⟩ ⟨t2, hws2, rfl, rfl⟩
      simpa [lngnAst, lngnLen_m] using h
  | n φ ih =>
      intro dv hws
      have h := hS.2.2.1 (lngnAst φ) dv φ.len (ih dv hws)
      simpa [lngnAst, lngnLen_n] using h
  | c φ ψ ihφ ihψ =>
      intro dv hws
      have hws1 : WellScoped dv φ = true :=
        ((Bool.and_eq_true _ _).mp hws).1
      have hws2 : WellScoped dv ψ = true :=
        ((Bool.and_eq_true _ _).mp hws).2
      have h := hS.2.2.2.1 (lngnAst φ) (lngnAst ψ) dv φ.len ψ.len
        (ihφ dv hws1) (ihψ dv hws2)
      simpa [lngnAst, lngnLen_c] using h
  | q φ ih =>
      intro dv hws
      have h := hS.2.2.2.2 (lngnAst φ) dv φ.len (ih (dv + 1) hws)
      simpa [lngnAst, lngnLen_q] using h

theorem wLngnFormF_eval (M : UniverseModel.{u})
    (trPred : HigherObj M.Carrier → HigherObj M.Carrier → Prop) {d : ℕ}
    (c d0 l : ChoraTerm)
    (hc : WellScopedChoraTerm d c = true) (hd : WellScopedChoraTerm d d0 = true)
    (hl : WellScopedChoraTerm d l = true)
    (h : WellScopedChora d 0 (wLngnFormF c d0 l) = true)
    (x : HigherObj M.Carrier) (env : Fin d → HigherObj M.Carrier)
    (cEnv : Fin 0 → MetaClass M.Carrier) :
    ChoraEvalWith M trPred (wLngnFormF c d0 l) h x env cEnv ↔
      ∃ cv dv lv : ℕ,
        ChoraEvalTerm M c hc x env = baseObj M (M.natEmbed cv) ∧
        ChoraEvalTerm M d0 hd x env = baseObj M (M.natEmbed dv) ∧
        ChoraEvalTerm M l hl x env = baseObj M (M.natEmbed lv) ∧
        ∃ φ : LNGNFormula, WellScoped dv φ = true ∧
          cv = lngnAst φ ∧ lv = φ.len := by
  have hExp : WellScopedChora d 0 (wLngnFormF c d0 l) = true := h
  unfold wLngnFormF at hExp
  rw [choraEvalWith_proof_irrel M trPred (wLngnFormF c d0 l) h hExp x env cEnv]
  unfold wLngnFormF
  simp only [andF_eval M trPred,
    stdNatF_eval M trPred c _ hc, stdNatF_eval M trPred d0 _ hd,
    stdNatF_eval M trPred l _ hl,
    wLngnFormForall_eval M trPred (d := d) c d0 l hc hd hl _]
  constructor
  · rintro ⟨⟨cv, hc'⟩, ⟨dv, hd'⟩, ⟨lv, hl'⟩, Hall⟩
    rcases Hall (goodLngnFormS M) (goodLngnFormS_closed M) with
      ⟨av, bv, cv', hcav, hdav, hlav, hmem⟩
    have hav : av = cv := M.natEmbed_inj (baseObj_injective M (hcav.symm.trans hc'))
    have hbv : bv = dv := M.natEmbed_inj (baseObj_injective M (hdav.symm.trans hd'))
    have hcv' : cv' = lv := M.natEmbed_inj (baseObj_injective M (hlav.symm.trans hl'))
    rcases (goodLngnFormS_mem_iff M (code3 av bv cv')).1 hmem with
      ⟨φ, dv', hws, hcode⟩
    rcases code3_injective hcode with ⟨h1, h2, h3⟩
    refine ⟨cv, dv, lv, hc', hd', hl', φ, ?_, ?_, ?_⟩
    · simpa [h2.symm.trans hbv] using hws
    · exact hav.symm.trans h1
    · exact hcv'.symm.trans h3
  · rintro ⟨cv, dv, lv, hc', hd', hl', φ, hws, hcv, hlv⟩
    refine ⟨⟨cv, hc'⟩, ⟨dv, hd'⟩, ⟨lv, hl'⟩, ?_⟩
    intro S hSclosed
    have hmem := lngnForm_closed_mem M S hSclosed φ dv hws
    exact ⟨cv, dv, lv, hc', hd', hl', by simpa [hcv, hlv] using hmem⟩

theorem lngnClosedLenLeF_eval (M : UniverseModel.{u})
    (trPred : HigherObj M.Carrier → HigherObj M.Carrier → Prop) {d : ℕ}
    (c n : ChoraTerm)
    (hc : WellScopedChoraTerm d c = true) (hn : WellScopedChoraTerm d n = true)
    (h : WellScopedChora d 0 (lngnClosedLenLeF c n) = true)
    (x : HigherObj M.Carrier) (env : Fin d → HigherObj M.Carrier)
    (cEnv : Fin 0 → MetaClass M.Carrier) :
    ChoraEvalWith M trPred (lngnClosedLenLeF c n) h x env cEnv ↔
      ∃ cv nv : ℕ,
        ChoraEvalTerm M c hc x env = baseObj M (M.natEmbed cv) ∧
        ChoraEvalTerm M n hn x env = baseObj M (M.natEmbed nv) ∧
        ∃ φ : LNGNFormula, WellScoped 0 φ = true ∧
          cv = lngnAst φ ∧ φ.len ≤ nv := by
  have hExp : WellScopedChora d 0 (lngnClosedLenLeF c n) = true := h
  unfold lngnClosedLenLeF at hExp
  rw [choraEvalWith_proof_irrel M trPred (lngnClosedLenLeF c n) h hExp x env cEnv]
  unfold lngnClosedLenLeF
  have h1 : WellScopedChora d 0 (stdNatF c) = true := wf_andF_left hExp
  have hR1 : WellScopedChora d 0
      (andF (stdNatF n)
        (existsF (existsF
          (andF (zeroF (var 1))
            (andF (stdNatF (var 0))
              (andF (natLeF (var 0) (liftTerm 2 n))
                (wLngnFormF (liftTerm 2 c) (var 1) (var 0)))))))) = true :=
    wf_andF_right hExp
  have h2 : WellScopedChora d 0 (stdNatF n) = true := wf_andF_left hR1
  have hE : WellScopedChora d 0
      (existsF (existsF
        (andF (zeroF (var 1))
          (andF (stdNatF (var 0))
            (andF (natLeF (var 0) (liftTerm 2 n))
              (wLngnFormF (liftTerm 2 c) (var 1) (var 0))))))) = true :=
    wf_andF_right hR1
  rw [andF_eval_canon M trPred _ _ hExp h1 hR1]
  rw [andF_eval_canon M trPred _ _ hR1 h2 hE]
  rw [stdNatF_eval M trPred c h1 hc]
  rw [stdNatF_eval M trPred n h2 hn]
  have hE1 : WellScopedChora (d + 1) 0
      (existsF
        (andF (zeroF (var 1))
          (andF (stdNatF (var 0))
            (andF (natLeF (var 0) (liftTerm 2 n))
              (wLngnFormF (liftTerm 2 c) (var 1) (var 0)))))) = true :=
    wf_existsF_body hE
  have hBody : WellScopedChora (d + 2) 0
      (andF (zeroF (var 1))
        (andF (stdNatF (var 0))
          (andF (natLeF (var 0) (liftTerm 2 n))
            (wLngnFormF (liftTerm 2 c) (var 1) (var 0))))) = true :=
    wf_existsF_body hE1
  rw [existsF_eval_canon M trPred _ hE hE1 x env cEnv]
  simp only [existsF_eval_canon M trPred _ hE1 hBody]
  have hz : WellScopedChora (d + 2) 0 (zeroF (var 1)) = true := wf_andF_left hBody
  have hr1 : WellScopedChora (d + 2) 0
      (andF (stdNatF (var 0))
        (andF (natLeF (var 0) (liftTerm 2 n))
          (wLngnFormF (liftTerm 2 c) (var 1) (var 0)))) = true := wf_andF_right hBody
  have hl : WellScopedChora (d + 2) 0 (stdNatF (var 0)) = true := wf_andF_left hr1
  have hr2 : WellScopedChora (d + 2) 0
      (andF (natLeF (var 0) (liftTerm 2 n))
        (wLngnFormF (liftTerm 2 c) (var 1) (var 0))) = true := wf_andF_right hr1
  have hle : WellScopedChora (d + 2) 0 (natLeF (var 0) (liftTerm 2 n)) = true :=
    wf_andF_left hr2
  have hwf : WellScopedChora (d + 2) 0
      (wLngnFormF (liftTerm 2 c) (var 1) (var 0)) = true := wf_andF_right hr2
  simp only [andF_eval_canon M trPred _ _ hBody hz hr1]
  simp only [andF_eval_canon M trPred _ _ hr1 hl hr2]
  simp only [andF_eval_canon M trPred _ _ hr2 hle hwf]
  simp only [zeroF_eval M trPred (var 1) hz
      (wellScoped_var (d := d + 2) (k := 1) (by omega)),
    stdNatF_eval M trPred (var 0) hl
      (wellScoped_var (d := d + 2) (by omega)),
    natLeF_eval_auto M trPred (var 0) (liftTerm 2 n) hle,
    wLngnFormF_eval M trPred (liftTerm 2 c) (var 1) (var 0)
      (wellScoped_liftTerm 2 hc)
      (wellScoped_var (d := d + 2) (k := 1) (by omega))
      (wellScoped_var (d := d + 2) (by omega)) hwf]
  simp only [choraEvalTerm_var_zero, choraEvalTerm_var_succ_auto,
    choraEvalTerm_liftTerm_succ, choraEvalTerm_liftTerm_zero_auto,
    choraEvalTerm_proof_irrel M d c _ hc, choraEvalTerm_proof_irrel M d n _ hn]
  constructor
  · rintro ⟨⟨cv, hcv⟩, ⟨nv, hnv⟩, y, y1, hy0, ⟨lv, hl⟩, hle,
      ⟨cv', dv, lv', hcv', hy, hl', φ, hws, hcast, hlen⟩⟩
    have hdv : dv = 0 := by
      have h : baseObj M (M.natEmbed dv) = baseObj M (M.natEmbed 0) := hy.symm.trans hy0
      exact M.natEmbed_inj (baseObj_injective M h)
    have hlvEq : lv = lv' := by
      have h : baseObj M (M.natEmbed lv) = baseObj M (M.natEmbed lv') := hl.symm.trans hl'
      exact M.natEmbed_inj (baseObj_injective M h)
    have hle' : lv' ≤ nv := by
      rw [hl, hnv] at hle
      have h : M.mem (M.natEmbed lv) (M.natEmbed nv) ∨
          M.natEmbed lv = M.natEmbed nv := by
        simpa [baseObj, higherMem] using hle
      have h2 := (natEmbed_le_iff M lv nv).1 h
      rwa [hlvEq] at h2
    refine ⟨cv', nv, hcv', hnv, φ, ?_, hcast, ?_⟩
    · simpa [hdv] using hws
    · simpa [hlen] using hle'
  · rintro ⟨cv, nv, hcv, hnv, φ, hws, hcast, hle⟩
    refine ⟨⟨cv, hcv⟩, ⟨nv, hnv⟩, baseObj M (M.natEmbed 0),
      baseObj M (M.natEmbed φ.len), rfl, ⟨φ.len, rfl⟩, ?_, ?_⟩
    · have h : M.mem (M.natEmbed φ.len) (M.natEmbed nv) ∨
          M.natEmbed φ.len = M.natEmbed nv :=
        (natEmbed_le_iff M φ.len nv).2 hle
      simpa [hnv, baseObj, higherMem] using h
    · exact ⟨cv, 0, φ.len, hcv, rfl, rfl, φ, hws, hcast, rfl⟩

theorem wLngnFormF_eval_nat (M : UniverseModel.{u})
    (trPred : HigherObj M.Carrier → HigherObj M.Carrier → Prop) {d : ℕ}
    (c d0 l : ChoraTerm)
    (hc : WellScopedChoraTerm d c = true) (hd : WellScopedChoraTerm d d0 = true)
    (hl : WellScopedChoraTerm d l = true)
    (h : WellScopedChora d 0 (wLngnFormF c d0 l) = true)
    (x : HigherObj M.Carrier) (env : Fin d → HigherObj M.Carrier)
    (cEnv : Fin 0 → MetaClass M.Carrier) (cv dv lv : ℕ)
    (hcv : ChoraEvalTerm M c hc x env = baseObj M (M.natEmbed cv))
    (hdv : ChoraEvalTerm M d0 hd x env = baseObj M (M.natEmbed dv))
    (hlv : ChoraEvalTerm M l hl x env = baseObj M (M.natEmbed lv)) :
    ChoraEvalWith M trPred (wLngnFormF c d0 l) h x env cEnv ↔
      ∃ φ : LNGNFormula, WellScoped dv φ = true ∧ cv = lngnAst φ ∧ lv = φ.len := by
  rw [wLngnFormF_eval M trPred c d0 l hc hd hl h x env cEnv]
  constructor
  · rintro ⟨cv', dv', lv', h1, h2, h3, rest⟩
    have e1 : cv' = cv := M.natEmbed_inj (baseObj_injective M (h1.symm.trans hcv))
    have e2 : dv' = dv := M.natEmbed_inj (baseObj_injective M (h2.symm.trans hdv))
    have e3 : lv' = lv := M.natEmbed_inj (baseObj_injective M (h3.symm.trans hlv))
    simpa only [e1, e2, e3] using rest
  · rintro ⟨φ, hws, hcast, hlen⟩
    exact ⟨cv, dv, lv, hcv, hdv, hlv, φ, hws, hcast, hlen⟩

theorem lngnClosedLenLeF_eval_nat (M : UniverseModel.{u})
    (trPred : HigherObj M.Carrier → HigherObj M.Carrier → Prop) {d : ℕ}
    (c n : ChoraTerm)
    (hc : WellScopedChoraTerm d c = true) (hn : WellScopedChoraTerm d n = true)
    (h : WellScopedChora d 0 (lngnClosedLenLeF c n) = true)
    (x : HigherObj M.Carrier) (env : Fin d → HigherObj M.Carrier)
    (cEnv : Fin 0 → MetaClass M.Carrier) (cv nv : ℕ)
    (hcv : ChoraEvalTerm M c hc x env = baseObj M (M.natEmbed cv))
    (hnv : ChoraEvalTerm M n hn x env = baseObj M (M.natEmbed nv)) :
    ChoraEvalWith M trPred (lngnClosedLenLeF c n) h x env cEnv ↔
      ∃ φ : LNGNFormula, WellScoped 0 φ = true ∧ cv = lngnAst φ ∧ φ.len ≤ nv := by
  rw [lngnClosedLenLeF_eval M trPred c n hc hn h x env cEnv]
  constructor
  · rintro ⟨cv', nv', h1, h2, rest⟩
    have e1 : cv' = cv := M.natEmbed_inj (baseObj_injective M (h1.symm.trans hcv))
    have e2 : nv' = nv := M.natEmbed_inj (baseObj_injective M (h2.symm.trans hnv))
    simpa only [e1, e2] using rest
  · rintro ⟨φ, hws, hcast, hlen⟩
    exact ⟨cv, nv, hcv, hnv, φ, hws, hcast, hlen⟩
