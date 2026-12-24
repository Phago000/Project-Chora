/-
Copyright (c) 2026 Project Chora. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Project Chora
-/
module

public import Chora.ChoraFormRulesAtomBase

/-!
# Composite closure rules for Chora formula codes

The negation, conjunction, existential and class-existential constructors are
closed by four rules over `choraCode4MemF`.
-/

set_option linter.style.longLine false
set_option linter.unusedSimpArgs false
set_option linter.style.multiGoal false
@[expose] public section

universe u

/-- Negation constructor rule. -/
def choraFormRuleNF (S : ChoraTerm) : ChoraFormula :=
  forallF (forallF (forallF (forallF
    (impF (choraCode4MemF (var 3) (var 2) (var 1) (var 0) (liftTerm 4 S))
      (existsF (existsF
        (andF (taggedCodeF 6 (var 5) (var 1))
          (andF (succF (var 2) (var 0))
            (choraCode4MemF (var 1) (var 4) (var 3) (var 0)
              (liftTerm 6 S))))))))))

/-- Conjunction constructor rule. -/
def choraFormRuleCF (S : ChoraTerm) : ChoraFormula :=
  forallF (forallF (forallF (forallF (forallF (forallF
    (impF
      (andF (choraCode4MemF (var 5) (var 3) (var 2) (var 1) (liftTerm 6 S))
        (choraCode4MemF (var 4) (var 3) (var 2) (var 0) (liftTerm 6 S)))
      (existsF (existsF
        (andF (choraTagPairF 7 (var 7) (var 6) (var 1))
          (andF (addSuccF (var 3) (var 2) (var 0))
            (choraCode4MemF (var 1) (var 5) (var 4) (var 0)
              (liftTerm 8 S))))))))))))

/-- Existential-quantifier constructor rule. -/
def choraFormRuleQF (S : ChoraTerm) : ChoraFormula :=
  forallF (forallF (forallF (forallF
    (impF
      (andF (stdNatF (var 2))
        (existsF (andF (succF (var 3) (var 0))
          (choraCode4MemF (var 4) (var 0) (var 2) (var 1)
            (liftTerm 5 S)))))
      (existsF (existsF
        (andF (taggedCodeF 8 (var 5) (var 1))
          (andF (succF (var 2) (var 0))
            (choraCode4MemF (var 1) (var 4) (var 3) (var 0)
              (liftTerm 6 S))))))))))

/-- Class-existential constructor rule. -/
def choraFormRuleQClassF (S : ChoraTerm) : ChoraFormula :=
  forallF (forallF (forallF (forallF
    (impF
      (andF (stdNatF (var 1))
        (existsF (andF (succF (var 2) (var 0))
          (choraCode4MemF (var 4) (var 3) (var 0) (var 1)
            (liftTerm 5 S)))))
      (existsF (existsF
        (andF (taggedCodeF 9 (var 5) (var 1))
          (andF (succF (var 2) (var 0))
            (choraCode4MemF (var 1) (var 4) (var 3) (var 0)
              (liftTerm 6 S))))))))))

theorem choraFormRuleNF_wellScoped {dep : ℕ} {S : ChoraTerm}
    (hS : WellScopedChoraTerm dep S = true) :
    WellScopedChora dep 0 (choraFormRuleNF S) = true := by
  unfold choraFormRuleNF
  apply forallF_wellScoped; apply forallF_wellScoped
  apply forallF_wellScoped; apply forallF_wellScoped
  apply impF_wellScoped
  · exact choraCode4MemF_wellScoped
      (wellScoped_var (d := dep + 4) (k := 3) (by omega))
      (wellScoped_var (d := dep + 4) (k := 2) (by omega))
      (wellScoped_var (d := dep + 4) (k := 1) (by omega))
      (wellScoped_var (d := dep + 4) (by omega))
      (wellScoped_liftTerm 4 hS)
  · apply existsF_wellScoped; apply existsF_wellScoped
    apply andF_wellScoped
    · exact taggedCodeF_wellScoped
        (wellScoped_var (d := dep + 6) (k := 5) (by omega))
        (wellScoped_var (d := dep + 6) (k := 1) (by omega))
    apply andF_wellScoped
    · exact succF_wellScoped
        (wellScoped_var (d := dep + 6) (k := 2) (by omega))
        (wellScoped_var (d := dep + 6) (by omega))
    · exact choraCode4MemF_wellScoped
        (wellScoped_var (d := dep + 6) (k := 1) (by omega))
        (wellScoped_var (d := dep + 6) (k := 4) (by omega))
        (wellScoped_var (d := dep + 6) (k := 3) (by omega))
        (wellScoped_var (d := dep + 6) (by omega))
        (wellScoped_liftTerm 6 hS)

theorem choraFormRuleCF_wellScoped {dep : ℕ} {S : ChoraTerm}
    (hS : WellScopedChoraTerm dep S = true) :
    WellScopedChora dep 0 (choraFormRuleCF S) = true := by
  unfold choraFormRuleCF
  apply forallF_wellScoped; apply forallF_wellScoped
  apply forallF_wellScoped; apply forallF_wellScoped
  apply forallF_wellScoped; apply forallF_wellScoped
  apply impF_wellScoped
  · apply andF_wellScoped
    · exact choraCode4MemF_wellScoped
        (wellScoped_var (d := dep + 6) (k := 5) (by omega))
        (wellScoped_var (d := dep + 6) (k := 3) (by omega))
        (wellScoped_var (d := dep + 6) (k := 2) (by omega))
        (wellScoped_var (d := dep + 6) (k := 1) (by omega))
        (wellScoped_liftTerm 6 hS)
    · exact choraCode4MemF_wellScoped
        (wellScoped_var (d := dep + 6) (k := 4) (by omega))
        (wellScoped_var (d := dep + 6) (k := 3) (by omega))
        (wellScoped_var (d := dep + 6) (k := 2) (by omega))
        (wellScoped_var (d := dep + 6) (by omega))
        (wellScoped_liftTerm 6 hS)
  · apply existsF_wellScoped; apply existsF_wellScoped
    apply andF_wellScoped
    · exact choraTagPairF_wellScoped
        (wellScoped_var (d := dep + 8) (k := 7) (by omega))
        (wellScoped_var (d := dep + 8) (k := 6) (by omega))
        (wellScoped_var (d := dep + 8) (k := 1) (by omega))
    apply andF_wellScoped
    · exact addSuccF_wellScoped
        (wellScoped_var (d := dep + 8) (k := 3) (by omega))
        (wellScoped_var (d := dep + 8) (k := 2) (by omega))
        (wellScoped_var (d := dep + 8) (by omega))
    · exact choraCode4MemF_wellScoped
        (wellScoped_var (d := dep + 8) (k := 1) (by omega))
        (wellScoped_var (d := dep + 8) (k := 5) (by omega))
        (wellScoped_var (d := dep + 8) (k := 4) (by omega))
        (wellScoped_var (d := dep + 8) (by omega))
        (wellScoped_liftTerm 8 hS)

theorem choraFormRuleQF_wellScoped {dep : ℕ} {S : ChoraTerm}
    (hS : WellScopedChoraTerm dep S = true) :
    WellScopedChora dep 0 (choraFormRuleQF S) = true := by
  unfold choraFormRuleQF
  apply forallF_wellScoped; apply forallF_wellScoped
  apply forallF_wellScoped; apply forallF_wellScoped
  apply impF_wellScoped
  · apply andF_wellScoped
    · exact stdNatF_wellScoped (wellScoped_var (d := dep + 4) (k := 2) (by omega))
    · apply existsF_wellScoped
      apply andF_wellScoped
      · exact succF_wellScoped
          (wellScoped_var (d := dep + 5) (k := 3) (by omega))
          (wellScoped_var (d := dep + 5) (by omega))
      · exact choraCode4MemF_wellScoped
          (wellScoped_var (d := dep + 5) (k := 4) (by omega))
          (wellScoped_var (d := dep + 5) (by omega))
          (wellScoped_var (d := dep + 5) (k := 2) (by omega))
          (wellScoped_var (d := dep + 5) (k := 1) (by omega))
          (wellScoped_liftTerm 5 hS)
  · apply existsF_wellScoped; apply existsF_wellScoped
    apply andF_wellScoped
    · exact taggedCodeF_wellScoped
        (wellScoped_var (d := dep + 6) (k := 5) (by omega))
        (wellScoped_var (d := dep + 6) (k := 1) (by omega))
    apply andF_wellScoped
    · exact succF_wellScoped
        (wellScoped_var (d := dep + 6) (k := 2) (by omega))
        (wellScoped_var (d := dep + 6) (by omega))
    · exact choraCode4MemF_wellScoped
        (wellScoped_var (d := dep + 6) (k := 1) (by omega))
        (wellScoped_var (d := dep + 6) (k := 4) (by omega))
        (wellScoped_var (d := dep + 6) (k := 3) (by omega))
        (wellScoped_var (d := dep + 6) (by omega))
        (wellScoped_liftTerm 6 hS)

theorem choraFormRuleQClassF_wellScoped {dep : ℕ} {S : ChoraTerm}
    (hS : WellScopedChoraTerm dep S = true) :
    WellScopedChora dep 0 (choraFormRuleQClassF S) = true := by
  unfold choraFormRuleQClassF
  apply forallF_wellScoped; apply forallF_wellScoped
  apply forallF_wellScoped; apply forallF_wellScoped
  apply impF_wellScoped
  · apply andF_wellScoped
    · exact stdNatF_wellScoped (wellScoped_var (d := dep + 4) (k := 1) (by omega))
    · apply existsF_wellScoped
      apply andF_wellScoped
      · exact succF_wellScoped
          (wellScoped_var (d := dep + 5) (k := 2) (by omega))
          (wellScoped_var (d := dep + 5) (by omega))
      · exact choraCode4MemF_wellScoped
          (wellScoped_var (d := dep + 5) (k := 4) (by omega))
          (wellScoped_var (d := dep + 5) (k := 3) (by omega))
          (wellScoped_var (d := dep + 5) (by omega))
          (wellScoped_var (d := dep + 5) (k := 1) (by omega))
          (wellScoped_liftTerm 5 hS)
  · apply existsF_wellScoped; apply existsF_wellScoped
    apply andF_wellScoped
    · exact taggedCodeF_wellScoped
        (wellScoped_var (d := dep + 6) (k := 5) (by omega))
        (wellScoped_var (d := dep + 6) (k := 1) (by omega))
    apply andF_wellScoped
    · exact succF_wellScoped
        (wellScoped_var (d := dep + 6) (k := 2) (by omega))
        (wellScoped_var (d := dep + 6) (by omega))
    · exact choraCode4MemF_wellScoped
        (wellScoped_var (d := dep + 6) (k := 1) (by omega))
        (wellScoped_var (d := dep + 6) (k := 4) (by omega))
        (wellScoped_var (d := dep + 6) (k := 3) (by omega))
        (wellScoped_var (d := dep + 6) (by omega))
        (wellScoped_liftTerm 6 hS)

theorem choraFormRuleNF_noTr (S : ChoraTerm) :
    noTr (choraFormRuleNF S) = true := by
  simp [choraFormRuleNF, noTr, forallF, impF, existsF, andF,
    choraCode4MemF_noTr, taggedCodeF_noTr, succF_noTr]

theorem choraFormRuleCF_noTr (S : ChoraTerm) :
    noTr (choraFormRuleCF S) = true := by
  simp [choraFormRuleCF, noTr, forallF, impF, existsF, andF,
    choraCode4MemF_noTr, choraTagPairF_noTr, addSuccF_noTr]

theorem choraFormRuleQF_noTr (S : ChoraTerm) :
    noTr (choraFormRuleQF S) = true := by
  simp [choraFormRuleQF, noTr, forallF, impF, existsF, andF,
    stdNatF_noTr, choraCode4MemF_noTr, taggedCodeF_noTr, succF_noTr]

theorem choraFormRuleQClassF_noTr (S : ChoraTerm) :
    noTr (choraFormRuleQClassF S) = true := by
  simp [choraFormRuleQClassF, noTr, forallF, impF, existsF, andF,
    stdNatF_noTr, choraCode4MemF_noTr, taggedCodeF_noTr, succF_noTr]

theorem choraFormRuleNF_len_le (S : ChoraTerm) :
    (choraFormRuleNF S).len ≤
      100000 * (encodeChoraTerm S).length + 17000000 := by
  have hAnt := choraCode4MemF_len_le (var 3) (var 2) (var 1) (var 0) (liftTerm 4 S)
  have hTag := taggedCodeF_len_le 6 (var 5) (var 1)
  have hSucc := succF_len_le (var 2) (var 0)
  have hCode := choraCode4MemF_len_le (var 1) (var 4) (var 3) (var 0) (liftTerm 6 S)
  have hL4 := liftTerm_len_le 4 S
  have hL6 := liftTerm_len_le 6 S
  have h0 := var_len 0; have h1 := var_len 1; have h2 := var_len 2
  have h3 := var_len 3; have h4 := var_len 4; have h5 := var_len 5
  simp only [choraFormRuleNF, forallF_len, impF_len, existsF_len, andF_len]
  omega

theorem choraFormRuleCF_len_le (S : ChoraTerm) :
    (choraFormRuleCF S).len ≤
      100000 * (encodeChoraTerm S).length + 22000000 := by
  have hA1 := choraCode4MemF_len_le (var 5) (var 3) (var 2) (var 1) (liftTerm 6 S)
  have hA2 := choraCode4MemF_len_le (var 4) (var 3) (var 2) (var 0) (liftTerm 6 S)
  have hTag := choraTagPairF_len_le 7 (var 7) (var 6) (var 1)
  have hAdd := addSuccF_len_le (var 3) (var 2) (var 0)
  have hCode := choraCode4MemF_len_le (var 1) (var 5) (var 4) (var 0) (liftTerm 8 S)
  have hL6 := liftTerm_len_le 6 S
  have hL8 := liftTerm_len_le 8 S
  have h0 := var_len 0; have h1 := var_len 1; have h2 := var_len 2
  have h3 := var_len 3; have h4 := var_len 4; have h5 := var_len 5
  have h6 := var_len 6; have h7 := var_len 7
  simp only [choraFormRuleCF, forallF_len, impF_len, existsF_len, andF_len]
  omega

theorem choraFormRuleQF_len_le (S : ChoraTerm) :
    (choraFormRuleQF S).len ≤
      100000 * (encodeChoraTerm S).length + 17000000 := by
  have hStd := stdNatF_len_le (var 2)
  have hSucc1 := succF_len_le (var 3) (var 0)
  have hCode1 := choraCode4MemF_len_le (var 4) (var 0) (var 2) (var 1) (liftTerm 5 S)
  have hTag := taggedCodeF_len_le 8 (var 5) (var 1)
  have hSucc2 := succF_len_le (var 2) (var 0)
  have hCode2 := choraCode4MemF_len_le (var 1) (var 4) (var 3) (var 0) (liftTerm 6 S)
  have hL5 := liftTerm_len_le 5 S
  have hL6 := liftTerm_len_le 6 S
  have h0 := var_len 0; have h1 := var_len 1; have h2 := var_len 2
  have h3 := var_len 3; have h4 := var_len 4; have h5 := var_len 5
  simp only [choraFormRuleQF, forallF_len, impF_len, existsF_len, andF_len]
  omega

theorem choraFormRuleQClassF_len_le (S : ChoraTerm) :
    (choraFormRuleQClassF S).len ≤
      100000 * (encodeChoraTerm S).length + 17000000 := by
  have hStd := stdNatF_len_le (var 1)
  have hSucc1 := succF_len_le (var 2) (var 0)
  have hCode1 := choraCode4MemF_len_le (var 4) (var 3) (var 0) (var 1) (liftTerm 5 S)
  have hTag := taggedCodeF_len_le 9 (var 5) (var 1)
  have hSucc2 := succF_len_le (var 2) (var 0)
  have hCode2 := choraCode4MemF_len_le (var 1) (var 4) (var 3) (var 0) (liftTerm 6 S)
  have hL5 := liftTerm_len_le 5 S
  have hL6 := liftTerm_len_le 6 S
  have h0 := var_len 0; have h1 := var_len 1; have h2 := var_len 2
  have h3 := var_len 3; have h4 := var_len 4; have h5 := var_len 5
  simp only [choraFormRuleQClassF, forallF_len, impF_len, existsF_len, andF_len]
  omega

/-- Semantic closure for the negation constructor. -/
def ChoraFormClosedN (M : UniverseModel.{u}) (S : HigherObj M.Carrier) : Prop :=
  ∀ c d cd l : ℕ,
    higherMem M (baseObj M (M.natEmbed (code4 c d cd l))) S →
    higherMem M (baseObj M (M.natEmbed
      (code4 (1 + Nat.pair 6 c) d cd (l + 1)))) S

/-- Semantic closure for the conjunction constructor. -/
def ChoraFormClosedC (M : UniverseModel.{u}) (S : HigherObj M.Carrier) : Prop :=
  ∀ c₁ c₂ d cd l₁ l₂ : ℕ,
    higherMem M (baseObj M (M.natEmbed (code4 c₁ d cd l₁))) S →
    higherMem M (baseObj M (M.natEmbed (code4 c₂ d cd l₂))) S →
    higherMem M (baseObj M (M.natEmbed
      (code4 (1 + Nat.pair 7 (Nat.pair c₁ c₂)) d cd (l₁ + l₂ + 1)))) S

/-- Semantic closure for the existential constructor. -/
def ChoraFormClosedQ (M : UniverseModel.{u}) (S : HigherObj M.Carrier) : Prop :=
  ∀ c d cd l : ℕ,
    higherMem M (baseObj M (M.natEmbed (code4 c (d + 1) cd l))) S →
    higherMem M (baseObj M (M.natEmbed
      (code4 (1 + Nat.pair 8 c) d cd (l + 1)))) S

/-- Semantic closure for the class-existential constructor. -/
def ChoraFormClosedQClass (M : UniverseModel.{u}) (S : HigherObj M.Carrier) : Prop :=
  ∀ c d cd l : ℕ,
    higherMem M (baseObj M (M.natEmbed (code4 c d (cd + 1) l))) S →
    higherMem M (baseObj M (M.natEmbed
      (code4 (1 + Nat.pair 9 c) d cd (l + 1)))) S

/-- All six semantic closure conditions together. -/
def ChoraFormClosed (M : UniverseModel.{u}) (S : HigherObj M.Carrier) : Prop :=
  ChoraFormClosedBinTerm M S ∧ ChoraFormClosedCMem M S ∧
    ChoraFormClosedN M S ∧ ChoraFormClosedC M S ∧
    ChoraFormClosedQ M S ∧ ChoraFormClosedQClass M S
