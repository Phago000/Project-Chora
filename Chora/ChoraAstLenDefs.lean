/-
Copyright (c) 2026 Project Chora. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Project Chora
-/
module

public import Chora.ChoraFormRulesComp

/-!
# Formula grammar closure formula and length-bound formula

`wChoraFormF c d cd l` says that `c` is the code of a `WellScopedChora d cd`
formula of exact encoded length `l`.  `choraClosedLenLeF c n` says that `c` is
the code of a unary-closed Chora formula of length at most `n`.
-/

set_option linter.style.longLine false
set_option linter.unusedSimpArgs false
set_option linter.style.multiGoal false
@[expose] public section

universe u

/-- Well-scoped Chora formulas of exact encoded length, as a least closed set. -/
def wChoraFormF (c d cd l : ChoraTerm) : ChoraFormula :=
  andF (stdNatF c)
    (andF (stdNatF d)
      (andF (stdNatF cd)
        (andF (stdNatF l)
          (forallF (impF
            (andF (choraFormRuleBinTermF (var 0))
              (andF (choraFormRuleCMemF (var 0))
                (andF (choraFormRuleNF (var 0))
                  (andF (choraFormRuleCF (var 0))
                    (andF (choraFormRuleQF (var 0))
                      (choraFormRuleQClassF (var 0)))))))
            (choraCode4MemF (liftTerm 1 c) (liftTerm 1 d)
              (liftTerm 1 cd) (liftTerm 1 l) (var 0)))))))

/-- Plug-in closed-formula length budget formula. -/
def choraClosedLenLeF (c n : ChoraTerm) : ChoraFormula :=
  andF (stdNatF c)
    (andF (stdNatF n)
      (existsF (existsF
        (andF (zeroF (var 1))
          (andF (stdNatF (var 0))
            (andF (natLeF (var 0) (liftTerm 2 n))
              (wChoraFormF (liftTerm 2 c) (var 1) (var 1) (var 0))))))))

theorem wChoraFormF_wellScoped {dep : ℕ} {c d cd l : ChoraTerm}
    (hc : WellScopedChoraTerm dep c = true)
    (hd : WellScopedChoraTerm dep d = true)
    (hcd : WellScopedChoraTerm dep cd = true)
    (hl : WellScopedChoraTerm dep l = true) :
    WellScopedChora dep 0 (wChoraFormF c d cd l) = true := by
  unfold wChoraFormF
  apply andF_wellScoped
  · exact stdNatF_wellScoped hc
  apply andF_wellScoped
  · exact stdNatF_wellScoped hd
  apply andF_wellScoped
  · exact stdNatF_wellScoped hcd
  apply andF_wellScoped
  · exact stdNatF_wellScoped hl
  apply forallF_wellScoped
  apply impF_wellScoped
  · have hS : WellScopedChoraTerm (dep + 1) (var 0) = true :=
      wellScoped_var (d := dep + 1) (by omega)
    apply andF_wellScoped
    · exact choraFormRuleBinTermF_wellScoped hS
    apply andF_wellScoped
    · exact choraFormRuleCMemF_wellScoped hS
    apply andF_wellScoped
    · exact choraFormRuleNF_wellScoped hS
    apply andF_wellScoped
    · exact choraFormRuleCF_wellScoped hS
    apply andF_wellScoped
    · exact choraFormRuleQF_wellScoped hS
    · exact choraFormRuleQClassF_wellScoped hS
  · exact choraCode4MemF_wellScoped
      (wellScoped_liftTerm 1 hc) (wellScoped_liftTerm 1 hd)
      (wellScoped_liftTerm 1 hcd) (wellScoped_liftTerm 1 hl)
      (wellScoped_var (d := dep + 1) (by omega))

theorem wChoraFormF_noTr (c d cd l : ChoraTerm) :
    noTr (wChoraFormF c d cd l) = true := by
  simp [wChoraFormF, noTr, andF, forallF, impF, stdNatF_noTr,
    choraFormRuleBinTermF_noTr, choraFormRuleCMemF_noTr,
    choraFormRuleNF_noTr, choraFormRuleCF_noTr,
    choraFormRuleQF_noTr, choraFormRuleQClassF_noTr,
    choraCode4MemF_noTr]

theorem wChoraFormF_len_le (c d cd l : ChoraTerm) :
    (wChoraFormF c d cd l).len ≤
      100000 * ((encodeChoraTerm c).length + (encodeChoraTerm d).length +
        (encodeChoraTerm cd).length + (encodeChoraTerm l).length) +
        200000000 := by
  have h1 := choraFormRuleBinTermF_len_le (var 0)
  have h2 := choraFormRuleCMemF_len_le (var 0)
  have h3 := choraFormRuleNF_len_le (var 0)
  have h4 := choraFormRuleCF_len_le (var 0)
  have h5 := choraFormRuleQF_len_le (var 0)
  have h6 := choraFormRuleQClassF_len_le (var 0)
  have hCon := choraCode4MemF_len_le (liftTerm 1 c) (liftTerm 1 d)
    (liftTerm 1 cd) (liftTerm 1 l) (var 0)
  have hc := stdNatF_len_le c
  have hd := stdNatF_len_le d
  have hcd := stdNatF_len_le cd
  have hl := stdNatF_len_le l
  have hlc := liftTerm_len_le 1 c
  have hld := liftTerm_len_le 1 d
  have hlcd := liftTerm_len_le 1 cd
  have hll := liftTerm_len_le 1 l
  have hv := var_len 0
  simp only [wChoraFormF, andF_len, forallF_len, impF_len]
  omega

theorem choraClosedLenLeF_wellScoped {dep : ℕ} {c n : ChoraTerm}
    (hc : WellScopedChoraTerm dep c = true)
    (hn : WellScopedChoraTerm dep n = true) :
    WellScopedChora dep 0 (choraClosedLenLeF c n) = true := by
  unfold choraClosedLenLeF
  apply andF_wellScoped
  · exact stdNatF_wellScoped hc
  apply andF_wellScoped
  · exact stdNatF_wellScoped hn
  apply existsF_wellScoped; apply existsF_wellScoped
  apply andF_wellScoped
  · exact zeroF_wellScoped (wellScoped_var (d := dep + 2) (k := 1) (by omega))
  apply andF_wellScoped
  · exact stdNatF_wellScoped (wellScoped_var (d := dep + 2) (by omega))
  apply andF_wellScoped
  · exact natLeF_wellScoped (wellScoped_var (d := dep + 2) (by omega))
      (wellScoped_liftTerm 2 hn)
  · exact wChoraFormF_wellScoped (wellScoped_liftTerm 2 hc)
      (wellScoped_var (d := dep + 2) (k := 1) (by omega))
      (wellScoped_var (d := dep + 2) (k := 1) (by omega))
      (wellScoped_var (d := dep + 2) (by omega))

theorem choraClosedLenLeF_noTr (c n : ChoraTerm) :
    noTr (choraClosedLenLeF c n) = true := by
  simp [choraClosedLenLeF, noTr, andF, existsF, stdNatF_noTr,
    zeroF_noTr, natLeF_noTr, wChoraFormF_noTr]

theorem choraClosedLenLeF_len_le (c n : ChoraTerm) :
    (choraClosedLenLeF c n).len ≤
      200000 * ((encodeChoraTerm c).length + (encodeChoraTerm n).length) +
        240000000 := by
  have hc := stdNatF_len_le c
  have hn := stdNatF_len_le n
  have hz := zeroF_len_le (var 1)
  have hl := stdNatF_len_le (var 0)
  have hle := natLeF_len_le (var 0) (liftTerm 2 n)
  have hw := wChoraFormF_len_le (liftTerm 2 c) (var 1) (var 1) (var 0)
  have hlc := liftTerm_len_le 2 c
  have hln := liftTerm_len_le 2 n
  have hv0 := var_len 0
  have hv1 := var_len 1
  simp only [choraClosedLenLeF, andF_len, existsF_len]
  omega

/-- Stage 4B budget certificate for the closed-length formula. -/
theorem choraClosedLenLeF_len_le_budget {c n : ChoraTerm}
    (hc : (encodeChoraTerm c).length ≤ 10)
    (hn : (encodeChoraTerm n).length ≤ 10) :
    (choraClosedLenLeF c n).len ≤ 10 ^ 9 := by
  have h := choraClosedLenLeF_len_le c n
  have hpow : (10 : ℕ) ^ 9 = 1000000000 := by decide
  rw [hpow]
  omega
