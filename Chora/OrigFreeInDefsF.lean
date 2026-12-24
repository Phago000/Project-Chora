/-
Copyright (c) 2026 Project Chora. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Project Chora
-/
module

public import Chora.OrigFreeInDefsRulesF

/-!
# Rule groups and the least free-variable closure

`origFreeInF kind code k` universally closes `code3 kind code k ∈ G` for every
graph `G` satisfying `origFreeInClosedF`.  The term group covers `var`, `univ`,
`theta`, `func`; the list group covers `cons`; the formula group covers `mem`,
`rel`, `neg`, `imp`, `ex`.
-/
set_option linter.style.longLine false
set_option linter.unusedSimpArgs false
set_option linter.style.multiGoal false
set_option linter.style.numericProjections false
set_option linter.longDeclaration false
@[expose] public section

noncomputable def origFreeInTermRulesF.{u} (G : ChoraTerm) : ChoraFormula :=
  andF (origFreeInVarRuleF.{u} G)
    (andF (origFreeInUnivRuleF.{u} G)
      (andF (origFreeInThetaRuleF.{u} G) (origFreeInFuncRuleF.{u} G)))

noncomputable def origFreeInListRulesF.{u} (G : ChoraTerm) : ChoraFormula :=
  origFreeInConsRuleF.{u} G

noncomputable def origFreeInFormRulesF.{u} (G : ChoraTerm) : ChoraFormula :=
  andF (origFreeInMemRuleF.{u} G)
    (andF (origFreeInRelRuleF.{u} G)
      (andF (origFreeInNegRuleF.{u} G)
        (andF (origFreeInImpRuleF.{u} G) (origFreeInExRuleF.{u} G))))

noncomputable def origFreeInClosedF.{u} (G : ChoraTerm) : ChoraFormula :=
  andF (origFreeInTermRulesF.{u} G)
    (andF (origFreeInListRulesF.{u} G) (origFreeInFormRulesF.{u} G))

/-- The least `∀ G` closure asserting that `k` is free in the object coded by
`kind` and `code` (kind 0: term, 1: term list, 2: formula). -/
noncomputable def origFreeInF.{u} (kind code k : ChoraTerm) : ChoraFormula :=
  andF (stdNatF kind) (andF (stdNatF code) (andF (stdNatF k)
    (forallF (impF (origFreeInClosedF.{u} (var 0))
      (origSyntaxMemF (liftTerm 1 kind) (liftTerm 1 code) (liftTerm 1 k) (var 0))))))

theorem origFreeInTermRulesF_wellScoped {d : ℕ} {G : ChoraTerm}
    (hG : WellScopedChoraTerm d G = true) :
    WellScopedChora d 0 (origFreeInTermRulesF.{u} G) = true := by
  unfold origFreeInTermRulesF
  apply andF_wellScoped
  · exact origFreeInVarRuleF_wellScoped hG
  apply andF_wellScoped
  · exact origFreeInUnivRuleF_wellScoped hG
  apply andF_wellScoped
  · exact origFreeInThetaRuleF_wellScoped hG
  · exact origFreeInFuncRuleF_wellScoped hG

theorem origFreeInListRulesF_wellScoped {d : ℕ} {G : ChoraTerm}
    (hG : WellScopedChoraTerm d G = true) :
    WellScopedChora d 0 (origFreeInListRulesF.{u} G) = true := by
  unfold origFreeInListRulesF
  exact origFreeInConsRuleF_wellScoped hG

theorem origFreeInFormRulesF_wellScoped {d : ℕ} {G : ChoraTerm}
    (hG : WellScopedChoraTerm d G = true) :
    WellScopedChora d 0 (origFreeInFormRulesF.{u} G) = true := by
  unfold origFreeInFormRulesF
  apply andF_wellScoped
  · exact origFreeInMemRuleF_wellScoped hG
  apply andF_wellScoped
  · exact origFreeInRelRuleF_wellScoped hG
  apply andF_wellScoped
  · exact origFreeInNegRuleF_wellScoped hG
  apply andF_wellScoped
  · exact origFreeInImpRuleF_wellScoped hG
  · exact origFreeInExRuleF_wellScoped hG

theorem origFreeInClosedF_wellScoped {d : ℕ} {G : ChoraTerm}
    (hG : WellScopedChoraTerm d G = true) :
    WellScopedChora d 0 (origFreeInClosedF.{u} G) = true := by
  unfold origFreeInClosedF
  apply andF_wellScoped
  · exact origFreeInTermRulesF_wellScoped hG
  apply andF_wellScoped
  · exact origFreeInListRulesF_wellScoped hG
  · exact origFreeInFormRulesF_wellScoped hG

theorem origFreeInTermRulesF_noTr (G : ChoraTerm) :
    noTr (origFreeInTermRulesF.{u} G) = true := by
  unfold origFreeInTermRulesF
  simp [andF, noTr, origFreeInVarRuleF_noTr, origFreeInUnivRuleF_noTr,
    origFreeInThetaRuleF_noTr, origFreeInFuncRuleF_noTr]

theorem origFreeInListRulesF_noTr (G : ChoraTerm) :
    noTr (origFreeInListRulesF.{u} G) = true := by
  unfold origFreeInListRulesF
  exact origFreeInConsRuleF_noTr G

theorem origFreeInFormRulesF_noTr (G : ChoraTerm) :
    noTr (origFreeInFormRulesF.{u} G) = true := by
  unfold origFreeInFormRulesF
  simp [andF, noTr, origFreeInMemRuleF_noTr, origFreeInRelRuleF_noTr,
    origFreeInNegRuleF_noTr, origFreeInImpRuleF_noTr, origFreeInExRuleF_noTr]

theorem origFreeInClosedF_noTr (G : ChoraTerm) :
    noTr (origFreeInClosedF.{u} G) = true := by
  unfold origFreeInClosedF
  simp [andF, noTr, origFreeInTermRulesF_noTr, origFreeInListRulesF_noTr,
    origFreeInFormRulesF_noTr]

theorem origFreeInTermRulesF_len_le (G : ChoraTerm) :
    (origFreeInTermRulesF.{u} G).len ≤
      (origFreeInVarRuleF.{u} G).len + (origFreeInUnivRuleF.{u} G).len +
        (origFreeInThetaRuleF.{u} G).len + (origFreeInFuncRuleF.{u} G).len + 20 := by
  unfold origFreeInTermRulesF
  simp only [andF_len]
  omega

theorem origFreeInListRulesF_len_le (G : ChoraTerm) :
    (origFreeInListRulesF.{u} G).len ≤ (origFreeInConsRuleF.{u} G).len + 10 := by
  unfold origFreeInListRulesF
  omega

theorem origFreeInFormRulesF_len_le (G : ChoraTerm) :
    (origFreeInFormRulesF.{u} G).len ≤
      (origFreeInMemRuleF.{u} G).len + (origFreeInRelRuleF.{u} G).len +
        (origFreeInNegRuleF.{u} G).len + (origFreeInImpRuleF.{u} G).len +
        (origFreeInExRuleF.{u} G).len + 20 := by
  unfold origFreeInFormRulesF
  simp only [andF_len]
  omega

theorem origFreeInClosedF_len_le (G : ChoraTerm) :
    (origFreeInClosedF.{u} G).len ≤
      (origFreeInTermRulesF.{u} G).len + (origFreeInListRulesF.{u} G).len +
        (origFreeInFormRulesF.{u} G).len + 20 := by
  unfold origFreeInClosedF
  simp only [andF_len]
  omega

theorem origFreeInF_wellScoped {d : ℕ} {kind code k : ChoraTerm}
    (hkind : WellScopedChoraTerm d kind = true)
    (hcode : WellScopedChoraTerm d code = true)
    (hkey : WellScopedChoraTerm d k = true) :
    WellScopedChora d 0 (origFreeInF.{u} kind code k) = true := by
  unfold origFreeInF
  apply andF_wellScoped
  · exact stdNatF_wellScoped hkind
  apply andF_wellScoped
  · exact stdNatF_wellScoped hcode
  apply andF_wellScoped
  · exact stdNatF_wellScoped hkey
  · apply forallF_wellScoped; apply impF_wellScoped
    · exact origFreeInClosedF_wellScoped (wellScoped_var (d := d + 1) (by omega))
    · exact origSyntaxMemF_wellScoped (wellScoped_liftTerm 1 hkind)
        (wellScoped_liftTerm 1 hcode) (wellScoped_liftTerm 1 hkey)
        (wellScoped_var (d := d + 1) (by omega))

theorem origFreeInF_noTr (kind code k : ChoraTerm) :
    noTr (origFreeInF.{u} kind code k) = true := by
  unfold origFreeInF
  simp [andF, forallF, impF, noTr, stdNatF_noTr, origFreeInClosedF_noTr,
    origSyntaxMemF_noTr]

theorem origFreeInF_len_le (kind code k : ChoraTerm) :
    (origFreeInF.{u} kind code k).len ≤
      (stdNatF kind).len + (stdNatF code).len + (stdNatF k).len +
        (origFreeInClosedF.{u} (var 0)).len +
        (origSyntaxMemF (liftTerm 1 kind) (liftTerm 1 code) (liftTerm 1 k) (var 0)).len +
        30 := by
  unfold origFreeInF
  simp only [andF_len, forallF_len, impF_len]
  omega
