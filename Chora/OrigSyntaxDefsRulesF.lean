/-
Copyright (c) 2026 Project Chora. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Project Chora
-/
module

public import Chora.OrigSyntaxDefsBodiesF

/-!
# The thirteen constructor rules of the original-syntax closure

Each rule is obtained from the generic builder `origSyntaxRuleF` applied to a
constructor body.  The theta rule is kept separate so that the closure can be
parameterized by `allowTheta`.
-/
set_option linter.style.longLine false
set_option linter.unusedSimpArgs false
set_option linter.style.multiGoal false
set_option linter.style.numericProjections false
set_option linter.longDeclaration false
set_option linter.deprecated false
@[expose] public section

/-! ## Rules -/

noncomputable def origSyntaxVarRuleF.{u} (G : ChoraTerm) : ChoraFormula :=
  origSyntaxRuleF (origSyntaxNameBodyF.{u} origSymVarR) G

noncomputable def origSyntaxConstRuleF.{u} (G : ChoraTerm) : ChoraFormula :=
  origSyntaxRuleF (origSyntaxNameBodyF.{u} origSymConstR) G

noncomputable def origSyntaxUnivRuleF.{u} (G : ChoraTerm) : ChoraFormula :=
  origSyntaxRuleF (origSyntaxWrapBodyF.{u} origSymUnivR 0 origSyntaxTermChildF) G

noncomputable def origSyntaxThetaRuleF.{u} (G : ChoraTerm) : ChoraFormula :=
  origSyntaxRuleF (origSyntaxWrapBodyF.{u} origSymThetaR 0 origSyntaxTermChildF) G

noncomputable def origSyntaxFuncRuleF.{u} (G : ChoraTerm) : ChoraFormula :=
  origSyntaxRuleF (origSyntaxIdx3BodyF.{u} origSymFuncR 0) G

noncomputable def origSyntaxNilRuleF (G : ChoraTerm) : ChoraFormula :=
  origSyntaxRuleF origSyntaxNilBodyF G

noncomputable def origSyntaxConsRuleF.{u} (G : ChoraTerm) : ChoraFormula :=
  origSyntaxRuleF origSyntaxConsBodyF.{u} G

noncomputable def origSyntaxBotRuleF.{u} (G : ChoraTerm) : ChoraFormula :=
  origSyntaxRuleF origSyntaxBotBodyF.{u} G

noncomputable def origSyntaxMemRuleF.{u} (G : ChoraTerm) : ChoraFormula :=
  origSyntaxRuleF (origSyntaxInfixBodyF.{u} origSymMemR origSyntaxTermChildF) G

noncomputable def origSyntaxRelRuleF.{u} (G : ChoraTerm) : ChoraFormula :=
  origSyntaxRuleF (origSyntaxIdx3BodyF.{u} origSymRelR 2) G

noncomputable def origSyntaxNegRuleF.{u} (G : ChoraTerm) : ChoraFormula :=
  origSyntaxRuleF (origSyntaxWrapBodyF.{u} origSymNegR 2 origSyntaxFormChildF) G

noncomputable def origSyntaxImpRuleF.{u} (G : ChoraTerm) : ChoraFormula :=
  origSyntaxRuleF (origSyntaxBinBodyF.{u} origSymImpR origSyntaxFormChildF) G

noncomputable def origSyntaxExRuleF.{u} (G : ChoraTerm) : ChoraFormula :=
  origSyntaxRuleF origSyntaxExBodyF.{u} G

/-! ## Structural lemmas for the rules -/

theorem origSyntaxVarRuleF_wellScoped {d : ℕ} {G : ChoraTerm}
    (hG : WellScopedChoraTerm d G = true) :
    WellScopedChora d 0 (origSyntaxVarRuleF.{u} G) = true :=
  origSyntaxRuleF_wellScoped (origSyntaxNameBodyF.{u} origSymVarR) hG
    (fun {_e} {_k} {_c} {_a} {_g} hk hc ha _hg => origSyntaxNameBodyF_wellScoped origSymVarR hk hc ha)

theorem origSyntaxVarRuleF_noTr (G : ChoraTerm) :
    noTr (origSyntaxVarRuleF.{u} G) = true :=
  origSyntaxRuleF_noTr _ G (fun k c a g => origSyntaxNameBodyF_noTr origSymVarR k c a g)

theorem origSyntaxVarRuleF_len_le (G : ChoraTerm) :
    (origSyntaxVarRuleF.{u} G).len ≤
      (origSyntaxRuleCKF (origSyntaxNameBodyF.{u} origSymVarR) (var 0) (liftTerm 1 G)).len + 10 :=
  origSyntaxRuleF_len_le _ G

theorem origSyntaxConstRuleF_wellScoped {d : ℕ} {G : ChoraTerm}
    (hG : WellScopedChoraTerm d G = true) :
    WellScopedChora d 0 (origSyntaxConstRuleF.{u} G) = true :=
  origSyntaxRuleF_wellScoped (origSyntaxNameBodyF.{u} origSymConstR) hG
    (fun {_e} {_k} {_c} {_a} {_g} hk hc ha _hg => origSyntaxNameBodyF_wellScoped origSymConstR hk hc ha)

theorem origSyntaxConstRuleF_noTr (G : ChoraTerm) :
    noTr (origSyntaxConstRuleF.{u} G) = true :=
  origSyntaxRuleF_noTr _ G (fun k c a g => origSyntaxNameBodyF_noTr origSymConstR k c a g)

theorem origSyntaxConstRuleF_len_le (G : ChoraTerm) :
    (origSyntaxConstRuleF.{u} G).len ≤
      (origSyntaxRuleCKF (origSyntaxNameBodyF.{u} origSymConstR) (var 0) (liftTerm 1 G)).len + 10 :=
  origSyntaxRuleF_len_le _ G

theorem origSyntaxUnivRuleF_wellScoped {d : ℕ} {G : ChoraTerm}
    (hG : WellScopedChoraTerm d G = true) :
    WellScopedChora d 0 (origSyntaxUnivRuleF.{u} G) = true :=
  origSyntaxRuleF_wellScoped (origSyntaxWrapBodyF.{u} origSymUnivR 0 origSyntaxTermChildF) hG
    (fun {_e} {_k} {_c} {_a} {_g} hk hc ha hg =>
      origSyntaxWrapBodyF_wellScoped origSymUnivR 0 origSyntaxTermChildF hk hc ha hg
        (fun {_e'} {_t} {_g'} ht hg' => origSyntaxTermChildF_wellScoped ht hg'))

theorem origSyntaxUnivRuleF_noTr (G : ChoraTerm) :
    noTr (origSyntaxUnivRuleF.{u} G) = true :=
  origSyntaxRuleF_noTr _ G
    (fun k c a g => origSyntaxWrapBodyF_noTr origSymUnivR 0 origSyntaxTermChildF k c a g
      (fun t g' => origSyntaxTermChildF_noTr t g'))

theorem origSyntaxUnivRuleF_len_le (G : ChoraTerm) :
    (origSyntaxUnivRuleF.{u} G).len ≤
      (origSyntaxRuleCKF (origSyntaxWrapBodyF.{u} origSymUnivR 0 origSyntaxTermChildF)
        (var 0) (liftTerm 1 G)).len + 10 :=
  origSyntaxRuleF_len_le _ G

theorem origSyntaxThetaRuleF_wellScoped {d : ℕ} {G : ChoraTerm}
    (hG : WellScopedChoraTerm d G = true) :
    WellScopedChora d 0 (origSyntaxThetaRuleF.{u} G) = true :=
  origSyntaxRuleF_wellScoped (origSyntaxWrapBodyF.{u} origSymThetaR 0 origSyntaxTermChildF) hG
    (fun {_e} {_k} {_c} {_a} {_g} hk hc ha hg =>
      origSyntaxWrapBodyF_wellScoped origSymThetaR 0 origSyntaxTermChildF hk hc ha hg
        (fun {_e'} {_t} {_g'} ht hg' => origSyntaxTermChildF_wellScoped ht hg'))

theorem origSyntaxThetaRuleF_noTr (G : ChoraTerm) :
    noTr (origSyntaxThetaRuleF.{u} G) = true :=
  origSyntaxRuleF_noTr _ G
    (fun k c a g => origSyntaxWrapBodyF_noTr origSymThetaR 0 origSyntaxTermChildF k c a g
      (fun t g' => origSyntaxTermChildF_noTr t g'))

theorem origSyntaxThetaRuleF_len_le (G : ChoraTerm) :
    (origSyntaxThetaRuleF.{u} G).len ≤
      (origSyntaxRuleCKF (origSyntaxWrapBodyF.{u} origSymThetaR 0 origSyntaxTermChildF)
        (var 0) (liftTerm 1 G)).len + 10 :=
  origSyntaxRuleF_len_le _ G

theorem origSyntaxFuncRuleF_wellScoped {d : ℕ} {G : ChoraTerm}
    (hG : WellScopedChoraTerm d G = true) :
    WellScopedChora d 0 (origSyntaxFuncRuleF.{u} G) = true :=
  origSyntaxRuleF_wellScoped (origSyntaxIdx3BodyF.{u} origSymFuncR 0) hG
    (fun {_e} {_k} {_c} {_a} {_g} hk hc ha hg => origSyntaxIdx3BodyF_wellScoped origSymFuncR 0 hk hc ha hg)

theorem origSyntaxFuncRuleF_noTr (G : ChoraTerm) :
    noTr (origSyntaxFuncRuleF.{u} G) = true :=
  origSyntaxRuleF_noTr _ G (fun k c a g => origSyntaxIdx3BodyF_noTr origSymFuncR 0 k c a g)

theorem origSyntaxFuncRuleF_len_le (G : ChoraTerm) :
    (origSyntaxFuncRuleF.{u} G).len ≤
      (origSyntaxRuleCKF (origSyntaxIdx3BodyF.{u} origSymFuncR 0) (var 0) (liftTerm 1 G)).len + 10 :=
  origSyntaxRuleF_len_le _ G

theorem origSyntaxNilRuleF_wellScoped {d : ℕ} {G : ChoraTerm}
    (hG : WellScopedChoraTerm d G = true) :
    WellScopedChora d 0 (origSyntaxNilRuleF G) = true :=
  origSyntaxRuleF_wellScoped origSyntaxNilBodyF hG
    (fun {_e} {_k} {_c} {_a} {_g} hk hc ha _hg => origSyntaxNilBodyF_wellScoped hk hc ha)

theorem origSyntaxNilRuleF_noTr (G : ChoraTerm) :
    noTr (origSyntaxNilRuleF G) = true :=
  origSyntaxRuleF_noTr _ G (fun k c a g => origSyntaxNilBodyF_noTr k c a g)

theorem origSyntaxNilRuleF_len_le (G : ChoraTerm) :
    (origSyntaxNilRuleF G).len ≤
      (origSyntaxRuleCKF origSyntaxNilBodyF (var 0) (liftTerm 1 G)).len + 10 :=
  origSyntaxRuleF_len_le _ G

theorem origSyntaxConsRuleF_wellScoped {d : ℕ} {G : ChoraTerm}
    (hG : WellScopedChoraTerm d G = true) :
    WellScopedChora d 0 (origSyntaxConsRuleF.{u} G) = true :=
  origSyntaxRuleF_wellScoped origSyntaxConsBodyF.{u} hG
    (fun {_e} {_k} {_c} {_a} {_g} hk hc ha hg => origSyntaxConsBodyF_wellScoped hk hc ha hg)

theorem origSyntaxConsRuleF_noTr (G : ChoraTerm) :
    noTr (origSyntaxConsRuleF.{u} G) = true :=
  origSyntaxRuleF_noTr _ G (fun k c a g => origSyntaxConsBodyF_noTr k c a g)

theorem origSyntaxConsRuleF_len_le (G : ChoraTerm) :
    (origSyntaxConsRuleF.{u} G).len ≤
      (origSyntaxRuleCKF origSyntaxConsBodyF.{u} (var 0) (liftTerm 1 G)).len + 10 :=
  origSyntaxRuleF_len_le _ G

theorem origSyntaxBotRuleF_wellScoped {d : ℕ} {G : ChoraTerm}
    (hG : WellScopedChoraTerm d G = true) :
    WellScopedChora d 0 (origSyntaxBotRuleF.{u} G) = true :=
  origSyntaxRuleF_wellScoped origSyntaxBotBodyF.{u} hG
    (fun {_e} {_k} {_c} {_a} {_g} hk hc ha _hg => origSyntaxBotBodyF_wellScoped hk hc ha)

theorem origSyntaxBotRuleF_noTr (G : ChoraTerm) :
    noTr (origSyntaxBotRuleF.{u} G) = true :=
  origSyntaxRuleF_noTr _ G (fun k c a g => origSyntaxBotBodyF_noTr k c a g)

theorem origSyntaxBotRuleF_len_le (G : ChoraTerm) :
    (origSyntaxBotRuleF.{u} G).len ≤
      (origSyntaxRuleCKF origSyntaxBotBodyF.{u} (var 0) (liftTerm 1 G)).len + 10 :=
  origSyntaxRuleF_len_le _ G

theorem origSyntaxMemRuleF_wellScoped {d : ℕ} {G : ChoraTerm}
    (hG : WellScopedChoraTerm d G = true) :
    WellScopedChora d 0 (origSyntaxMemRuleF.{u} G) = true :=
  origSyntaxRuleF_wellScoped (origSyntaxInfixBodyF.{u} origSymMemR origSyntaxTermChildF) hG
    (fun {_e} {_k} {_c} {_a} {_g} hk hc ha hg =>
      origSyntaxInfixBodyF_wellScoped origSymMemR origSyntaxTermChildF hk hc ha hg
        (fun {_e'} {_t} {_g'} ht hg' => origSyntaxTermChildF_wellScoped ht hg'))

theorem origSyntaxMemRuleF_noTr (G : ChoraTerm) :
    noTr (origSyntaxMemRuleF.{u} G) = true :=
  origSyntaxRuleF_noTr _ G
    (fun k c a g => origSyntaxInfixBodyF_noTr origSymMemR origSyntaxTermChildF k c a g
      (fun t g' => origSyntaxTermChildF_noTr t g'))

theorem origSyntaxMemRuleF_len_le (G : ChoraTerm) :
    (origSyntaxMemRuleF.{u} G).len ≤
      (origSyntaxRuleCKF (origSyntaxInfixBodyF.{u} origSymMemR origSyntaxTermChildF)
        (var 0) (liftTerm 1 G)).len + 10 :=
  origSyntaxRuleF_len_le _ G

theorem origSyntaxRelRuleF_wellScoped {d : ℕ} {G : ChoraTerm}
    (hG : WellScopedChoraTerm d G = true) :
    WellScopedChora d 0 (origSyntaxRelRuleF.{u} G) = true :=
  origSyntaxRuleF_wellScoped (origSyntaxIdx3BodyF.{u} origSymRelR 2) hG
    (fun {_e} {_k} {_c} {_a} {_g} hk hc ha hg => origSyntaxIdx3BodyF_wellScoped origSymRelR 2 hk hc ha hg)

theorem origSyntaxRelRuleF_noTr (G : ChoraTerm) :
    noTr (origSyntaxRelRuleF.{u} G) = true :=
  origSyntaxRuleF_noTr _ G (fun k c a g => origSyntaxIdx3BodyF_noTr origSymRelR 2 k c a g)

theorem origSyntaxRelRuleF_len_le (G : ChoraTerm) :
    (origSyntaxRelRuleF.{u} G).len ≤
      (origSyntaxRuleCKF (origSyntaxIdx3BodyF.{u} origSymRelR 2) (var 0) (liftTerm 1 G)).len + 10 :=
  origSyntaxRuleF_len_le _ G

theorem origSyntaxNegRuleF_wellScoped {d : ℕ} {G : ChoraTerm}
    (hG : WellScopedChoraTerm d G = true) :
    WellScopedChora d 0 (origSyntaxNegRuleF.{u} G) = true :=
  origSyntaxRuleF_wellScoped (origSyntaxWrapBodyF.{u} origSymNegR 2 origSyntaxFormChildF) hG
    (fun {_e} {_k} {_c} {_a} {_g} hk hc ha hg =>
      origSyntaxWrapBodyF_wellScoped origSymNegR 2 origSyntaxFormChildF hk hc ha hg
        (fun {_e'} {_t} {_g'} ht hg' => origSyntaxFormChildF_wellScoped ht hg'))

theorem origSyntaxNegRuleF_noTr (G : ChoraTerm) :
    noTr (origSyntaxNegRuleF.{u} G) = true :=
  origSyntaxRuleF_noTr _ G
    (fun k c a g => origSyntaxWrapBodyF_noTr origSymNegR 2 origSyntaxFormChildF k c a g
      (fun t g' => origSyntaxFormChildF_noTr t g'))

theorem origSyntaxNegRuleF_len_le (G : ChoraTerm) :
    (origSyntaxNegRuleF.{u} G).len ≤
      (origSyntaxRuleCKF (origSyntaxWrapBodyF.{u} origSymNegR 2 origSyntaxFormChildF)
        (var 0) (liftTerm 1 G)).len + 10 :=
  origSyntaxRuleF_len_le _ G

theorem origSyntaxImpRuleF_wellScoped {d : ℕ} {G : ChoraTerm}
    (hG : WellScopedChoraTerm d G = true) :
    WellScopedChora d 0 (origSyntaxImpRuleF.{u} G) = true :=
  origSyntaxRuleF_wellScoped (origSyntaxBinBodyF.{u} origSymImpR origSyntaxFormChildF) hG
    (fun {_e} {_k} {_c} {_a} {_g} hk hc ha hg =>
      origSyntaxBinBodyF_wellScoped origSymImpR origSyntaxFormChildF hk hc ha hg
        (fun {_e'} {_t} {_g'} ht hg' => origSyntaxFormChildF_wellScoped ht hg'))

theorem origSyntaxImpRuleF_noTr (G : ChoraTerm) :
    noTr (origSyntaxImpRuleF.{u} G) = true :=
  origSyntaxRuleF_noTr _ G
    (fun k c a g => origSyntaxBinBodyF_noTr origSymImpR origSyntaxFormChildF k c a g
      (fun t g' => origSyntaxFormChildF_noTr t g'))

theorem origSyntaxImpRuleF_len_le (G : ChoraTerm) :
    (origSyntaxImpRuleF.{u} G).len ≤
      (origSyntaxRuleCKF (origSyntaxBinBodyF.{u} origSymImpR origSyntaxFormChildF)
        (var 0) (liftTerm 1 G)).len + 10 :=
  origSyntaxRuleF_len_le _ G

theorem origSyntaxExRuleF_wellScoped {d : ℕ} {G : ChoraTerm}
    (hG : WellScopedChoraTerm d G = true) :
    WellScopedChora d 0 (origSyntaxExRuleF.{u} G) = true :=
  origSyntaxRuleF_wellScoped origSyntaxExBodyF.{u} hG
    (fun {_e} {_k} {_c} {_a} {_g} hk hc ha hg => origSyntaxExBodyF_wellScoped hk hc ha hg)

theorem origSyntaxExRuleF_noTr (G : ChoraTerm) :
    noTr (origSyntaxExRuleF.{u} G) = true :=
  origSyntaxRuleF_noTr _ G (fun k c a g => origSyntaxExBodyF_noTr k c a g)

theorem origSyntaxExRuleF_len_le (G : ChoraTerm) :
    (origSyntaxExRuleF.{u} G).len ≤
      (origSyntaxRuleCKF origSyntaxExBodyF.{u} (var 0) (liftTerm 1 G)).len + 10 :=
  origSyntaxRuleF_len_le _ G

/-! ## Rule groups -/

noncomputable def origSyntaxTermRulesF.{u} (allowTheta : Bool) (G : ChoraTerm) : ChoraFormula :=
  andF (origSyntaxVarRuleF.{u} G) (andF (origSyntaxConstRuleF.{u} G)
    (andF (origSyntaxUnivRuleF.{u} G) (andF (origSyntaxFuncRuleF.{u} G)
      (if allowTheta then origSyntaxThetaRuleF.{u} G else origSyntaxTrueF))))

noncomputable def origSyntaxListRulesF.{u} (G : ChoraTerm) : ChoraFormula :=
  andF (origSyntaxNilRuleF G) (origSyntaxConsRuleF.{u} G)

noncomputable def origSyntaxFormRulesF.{u} (G : ChoraTerm) : ChoraFormula :=
  andF (origSyntaxBotRuleF.{u} G) (andF (origSyntaxMemRuleF.{u} G)
    (andF (origSyntaxRelRuleF.{u} G) (andF (origSyntaxNegRuleF.{u} G)
      (andF (origSyntaxImpRuleF.{u} G) (origSyntaxExRuleF.{u} G)))))

theorem origSyntaxTermRulesF_wellScoped {d : ℕ} {allowTheta : Bool} {G : ChoraTerm}
    (hG : WellScopedChoraTerm d G = true) :
    WellScopedChora d 0 (origSyntaxTermRulesF.{u} allowTheta G) = true := by
  unfold origSyntaxTermRulesF
  apply andF_wellScoped
  · exact origSyntaxVarRuleF_wellScoped hG
  apply andF_wellScoped
  · exact origSyntaxConstRuleF_wellScoped hG
  apply andF_wellScoped
  · exact origSyntaxUnivRuleF_wellScoped hG
  apply andF_wellScoped
  · exact origSyntaxFuncRuleF_wellScoped hG
  · by_cases ha : allowTheta = true
    · rw [if_pos ha]; exact origSyntaxThetaRuleF_wellScoped hG
    · rw [if_neg ha]; exact origSyntaxTrueF_wellScoped _

theorem origSyntaxTermRulesF_noTr (allowTheta : Bool) (G : ChoraTerm) :
    noTr (origSyntaxTermRulesF.{u} allowTheta G) = true := by
  unfold origSyntaxTermRulesF
  apply andF_noTr; · exact origSyntaxVarRuleF_noTr G
  apply andF_noTr; · exact origSyntaxConstRuleF_noTr G
  apply andF_noTr; · exact origSyntaxUnivRuleF_noTr G
  apply andF_noTr; · exact origSyntaxFuncRuleF_noTr G
  · by_cases ha : allowTheta = true
    · rw [if_pos ha]; exact origSyntaxThetaRuleF_noTr G
    · rw [if_neg ha]; exact origSyntaxTrueF_noTr

theorem origSyntaxTermRulesF_len_le (allowTheta : Bool) (G : ChoraTerm) :
    (origSyntaxTermRulesF.{u} allowTheta G).len ≤
      (origSyntaxVarRuleF.{u} G).len + (origSyntaxConstRuleF.{u} G).len +
      (origSyntaxUnivRuleF.{u} G).len + (origSyntaxFuncRuleF.{u} G).len +
      (origSyntaxThetaRuleF.{u} G).len + 100 := by
  unfold origSyntaxTermRulesF
  have htrue := origSyntaxTrueF_len_le
  by_cases ha : allowTheta = true
  · rw [if_pos ha]; simp only [andF_len]; omega
  · rw [if_neg ha]; simp only [andF_len]; omega

theorem origSyntaxListRulesF_wellScoped {d : ℕ} {G : ChoraTerm}
    (hG : WellScopedChoraTerm d G = true) :
    WellScopedChora d 0 (origSyntaxListRulesF.{u} G) = true := by
  unfold origSyntaxListRulesF
  exact andF_wellScoped (origSyntaxNilRuleF_wellScoped hG) (origSyntaxConsRuleF_wellScoped hG)

theorem origSyntaxListRulesF_noTr (G : ChoraTerm) :
    noTr (origSyntaxListRulesF.{u} G) = true := by
  unfold origSyntaxListRulesF
  exact andF_noTr (origSyntaxNilRuleF_noTr G) (origSyntaxConsRuleF_noTr G)

theorem origSyntaxListRulesF_len_le (G : ChoraTerm) :
    (origSyntaxListRulesF.{u} G).len ≤
    (origSyntaxNilRuleF G).len + (origSyntaxConsRuleF.{u} G).len + 20 := by
  unfold origSyntaxListRulesF
  simp only [andF_len]
  omega

theorem origSyntaxFormRulesF_wellScoped {d : ℕ} {G : ChoraTerm}
    (hG : WellScopedChoraTerm d G = true) :
    WellScopedChora d 0 (origSyntaxFormRulesF.{u} G) = true := by
  unfold origSyntaxFormRulesF
  apply andF_wellScoped; · exact origSyntaxBotRuleF_wellScoped hG
  apply andF_wellScoped; · exact origSyntaxMemRuleF_wellScoped hG
  apply andF_wellScoped; · exact origSyntaxRelRuleF_wellScoped hG
  apply andF_wellScoped; · exact origSyntaxNegRuleF_wellScoped hG
  apply andF_wellScoped; · exact origSyntaxImpRuleF_wellScoped hG
  · exact origSyntaxExRuleF_wellScoped hG

theorem origSyntaxFormRulesF_noTr (G : ChoraTerm) :
    noTr (origSyntaxFormRulesF.{u} G) = true := by
  unfold origSyntaxFormRulesF
  apply andF_noTr; · exact origSyntaxBotRuleF_noTr G
  apply andF_noTr; · exact origSyntaxMemRuleF_noTr G
  apply andF_noTr; · exact origSyntaxRelRuleF_noTr G
  apply andF_noTr; · exact origSyntaxNegRuleF_noTr G
  apply andF_noTr; · exact origSyntaxImpRuleF_noTr G
  · exact origSyntaxExRuleF_noTr G

theorem origSyntaxFormRulesF_len_le (G : ChoraTerm) :
    (origSyntaxFormRulesF.{u} G).len ≤
      (origSyntaxBotRuleF.{u} G).len + (origSyntaxMemRuleF.{u} G).len +
      (origSyntaxRelRuleF.{u} G).len + (origSyntaxNegRuleF.{u} G).len +
      (origSyntaxImpRuleF.{u} G).len + (origSyntaxExRuleF.{u} G).len + 100 := by
  unfold origSyntaxFormRulesF
  simp only [andF_len]
  omega
