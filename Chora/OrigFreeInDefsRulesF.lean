/-
Copyright (c) 2026 Project Chora. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Project Chora
-/
module

public import Chora.OrigFreeInDefsBodyF

/-!
# The least free-variable closure for original syntax

`origFreeInF kind code k` is the least `∀ G` closure over the triple
`code3 kind code k`, using the exact `freeVarsTerm`/`freeVarsTermList`/`freeVars`
recursion from `OrigMetaCode.lean`.  Binary rules guard the sibling subtree by
`origSyntaxF`; `func`/`rel` guard the argument list syntax; `ex` adds `k ≠ i`.
-/
set_option linter.style.longLine false
set_option linter.unusedSimpArgs false
set_option linter.style.multiGoal false
set_option linter.style.numericProjections false
set_option linter.longDeclaration false
@[expose] public section

/-- Generic body of a free-in rule: universally close over the triple components. -/
noncomputable def origFreeInRuleCKF
    (B : ChoraTerm → ChoraTerm → ChoraTerm → ChoraTerm → ChoraFormula)
    (kind G : ChoraTerm) : ChoraFormula :=
  forallF (forallF (impF (B (liftTerm 2 kind) (var 1) (var 0) (liftTerm 2 G))
    (origSyntaxMemF (liftTerm 2 kind) (var 1) (var 0) (liftTerm 2 G))))

theorem origFreeInRuleCKF_wellScoped {d : ℕ}
    (B : ChoraTerm → ChoraTerm → ChoraTerm → ChoraTerm → ChoraFormula)
    {kind G : ChoraTerm} (hkind : WellScopedChoraTerm d kind = true)
    (hG : WellScopedChoraTerm d G = true)
    (hB : ∀ {e : ℕ} {kind code k g : ChoraTerm}, WellScopedChoraTerm e kind = true →
      WellScopedChoraTerm e code = true → WellScopedChoraTerm e k = true →
      WellScopedChoraTerm e g = true → WellScopedChora e 0 (B kind code k g) = true) :
    WellScopedChora d 0 (origFreeInRuleCKF B kind G) = true := by
  unfold origFreeInRuleCKF
  apply forallF_wellScoped; apply forallF_wellScoped
  apply impF_wellScoped
  · exact hB (wellScoped_liftTerm 2 hkind) (wellScoped_var (d := d + 2) (k := 1) (by omega))
      (wellScoped_var (d := d + 2) (by omega)) (wellScoped_liftTerm 2 hG)
  · exact origSyntaxMemF_wellScoped (wellScoped_liftTerm 2 hkind)
      (wellScoped_var (d := d + 2) (k := 1) (by omega))
      (wellScoped_var (d := d + 2) (by omega)) (wellScoped_liftTerm 2 hG)

theorem origFreeInRuleCKF_noTr
    (B : ChoraTerm → ChoraTerm → ChoraTerm → ChoraTerm → ChoraFormula)
    (kind G : ChoraTerm)
    (hB : ∀ kind code k g : ChoraTerm, noTr (B kind code k g) = true) :
    noTr (origFreeInRuleCKF B kind G) = true := by
  unfold origFreeInRuleCKF
  apply forallF_noTr; apply forallF_noTr
  apply impF_noTr
  · exact hB _ _ _ _
  · exact origSyntaxMemF_noTr _ _ _ _

theorem origFreeInRuleCKF_len_le
    (B : ChoraTerm → ChoraTerm → ChoraTerm → ChoraTerm → ChoraFormula)
    (kind G : ChoraTerm) :
    (origFreeInRuleCKF B kind G).len ≤
      (B (liftTerm 2 kind) (var 1) (var 0) (liftTerm 2 G)).len +
        (origSyntaxMemF (liftTerm 2 kind) (var 1) (var 0) (liftTerm 2 G)).len + 10 := by
  unfold origFreeInRuleCKF
  simp only [forallF_len, impF_len]
  omega

/-- Generic rule wrapper universally closed over the graph argument. -/
noncomputable def origFreeInRuleF
    (B : ChoraTerm → ChoraTerm → ChoraTerm → ChoraTerm → ChoraFormula)
    (G : ChoraTerm) : ChoraFormula :=
  forallF (origFreeInRuleCKF B (var 0) (liftTerm 1 G))

theorem origFreeInRuleF_wellScoped {d : ℕ}
    (B : ChoraTerm → ChoraTerm → ChoraTerm → ChoraTerm → ChoraFormula)
    {G : ChoraTerm} (hG : WellScopedChoraTerm d G = true)
    (hB : ∀ {e : ℕ} {kind code k g : ChoraTerm}, WellScopedChoraTerm e kind = true →
      WellScopedChoraTerm e code = true → WellScopedChoraTerm e k = true →
      WellScopedChoraTerm e g = true → WellScopedChora e 0 (B kind code k g) = true) :
    WellScopedChora d 0 (origFreeInRuleF B G) = true := by
  unfold origFreeInRuleF
  apply forallF_wellScoped
  exact origFreeInRuleCKF_wellScoped B (wellScoped_var (d := d + 1) (by omega))
    (wellScoped_liftTerm 1 hG) hB

theorem origFreeInRuleF_noTr
    (B : ChoraTerm → ChoraTerm → ChoraTerm → ChoraTerm → ChoraFormula)
    (G : ChoraTerm)
    (hB : ∀ kind code k g : ChoraTerm, noTr (B kind code k g) = true) :
    noTr (origFreeInRuleF B G) = true := by
  unfold origFreeInRuleF
  apply forallF_noTr
  exact origFreeInRuleCKF_noTr B (var 0) (liftTerm 1 G) hB

theorem origFreeInRuleF_len_le
    (B : ChoraTerm → ChoraTerm → ChoraTerm → ChoraTerm → ChoraFormula)
    (G : ChoraTerm) :
    (origFreeInRuleF B G).len ≤
      (origFreeInRuleCKF B (var 0) (liftTerm 1 G)).len + 10 := by
  unfold origFreeInRuleF
  simp only [forallF_len]
  omega

/-! ## The ten constructor rules -/

noncomputable def origFreeInVarRuleF.{u} (G : ChoraTerm) : ChoraFormula :=
  origFreeInRuleF origFreeInVarBodyF.{u} G

noncomputable def origFreeInUnivRuleF.{u} (G : ChoraTerm) : ChoraFormula :=
  origFreeInRuleF (origFreeInUnaryBodyF.{u} origSymUnivR 0
    (fun t kk gg => origFreeInMemNatF 0 t kk gg)) G

noncomputable def origFreeInThetaRuleF.{u} (G : ChoraTerm) : ChoraFormula :=
  origFreeInRuleF (origFreeInUnaryBodyF.{u} origSymThetaR 0
    (fun t kk gg => origFreeInMemNatF 0 t kk gg)) G

noncomputable def origFreeInFuncRuleF.{u} (G : ChoraTerm) : ChoraFormula :=
  origFreeInRuleF (origFreeInIdx3BodyF.{u} origSymFuncR 0 1) G

noncomputable def origFreeInConsRuleF.{u} (G : ChoraTerm) : ChoraFormula :=
  origFreeInRuleF origFreeInConsBodyF.{u} G

noncomputable def origFreeInMemRuleF.{u} (G : ChoraTerm) : ChoraFormula :=
  origFreeInRuleF (origFreeInInfixBodyF.{u} origSymMemR 2
    (fun t kk gg => origFreeInMemNatF 0 t kk gg)
    (fun t => origSyntaxGuardZeroF.{u} 0 t)) G

noncomputable def origFreeInRelRuleF.{u} (G : ChoraTerm) : ChoraFormula :=
  origFreeInRuleF (origFreeInIdx3BodyF.{u} origSymRelR 2 1) G

noncomputable def origFreeInNegRuleF.{u} (G : ChoraTerm) : ChoraFormula :=
  origFreeInRuleF (origFreeInUnaryBodyF.{u} origSymNegR 2
    (fun t kk gg => origFreeInMemNatF 2 t kk gg)) G

noncomputable def origFreeInImpRuleF.{u} (G : ChoraTerm) : ChoraFormula :=
  origFreeInRuleF (origFreeInBinBodyF.{u} origSymImpR 2
    (fun t kk gg => origFreeInMemNatF 2 t kk gg)
    (fun t => origSyntaxGuardZeroF.{u} 2 t)) G

noncomputable def origFreeInExRuleF.{u} (G : ChoraTerm) : ChoraFormula :=
  origFreeInRuleF origFreeInExBodyF.{u} G

/-! ### Well-scopedness -/

theorem origFreeInVarRuleF_wellScoped {d : ℕ} {G : ChoraTerm}
    (hG : WellScopedChoraTerm d G = true) :
    WellScopedChora d 0 (origFreeInVarRuleF.{u} G) = true := by
  unfold origFreeInVarRuleF
  refine origFreeInRuleF_wellScoped _ (G := G) hG ?_
  intro e kind code k g hkind hcode hkey hg
  exact origFreeInVarBodyF_wellScoped hkind hcode hkey

theorem origFreeInUnivRuleF_wellScoped {d : ℕ} {G : ChoraTerm}
    (hG : WellScopedChoraTerm d G = true) :
    WellScopedChora d 0 (origFreeInUnivRuleF.{u} G) = true := by
  unfold origFreeInUnivRuleF
  refine origFreeInRuleF_wellScoped _ (G := G) hG ?_
  intro e kind code k g hkind hcode hkey hg
  exact origFreeInUnaryBodyF_wellScoped origSymUnivR (kc := 0) _ hkind hcode hkey hg
    (by intro E t kk gg ht hkk hgg; exact origFreeInMemNatF_wellScoped ht hkk hgg)

theorem origFreeInThetaRuleF_wellScoped {d : ℕ} {G : ChoraTerm}
    (hG : WellScopedChoraTerm d G = true) :
    WellScopedChora d 0 (origFreeInThetaRuleF.{u} G) = true := by
  unfold origFreeInThetaRuleF
  refine origFreeInRuleF_wellScoped _ (G := G) hG ?_
  intro e kind code k g hkind hcode hkey hg
  exact origFreeInUnaryBodyF_wellScoped origSymThetaR (kc := 0) _ hkind hcode hkey hg
    (by intro E t kk gg ht hkk hgg; exact origFreeInMemNatF_wellScoped ht hkk hgg)

theorem origFreeInFuncRuleF_wellScoped {d : ℕ} {G : ChoraTerm}
    (hG : WellScopedChoraTerm d G = true) :
    WellScopedChora d 0 (origFreeInFuncRuleF.{u} G) = true := by
  unfold origFreeInFuncRuleF
  refine origFreeInRuleF_wellScoped _ (G := G) hG ?_
  intro e kind code k g hkind hcode hkey hg
  exact origFreeInIdx3BodyF_wellScoped origSymFuncR hkind hcode hkey hg

theorem origFreeInConsRuleF_wellScoped {d : ℕ} {G : ChoraTerm}
    (hG : WellScopedChoraTerm d G = true) :
    WellScopedChora d 0 (origFreeInConsRuleF.{u} G) = true := by
  unfold origFreeInConsRuleF
  refine origFreeInRuleF_wellScoped _ (G := G) hG ?_
  intro e kind code k g hkind hcode hkey hg
  exact origFreeInConsBodyF_wellScoped hkind hcode hkey hg

theorem origFreeInMemRuleF_wellScoped {d : ℕ} {G : ChoraTerm}
    (hG : WellScopedChoraTerm d G = true) :
    WellScopedChora d 0 (origFreeInMemRuleF.{u} G) = true := by
  unfold origFreeInMemRuleF
  refine origFreeInRuleF_wellScoped _ (G := G) hG ?_
  intro e kind code k g hkind hcode hkey hg
  exact origFreeInInfixBodyF_wellScoped origSymMemR (kc := 2) _ _ hkind hcode hkey hg
    (by intro E t kk gg ht hkk hgg; exact origFreeInMemNatF_wellScoped ht hkk hgg)
    (by intro E t ht; exact origSyntaxGuardZeroF_wellScoped ht)

theorem origFreeInRelRuleF_wellScoped {d : ℕ} {G : ChoraTerm}
    (hG : WellScopedChoraTerm d G = true) :
    WellScopedChora d 0 (origFreeInRelRuleF.{u} G) = true := by
  unfold origFreeInRelRuleF
  refine origFreeInRuleF_wellScoped _ (G := G) hG ?_
  intro e kind code k g hkind hcode hkey hg
  exact origFreeInIdx3BodyF_wellScoped origSymRelR hkind hcode hkey hg

theorem origFreeInNegRuleF_wellScoped {d : ℕ} {G : ChoraTerm}
    (hG : WellScopedChoraTerm d G = true) :
    WellScopedChora d 0 (origFreeInNegRuleF.{u} G) = true := by
  unfold origFreeInNegRuleF
  refine origFreeInRuleF_wellScoped _ (G := G) hG ?_
  intro e kind code k g hkind hcode hkey hg
  exact origFreeInUnaryBodyF_wellScoped origSymNegR (kc := 2) _ hkind hcode hkey hg
    (by intro E t kk gg ht hkk hgg; exact origFreeInMemNatF_wellScoped ht hkk hgg)

theorem origFreeInImpRuleF_wellScoped {d : ℕ} {G : ChoraTerm}
    (hG : WellScopedChoraTerm d G = true) :
    WellScopedChora d 0 (origFreeInImpRuleF.{u} G) = true := by
  unfold origFreeInImpRuleF
  refine origFreeInRuleF_wellScoped _ (G := G) hG ?_
  intro e kind code k g hkind hcode hkey hg
  exact origFreeInBinBodyF_wellScoped origSymImpR (kc := 2) _ _ hkind hcode hkey hg
    (by intro E t kk gg ht hkk hgg; exact origFreeInMemNatF_wellScoped ht hkk hgg)
    (by intro E t ht; exact origSyntaxGuardZeroF_wellScoped ht)

theorem origFreeInExRuleF_wellScoped {d : ℕ} {G : ChoraTerm}
    (hG : WellScopedChoraTerm d G = true) :
    WellScopedChora d 0 (origFreeInExRuleF.{u} G) = true := by
  unfold origFreeInExRuleF
  refine origFreeInRuleF_wellScoped _ (G := G) hG ?_
  intro e kind code k g hkind hcode hkey hg
  exact origFreeInExBodyF_wellScoped hkind hcode hkey hg

/-! ### No ternary atom -/

theorem origFreeInVarRuleF_noTr (G : ChoraTerm) :
    noTr (origFreeInVarRuleF.{u} G) = true := by
  unfold origFreeInVarRuleF
  apply origFreeInRuleF_noTr
  intro kind code k g
  exact origFreeInVarBodyF_noTr kind code k g

theorem origFreeInUnivRuleF_noTr (G : ChoraTerm) :
    noTr (origFreeInUnivRuleF.{u} G) = true := by
  unfold origFreeInUnivRuleF
  apply origFreeInRuleF_noTr
  intro kind code k g
  exact origFreeInUnaryBodyF_noTr origSymUnivR 0 _ kind code k g
    (by intro t kk gg; exact origFreeInMemNatF_noTr 0 t kk gg)

theorem origFreeInThetaRuleF_noTr (G : ChoraTerm) :
    noTr (origFreeInThetaRuleF.{u} G) = true := by
  unfold origFreeInThetaRuleF
  apply origFreeInRuleF_noTr
  intro kind code k g
  exact origFreeInUnaryBodyF_noTr origSymThetaR 0 _ kind code k g
    (by intro t kk gg; exact origFreeInMemNatF_noTr 0 t kk gg)

theorem origFreeInFuncRuleF_noTr (G : ChoraTerm) :
    noTr (origFreeInFuncRuleF.{u} G) = true := by
  unfold origFreeInFuncRuleF
  apply origFreeInRuleF_noTr
  intro kind code k g
  exact origFreeInIdx3BodyF_noTr origSymFuncR 0 1 kind code k g

theorem origFreeInConsRuleF_noTr (G : ChoraTerm) :
    noTr (origFreeInConsRuleF.{u} G) = true := by
  unfold origFreeInConsRuleF
  apply origFreeInRuleF_noTr
  intro kind code k g
  exact origFreeInConsBodyF_noTr kind code k g

theorem origFreeInMemRuleF_noTr (G : ChoraTerm) :
    noTr (origFreeInMemRuleF.{u} G) = true := by
  unfold origFreeInMemRuleF
  apply origFreeInRuleF_noTr
  intro kind code k g
  exact origFreeInInfixBodyF_noTr origSymMemR 2 _ _ kind code k g
    (by intro t kk gg; exact origFreeInMemNatF_noTr 0 t kk gg)
    (by intro t; exact origSyntaxGuardZeroF_noTr 0 t)

theorem origFreeInRelRuleF_noTr (G : ChoraTerm) :
    noTr (origFreeInRelRuleF.{u} G) = true := by
  unfold origFreeInRelRuleF
  apply origFreeInRuleF_noTr
  intro kind code k g
  exact origFreeInIdx3BodyF_noTr origSymRelR 2 1 kind code k g

theorem origFreeInNegRuleF_noTr (G : ChoraTerm) :
    noTr (origFreeInNegRuleF.{u} G) = true := by
  unfold origFreeInNegRuleF
  apply origFreeInRuleF_noTr
  intro kind code k g
  exact origFreeInUnaryBodyF_noTr origSymNegR 2 _ kind code k g
    (by intro t kk gg; exact origFreeInMemNatF_noTr 2 t kk gg)

theorem origFreeInImpRuleF_noTr (G : ChoraTerm) :
    noTr (origFreeInImpRuleF.{u} G) = true := by
  unfold origFreeInImpRuleF
  apply origFreeInRuleF_noTr
  intro kind code k g
  exact origFreeInBinBodyF_noTr origSymImpR 2 _ _ kind code k g
    (by intro t kk gg; exact origFreeInMemNatF_noTr 2 t kk gg)
    (by intro t; exact origSyntaxGuardZeroF_noTr 2 t)

theorem origFreeInExRuleF_noTr (G : ChoraTerm) :
    noTr (origFreeInExRuleF.{u} G) = true := by
  unfold origFreeInExRuleF
  apply origFreeInRuleF_noTr
  intro kind code k g
  exact origFreeInExBodyF_noTr kind code k g

/-! ### Length bounds -/

theorem origFreeInVarRuleF_len_le (G : ChoraTerm) :
    (origFreeInVarRuleF.{u} G).len ≤
      (origFreeInVarBodyF.{u} (liftTerm 2 (var 0)) (var 1) (var 0)
        (liftTerm 2 (liftTerm 1 G))).len +
        (origSyntaxMemF (liftTerm 2 (var 0)) (var 1) (var 0)
          (liftTerm 2 (liftTerm 1 G))).len + 20 := by
  unfold origFreeInVarRuleF origFreeInRuleF origFreeInRuleCKF
  simp only [forallF_len, impF_len]
  omega

theorem origFreeInUnivRuleF_len_le (G : ChoraTerm) :
    (origFreeInUnivRuleF.{u} G).len ≤
      (origFreeInUnaryBodyF.{u} origSymUnivR 0
        (fun t kk gg => origFreeInMemNatF 0 t kk gg)
        (liftTerm 2 (var 0)) (var 1) (var 0) (liftTerm 2 (liftTerm 1 G))).len +
        (origSyntaxMemF (liftTerm 2 (var 0)) (var 1) (var 0)
          (liftTerm 2 (liftTerm 1 G))).len + 20 := by
  unfold origFreeInUnivRuleF origFreeInRuleF origFreeInRuleCKF
  simp only [forallF_len, impF_len]
  omega

theorem origFreeInThetaRuleF_len_le (G : ChoraTerm) :
    (origFreeInThetaRuleF.{u} G).len ≤
      (origFreeInUnaryBodyF.{u} origSymThetaR 0
        (fun t kk gg => origFreeInMemNatF 0 t kk gg)
        (liftTerm 2 (var 0)) (var 1) (var 0) (liftTerm 2 (liftTerm 1 G))).len +
        (origSyntaxMemF (liftTerm 2 (var 0)) (var 1) (var 0)
          (liftTerm 2 (liftTerm 1 G))).len + 20 := by
  unfold origFreeInThetaRuleF origFreeInRuleF origFreeInRuleCKF
  simp only [forallF_len, impF_len]
  omega

theorem origFreeInFuncRuleF_len_le (G : ChoraTerm) :
    (origFreeInFuncRuleF.{u} G).len ≤
      (origFreeInIdx3BodyF.{u} origSymFuncR 0 1 (liftTerm 2 (var 0)) (var 1)
        (var 0) (liftTerm 2 (liftTerm 1 G))).len +
        (origSyntaxMemF (liftTerm 2 (var 0)) (var 1) (var 0)
          (liftTerm 2 (liftTerm 1 G))).len + 20 := by
  unfold origFreeInFuncRuleF origFreeInRuleF origFreeInRuleCKF
  simp only [forallF_len, impF_len]
  omega

theorem origFreeInConsRuleF_len_le (G : ChoraTerm) :
    (origFreeInConsRuleF.{u} G).len ≤
      (origFreeInConsBodyF.{u} (liftTerm 2 (var 0)) (var 1) (var 0)
        (liftTerm 2 (liftTerm 1 G))).len +
        (origSyntaxMemF (liftTerm 2 (var 0)) (var 1) (var 0)
          (liftTerm 2 (liftTerm 1 G))).len + 20 := by
  unfold origFreeInConsRuleF origFreeInRuleF origFreeInRuleCKF
  simp only [forallF_len, impF_len]
  omega

theorem origFreeInMemRuleF_len_le (G : ChoraTerm) :
    (origFreeInMemRuleF.{u} G).len ≤
      (origFreeInInfixBodyF.{u} origSymMemR 2
        (fun t kk gg => origFreeInMemNatF 0 t kk gg)
        (fun t => origSyntaxGuardZeroF.{u} 0 t)
        (liftTerm 2 (var 0)) (var 1) (var 0) (liftTerm 2 (liftTerm 1 G))).len +
        (origSyntaxMemF (liftTerm 2 (var 0)) (var 1) (var 0)
          (liftTerm 2 (liftTerm 1 G))).len + 20 := by
  unfold origFreeInMemRuleF origFreeInRuleF origFreeInRuleCKF
  simp only [forallF_len, impF_len]
  omega

theorem origFreeInRelRuleF_len_le (G : ChoraTerm) :
    (origFreeInRelRuleF.{u} G).len ≤
      (origFreeInIdx3BodyF.{u} origSymRelR 2 1 (liftTerm 2 (var 0)) (var 1)
        (var 0) (liftTerm 2 (liftTerm 1 G))).len +
        (origSyntaxMemF (liftTerm 2 (var 0)) (var 1) (var 0)
          (liftTerm 2 (liftTerm 1 G))).len + 20 := by
  unfold origFreeInRelRuleF origFreeInRuleF origFreeInRuleCKF
  simp only [forallF_len, impF_len]
  omega

theorem origFreeInNegRuleF_len_le (G : ChoraTerm) :
    (origFreeInNegRuleF.{u} G).len ≤
      (origFreeInUnaryBodyF.{u} origSymNegR 2
        (fun t kk gg => origFreeInMemNatF 2 t kk gg)
        (liftTerm 2 (var 0)) (var 1) (var 0) (liftTerm 2 (liftTerm 1 G))).len +
        (origSyntaxMemF (liftTerm 2 (var 0)) (var 1) (var 0)
          (liftTerm 2 (liftTerm 1 G))).len + 20 := by
  unfold origFreeInNegRuleF origFreeInRuleF origFreeInRuleCKF
  simp only [forallF_len, impF_len]
  omega

theorem origFreeInImpRuleF_len_le (G : ChoraTerm) :
    (origFreeInImpRuleF.{u} G).len ≤
      (origFreeInBinBodyF.{u} origSymImpR 2
        (fun t kk gg => origFreeInMemNatF 2 t kk gg)
        (fun t => origSyntaxGuardZeroF.{u} 2 t)
        (liftTerm 2 (var 0)) (var 1) (var 0) (liftTerm 2 (liftTerm 1 G))).len +
        (origSyntaxMemF (liftTerm 2 (var 0)) (var 1) (var 0)
          (liftTerm 2 (liftTerm 1 G))).len + 20 := by
  unfold origFreeInImpRuleF origFreeInRuleF origFreeInRuleCKF
  simp only [forallF_len, impF_len]
  omega

theorem origFreeInExRuleF_len_le (G : ChoraTerm) :
    (origFreeInExRuleF.{u} G).len ≤
      (origFreeInExBodyF.{u} (liftTerm 2 (var 0)) (var 1) (var 0)
        (liftTerm 2 (liftTerm 1 G))).len +
        (origSyntaxMemF (liftTerm 2 (var 0)) (var 1) (var 0)
          (liftTerm 2 (liftTerm 1 G))).len + 20 := by
  unfold origFreeInExRuleF origFreeInRuleF origFreeInRuleCKF
  simp only [forallF_len, impF_len]
  omega

