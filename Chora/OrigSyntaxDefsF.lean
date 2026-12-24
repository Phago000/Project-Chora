/-
Copyright (c) 2026 Project Chora. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Project Chora
-/
module

public import Chora.OrigSyntaxDefsRulesF

/-!
# The original-syntax closure and its public aliases

`origSyntaxGenF allowTheta` is the least set of triples `code3 kind code arity`
closed under the constructor rules; `allowTheta = false` omits only the theta
term constructor.  `origSyntaxF` and `origNoThetaSyntaxF` are the two public
instances; `origNoThetaFormF` restricts to theta-free formula codes.
-/
set_option linter.style.longLine false
set_option linter.unusedSimpArgs false
set_option linter.style.multiGoal false
set_option linter.style.numericProjections false
set_option linter.longDeclaration false
set_option linter.deprecated false
@[expose] public section

/-- A graph closed under all constructor rules (with the theta rule optional). -/
noncomputable def origSyntaxClosedF.{u} (allowTheta : Bool) (G : ChoraTerm) : ChoraFormula :=
  andF (origSyntaxTermRulesF.{u} allowTheta G)
    (andF (origSyntaxListRulesF.{u} G) (origSyntaxFormRulesF.{u} G))

theorem origSyntaxClosedF_wellScoped {d : ℕ} {allowTheta : Bool} {G : ChoraTerm}
    (hG : WellScopedChoraTerm d G = true) :
    WellScopedChora d 0 (origSyntaxClosedF.{u} allowTheta G) = true := by
  unfold origSyntaxClosedF
  apply andF_wellScoped
  · exact origSyntaxTermRulesF_wellScoped hG
  apply andF_wellScoped
  · exact origSyntaxListRulesF_wellScoped hG
  · exact origSyntaxFormRulesF_wellScoped hG

theorem origSyntaxClosedF_noTr (allowTheta : Bool) (G : ChoraTerm) :
    noTr (origSyntaxClosedF.{u} allowTheta G) = true := by
  unfold origSyntaxClosedF
  apply andF_noTr
  · exact origSyntaxTermRulesF_noTr allowTheta G
  apply andF_noTr
  · exact origSyntaxListRulesF_noTr G
  · exact origSyntaxFormRulesF_noTr G

theorem origSyntaxClosedF_len_le (allowTheta : Bool) (G : ChoraTerm) :
    (origSyntaxClosedF.{u} allowTheta G).len ≤
      (origSyntaxTermRulesF.{u} allowTheta G).len +
      (origSyntaxListRulesF.{u} G).len + (origSyntaxFormRulesF.{u} G).len + 20 := by
  unfold origSyntaxClosedF
  simp only [andF_len]
  omega

/-- Least closure of the original syntax triples. -/
noncomputable def origSyntaxGenF.{u} (allowTheta : Bool) (kind code arity : ChoraTerm) :
    ChoraFormula :=
  andF (stdNatF kind) (andF (stdNatF code) (andF (stdNatF arity)
    (forallF (impF (origSyntaxClosedF.{u} allowTheta (var 0))
      (origSyntaxMemF (liftTerm 1 kind) (liftTerm 1 code) (liftTerm 1 arity) (var 0))))))

theorem origSyntaxGenF_wellScoped {d : ℕ} {allowTheta : Bool}
    {kind code arity : ChoraTerm} (hk : WellScopedChoraTerm d kind = true)
    (hc : WellScopedChoraTerm d code = true) (ha : WellScopedChoraTerm d arity = true) :
    WellScopedChora d 0 (origSyntaxGenF.{u} allowTheta kind code arity) = true := by
  unfold origSyntaxGenF
  apply andF_wellScoped
  · exact stdNatF_wellScoped hk
  apply andF_wellScoped
  · exact stdNatF_wellScoped hc
  apply andF_wellScoped
  · exact stdNatF_wellScoped ha
  · apply forallF_wellScoped; apply impF_wellScoped
    · exact origSyntaxClosedF_wellScoped (wellScoped_var (d := d + 1) (by omega))
    · exact origSyntaxMemF_wellScoped (wellScoped_liftTerm 1 hk) (wellScoped_liftTerm 1 hc)
        (wellScoped_liftTerm 1 ha) (wellScoped_var (d := d + 1) (by omega))

theorem origSyntaxGenF_noTr (allowTheta : Bool) (kind code arity : ChoraTerm) :
    noTr (origSyntaxGenF.{u} allowTheta kind code arity) = true := by
  unfold origSyntaxGenF
  simp [forallF, impF, andF, noTr, stdNatF_noTr, origSyntaxClosedF_noTr,
    origSyntaxMemF_noTr]

theorem origSyntaxGenF_len_le (allowTheta : Bool) (kind code arity : ChoraTerm) :
    (origSyntaxGenF.{u} allowTheta kind code arity).len ≤
      (origSyntaxClosedF.{u} allowTheta (var 0)).len +
      (origSyntaxMemF (liftTerm 1 kind) (liftTerm 1 code) (liftTerm 1 arity) (var 0)).len +
      100 * ((encodeChoraTerm kind).length + (encodeChoraTerm code).length +
        (encodeChoraTerm arity).length) + 10000 := by
  have hk := stdNatF_len_le kind
  have hc := stdNatF_len_le code
  have ha := stdNatF_len_le arity
  unfold origSyntaxGenF
  simp only [andF_len, forallF_len, impF_len]
  omega

/-- The original-syntax closure including the theta rule. -/
noncomputable def origSyntaxF.{u} (kind code arity : ChoraTerm) : ChoraFormula :=
  origSyntaxGenF.{u} true kind code arity

/-- The original-syntax closure without the theta rule. -/
noncomputable def origNoThetaSyntaxF.{u} (kind code arity : ChoraTerm) : ChoraFormula :=
  origSyntaxGenF.{u} false kind code arity

theorem origSyntaxF_wellScoped {d : ℕ} {kind code arity : ChoraTerm}
    (hk : WellScopedChoraTerm d kind = true)
    (hc : WellScopedChoraTerm d code = true) (ha : WellScopedChoraTerm d arity = true) :
    WellScopedChora d 0 (origSyntaxF.{u} kind code arity) = true :=
  origSyntaxGenF_wellScoped hk hc ha

theorem origSyntaxF_noTr (kind code arity : ChoraTerm) :
    noTr (origSyntaxF.{u} kind code arity) = true :=
  origSyntaxGenF_noTr true kind code arity

theorem origSyntaxF_len_le (kind code arity : ChoraTerm) :
    (origSyntaxF.{u} kind code arity).len ≤
      (origSyntaxClosedF.{u} true (var 0)).len +
      (origSyntaxMemF (liftTerm 1 kind) (liftTerm 1 code) (liftTerm 1 arity) (var 0)).len +
      100 * ((encodeChoraTerm kind).length + (encodeChoraTerm code).length +
        (encodeChoraTerm arity).length) + 10000 :=
  origSyntaxGenF_len_le true kind code arity

theorem origNoThetaSyntaxF_wellScoped {d : ℕ} {kind code arity : ChoraTerm}
    (hk : WellScopedChoraTerm d kind = true)
    (hc : WellScopedChoraTerm d code = true) (ha : WellScopedChoraTerm d arity = true) :
    WellScopedChora d 0 (origNoThetaSyntaxF.{u} kind code arity) = true :=
  origSyntaxGenF_wellScoped hk hc ha

theorem origNoThetaSyntaxF_noTr (kind code arity : ChoraTerm) :
    noTr (origNoThetaSyntaxF.{u} kind code arity) = true :=
  origSyntaxGenF_noTr false kind code arity

theorem origNoThetaSyntaxF_len_le (kind code arity : ChoraTerm) :
    (origNoThetaSyntaxF.{u} kind code arity).len ≤
      (origSyntaxClosedF.{u} false (var 0)).len +
      (origSyntaxMemF (liftTerm 1 kind) (liftTerm 1 code) (liftTerm 1 arity) (var 0)).len +
      100 * ((encodeChoraTerm kind).length + (encodeChoraTerm code).length +
        (encodeChoraTerm arity).length) + 10000 :=
  origSyntaxGenF_len_le false kind code arity

/-- Theta-free original formulas, by their meta-code. -/
noncomputable def origNoThetaFormF.{u} (c : ChoraTerm) : ChoraFormula :=
  existsF (existsF (andF (constNatF 2 (var 1)) (andF (constNatF 0 (var 0))
    (origNoThetaSyntaxF.{u} (var 1) (liftTerm 2 c) (var 0)))))

theorem origNoThetaFormF_wellScoped {d : ℕ} {c : ChoraTerm}
    (hc : WellScopedChoraTerm d c = true) :
    WellScopedChora d 0 (origNoThetaFormF.{u} c) = true := by
  unfold origNoThetaFormF
  apply existsF_wellScoped; apply existsF_wellScoped
  apply andF_wellScoped
  · exact constNatF_wellScoped 2 (wellScoped_var (d := d + 2) (k := 1) (by omega))
  apply andF_wellScoped
  · exact constNatF_wellScoped 0 (wellScoped_var (d := d + 2) (by omega))
  · exact origNoThetaSyntaxF_wellScoped
      (wellScoped_var (d := d + 2) (k := 1) (by omega))
      (wellScoped_liftTerm 2 hc) (wellScoped_var (d := d + 2) (by omega))

theorem origNoThetaFormF_noTr (c : ChoraTerm) :
    noTr (origNoThetaFormF.{u} c) = true := by
  unfold origNoThetaFormF
  simp [existsF, andF, noTr, constNatF_noTr, origNoThetaSyntaxF_noTr]

theorem origNoThetaFormF_len_le (c : ChoraTerm) :
    (origNoThetaFormF.{u} c).len ≤
      (constNatF 2 (var 1)).len + (constNatF 0 (var 0)).len +
      (origNoThetaSyntaxF.{u} (var 1) (liftTerm 2 c) (var 0)).len + 20 := by
  unfold origNoThetaFormF
  simp only [existsF_len, andF_len]
  omega
