/-
Copyright (c) 2026 Project Chora. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Project Chora
-/
module

public import Chora.OrigSyntaxDefsF

/-!
# Auxiliary gadgets for the free-variable closure

The recursive premises of the free-in rules are memberships in the same graph
`G`.  The gadgets below fix the kind component to `0`, `1` or `2` using the
standard `constNatF` coding, and guard sibling subtrees by the syntax closure
`origSyntaxF`.
-/
set_option linter.style.longLine false
set_option linter.unusedSimpArgs false
set_option linter.style.multiGoal false
set_option linter.style.numericProjections false
set_option linter.longDeclaration false
@[expose] public section

/-- Membership of the triple `code3 ck code k` in `G`. -/
noncomputable def origFreeInMemNatF (ck : ℕ) (code k G : ChoraTerm) : ChoraFormula :=
  existsF (andF (constNatF ck (var 0))
    (andF (stdNatF (liftTerm 1 code))
      (andF (stdNatF (liftTerm 1 k))
        (origSyntaxMemF (var 0) (liftTerm 1 code) (liftTerm 1 k) (liftTerm 1 G)))))

theorem origFreeInMemNatF_wellScoped {d : ℕ} {ck : ℕ} {code k G : ChoraTerm}
    (hc : WellScopedChoraTerm d code = true) (hk : WellScopedChoraTerm d k = true)
    (hG : WellScopedChoraTerm d G = true) :
    WellScopedChora d 0 (origFreeInMemNatF ck code k G) = true := by
  unfold origFreeInMemNatF
  apply existsF_wellScoped
  apply andF_wellScoped
  · exact constNatF_wellScoped ck (wellScoped_var (d := d + 1) (by omega))
  apply andF_wellScoped
  · exact stdNatF_wellScoped (wellScoped_liftTerm 1 hc)
  apply andF_wellScoped
  · exact stdNatF_wellScoped (wellScoped_liftTerm 1 hk)
  · exact origSyntaxMemF_wellScoped (wellScoped_var (d := d + 1) (by omega))
      (wellScoped_liftTerm 1 hc) (wellScoped_liftTerm 1 hk) (wellScoped_liftTerm 1 hG)

theorem origFreeInMemNatF_noTr (ck : ℕ) (code k G : ChoraTerm) :
    noTr (origFreeInMemNatF ck code k G) = true := by
  unfold origFreeInMemNatF
  simp [existsF, andF, noTr, constNatF_noTr, stdNatF_noTr, origSyntaxMemF_noTr]

theorem origFreeInMemNatF_len_le (ck : ℕ) (code k G : ChoraTerm) :
    (origFreeInMemNatF ck code k G).len ≤
      (constNatF ck (var 0)).len + (stdNatF (liftTerm 1 code)).len +
        (stdNatF (liftTerm 1 k)).len +
        (origSyntaxMemF (var 0) (liftTerm 1 code) (liftTerm 1 k) (liftTerm 1 G)).len +
        20 := by
  unfold origFreeInMemNatF
  simp only [existsF_len, andF_len]
  omega

/-- Sibling syntax guard of kind `ck` and arity zero. -/
noncomputable def origSyntaxGuardZeroF.{u} (ck : ℕ) (code : ChoraTerm) : ChoraFormula :=
  existsF (existsF (andF (constNatF ck (var 1)) (andF (constNatF 0 (var 0))
    (origSyntaxF.{u} (var 1) (liftTerm 2 code) (var 0)))))

theorem origSyntaxGuardZeroF_wellScoped {d : ℕ} {ck : ℕ} {code : ChoraTerm}
    (hc : WellScopedChoraTerm d code = true) :
    WellScopedChora d 0 (origSyntaxGuardZeroF.{u} ck code) = true := by
  unfold origSyntaxGuardZeroF
  apply existsF_wellScoped; apply existsF_wellScoped
  apply andF_wellScoped
  · exact constNatF_wellScoped ck (wellScoped_var (d := d + 2) (k := 1) (by omega))
  apply andF_wellScoped
  · exact constNatF_wellScoped 0 (wellScoped_var (d := d + 2) (by omega))
  · exact origSyntaxF_wellScoped (wellScoped_var (d := d + 2) (k := 1) (by omega))
      (wellScoped_liftTerm 2 hc) (wellScoped_var (d := d + 2) (by omega))

theorem origSyntaxGuardZeroF_noTr (ck : ℕ) (code : ChoraTerm) :
    noTr (origSyntaxGuardZeroF.{u} ck code) = true := by
  unfold origSyntaxGuardZeroF
  simp [existsF, andF, noTr, constNatF_noTr, origSyntaxF_noTr]

theorem origSyntaxGuardZeroF_len_le (ck : ℕ) (code : ChoraTerm) :
    (origSyntaxGuardZeroF.{u} ck code).len ≤
      (constNatF ck (var 1)).len + (constNatF 0 (var 0)).len +
        (origSyntaxF.{u} (var 1) (liftTerm 2 code) (var 0)).len + 20 := by
  unfold origSyntaxGuardZeroF
  simp only [existsF_len, andF_len]
  omega

/-- Sibling syntax guard: `code` is a valid list code with arity `arity`. -/
noncomputable def origSyntaxListGuardF.{u} (code arity : ChoraTerm) : ChoraFormula :=
  existsF (andF (constNatF 1 (var 0))
    (origSyntaxF.{u} (var 0) (liftTerm 1 code) (liftTerm 1 arity)))

theorem origSyntaxListGuardF_wellScoped {d : ℕ} {code arity : ChoraTerm}
    (hc : WellScopedChoraTerm d code = true) (ha : WellScopedChoraTerm d arity = true) :
    WellScopedChora d 0 (origSyntaxListGuardF.{u} code arity) = true := by
  unfold origSyntaxListGuardF
  apply existsF_wellScoped
  apply andF_wellScoped
  · exact constNatF_wellScoped 1 (wellScoped_var (d := d + 1) (by omega))
  · exact origSyntaxF_wellScoped (wellScoped_var (d := d + 1) (by omega))
      (wellScoped_liftTerm 1 hc) (wellScoped_liftTerm 1 ha)

theorem origSyntaxListGuardF_noTr (code arity : ChoraTerm) :
    noTr (origSyntaxListGuardF.{u} code arity) = true := by
  unfold origSyntaxListGuardF
  simp [existsF, andF, noTr, constNatF_noTr, origSyntaxF_noTr]

theorem origSyntaxListGuardF_len_le (code arity : ChoraTerm) :
    (origSyntaxListGuardF.{u} code arity).len ≤
      (constNatF 1 (var 0)).len +
        (origSyntaxF.{u} (var 0) (liftTerm 1 code) (liftTerm 1 arity)).len + 10 := by
  unfold origSyntaxListGuardF
  simp only [existsF_len, andF_len]
  omega
