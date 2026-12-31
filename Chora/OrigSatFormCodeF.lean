/-
Copyright (c) 2026 Project Chora. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Project Chora
-/
module
public import Chora.OrigSatTermCodeF
/-!
# Code-shape formulas for the original formula constructors

Fixed tokens are compared through the existing symbol relations.  Binary
formulas use a five-fold concatenation through `origCodeBinF`; the
existential quantifier prefix is assembled in `origCodeExF`.  Every
definition introduces at most two quantifiers.
-/
set_option linter.style.longLine false
set_option linter.unusedSimpArgs false
set_option linter.style.multiGoal false
set_option linter.style.numericProjections false
set_option linter.longDeclaration false
set_option linter.unusedVariables false
@[expose] public section

/-- Code of `⊥`. -/
noncomputable def origCodeBotF.{u} (code : ChoraTerm) : ChoraFormula :=
  origSyntaxSymAtF.{u} origSymBotR code

/-- Tail of a five-chunk binary formula code, after the trailing symbol. -/
noncomputable def origCodeBinTailF.{u} {Rpost : ℕ → Prop} (rpost : ChoraRel1.{u} Rpost)
    (pre mid p q code : ChoraTerm) : ChoraFormula :=
  existsF (andF (stdNatF (var 0))
    (andF (origSyntaxSymAtF.{u} rpost (var 0))
      (origSyntaxCat5F.{u} (liftTerm 1 pre) (liftTerm 1 p) (liftTerm 1 mid) (liftTerm 1 q)
        (var 0) (liftTerm 1 code))))

/-- Five-chunk binary formula code with fixed leading, middle and trailing symbol classes. -/
noncomputable def origCodeBinF.{u} {Rpre Rmid Rpost : ℕ → Prop}
    (rpre : ChoraRel1.{u} Rpre) (rmid : ChoraRel1.{u} Rmid)
    (rpost : ChoraRel1.{u} Rpost) (p q code : ChoraTerm) : ChoraFormula :=
  existsF (existsF (andF (stdNatF (var 1))
    (andF (stdNatF (var 0))
      (andF (origSyntaxSymAtF.{u} rpre (var 1))
        (andF (origSyntaxSymAtF.{u} rmid (var 0))
          (origCodeBinTailF.{u} rpost (var 1) (var 0) (liftTerm 2 p) (liftTerm 2 q)
            (liftTerm 2 code)))))))

/-- Three-chunk infix binary formula code `p ++ [mid] ++ q = code` (unparenthesised `t₁ ∈ t₂`). -/
noncomputable def origCodeInfixF.{u} {Rmid : ℕ → Prop} (rmid : ChoraRel1.{u} Rmid)
    (p q code : ChoraTerm) : ChoraFormula :=
  existsF (andF (stdNatF (var 0))
    (andF (origSyntaxSymAtF.{u} rmid (var 0))
      (origSeqConcat3F.{u} (liftTerm 1 p) (var 0) (liftTerm 1 q) (liftTerm 1 code))))

/-- Code of a membership formula `t₁ ∈ t₂` (unparenthesised, verbatim Japanese notation). -/
noncomputable def origCodeMemF.{u} (p q code : ChoraTerm) : ChoraFormula :=
  origCodeInfixF.{u} origSymMemR p q code

/-- Code of an implication formula `P → Q`. -/
noncomputable def origCodeImpF.{u} (p q code : ChoraTerm) : ChoraFormula :=
  origCodeBinF.{u} origSymLpR origSymImpR origSymRpR p q code

/-- Code of a negation formula `¬ P`. -/
noncomputable def origCodeNegF.{u} (p code : ChoraTerm) : ChoraFormula :=
  origCodeWrapSymF.{u} origSymNegR origSymLpR origSymRpR p code

/-- Head of an existential formula code: `[ex] ++ [var i] ++ [lp]`. -/
noncomputable def origCodeExHeadVarF.{u} (varC head : ChoraTerm) : ChoraFormula :=
  existsF (existsF (andF (stdNatF (var 1))
    (andF (stdNatF (var 0))
      (andF (origSyntaxSymAtF.{u} origSymExR (var 1))
        (andF (origSyntaxSymAtF.{u} origSymLpR (var 0))
          (origSeqConcat3F.{u} (var 1) (liftTerm 2 varC) (var 0) (liftTerm 2 head)))))))

/-- Head of an existential formula code for variable index `i`. -/
noncomputable def origCodeExHeadF.{u} (i head : ChoraTerm) : ChoraFormula :=
  existsF (andF (stdNatF (var 0))
    (andF (origSyntaxSymIdxF.{u} origSymVarR (liftTerm 1 i) (var 0))
      (origCodeExHeadVarF.{u} (var 0) (liftTerm 1 head))))

/-- Code of an existential formula `∃ i, P`. -/
noncomputable def origCodeExF.{u} (i pCode code : ChoraTerm) : ChoraFormula :=
  existsF (existsF (andF (stdNatF (var 1))
    (andF (stdNatF (var 0))
      (andF (origCodeExHeadF.{u} (liftTerm 2 i) (var 1))
        (andF (origSyntaxSymAtF.{u} origSymRpR (var 0))
          (origSeqConcat3F.{u} (var 1) (liftTerm 2 pCode) (var 0) (liftTerm 2 code)))))))

theorem origCodeBotF_wellScoped.{u} {d : ℕ} {code : ChoraTerm}
    (hc : WellScopedChoraTerm d code = true) :
    WellScopedChora d 0 (origCodeBotF.{u} code) = true :=
  origSyntaxSymAtF_wellScoped origSymBotR hc

theorem origCodeBotF_noTr.{u} (code : ChoraTerm) : noTr (origCodeBotF.{u} code) = true :=
  origSyntaxSymAtF_noTr origSymBotR code

theorem origCodeBinTailF_wellScoped.{u} {d : ℕ} {Rpost : ℕ → Prop}
    (rpost : ChoraRel1.{u} Rpost) {pre mid p q code : ChoraTerm}
    (hpre : WellScopedChoraTerm d pre = true) (hmid : WellScopedChoraTerm d mid = true)
    (hp : WellScopedChoraTerm d p = true) (hq : WellScopedChoraTerm d q = true)
    (hcode : WellScopedChoraTerm d code = true) :
    WellScopedChora d 0 (origCodeBinTailF.{u} rpost pre mid p q code) = true := by
  unfold origCodeBinTailF
  apply existsF_wellScoped
  apply andF_wellScoped
  · exact stdNatF_wellScoped (wellScoped_var (d := d + 1) (by omega))
  apply andF_wellScoped
  · exact origSyntaxSymAtF_wellScoped rpost (wellScoped_var (d := d + 1) (by omega))
  · exact origSyntaxCat5F_wellScoped (wellScoped_liftTerm 1 hpre)
      (wellScoped_liftTerm 1 hp) (wellScoped_liftTerm 1 hmid)
      (wellScoped_liftTerm 1 hq) (wellScoped_var (d := d + 1) (by omega))
      (wellScoped_liftTerm 1 hcode)

theorem origCodeBinTailF_noTr.{u} {Rpost : ℕ → Prop} (rpost : ChoraRel1.{u} Rpost)
    (pre mid p q code : ChoraTerm) :
    noTr (origCodeBinTailF.{u} rpost pre mid p q code) = true := by
  unfold origCodeBinTailF
  simp [existsF, andF, noTr, stdNatF_noTr, origSyntaxSymAtF_noTr, origSyntaxCat5F_noTr]

theorem origCodeBinF_wellScoped.{u} {d : ℕ} {Rpre Rmid Rpost : ℕ → Prop}
    (rpre : ChoraRel1.{u} Rpre) (rmid : ChoraRel1.{u} Rmid)
    (rpost : ChoraRel1.{u} Rpost) {p q code : ChoraTerm}
    (hp : WellScopedChoraTerm d p = true) (hq : WellScopedChoraTerm d q = true)
    (hcode : WellScopedChoraTerm d code = true) :
    WellScopedChora d 0 (origCodeBinF.{u} rpre rmid rpost p q code) = true := by
  unfold origCodeBinF
  apply existsF_wellScoped; apply existsF_wellScoped
  apply andF_wellScoped
  · exact stdNatF_wellScoped (wellScoped_var (d := d + 2) (k := 1) (by omega))
  apply andF_wellScoped
  · exact stdNatF_wellScoped (wellScoped_var (d := d + 2) (by omega))
  apply andF_wellScoped
  · exact origSyntaxSymAtF_wellScoped rpre (wellScoped_var (d := d + 2) (k := 1) (by omega))
  apply andF_wellScoped
  · exact origSyntaxSymAtF_wellScoped rmid (wellScoped_var (d := d + 2) (by omega))
  · exact origCodeBinTailF_wellScoped rpost (wellScoped_var (d := d + 2) (k := 1) (by omega))
      (wellScoped_var (d := d + 2) (by omega)) (wellScoped_liftTerm 2 hp)
      (wellScoped_liftTerm 2 hq) (wellScoped_liftTerm 2 hcode)

theorem origCodeBinF_noTr.{u} {Rpre Rmid Rpost : ℕ → Prop}
    (rpre : ChoraRel1.{u} Rpre) (rmid : ChoraRel1.{u} Rmid)
    (rpost : ChoraRel1.{u} Rpost) (p q code : ChoraTerm) :
    noTr (origCodeBinF.{u} rpre rmid rpost p q code) = true := by
  unfold origCodeBinF
  simp [existsF, andF, noTr, stdNatF_noTr, origSyntaxSymAtF_noTr, origCodeBinTailF_noTr]

theorem origCodeInfixF_wellScoped.{u} {d : ℕ} {Rmid : ℕ → Prop}
    (rmid : ChoraRel1.{u} Rmid) {p q code : ChoraTerm}
    (hp : WellScopedChoraTerm d p = true) (hq : WellScopedChoraTerm d q = true)
    (hcode : WellScopedChoraTerm d code = true) :
    WellScopedChora d 0 (origCodeInfixF.{u} rmid p q code) = true := by
  unfold origCodeInfixF
  apply existsF_wellScoped
  apply andF_wellScoped
  · exact stdNatF_wellScoped (wellScoped_var (d := d + 1) (by omega))
  apply andF_wellScoped
  · exact origSyntaxSymAtF_wellScoped rmid (wellScoped_var (d := d + 1) (by omega))
  · exact origSeqConcat3F_wellScoped (wellScoped_liftTerm 1 hp)
      (wellScoped_var (d := d + 1) (by omega)) (wellScoped_liftTerm 1 hq)
      (wellScoped_liftTerm 1 hcode)

theorem origCodeInfixF_noTr.{u} {Rmid : ℕ → Prop} (rmid : ChoraRel1.{u} Rmid)
    (p q code : ChoraTerm) :
    noTr (origCodeInfixF.{u} rmid p q code) = true := by
  unfold origCodeInfixF
  simp [existsF, andF, noTr, stdNatF_noTr, origSyntaxSymAtF_noTr, origSeqConcat3F_noTr]

theorem origCodeMemF_wellScoped.{u} {d : ℕ} {p q code : ChoraTerm}
    (hp : WellScopedChoraTerm d p = true) (hq : WellScopedChoraTerm d q = true)
    (hcode : WellScopedChoraTerm d code = true) :
    WellScopedChora d 0 (origCodeMemF.{u} p q code) = true :=
  origCodeInfixF_wellScoped origSymMemR hp hq hcode

theorem origCodeMemF_noTr.{u} (p q code : ChoraTerm) :
    noTr (origCodeMemF.{u} p q code) = true :=
  origCodeInfixF_noTr _ p q code

theorem origCodeImpF_wellScoped.{u} {d : ℕ} {p q code : ChoraTerm}
    (hp : WellScopedChoraTerm d p = true) (hq : WellScopedChoraTerm d q = true)
    (hcode : WellScopedChoraTerm d code = true) :
    WellScopedChora d 0 (origCodeImpF.{u} p q code) = true :=
  origCodeBinF_wellScoped origSymLpR origSymImpR origSymRpR hp hq hcode

theorem origCodeImpF_noTr.{u} (p q code : ChoraTerm) :
    noTr (origCodeImpF.{u} p q code) = true :=
  origCodeBinF_noTr _ _ _ p q code

theorem origCodeNegF_wellScoped.{u} {d : ℕ} {p code : ChoraTerm}
    (hp : WellScopedChoraTerm d p = true) (hcode : WellScopedChoraTerm d code = true) :
    WellScopedChora d 0 (origCodeNegF.{u} p code) = true :=
  origCodeWrapSymF_wellScoped origSymNegR origSymLpR origSymRpR hp hcode

theorem origCodeNegF_noTr.{u} (p code : ChoraTerm) :
    noTr (origCodeNegF.{u} p code) = true :=
  origCodeWrapSymF_noTr _ _ _ p code

theorem origCodeExHeadVarF_wellScoped.{u} {d : ℕ} {varC head : ChoraTerm}
    (hvar : WellScopedChoraTerm d varC = true) (hhead : WellScopedChoraTerm d head = true) :
    WellScopedChora d 0 (origCodeExHeadVarF.{u} varC head) = true := by
  unfold origCodeExHeadVarF
  apply existsF_wellScoped; apply existsF_wellScoped
  apply andF_wellScoped
  · exact stdNatF_wellScoped (wellScoped_var (d := d + 2) (k := 1) (by omega))
  apply andF_wellScoped
  · exact stdNatF_wellScoped (wellScoped_var (d := d + 2) (by omega))
  apply andF_wellScoped
  · exact origSyntaxSymAtF_wellScoped origSymExR
      (wellScoped_var (d := d + 2) (k := 1) (by omega))
  apply andF_wellScoped
  · exact origSyntaxSymAtF_wellScoped origSymLpR
      (wellScoped_var (d := d + 2) (by omega))
  · exact origSeqConcat3F_wellScoped (wellScoped_var (d := d + 2) (k := 1) (by omega))
      (wellScoped_liftTerm 2 hvar) (wellScoped_var (d := d + 2) (by omega))
      (wellScoped_liftTerm 2 hhead)

theorem origCodeExHeadVarF_noTr.{u} (varC head : ChoraTerm) :
    noTr (origCodeExHeadVarF.{u} varC head) = true := by
  unfold origCodeExHeadVarF
  simp [existsF, andF, noTr, stdNatF_noTr, origSyntaxSymAtF_noTr, origSeqConcat3F_noTr]

theorem origCodeExHeadF_wellScoped.{u} {d : ℕ} {i head : ChoraTerm}
    (hi : WellScopedChoraTerm d i = true) (hhead : WellScopedChoraTerm d head = true) :
    WellScopedChora d 0 (origCodeExHeadF.{u} i head) = true := by
  unfold origCodeExHeadF
  apply existsF_wellScoped
  apply andF_wellScoped
  · exact stdNatF_wellScoped (wellScoped_var (d := d + 1) (by omega))
  apply andF_wellScoped
  · exact origSyntaxSymIdxF_wellScoped origSymVarR (wellScoped_liftTerm 1 hi)
      (wellScoped_var (d := d + 1) (by omega))
  · exact origCodeExHeadVarF_wellScoped (wellScoped_var (d := d + 1) (by omega))
      (wellScoped_liftTerm 1 hhead)

theorem origCodeExHeadF_noTr.{u} (i head : ChoraTerm) :
    noTr (origCodeExHeadF.{u} i head) = true := by
  unfold origCodeExHeadF
  simp [existsF, andF, noTr, stdNatF_noTr, origSyntaxSymIdxF_noTr, origCodeExHeadVarF_noTr]

theorem origCodeExF_wellScoped.{u} {d : ℕ} {i pCode code : ChoraTerm}
    (hi : WellScopedChoraTerm d i = true) (hp : WellScopedChoraTerm d pCode = true)
    (hcode : WellScopedChoraTerm d code = true) :
    WellScopedChora d 0 (origCodeExF.{u} i pCode code) = true := by
  unfold origCodeExF
  apply existsF_wellScoped; apply existsF_wellScoped
  apply andF_wellScoped
  · exact stdNatF_wellScoped (wellScoped_var (d := d + 2) (k := 1) (by omega))
  apply andF_wellScoped
  · exact stdNatF_wellScoped (wellScoped_var (d := d + 2) (by omega))
  apply andF_wellScoped
  · exact origCodeExHeadF_wellScoped (wellScoped_liftTerm 2 hi)
      (wellScoped_var (d := d + 2) (k := 1) (by omega))
  apply andF_wellScoped
  · exact origSyntaxSymAtF_wellScoped origSymRpR
      (wellScoped_var (d := d + 2) (by omega))
  · exact origSeqConcat3F_wellScoped (wellScoped_var (d := d + 2) (k := 1) (by omega))
      (wellScoped_liftTerm 2 hp) (wellScoped_var (d := d + 2) (by omega))
      (wellScoped_liftTerm 2 hcode)

theorem origCodeExF_noTr.{u} (i pCode code : ChoraTerm) :
    noTr (origCodeExF.{u} i pCode code) = true := by
  unfold origCodeExF
  simp [existsF, andF, noTr, stdNatF_noTr, origCodeExHeadF_noTr, origSyntaxSymAtF_noTr,
    origSeqConcat3F_noTr]
