/-
Copyright (c) 2026 Project Chora. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Project Chora
-/
module

public import Chora.MKWellFormCode
public import Chora.ChoraFormRulesAtom
public import Chora.ChoraFormRulesComp

/-!
# MK grammar closure and closed-formula budgets

`wMkFormF allowTr c d cd l` recognizes codes of the mirrored MK syntax at
set-variable depth `d`, class-variable depth `cd`, and exact encoded length
`l`.  The six closure rules are the variable/atomic rule, the class-membership
rule, and the four composite rules; the `tr` atom is enabled precisely when
`allowTr = true`.
-/

set_option linter.style.longLine false
set_option linter.unusedSimpArgs false
set_option linter.style.multiGoal false
@[expose] public section

universe u

/-- The tags admitted by the shared variable/atomic rule. -/
def mkFormTagAllowedF : Bool → ChoraTerm → ChoraFormula
  | false, t => orF (constNatF 0 t) (constNatF 1 t)
  | true, t => orF (constNatF 0 t) (orF (constNatF 1 t) (constNatF 5 t))

/-- The shared variable/atomic rule antecedent, restricted to the MK tags. -/
def mkFormBinAnteF (allowTr : Bool) : ChoraFormula :=
  andF choraFormBinAnteF (mkFormTagAllowedF allowTr (var 6))

/-- The shared variable/atomic rule for the MK atoms `.e`, `.m`, and `.tr`. -/
def mkFormRuleBinTermF (allowTr : Bool) (S : ChoraTerm) : ChoraFormula :=
  forallF (forallF (forallF (forallF (forallF (forallF (forallF
    (impF (mkFormBinAnteF allowTr)
      (choraFormBinConseqF (liftTerm 9 S)))))))))

/-- The six MK closure rules (the truth-jump rule is switched by `allowTr`). -/
def mkFormRuleConjF (allowTr : Bool) (S : ChoraTerm) : ChoraFormula :=
  andF (mkFormRuleBinTermF allowTr S)
    (andF (choraFormRuleCMemF S)
      (andF (choraFormRuleNF S)
        (andF (choraFormRuleCF S)
          (andF (choraFormRuleQF S) (choraFormRuleQClassF S)))))

/-- Well-scoped, exactly measured MK formula codes as a least closed set. -/
def wMkFormF (allowTr : Bool) (c d cd l : ChoraTerm) : ChoraFormula :=
  andF (stdNatF c)
    (andF (stdNatF d)
      (andF (stdNatF cd)
        (andF (stdNatF l)
          (forallF (impF (mkFormRuleConjF allowTr (var 0))
            (choraCode4MemF (liftTerm 1 c) (liftTerm 1 d)
              (liftTerm 1 cd) (liftTerm 1 l) (var 0)))))))

private theorem choraFormBinAnteF_wellScoped_local {d : ℕ} (hd : 7 ≤ d) :
    WellScopedChora d 0 choraFormBinAnteF = true := by
  unfold choraFormBinAnteF
  apply andF_wellScoped
  · exact stdNatF_wellScoped (wellScoped_var (d := d) (k := 6) (by omega))
  apply andF_wellScoped
  · apply existsF_wellScoped
    apply andF_wellScoped
    · exact constNatF_wellScoped 5 (wellScoped_var (d := d + 1) (by omega))
    · exact natLeF_wellScoped (wellScoped_var (d := d + 1) (k := 7) (by omega))
        (wellScoped_var (d := d + 1) (by omega))
  apply andF_wellScoped
  · exact notF_wellScoped
      (constNatF_wellScoped 4 (wellScoped_var (d := d) (k := 6) (by omega)))
  apply andF_wellScoped
  · exact stdNatF_wellScoped (wellScoped_var (d := d) (k := 2) (by omega))
  apply andF_wellScoped
  · exact choraTermOkF_wellScoped (wellScoped_var (d := d) (k := 5) (by omega))
      (wellScoped_var (d := d) (k := 3) (by omega))
      (wellScoped_var (d := d) (k := 1) (by omega))
  · exact choraTermOkF_wellScoped (wellScoped_var (d := d) (k := 4) (by omega))
      (wellScoped_var (d := d) (k := 3) (by omega))
      (wellScoped_var (d := d) (by omega))

private theorem mkFormTagAllowedF_wellScoped (allowTr : Bool) {d : ℕ}
    {t : ChoraTerm} (ht : WellScopedChoraTerm d t = true) :
    WellScopedChora d 0 (mkFormTagAllowedF allowTr t) = true := by
  cases allowTr with
  | false =>
      apply orF_wellScoped
      · exact constNatF_wellScoped 0 ht
      · exact constNatF_wellScoped 1 ht
  | true =>
      apply orF_wellScoped
      · exact constNatF_wellScoped 0 ht
      · apply orF_wellScoped
        · exact constNatF_wellScoped 1 ht
        · exact constNatF_wellScoped 5 ht

theorem mkFormRuleBinTermF_wellScoped (allowTr : Bool) {dep : ℕ} {S : ChoraTerm}
    (hS : WellScopedChoraTerm dep S = true) :
    WellScopedChora dep 0 (mkFormRuleBinTermF allowTr S) = true := by
  unfold mkFormRuleBinTermF
  apply forallF_wellScoped; apply forallF_wellScoped; apply forallF_wellScoped
  apply forallF_wellScoped; apply forallF_wellScoped; apply forallF_wellScoped
  apply forallF_wellScoped
  apply impF_wellScoped
  · unfold mkFormBinAnteF
    apply andF_wellScoped
    · exact choraFormBinAnteF_wellScoped_local (d := dep + 7) (by omega)
    · exact mkFormTagAllowedF_wellScoped allowTr
        (wellScoped_var (d := dep + 7) (k := 6) (by omega))
  · have hGen := choraFormRuleBinTermF_wellScoped (dep := dep) (S := S) hS
    have h1 := wf_forallF_body hGen
    have h2 := wf_forallF_body h1
    have h3 := wf_forallF_body h2
    have h4 := wf_forallF_body h3
    have h5 := wf_forallF_body h4
    have h6 := wf_forallF_body h5
    have h7 := wf_forallF_body h6
    exact wf_impF_right h7

theorem mkFormRuleConjF_wellScoped (allowTr : Bool) {dep : ℕ} {S : ChoraTerm}
    (hS : WellScopedChoraTerm dep S = true) :
    WellScopedChora dep 0 (mkFormRuleConjF allowTr S) = true := by
  unfold mkFormRuleConjF
  apply andF_wellScoped
  · exact mkFormRuleBinTermF_wellScoped allowTr hS
  apply andF_wellScoped
  · exact choraFormRuleCMemF_wellScoped hS
  apply andF_wellScoped
  · exact choraFormRuleNF_wellScoped hS
  apply andF_wellScoped
  · exact choraFormRuleCF_wellScoped hS
  apply andF_wellScoped
  · exact choraFormRuleQF_wellScoped hS
  · exact choraFormRuleQClassF_wellScoped hS

private theorem choraFormBinAnteF_noTr_local :
    noTr choraFormBinAnteF = true := by
  simp [choraFormBinAnteF, noTr, andF, existsF, notF, stdNatF_noTr,
    constNatF_noTr, natLeF_noTr, choraTermOkF_noTr]

private theorem choraFormBinConseqF_noTr_local (S9 : ChoraTerm) :
    noTr (choraFormBinConseqF S9) = true := by
  simp [choraFormBinConseqF, noTr, existsF, andF, pairTaggedVarF_noTr,
    addSuccF_noTr, choraCode4MemF_noTr]

private theorem mkFormTagAllowedF_noTr (allowTr : Bool) (t : ChoraTerm) :
    noTr (mkFormTagAllowedF allowTr t) = true := by
  cases allowTr <;>
    simp [mkFormTagAllowedF, noTr, orF, constNatF_noTr]

theorem mkFormRuleBinTermF_noTr (allowTr : Bool) (S : ChoraTerm) :
    noTr (mkFormRuleBinTermF allowTr S) = true := by
  simp [mkFormRuleBinTermF, mkFormBinAnteF, noTr, forallF, impF, andF,
    choraFormBinAnteF_noTr_local, mkFormTagAllowedF_noTr,
    choraFormBinConseqF_noTr_local]

theorem mkFormRuleConjF_noTr (allowTr : Bool) (S : ChoraTerm) :
    noTr (mkFormRuleConjF allowTr S) = true := by
  simp [mkFormRuleConjF, noTr, andF, mkFormRuleBinTermF_noTr,
    choraFormRuleCMemF_noTr, choraFormRuleNF_noTr, choraFormRuleCF_noTr,
    choraFormRuleQF_noTr, choraFormRuleQClassF_noTr]

theorem wMkFormF_wellScoped (allowTr : Bool) {dep : ℕ} {c d cd l : ChoraTerm}
    (hc : WellScopedChoraTerm dep c = true)
    (hd : WellScopedChoraTerm dep d = true)
    (hcd : WellScopedChoraTerm dep cd = true)
    (hl : WellScopedChoraTerm dep l = true) :
    WellScopedChora dep 0 (wMkFormF allowTr c d cd l) = true := by
  unfold wMkFormF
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
  · exact mkFormRuleConjF_wellScoped allowTr
      (wellScoped_var (d := dep + 1) (by omega))
  · exact choraCode4MemF_wellScoped
      (wellScoped_liftTerm 1 hc) (wellScoped_liftTerm 1 hd)
      (wellScoped_liftTerm 1 hcd) (wellScoped_liftTerm 1 hl)
      (wellScoped_var (d := dep + 1) (by omega))

theorem wMkFormF_noTr (allowTr : Bool) (c d cd l : ChoraTerm) :
    noTr (wMkFormF allowTr c d cd l) = true := by
  simp [wMkFormF, noTr, andF, forallF, impF, stdNatF_noTr,
    mkFormRuleConjF_noTr, choraCode4MemF_noTr]

private theorem choraFormBinAnteF_len_le_local :
    choraFormBinAnteF.len ≤ 100000 := by
  have hTag := stdNatF_len_le (var 6)
  have hC5 := constNatF_len_le 5 (var 0)
  have hLe5 := natLeF_len_le (var 7) (var 0)
  have hC4 := constNatF_len_le 4 (var 6)
  have hNot := notF_len (constNatF 4 (var 6))
  have hCd := stdNatF_len_le (var 2)
  have hOk1 := choraTermOkF_len_le (var 5) (var 3) (var 1)
  have hOk2 := choraTermOkF_len_le (var 4) (var 3) (var 0)
  have h6 := var_len 6
  have h0 := var_len 0
  have h7 := var_len 7
  have h2 := var_len 2
  have h5 := var_len 5
  have h3 := var_len 3
  have h1 := var_len 1
  have h4 := var_len 4
  simp only [choraFormBinAnteF, andF_len, existsF_len]
  omega

private theorem choraFormBinConseqF_len_le_local (S9 : ChoraTerm) :
    (choraFormBinConseqF S9).len ≤
      6000000 + (encodeChoraTerm S9).length := by
  have hPair := pairTaggedVarF_len_le (var 8) (var 7) (var 6) (var 1)
  have hAdd := addSuccF_len_le (var 3) (var 2) (var 0)
  have hCode := choraCode4MemF_len_le (var 1) (var 5) (var 4) (var 0) S9
  have h8 := var_len 8
  have h7 := var_len 7
  have h6 := var_len 6
  have h5 := var_len 5
  have h4 := var_len 4
  have h3 := var_len 3
  have h2 := var_len 2
  have h1 := var_len 1
  have h0 := var_len 0
  simp only [choraFormBinConseqF, existsF_len, andF_len]
  omega

private theorem mkFormTagAllowedF_len_le (allowTr : Bool) (t : ChoraTerm) :
    (mkFormTagAllowedF allowTr t).len ≤
      5000 * (encodeChoraTerm t).length + 5000 := by
  have h0 := constNatF_len_le 0 t
  have h1 := constNatF_len_le 1 t
  have h5 := constNatF_len_le 5 t
  cases allowTr <;>
    simp only [mkFormTagAllowedF, orF_len] <;> omega

theorem mkFormRuleBinTermF_len_le (allowTr : Bool) (S : ChoraTerm) :
    (mkFormRuleBinTermF allowTr S).len ≤
      100000 * (encodeChoraTerm S).length + 8000000 := by
  have hA := choraFormBinAnteF_len_le_local
  have hT := mkFormTagAllowedF_len_le allowTr (var 6)
  have hv6 := var_len 6
  have hC := choraFormBinConseqF_len_le_local (liftTerm 9 S)
  have hL := liftTerm_len_le 9 S
  simp only [mkFormRuleBinTermF, forallF_len, impF_len, mkFormBinAnteF,
    andF_len]
  omega

theorem mkFormRuleConjF_len_le (allowTr : Bool) (S : ChoraTerm) :
    (mkFormRuleConjF allowTr S).len ≤
      600000 * (encodeChoraTerm S).length + 100000000 := by
  have hB := mkFormRuleBinTermF_len_le allowTr S
  have hM := choraFormRuleCMemF_len_le S
  have hN := choraFormRuleNF_len_le S
  have hC := choraFormRuleCF_len_le S
  have hQ := choraFormRuleQF_len_le S
  have hQC := choraFormRuleQClassF_len_le S
  simp only [mkFormRuleConjF, andF_len]
  omega

theorem wMkFormF_len_le (allowTr : Bool) (c d cd l : ChoraTerm) :
    (wMkFormF allowTr c d cd l).len ≤
      1000000 * ((encodeChoraTerm c).length + (encodeChoraTerm d).length +
        (encodeChoraTerm cd).length + (encodeChoraTerm l).length) +
        300000000 := by
  have hc := stdNatF_len_le c
  have hd := stdNatF_len_le d
  have hcd := stdNatF_len_le cd
  have hl := stdNatF_len_le l
  have hRule := mkFormRuleConjF_len_le allowTr (var 0)
  have hCode := choraCode4MemF_len_le (liftTerm 1 c) (liftTerm 1 d)
    (liftTerm 1 cd) (liftTerm 1 l) (var 0)
  have hlc := liftTerm_len_le 1 c
  have hld := liftTerm_len_le 1 d
  have hlcd := liftTerm_len_le 1 cd
  have hll := liftTerm_len_le 1 l
  have hv := var_len 0
  simp only [wMkFormF, andF_len, forallF_len, impF_len]
  omega

/-- The zero-level branch of the level-indexed closed code predicate. -/
def mkValidFalseBranchF (lvl c : ChoraTerm) : ChoraFormula :=
  andF (zeroF (liftTerm 2 lvl))
    (wMkFormF false (liftTerm 2 c) (var 1) (var 1) (var 0))

/-- The positive-level branch of the level-indexed closed code predicate. -/
def mkValidTrueBranchF (lvl c : ChoraTerm) : ChoraFormula :=
  andF (notF (zeroF (liftTerm 2 lvl)))
    (wMkFormF true (liftTerm 2 c) (var 1) (var 1) (var 0))

/-- The two level branches combined. -/
def mkValidAtLevelOrF (lvl c : ChoraTerm) : ChoraFormula :=
  orF (mkValidFalseBranchF lvl c) (mkValidTrueBranchF lvl c)

/-- The body of the level-indexed closed-code existential. -/
def mkValidAtLevelBodyF (lvl c : ChoraTerm) : ChoraFormula :=
  andF (zeroF (var 1)) (mkValidAtLevelOrF lvl c)

/-- Closed formula valid at a numeric level, with a plug-in code variable. -/
def mkValidClosedF (lvl c : ChoraTerm) : ChoraFormula :=
  existsF (existsF (mkValidAtLevelBodyF lvl c))

/-- The bound-carrying body of the length-limited closed-code existential. -/
def mkValidBoundBodyF (lvl c n : ChoraTerm) : ChoraFormula :=
  andF (zeroF (var 1))
    (andF (natLeF (var 0) (liftTerm 2 n)) (mkValidAtLevelOrF lvl c))

/-- Closed formula valid at a level, with a bound on its encoded length. -/
def mkValidClosedLenLeF (lvl c n : ChoraTerm) : ChoraFormula :=
  existsF (existsF (mkValidBoundBodyF lvl c n))

theorem mkValidClosedF_wellScoped {dep : ℕ} {lvl c : ChoraTerm}
    (hlvl : WellScopedChoraTerm dep lvl = true)
    (hc : WellScopedChoraTerm dep c = true) :
    WellScopedChora dep 0 (mkValidClosedF lvl c) = true := by
  unfold mkValidClosedF mkValidAtLevelBodyF mkValidAtLevelOrF
    mkValidFalseBranchF mkValidTrueBranchF
  apply existsF_wellScoped; apply existsF_wellScoped
  apply andF_wellScoped
  · exact zeroF_wellScoped (wellScoped_var (d := dep + 2) (k := 1) (by omega))
  apply orF_wellScoped
  · apply andF_wellScoped
    · exact zeroF_wellScoped (wellScoped_liftTerm 2 hlvl)
    · exact wMkFormF_wellScoped false (wellScoped_liftTerm 2 hc)
        (wellScoped_var (d := dep + 2) (k := 1) (by omega))
        (wellScoped_var (d := dep + 2) (k := 1) (by omega))
        (wellScoped_var (d := dep + 2) (by omega))
  · apply andF_wellScoped
    · exact notF_wellScoped (zeroF_wellScoped (wellScoped_liftTerm 2 hlvl))
    · exact wMkFormF_wellScoped true (wellScoped_liftTerm 2 hc)
        (wellScoped_var (d := dep + 2) (k := 1) (by omega))
        (wellScoped_var (d := dep + 2) (k := 1) (by omega))
        (wellScoped_var (d := dep + 2) (by omega))

theorem mkValidClosedLenLeF_wellScoped {dep : ℕ} {lvl c n : ChoraTerm}
    (hlvl : WellScopedChoraTerm dep lvl = true)
    (hc : WellScopedChoraTerm dep c = true)
    (hn : WellScopedChoraTerm dep n = true) :
    WellScopedChora dep 0 (mkValidClosedLenLeF lvl c n) = true := by
  unfold mkValidClosedLenLeF mkValidBoundBodyF mkValidAtLevelOrF
    mkValidFalseBranchF mkValidTrueBranchF
  apply existsF_wellScoped; apply existsF_wellScoped
  apply andF_wellScoped
  · exact zeroF_wellScoped (wellScoped_var (d := dep + 2) (k := 1) (by omega))
  apply andF_wellScoped
  · exact natLeF_wellScoped (wellScoped_var (d := dep + 2) (by omega))
      (wellScoped_liftTerm 2 hn)
  apply orF_wellScoped
  · apply andF_wellScoped
    · exact zeroF_wellScoped (wellScoped_liftTerm 2 hlvl)
    · exact wMkFormF_wellScoped false (wellScoped_liftTerm 2 hc)
        (wellScoped_var (d := dep + 2) (k := 1) (by omega))
        (wellScoped_var (d := dep + 2) (k := 1) (by omega))
        (wellScoped_var (d := dep + 2) (by omega))
  · apply andF_wellScoped
    · exact notF_wellScoped (zeroF_wellScoped (wellScoped_liftTerm 2 hlvl))
    · exact wMkFormF_wellScoped true (wellScoped_liftTerm 2 hc)
        (wellScoped_var (d := dep + 2) (k := 1) (by omega))
        (wellScoped_var (d := dep + 2) (k := 1) (by omega))
        (wellScoped_var (d := dep + 2) (by omega))

theorem mkValidClosedF_noTr (lvl c : ChoraTerm) :
    noTr (mkValidClosedF lvl c) = true := by
  simp [mkValidClosedF, mkValidAtLevelBodyF, mkValidAtLevelOrF,
    mkValidFalseBranchF, mkValidTrueBranchF, noTr, existsF, andF, orF, notF,
    zeroF_noTr, wMkFormF_noTr]

theorem mkValidClosedLenLeF_noTr (lvl c n : ChoraTerm) :
    noTr (mkValidClosedLenLeF lvl c n) = true := by
  simp [mkValidClosedLenLeF, mkValidBoundBodyF, mkValidAtLevelOrF,
    mkValidFalseBranchF, mkValidTrueBranchF, noTr, existsF, andF, orF, notF,
    zeroF_noTr, natLeF_noTr, wMkFormF_noTr]

theorem mkValidClosedF_len_le (lvl c : ChoraTerm) :
    (mkValidClosedF lvl c).len ≤
      4000000 * ((encodeChoraTerm lvl).length + (encodeChoraTerm c).length) +
        1000000000 := by
  have hz := zeroF_len_le (var 1)
  have hzl := zeroF_len_le (liftTerm 2 lvl)
  have hnzl := notF_len (zeroF (liftTerm 2 lvl))
  have hF := wMkFormF_len_le false (liftTerm 2 c) (var 1) (var 1) (var 0)
  have hT := wMkFormF_len_le true (liftTerm 2 c) (var 1) (var 1) (var 0)
  have hlc := liftTerm_len_le 2 lvl
  have hcc := liftTerm_len_le 2 c
  have hv0 := var_len 0
  have hv1 := var_len 1
  simp only [mkValidClosedF, mkValidAtLevelBodyF, mkValidAtLevelOrF,
    mkValidFalseBranchF, mkValidTrueBranchF, existsF_len, andF_len,
    orF_len, notF_len]
  omega

theorem mkValidClosedLenLeF_len_le (lvl c n : ChoraTerm) :
    (mkValidClosedLenLeF lvl c n).len ≤
      5000000 * ((encodeChoraTerm lvl).length + (encodeChoraTerm c).length +
        (encodeChoraTerm n).length) + 1200000000 := by
  have hz := zeroF_len_le (var 1)
  have hle := natLeF_len_le (var 0) (liftTerm 2 n)
  have hzl := zeroF_len_le (liftTerm 2 lvl)
  have hnzl := notF_len (zeroF (liftTerm 2 lvl))
  have hF := wMkFormF_len_le false (liftTerm 2 c) (var 1) (var 1) (var 0)
  have hT := wMkFormF_len_le true (liftTerm 2 c) (var 1) (var 1) (var 0)
  have hlc := liftTerm_len_le 2 lvl
  have hcc := liftTerm_len_le 2 c
  have hnn := liftTerm_len_le 2 n
  have hv0 := var_len 0
  have hv1 := var_len 1
  simp only [mkValidClosedLenLeF, mkValidBoundBodyF, mkValidAtLevelOrF,
    mkValidFalseBranchF, mkValidTrueBranchF, existsF_len, andF_len,
    orF_len, notF_len]
  omega
