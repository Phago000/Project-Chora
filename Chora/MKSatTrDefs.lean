/-
Copyright (c) 2026 Project Chora. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Project Chora
-/
module
public import Chora.MKSatAtomMCEval
/-! Object-language clauses for the MK truth atom. -/
set_option linter.style.longLine false
set_option linter.unusedSimpArgs false
set_option linter.style.multiGoal false
set_option linter.longDeclaration false
@[expose] public section
universe u
/-- The closed-code witness of a successor truth atom. -/
def mkTrSuccWitnessF : ChoraFormula :=
  existsF (existsF
    (andF (stdNatF (var 1))
      (andF (isBlock1F (var 0))
        (andF (isLayer12LikeF (var 0))
          (andF (jointEnvEmptyF (var 0))
            (andF (mkValidClosedF (var 6) (var 1))
              (andF (mkAstZFF (var 1) (var 3))
                (mkFormSatF (var 6) (var 1) (var 2) (var 0)))))))))
/-- The right-hand side of the successor truth-atom clause. -/
def mkTrSuccRhsF : ChoraFormula :=
  existsF (existsF
    (andF (mkVarEvalF (var 3) (var 7) (var 6) (var 1))
      (andF (mkVarEvalF (var 2) (var 7) (var 6) (var 0))
        mkTrSuccWitnessF)))
theorem mkTrSuccWitnessF_wellScoped :
    WellScopedChora 10 1 mkTrSuccWitnessF = true := by
  unfold mkTrSuccWitnessF
  apply existsF_wellScoped
  apply existsF_wellScoped
  apply andF_wellScoped
  · exact wellScopedChora_mono_cd (Nat.zero_le 1)
      (stdNatF_wellScoped (wellScoped_var (d := 12) (k := 1) (by omega)))
  apply andF_wellScoped
  · exact wellScopedChora_mono_cd (Nat.zero_le 1)
      (isBlock1F_wellScoped (wellScoped_var (d := 12) (k := 0) (by omega)))
  apply andF_wellScoped
  · exact wellScopedChora_mono_cd (Nat.zero_le 1)
      (isLayer12LikeF_wellScoped (wellScoped_var (d := 12) (k := 0) (by omega)))
  apply andF_wellScoped
  · exact wellScopedChora_mono_cd (Nat.zero_le 1)
      (jointEnvEmptyF_wellScoped (wellScoped_var (d := 12) (k := 0) (by omega)))
  apply andF_wellScoped
  · exact wellScopedChora_mono_cd (Nat.zero_le 1)
      (mkValidClosedF_wellScoped (dep := 12) (lvl := var 6) (c := var 1)
        (wellScoped_var (d := 12) (k := 6) (by omega))
        (wellScoped_var (d := 12) (k := 1) (by omega)))
  apply andF_wellScoped
  · exact wellScopedChora_mono_cd (Nat.zero_le 1)
      (by decide : WellScopedChora 12 0 (mkAstZFF (var 1) (var 3)) = true)
  · exact mkFormSatF_wellScoped (wellScoped_var (d := 12) (k := 6) (by omega))
      (wellScoped_var (d := 12) (k := 1) (by omega))
      (wellScoped_var (d := 12) (k := 2) (by omega))
      (wellScoped_var (d := 12) (k := 0) (by omega))
theorem mkTrSuccRhsF_wellScoped :
    WellScopedChora 8 1 mkTrSuccRhsF = true := by
  unfold mkTrSuccRhsF
  apply existsF_wellScoped
  apply existsF_wellScoped
  apply andF_wellScoped
  · exact wellScopedChora_mono_cd (Nat.zero_le 1)
      (mkVarEvalF_wellScoped (wellScoped_var (d := 10) (k := 3) (by omega))
        (wellScoped_var (d := 10) (k := 7) (by omega))
        (wellScoped_var (d := 10) (k := 6) (by omega))
        (wellScoped_var (d := 10) (k := 1) (by omega)))
  apply andF_wellScoped
  · exact wellScopedChora_mono_cd (Nat.zero_le 1)
      (mkVarEvalF_wellScoped (wellScoped_var (d := 10) (k := 2) (by omega))
        (wellScoped_var (d := 10) (k := 7) (by omega))
        (wellScoped_var (d := 10) (k := 6) (by omega))
        (wellScoped_var (d := 10) (k := 0) (by omega)))
  · exact mkTrSuccWitnessF_wellScoped
theorem mkTrSuccWitnessF_noTr : noTr mkTrSuccWitnessF = true := by
  decide
theorem mkTrSuccRhsF_noTr : noTr mkTrSuccRhsF = true := by
  decide
theorem mkTrSuccWitnessF_len_le : mkTrSuccWitnessF.len ≤ 10 ^ 18 := by
  have hsn := stdNatF_len_le (var 1)
  have hb := isBlock1F_len_le (var 0)
  have hl := isLayer12LikeF_len_le (var 0)
  have he := jointEnvEmptyF_len_le (var 0)
  have hv := mkValidClosedF_len_le (var 6) (var 1)
  have ha := mkAstZFF_len_le (var 1) (var 3)
  have hs := mkFormSatF_len_le (var 6) (var 1) (var 2) (var 0)
  simp only [var_len] at *
  unfold mkTrSuccWitnessF
  simp only [existsF_len, andF_len]
  omega
theorem mkTrSuccRhsF_len_le : mkTrSuccRhsF.len ≤ 10 ^ 19 := by
  have h1 := mkVarEvalF_len_le (var 3) (var 7) (var 6) (var 1)
  have h2 := mkVarEvalF_len_le (var 2) (var 7) (var 6) (var 0)
  have hw := mkTrSuccWitnessF_len_le
  simp only [var_len] at h1 h2
  unfold mkTrSuccRhsF
  simp only [existsF_len, andF_len]
  omega
def mkClauseTrZeroGuardF : ChoraFormula :=
  andF (stdNatF (var 7))
    (andF (zeroF (var 7))
      (andF (baseF (var 5))
        (andF (stdNatF (var 6))
          (andF (stdNatF (var 3))
            (andF (stdNatF (var 2))
              (andF (stdNatF (var 1))
                (andF (stdNatF (var 0))
                  (andF (isJointEnvOfDepthF (var 4) (var 3))
                    (andF (natLeF (var 1) (var 3))
                      (andF (natLeF (var 0) (var 3))
                        (mkAstNatBinF 5 (var 1) (var 0) (var 6))))))))))))
def mkClauseTrZeroBodyF : ChoraFormula :=
  impF mkClauseTrZeroGuardF
    (notF (mkFormSatF (var 7) (var 6) (var 5) (var 4)))
def mkClauseTrZeroRuleF : ChoraFormula :=
  wrap2F (wrap2F (wrap2F (wrap2F mkClauseTrZeroBodyF)))
def mkClauseTrSuccGuardF : ChoraFormula :=
  andF (stdNatF (var 7))
    (andF (succF (var 2) (var 7))
      (andF (baseF (var 5))
        (andF (stdNatF (var 6))
          (andF (stdNatF (var 3))
            (andF (stdNatF (var 2))
              (andF (stdNatF (var 1))
                (andF (stdNatF (var 0))
                  (andF (isJointEnvOfDepthF (var 4) (var 3))
                    (andF (natLeF (var 1) (var 3))
                      (andF (natLeF (var 0) (var 3))
                        (mkAstNatBinF 5 (var 1) (var 0) (var 6))))))))))))
def mkClauseTrSuccBodyF : ChoraFormula :=
  impF mkClauseTrSuccGuardF
    (iffF (mkFormSatF (var 7) (var 6) (var 5) (var 4)) mkTrSuccRhsF)
def mkClauseTrSuccRuleF : ChoraFormula :=
  wrap2F (wrap2F (wrap2F (wrap2F mkClauseTrSuccBodyF)))
theorem mkClauseTrZeroRuleF_wellScoped :
    WellScopedChora 0 1 mkClauseTrZeroRuleF = true := by
  unfold mkClauseTrZeroRuleF
  exact wrap2F4_wellScoped (by decide)
theorem mkClauseTrZeroRuleF_noTr : noTr mkClauseTrZeroRuleF = true := by
  unfold mkClauseTrZeroRuleF
  exact forallF_noTr (forallF_noTr (forallF_noTr (forallF_noTr
    (forallF_noTr (forallF_noTr (forallF_noTr (forallF_noTr (by decide))))))))
theorem mkClauseTrSuccRuleF_wellScoped :
    WellScopedChora 0 1 mkClauseTrSuccRuleF = true := by
  unfold mkClauseTrSuccRuleF
  exact wrap2F4_wellScoped (by decide)
theorem mkClauseTrSuccRuleF_noTr : noTr mkClauseTrSuccRuleF = true := by
  unfold mkClauseTrSuccRuleF
  exact forallF_noTr (forallF_noTr (forallF_noTr (forallF_noTr
    (forallF_noTr (forallF_noTr (forallF_noTr (forallF_noTr (by decide))))))))
