/-
Copyright (c) 2026 Project Chora. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Project Chora
-/
module
public import Chora.MKSatClsAux
/-! The object-language Tarski clause for MK class-membership atoms. -/
set_option linter.style.longLine false
set_option linter.unusedSimpArgs false
set_option linter.style.multiGoal false
set_option linter.longDeclaration false
@[expose] public section
universe u
def mkClauseMCGuardF : ChoraFormula :=
  andF (stdNatF (var 7))
    (andF (baseF (var 5))
      (andF (stdNatF (var 6))
        (andF (stdNatF (var 3))
          (andF (stdNatF (var 2))
            (andF (stdNatF (var 1))
              (andF (stdNatF (var 0))
                (andF (isJointEnvOfDepthF (var 4) (var 3))
                  (andF (wMkFormAtF true (var 6) (var 3) (var 2))
                    (andF (natLeF (var 1) (var 3))
                      (andF (natLtF (var 0) (var 2))
                        (mkAstNatBinF 4 (var 0) (var 1) (var 6))))))))))))
def mkClauseMCBodyF : ChoraFormula :=
  impF mkClauseMCGuardF
    (iffF (mkFormSatF (var 7) (var 6) (var 5) (var 4))
      (mkClauseMCRhsF (var 1) (var 0) (var 5) (var 4)))
def mkClauseMCObjRuleF : ChoraFormula :=
  wrap2F (wrap2F (wrap2F (wrap2F mkClauseMCBodyF)))
theorem mkClauseMCGuardF_wellScoped :
    WellScopedChora 8 0 mkClauseMCGuardF = true := by decide
theorem mkClauseMCBodyF_wellScoped :
    WellScopedChora 8 1 mkClauseMCBodyF = true := by
  unfold mkClauseMCBodyF
  apply impF_wellScoped
  · exact wellScopedChora_mono_cd (Nat.zero_le 1) mkClauseMCGuardF_wellScoped
  apply iffF_wellScoped
  · exact mkFormSatF_wellScoped (wellScoped_var (d := 8) (k := 7) (by omega))
      (wellScoped_var (d := 8) (k := 6) (by omega))
      (wellScoped_var (d := 8) (k := 5) (by omega))
      (wellScoped_var (d := 8) (k := 4) (by omega))
  · exact wellScopedChora_mono_cd (Nat.zero_le 1)
      (mkClauseMCRhsF_wellScoped (wellScoped_var (d := 8) (k := 1) (by omega))
        (wellScoped_var (d := 8) (by omega))
        (wellScoped_var (d := 8) (k := 5) (by omega))
        (wellScoped_var (d := 8) (k := 4) (by omega)))
theorem mkClauseMCObjRuleF_wellScoped :
    WellScopedChora 0 1 mkClauseMCObjRuleF = true := by
  unfold mkClauseMCObjRuleF
  exact wrap2F4_wellScoped (by simpa only [Nat.zero_add] using mkClauseMCBodyF_wellScoped)
theorem mkClauseMCGuardF_noTr : noTr mkClauseMCGuardF = true := by decide
theorem mkClauseMCBodyF_noTr : noTr mkClauseMCBodyF = true := by
  unfold mkClauseMCBodyF
  apply impF_noTr
  · exact mkClauseMCGuardF_noTr
  · apply iffF_noTr
    · exact mkFormSatF_noTr _ _ _ _
    · exact mkClauseMCRhsF_noTr _ _ _ _
theorem mkClauseMCObjRuleF_noTr : noTr mkClauseMCObjRuleF = true := by
  unfold mkClauseMCObjRuleF
  exact forallF_noTr (forallF_noTr (forallF_noTr (forallF_noTr
    (forallF_noTr (forallF_noTr (forallF_noTr (forallF_noTr
      mkClauseMCBodyF_noTr)))))))
noncomputable def mkClauseMCEnv8 (lvl fc : ℕ) (a : ZFSet.{0})
    (E : HigherObj ZFSetModel.Carrier) (ds dc u cidx : ℕ) :
    Fin 8 → HigherObj ZFSetModel.Carrier :=
  choraPushEnv (baseObj ZFSetModel (ZFSetModel.natEmbed cidx))
    (choraPushEnv (baseObj ZFSetModel (ZFSetModel.natEmbed u))
      (choraPushEnv (baseObj ZFSetModel (ZFSetModel.natEmbed dc))
        (choraPushEnv (baseObj ZFSetModel (ZFSetModel.natEmbed ds))
          (choraPushEnv E
            (choraPushEnv (baseObj ZFSetModel a)
              (choraPushEnv (baseObj ZFSetModel (ZFSetModel.natEmbed fc))
                (choraPushEnv (baseObj ZFSetModel (ZFSetModel.natEmbed lvl))
                  Fin.elim0)))))))
theorem mkClauseMCEnv8_evalVars (lvl fc : ℕ) (a : ZFSet.{0})
    (E : HigherObj ZFSetModel.Carrier) (ds dc u cidx : ℕ)
    (x : HigherObj ZFSetModel.Carrier) :
    ChoraEvalTerm ZFSetModel (var 7)
        (wellScoped_var (d := 8) (k := 7) (by omega)) x
        (mkClauseMCEnv8 lvl fc a E ds dc u cidx) =
      baseObj ZFSetModel (ZFSetModel.natEmbed lvl) ∧
    ChoraEvalTerm ZFSetModel (var 6)
        (wellScoped_var (d := 8) (k := 6) (by omega)) x
        (mkClauseMCEnv8 lvl fc a E ds dc u cidx) =
      baseObj ZFSetModel (ZFSetModel.natEmbed fc) ∧
    ChoraEvalTerm ZFSetModel (var 5)
        (wellScoped_var (d := 8) (k := 5) (by omega)) x
        (mkClauseMCEnv8 lvl fc a E ds dc u cidx) = baseObj ZFSetModel a ∧
    ChoraEvalTerm ZFSetModel (var 4)
        (wellScoped_var (d := 8) (k := 4) (by omega)) x
        (mkClauseMCEnv8 lvl fc a E ds dc u cidx) = E ∧
    ChoraEvalTerm ZFSetModel (var 3)
        (wellScoped_var (d := 8) (k := 3) (by omega)) x
        (mkClauseMCEnv8 lvl fc a E ds dc u cidx) =
      baseObj ZFSetModel (ZFSetModel.natEmbed ds) ∧
    ChoraEvalTerm ZFSetModel (var 2)
        (wellScoped_var (d := 8) (k := 2) (by omega)) x
        (mkClauseMCEnv8 lvl fc a E ds dc u cidx) =
      baseObj ZFSetModel (ZFSetModel.natEmbed dc) ∧
    ChoraEvalTerm ZFSetModel (var 1)
        (wellScoped_var (d := 8) (k := 1) (by omega)) x
        (mkClauseMCEnv8 lvl fc a E ds dc u cidx) =
      baseObj ZFSetModel (ZFSetModel.natEmbed u) ∧
    ChoraEvalTerm ZFSetModel (var 0)
        (wellScoped_var (d := 8) (by omega)) x
        (mkClauseMCEnv8 lvl fc a E ds dc u cidx) =
      baseObj ZFSetModel (ZFSetModel.natEmbed cidx) := by
  simp [mkClauseMCEnv8, choraEvalTerm_var_zero, choraEvalTerm_var_succ_auto]
theorem mkClauseMCGuardF_len_le : mkClauseMCGuardF.len ≤ 10 ^ 12 := by
  have h7 := stdNatF_len_le (var 7)
  have h5 := baseF_len_le (var 5)
  have h6 := stdNatF_len_le (var 6)
  have h3 := stdNatF_len_le (var 3)
  have h2 := stdNatF_len_le (var 2)
  have h1 := stdNatF_len_le (var 1)
  have h0 := stdNatF_len_le (var 0)
  have hJ := isJointEnvOfDepthF_len_le (var 4) (var 3)
  have hW := wMkFormAtF_len_le true (var 6) (var 3) (var 2)
  have hN := natLeF_len_le (var 1) (var 3)
  have hL := natLtF_len (var 0) (var 2)
  have hT := mkAstNatBinF_len_le 4 (var 0) (var 1) (var 6)
  unfold mkClauseMCGuardF
  simp only [andF_len, var_len] at *
  omega
theorem mkClauseMCBodyF_len_le : mkClauseMCBodyF.len ≤ 10 ^ 13 := by
  have hG := mkClauseMCGuardF_len_le
  have hSat := mkFormSatF_len_le (var 7) (var 6) (var 5) (var 4)
  have hRhs := mkClauseMCRhsF_len_le (var 1) (var 0) (var 5) (var 4)
  simp only [var_len] at hSat hRhs
  unfold mkClauseMCBodyF
  simp only [impF_len, iffF_len]
  omega
theorem mkClauseMCObjRuleF_len_le : mkClauseMCObjRuleF.len ≤ 10 ^ 14 := by
  have hB := mkClauseMCBodyF_len_le
  unfold mkClauseMCObjRuleF wrap2F
  simp only [forallF_len]
  omega
