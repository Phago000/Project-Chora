/-
Copyright (c) 2026 Project Chora. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Project Chora
-/
module
public import Chora.MKSatCompN
/-! Object-language Tarski clause for MK conjunction. -/
set_option linter.style.longLine false
set_option linter.unusedSimpArgs false
set_option linter.style.multiGoal false
set_option linter.longDeclaration false
@[expose] public section
universe u
/-- Guard for the `.c` Tarski clause at eight bound variables. -/
def mkClauseCGuardF : ChoraFormula :=
  andF (stdNatF (var 7))
    (andF (baseF (var 5))
      (andF (stdNatF (var 6))
        (andF (stdNatF (var 3))
          (andF (stdNatF (var 2))
            (andF (stdNatF (var 1))
              (andF (stdNatF (var 0))
                (andF (isJointEnvOfDepthF (var 4) (var 3))
                  (andF (wMkFormAtF true (var 6) (var 3) (var 2))
                    (andF (wMkFormAtF true (var 1) (var 3) (var 2))
                      (andF (wMkFormAtF true (var 0) (var 3) (var 2))
                        (mkAstNatBinF 7 (var 1) (var 0) (var 6))))))))))))
/-- Body of the conjunction rule, before its eight outer quantifiers. -/
def mkClauseCBodyF : ChoraFormula :=
  impF mkClauseCGuardF
    (iffF (mkFormSatF (var 7) (var 6) (var 5) (var 4))
      (andF (mkFormSatF (var 7) (var 1) (var 5) (var 4))
        (mkFormSatF (var 7) (var 0) (var 5) (var 4))))
/-- Object-language Tarski clause for `.c`. -/
def mkClauseCRuleF : ChoraFormula :=
  wrap2F (wrap2F (wrap2F (wrap2F mkClauseCBodyF)))
theorem mkClauseCGuardF_wellScoped :
    WellScopedChora 8 0 mkClauseCGuardF = true := by decide
theorem mkClauseCBodyF_wellScoped :
    WellScopedChora 8 1 mkClauseCBodyF = true := by
  unfold mkClauseCBodyF
  apply impF_wellScoped
  · exact wellScopedChora_mono_cd (Nat.zero_le 1) mkClauseCGuardF_wellScoped
  apply iffF_wellScoped
  · exact mkFormSatF_wellScoped (wellScoped_var (d := 8) (k := 7) (by omega))
      (wellScoped_var (d := 8) (k := 6) (by omega))
      (wellScoped_var (d := 8) (k := 5) (by omega))
      (wellScoped_var (d := 8) (k := 4) (by omega))
  · apply andF_wellScoped
    · exact mkFormSatF_wellScoped (wellScoped_var (d := 8) (k := 7) (by omega))
        (wellScoped_var (d := 8) (k := 1) (by omega))
        (wellScoped_var (d := 8) (k := 5) (by omega))
        (wellScoped_var (d := 8) (k := 4) (by omega))
    · exact mkFormSatF_wellScoped (wellScoped_var (d := 8) (k := 7) (by omega))
        (wellScoped_var (d := 8) (k := 0) (by omega))
        (wellScoped_var (d := 8) (k := 5) (by omega))
        (wellScoped_var (d := 8) (k := 4) (by omega))
theorem mkClauseCRuleF_wellScoped :
    WellScopedChora 0 1 mkClauseCRuleF = true := by
  unfold mkClauseCRuleF
  exact wrap2F4_wellScoped (by simpa only [Nat.zero_add] using mkClauseCBodyF_wellScoped)
theorem mkClauseCGuardF_noTr : noTr mkClauseCGuardF = true := by decide
theorem mkClauseCBodyF_noTr : noTr mkClauseCBodyF = true := by
  unfold mkClauseCBodyF
  apply impF_noTr
  · exact mkClauseCGuardF_noTr
  · apply iffF_noTr
    · exact mkFormSatF_noTr _ _ _ _
    · exact andF_noTr (mkFormSatF_noTr _ _ _ _) (mkFormSatF_noTr _ _ _ _)
theorem mkClauseCRuleF_noTr : noTr mkClauseCRuleF = true := by
  unfold mkClauseCRuleF
  exact forallF_noTr (forallF_noTr (forallF_noTr (forallF_noTr
    (forallF_noTr (forallF_noTr (forallF_noTr (forallF_noTr
      mkClauseCBodyF_noTr)))))))
theorem mkClauseCGuardF_len_le : mkClauseCGuardF.len ≤ 10 ^ 18 := by
  have h7 := stdNatF_len_le (var 7)
  have h5 := baseF_len_le (var 5)
  have h6 := stdNatF_len_le (var 6)
  have h3 := stdNatF_len_le (var 3)
  have h2 := stdNatF_len_le (var 2)
  have h1 := stdNatF_len_le (var 1)
  have h0 := stdNatF_len_le (var 0)
  have hJ := isJointEnvOfDepthF_len_le (var 4) (var 3)
  have hW6 := wMkFormAtF_len_le true (var 6) (var 3) (var 2)
  have hW1 := wMkFormAtF_len_le true (var 1) (var 3) (var 2)
  have hW0 := wMkFormAtF_len_le true (var 0) (var 3) (var 2)
  have hT := mkAstNatBinF_len_le 7 (var 1) (var 0) (var 6)
  simp only [var_len] at *
  unfold mkClauseCGuardF
  simp only [andF_len]
  omega
theorem mkClauseCBodyF_len_le : mkClauseCBodyF.len ≤ 10 ^ 19 := by
  have hG := mkClauseCGuardF_len_le
  have hSat := mkFormSatF_len_le (var 7) (var 6) (var 5) (var 4)
  have hSat1 := mkFormSatF_len_le (var 7) (var 1) (var 5) (var 4)
  have hSat2 := mkFormSatF_len_le (var 7) (var 0) (var 5) (var 4)
  simp only [var_len] at hSat hSat1 hSat2
  unfold mkClauseCBodyF
  simp only [impF_len, iffF_len, andF_len]
  omega
theorem mkClauseCRuleF_len_le : mkClauseCRuleF.len ≤ 10 ^ 20 := by
  have hB := mkClauseCBodyF_len_le
  unfold mkClauseCRuleF wrap2F
  simp only [forallF_len]
  omega
theorem mkClauseCGuardF_eval_canon
    (trPred : HigherObj ZFSetModel.Carrier → HigherObj ZFSetModel.Carrier → Prop)
    (lvl fc ds dc : ℕ) (φ ψ : SDMKFormula) (a : ZFSet.{0})
    (E : HigherObj ZFSetModel.Carrier) (senv : Fin ds → ZFSet.{0})
    (hwsφ : SDMKFormula.WellScoped ds dc φ = true)
    (hwsψ : SDMKFormula.WellScoped ds dc ψ = true)
    (hfc : fc = sdMkAstNat (.c φ ψ))
    (hE1 : E.1 = 1) (hL : IsLayer12Like ZFSetModel E)
    (hObj : JointObjMatchesExact ZFSetModel E senv)
    (x : HigherObj ZFSetModel.Carrier) (cEnv : Fin 0 → MetaClass ZFSetModel.Carrier)
    (hG : WellScopedChora 8 0 mkClauseCGuardF = true) :
    ChoraEvalWith ZFSetModel trPred mkClauseCGuardF hG x
      (mkClauseBinEnv8 lvl fc a E ds dc (sdMkAstNat φ) (sdMkAstNat ψ)) cEnv := by
  let env8 := mkClauseBinEnv8 lvl fc a E ds dc (sdMkAstNat φ) (sdMkAstNat ψ)
  have hV := mkClauseBinEnv8_evalVars lvl fc a E ds dc (sdMkAstNat φ) (sdMkAstNat ψ) x
  rcases hV with ⟨hv7, hv6, hv5, hv4, hv3, hv2, hv1, hv0⟩
  have h7 := (stdNatF_eval ZFSetModel trPred (var 7)
    (stdNatF_wellScoped (wellScoped_var (d := 8) (k := 7) (by omega)))
    (wellScoped_var (d := 8) (k := 7) (by omega)) x env8 cEnv).2 ⟨lvl, hv7⟩
  have h5 := (baseF_eval ZFSetModel trPred (var 5)
    (baseF_wellScoped (wellScoped_var (d := 8) (k := 5) (by omega)))
    (wellScoped_var (d := 8) (k := 5) (by omega)) x env8 cEnv).2
    (by rw [hv5]; rfl)
  have h6 := (stdNatF_eval ZFSetModel trPred (var 6)
    (stdNatF_wellScoped (wellScoped_var (d := 8) (k := 6) (by omega)))
    (wellScoped_var (d := 8) (k := 6) (by omega)) x env8 cEnv).2 ⟨fc, hv6⟩
  have h3 := (stdNatF_eval ZFSetModel trPred (var 3)
    (stdNatF_wellScoped (wellScoped_var (d := 8) (k := 3) (by omega)))
    (wellScoped_var (d := 8) (k := 3) (by omega)) x env8 cEnv).2 ⟨ds, hv3⟩
  have h2 := (stdNatF_eval ZFSetModel trPred (var 2)
    (stdNatF_wellScoped (wellScoped_var (d := 8) (k := 2) (by omega)))
    (wellScoped_var (d := 8) (k := 2) (by omega)) x env8 cEnv).2 ⟨dc, hv2⟩
  have h1 := (stdNatF_eval ZFSetModel trPred (var 1)
    (stdNatF_wellScoped (wellScoped_var (d := 8) (k := 1) (by omega)))
    (wellScoped_var (d := 8) (k := 1) (by omega)) x env8 cEnv).2
    ⟨sdMkAstNat φ, hv1⟩
  have h0 := (stdNatF_eval ZFSetModel trPred (var 0)
    (stdNatF_wellScoped (wellScoped_var (d := 8) (by omega)))
    (wellScoped_var (d := 8) (by omega)) x env8 cEnv).2
    ⟨sdMkAstNat ψ, hv0⟩
  have hEnvSem : IsJointEnvOfDepthSem ZFSetModel E ds :=
    (isJointEnvOfDepthSem_iff ZFSetModel E ds).2 ⟨hE1, hL, senv, hObj⟩
  have hJ := (isJointEnvOfDepthF_eval ZFSetModel trPred (var 4) (var 3)
    (wellScoped_var (d := 8) (k := 4) (by omega))
    (wellScoped_var (d := 8) (k := 3) (by omega))
    (isJointEnvOfDepthF_wellScoped
      (wellScoped_var (d := 8) (k := 4) (by omega))
      (wellScoped_var (d := 8) (k := 3) (by omega)))
    x env8 cEnv).2 ⟨ds, hv3, by simpa only [env8, hv4] using hEnvSem⟩
  have hW6 := (wMkFormAtF_eval_nat ZFSetModel trPred true (var 6) (var 3) (var 2)
    (wellScoped_var (d := 8) (k := 6) (by omega))
    (wellScoped_var (d := 8) (k := 3) (by omega))
    (wellScoped_var (d := 8) (k := 2) (by omega))
    (wMkFormAtF_wellScoped true
      (wellScoped_var (d := 8) (k := 6) (by omega))
      (wellScoped_var (d := 8) (k := 3) (by omega))
      (wellScoped_var (d := 8) (k := 2) (by omega)))
    x env8 cEnv fc ds dc hv6 hv3 hv2).2
    ⟨SDMKFormula.c φ ψ,
      by simp [SDMKFormula.WellScoped, hwsφ, hwsψ],
      Or.inl rfl, hfc⟩
  have hW1 := (wMkFormAtF_eval_nat ZFSetModel trPred true (var 1) (var 3) (var 2)
    (wellScoped_var (d := 8) (k := 1) (by omega))
    (wellScoped_var (d := 8) (k := 3) (by omega))
    (wellScoped_var (d := 8) (k := 2) (by omega))
    (wMkFormAtF_wellScoped true
      (wellScoped_var (d := 8) (k := 1) (by omega))
      (wellScoped_var (d := 8) (k := 3) (by omega))
      (wellScoped_var (d := 8) (k := 2) (by omega)))
    x env8 cEnv (sdMkAstNat φ) ds dc hv1 hv3 hv2).2
    ⟨φ, hwsφ, Or.inl rfl, rfl⟩
  have hW0 := (wMkFormAtF_eval_nat ZFSetModel trPred true (var 0) (var 3) (var 2)
    (wellScoped_var (d := 8) (by omega))
    (wellScoped_var (d := 8) (k := 3) (by omega))
    (wellScoped_var (d := 8) (k := 2) (by omega))
    (wMkFormAtF_wellScoped true
      (wellScoped_var (d := 8) (by omega))
      (wellScoped_var (d := 8) (k := 3) (by omega))
      (wellScoped_var (d := 8) (k := 2) (by omega)))
    x env8 cEnv (sdMkAstNat ψ) ds dc hv0 hv3 hv2).2
    ⟨ψ, hwsψ, Or.inl rfl, rfl⟩
  have hCodeW : WellScopedChora 8 0
      (mkAstNatBinF 7 (var 1) (var 0) (var 6)) = true := by decide
  have hCodeArith : fc = 1 + Nat.pair 7 (Nat.pair (sdMkAstNat φ) (sdMkAstNat ψ)) := by
    rw [hfc]; simp
  have hCode := (mkAstNatBinF_eval trPred 7 (var 1) (var 0) (var 6)
    (wellScoped_var (d := 8) (k := 1) (by omega))
    (wellScoped_var (d := 8) (by omega))
    (wellScoped_var (d := 8) (k := 6) (by omega))
    hCodeW x env8 cEnv (sdMkAstNat φ) (sdMkAstNat ψ) fc hv1 hv0 hv6).2 hCodeArith
  unfold mkClauseCGuardF at hG ⊢
  simp only [andF_eval ZFSetModel trPred]
  exact ⟨h7, h5, h6, h3, h2, h1, h0, hJ, hW6, hW1, hW0, hCode⟩
