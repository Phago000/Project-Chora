/-
Copyright (c) 2026 Project Chora. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Project Chora
-/
module
public import Chora.MKSatTrRhs
/-! Canonical evaluation of the truth-atom clause guards. -/
set_option linter.style.longLine false
set_option linter.unusedSimpArgs false
set_option linter.style.multiGoal false
set_option linter.longDeclaration false
@[expose] public section
universe u
theorem mkClauseTrZeroGuardF_wellScoped :
    WellScopedChora 8 0 mkClauseTrZeroGuardF = true := by decide
theorem mkClauseTrSuccGuardF_wellScoped :
    WellScopedChora 8 0 mkClauseTrSuccGuardF = true := by decide
theorem mkClauseTrZeroGuardF_eval_canon
    (trPred : HigherObj ZFSetModel.Carrier → HigherObj ZFSetModel.Carrier → Prop)
    (lvl fc ds m u v : ℕ) (a : ZFSet.{0}) (E : HigherObj ZFSetModel.Carrier)
    (senv : Fin ds → ZFSet.{0})
    (hlvl : lvl = 0) (hle : u ≤ ds) (hlev : v ≤ ds)
    (hfc : fc = sdMkAstNat (SDMKFormula.tr (sdVarOfNat u) (sdVarOfNat v)))
    (hE1 : E.1 = 1) (hL : IsLayer12Like ZFSetModel E)
    (hObj : JointObjMatchesExact ZFSetModel E senv)
    (x : HigherObj ZFSetModel.Carrier)
    (cEnv : Fin 0 → MetaClass ZFSetModel.Carrier)
    (hG : WellScopedChora 8 0 mkClauseTrZeroGuardF = true) :
    ChoraEvalWith ZFSetModel trPred mkClauseTrZeroGuardF hG x
      (mkClauseTrEnv8 lvl fc a E ds m u v) cEnv := by
  let env8 := mkClauseTrEnv8 lvl fc a E ds m u v
  rcases mkClauseTrEnv8_evalVars lvl fc a E ds m u v x with
    ⟨hv7, hv6, hv5, hv4, hv3, hv2, hv1, hv0⟩
  have h7 := (stdNatF_eval ZFSetModel trPred (var 7)
    (stdNatF_wellScoped (wellScoped_var (d := 8) (k := 7) (by omega)))
    (wellScoped_var (d := 8) (k := 7) (by omega)) x env8 cEnv).2 ⟨lvl, hv7⟩
  have hZ := (zeroF_eval ZFSetModel trPred (var 7)
    (zeroF_wellScoped (wellScoped_var (d := 8) (k := 7) (by omega)))
    (wellScoped_var (d := 8) (k := 7) (by omega)) x env8 cEnv).2
    (by rw [hv7, hlvl])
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
    (wellScoped_var (d := 8) (k := 2) (by omega)) x env8 cEnv).2 ⟨m, hv2⟩
  have h1 := (stdNatF_eval ZFSetModel trPred (var 1)
    (stdNatF_wellScoped (wellScoped_var (d := 8) (k := 1) (by omega)))
    (wellScoped_var (d := 8) (k := 1) (by omega)) x env8 cEnv).2 ⟨u, hv1⟩
  have h0 := (stdNatF_eval ZFSetModel trPred (var 0)
    (stdNatF_wellScoped (wellScoped_var (d := 8) (k := 0) (by omega)))
    (wellScoped_var (d := 8) (k := 0) (by omega)) x env8 cEnv).2 ⟨v, hv0⟩
  have hEnvSem : IsJointEnvOfDepthSem ZFSetModel E ds :=
    (isJointEnvOfDepthSem_iff ZFSetModel E ds).2 ⟨hE1, hL, senv, hObj⟩
  have hJ := (isJointEnvOfDepthF_eval ZFSetModel trPred (var 4) (var 3)
    (wellScoped_var (d := 8) (k := 4) (by omega))
    (wellScoped_var (d := 8) (k := 3) (by omega))
    (isJointEnvOfDepthF_wellScoped
      (wellScoped_var (d := 8) (k := 4) (by omega))
      (wellScoped_var (d := 8) (k := 3) (by omega)))
    x env8 cEnv).2 ⟨ds, hv3, by simpa only [env8, hv4] using hEnvSem⟩
  have hNU := (natLeF_eval_nat ZFSetModel trPred (var 1) (var 3)
    (natLeF_wellScoped (wellScoped_var (d := 8) (k := 1) (by omega))
      (wellScoped_var (d := 8) (k := 3) (by omega)))
    (wellScoped_var (d := 8) (k := 1) (by omega))
    (wellScoped_var (d := 8) (k := 3) (by omega))
    x env8 cEnv u ds hv1 hv3).2 hle
  have hNV := (natLeF_eval_nat ZFSetModel trPred (var 0) (var 3)
    (natLeF_wellScoped (wellScoped_var (d := 8) (k := 0) (by omega))
      (wellScoped_var (d := 8) (k := 3) (by omega)))
    (wellScoped_var (d := 8) (k := 0) (by omega))
    (wellScoped_var (d := 8) (k := 3) (by omega))
    x env8 cEnv v ds hv0 hv3).2 hlev
  have hCodeArith : fc = 1 + Nat.pair 5 (Nat.pair u v) := by
    rw [hfc]
    simp [sdMkAstNat_tr, sdVarNat_sdVarOfNat]
  have hCode := (mkAstNatBinF_eval trPred 5 (var 1) (var 0) (var 6)
    (wellScoped_var (d := 8) (k := 1) (by omega))
    (wellScoped_var (d := 8) (k := 0) (by omega))
    (wellScoped_var (d := 8) (k := 6) (by omega))
    (by decide) x env8 cEnv u v fc hv1 hv0 hv6).2 hCodeArith
  unfold mkClauseTrZeroGuardF at hG ⊢
  simp only [andF_eval ZFSetModel trPred]
  exact ⟨h7, hZ, h5, h6, h3, h2, h1, h0, hJ, hNU, hNV, hCode⟩
theorem mkClauseTrSuccGuardF_eval_canon
    (trPred : HigherObj ZFSetModel.Carrier → HigherObj ZFSetModel.Carrier → Prop)
    (lvl fc ds m u v : ℕ) (a : ZFSet.{0}) (E : HigherObj ZFSetModel.Carrier)
    (senv : Fin ds → ZFSet.{0})
    (hlvl : lvl = m + 1) (hle : u ≤ ds) (hlev : v ≤ ds)
    (hfc : fc = sdMkAstNat (SDMKFormula.tr (sdVarOfNat u) (sdVarOfNat v)))
    (hE1 : E.1 = 1) (hL : IsLayer12Like ZFSetModel E)
    (hObj : JointObjMatchesExact ZFSetModel E senv)
    (x : HigherObj ZFSetModel.Carrier)
    (cEnv : Fin 0 → MetaClass ZFSetModel.Carrier)
    (hG : WellScopedChora 8 0 mkClauseTrSuccGuardF = true) :
    ChoraEvalWith ZFSetModel trPred mkClauseTrSuccGuardF hG x
      (mkClauseTrEnv8 lvl fc a E ds m u v) cEnv := by
  let env8 := mkClauseTrEnv8 lvl fc a E ds m u v
  rcases mkClauseTrEnv8_evalVars lvl fc a E ds m u v x with
    ⟨hv7, hv6, hv5, hv4, hv3, hv2, hv1, hv0⟩
  have h7 := (stdNatF_eval ZFSetModel trPred (var 7)
    (stdNatF_wellScoped (wellScoped_var (d := 8) (k := 7) (by omega)))
    (wellScoped_var (d := 8) (k := 7) (by omega)) x env8 cEnv).2 ⟨lvl, hv7⟩
  have hS := (succF_eval_nat_left ZFSetModel trPred (var 2) (var 7)
    (succF_wellScoped (wellScoped_var (d := 8) (k := 2) (by omega))
      (wellScoped_var (d := 8) (k := 7) (by omega)))
    (wellScoped_var (d := 8) (k := 2) (by omega))
    (wellScoped_var (d := 8) (k := 7) (by omega)) x env8 cEnv m hv2).2
    (by rw [hv7, hlvl])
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
    (wellScoped_var (d := 8) (k := 2) (by omega)) x env8 cEnv).2 ⟨m, hv2⟩
  have h1 := (stdNatF_eval ZFSetModel trPred (var 1)
    (stdNatF_wellScoped (wellScoped_var (d := 8) (k := 1) (by omega)))
    (wellScoped_var (d := 8) (k := 1) (by omega)) x env8 cEnv).2 ⟨u, hv1⟩
  have h0 := (stdNatF_eval ZFSetModel trPred (var 0)
    (stdNatF_wellScoped (wellScoped_var (d := 8) (k := 0) (by omega)))
    (wellScoped_var (d := 8) (k := 0) (by omega)) x env8 cEnv).2 ⟨v, hv0⟩
  have hEnvSem : IsJointEnvOfDepthSem ZFSetModel E ds :=
    (isJointEnvOfDepthSem_iff ZFSetModel E ds).2 ⟨hE1, hL, senv, hObj⟩
  have hJ := (isJointEnvOfDepthF_eval ZFSetModel trPred (var 4) (var 3)
    (wellScoped_var (d := 8) (k := 4) (by omega))
    (wellScoped_var (d := 8) (k := 3) (by omega))
    (isJointEnvOfDepthF_wellScoped
      (wellScoped_var (d := 8) (k := 4) (by omega))
      (wellScoped_var (d := 8) (k := 3) (by omega)))
    x env8 cEnv).2 ⟨ds, hv3, by simpa only [env8, hv4] using hEnvSem⟩
  have hNU := (natLeF_eval_nat ZFSetModel trPred (var 1) (var 3)
    (natLeF_wellScoped (wellScoped_var (d := 8) (k := 1) (by omega))
      (wellScoped_var (d := 8) (k := 3) (by omega)))
    (wellScoped_var (d := 8) (k := 1) (by omega))
    (wellScoped_var (d := 8) (k := 3) (by omega))
    x env8 cEnv u ds hv1 hv3).2 hle
  have hNV := (natLeF_eval_nat ZFSetModel trPred (var 0) (var 3)
    (natLeF_wellScoped (wellScoped_var (d := 8) (k := 0) (by omega))
      (wellScoped_var (d := 8) (k := 3) (by omega)))
    (wellScoped_var (d := 8) (k := 0) (by omega))
    (wellScoped_var (d := 8) (k := 3) (by omega))
    x env8 cEnv v ds hv0 hv3).2 hlev
  have hCodeArith : fc = 1 + Nat.pair 5 (Nat.pair u v) := by
    rw [hfc]
    simp [sdMkAstNat_tr, sdVarNat_sdVarOfNat]
  have hCode := (mkAstNatBinF_eval trPred 5 (var 1) (var 0) (var 6)
    (wellScoped_var (d := 8) (k := 1) (by omega))
    (wellScoped_var (d := 8) (k := 0) (by omega))
    (wellScoped_var (d := 8) (k := 6) (by omega))
    (by decide) x env8 cEnv u v fc hv1 hv0 hv6).2 hCodeArith
  unfold mkClauseTrSuccGuardF at hG ⊢
  simp only [andF_eval ZFSetModel trPred]
  exact ⟨h7, hS, h5, h6, h3, h2, h1, h0, hJ, hNU, hNV, hCode⟩
