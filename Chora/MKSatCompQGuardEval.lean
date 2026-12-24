/-
Copyright (c) 2026 Project Chora. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Project Chora
-/
module
public import Chora.MKSatCompQDefs
/-! Canonical evaluation of the `.q` and `.qc` clause guards. -/
set_option linter.style.longLine false
set_option linter.unusedSimpArgs false
set_option linter.style.multiGoal false
set_option linter.longDeclaration false
@[expose] public section
universe u
theorem mkClauseQGuardF_eval_canon
    (trPred : HigherObj ZFSetModel.Carrier → HigherObj ZFSetModel.Carrier → Prop)
    (lvl fc ds dc : ℕ) (φ : SDMKFormula) (a : ZFSet.{0})
    (E : HigherObj ZFSetModel.Carrier) (senv : Fin ds → ZFSet.{0})
    (hws : SDMKFormula.WellScoped (ds + 1) dc φ = true)
    (hfc : fc = sdMkAstNat (.q φ))
    (hE1 : E.1 = 1) (hL : IsLayer12Like ZFSetModel E)
    (hObj : JointObjMatchesExact ZFSetModel E senv)
    (x : HigherObj ZFSetModel.Carrier) (cEnv : Fin 0 → MetaClass ZFSetModel.Carrier)
    (hG : WellScopedChora 8 0 mkClauseQGuardF = true) :
    ChoraEvalWith ZFSetModel trPred mkClauseQGuardF hG x
      (mkClauseBinEnv8 lvl fc a E ds dc (sdMkAstNat φ) (ds + 1)) cEnv := by
  let env8 := mkClauseBinEnv8 lvl fc a E ds dc (sdMkAstNat φ) (ds + 1)
  have hV := mkClauseBinEnv8_evalVars lvl fc a E ds dc (sdMkAstNat φ) (ds + 1) x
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
    (stdNatF_wellScoped (wellScoped_var (d := 8) (k := 0) (by omega)))
    (wellScoped_var (d := 8) (k := 0) (by omega)) x env8 cEnv).2
    ⟨ds + 1, hv0⟩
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
    ⟨SDMKFormula.q φ, by simpa only [SDMKFormula.WellScoped] using hws, Or.inl rfl, hfc⟩
  have hW1 := (wMkFormAtF_eval_nat ZFSetModel trPred true (var 1) (var 0) (var 2)
    (wellScoped_var (d := 8) (k := 1) (by omega))
    (wellScoped_var (d := 8) (k := 0) (by omega))
    (wellScoped_var (d := 8) (k := 2) (by omega))
    (wMkFormAtF_wellScoped true
      (wellScoped_var (d := 8) (k := 1) (by omega))
      (wellScoped_var (d := 8) (k := 0) (by omega))
      (wellScoped_var (d := 8) (k := 2) (by omega)))
    x env8 cEnv (sdMkAstNat φ) (ds + 1) dc hv1 hv0 hv2).2
    ⟨φ, hws, Or.inl rfl, rfl⟩
  have hSucc := (succF_eval_nat_left ZFSetModel trPred (var 3) (var 0)
    (succF_wellScoped
      (wellScoped_var (d := 8) (k := 3) (by omega))
      (wellScoped_var (d := 8) (k := 0) (by omega)))
    (wellScoped_var (d := 8) (k := 3) (by omega))
    (wellScoped_var (d := 8) (k := 0) (by omega)) x env8 cEnv ds hv3).2 hv0
  have hCodeW : WellScopedChora 8 0
      (mkAstNatUnaryF 8 (var 1) (var 6)) = true := by decide
  have hCodeArith : fc = 1 + Nat.pair 8 (sdMkAstNat φ) := by
    rw [hfc]; simp
  have hCode := (mkAstNatUnaryF_eval trPred 8 (var 1) (var 6)
    (wellScoped_var (d := 8) (k := 1) (by omega))
    (wellScoped_var (d := 8) (k := 6) (by omega))
    hCodeW x env8 cEnv (sdMkAstNat φ) fc hv1 hv6).2 hCodeArith
  unfold mkClauseQGuardF at hG ⊢
  simp only [andF_eval ZFSetModel trPred]
  exact ⟨h7, h5, h6, h3, h2, h1, h0, hJ, hW6, hW1, hSucc, hCode⟩
theorem mkClauseQCGuardF_eval_canon
    (trPred : HigherObj ZFSetModel.Carrier → HigherObj ZFSetModel.Carrier → Prop)
    (lvl fc ds dc : ℕ) (φ : SDMKFormula) (a : ZFSet.{0})
    (E : HigherObj ZFSetModel.Carrier) (senv : Fin ds → ZFSet.{0})
    (hws : SDMKFormula.WellScoped ds (dc + 1) φ = true)
    (hfc : fc = sdMkAstNat (.qc φ))
    (hE1 : E.1 = 1) (hL : IsLayer12Like ZFSetModel E)
    (hObj : JointObjMatchesExact ZFSetModel E senv)
    (x : HigherObj ZFSetModel.Carrier) (cEnv : Fin 0 → MetaClass ZFSetModel.Carrier)
    (hG : WellScopedChora 8 0 mkClauseQCGuardF = true) :
    ChoraEvalWith ZFSetModel trPred mkClauseQCGuardF hG x
      (mkClauseBinEnv8 lvl fc a E ds dc (sdMkAstNat φ) (dc + 1)) cEnv := by
  let env8 := mkClauseBinEnv8 lvl fc a E ds dc (sdMkAstNat φ) (dc + 1)
  have hV := mkClauseBinEnv8_evalVars lvl fc a E ds dc (sdMkAstNat φ) (dc + 1) x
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
    (stdNatF_wellScoped (wellScoped_var (d := 8) (k := 0) (by omega)))
    (wellScoped_var (d := 8) (k := 0) (by omega)) x env8 cEnv).2
    ⟨dc + 1, hv0⟩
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
    ⟨SDMKFormula.qc φ, by simpa only [SDMKFormula.WellScoped] using hws, Or.inl rfl, hfc⟩
  have hW1 := (wMkFormAtF_eval_nat ZFSetModel trPred true (var 1) (var 3) (var 0)
    (wellScoped_var (d := 8) (k := 1) (by omega))
    (wellScoped_var (d := 8) (k := 3) (by omega))
    (wellScoped_var (d := 8) (k := 0) (by omega))
    (wMkFormAtF_wellScoped true
      (wellScoped_var (d := 8) (k := 1) (by omega))
      (wellScoped_var (d := 8) (k := 3) (by omega))
      (wellScoped_var (d := 8) (k := 0) (by omega)))
    x env8 cEnv (sdMkAstNat φ) ds (dc + 1) hv1 hv3 hv0).2
    ⟨φ, hws, Or.inl rfl, rfl⟩
  have hSucc := (succF_eval_nat_left ZFSetModel trPred (var 2) (var 0)
    (succF_wellScoped
      (wellScoped_var (d := 8) (k := 2) (by omega))
      (wellScoped_var (d := 8) (k := 0) (by omega)))
    (wellScoped_var (d := 8) (k := 2) (by omega))
    (wellScoped_var (d := 8) (k := 0) (by omega)) x env8 cEnv dc hv2).2 hv0
  have hCodeW : WellScopedChora 8 0
      (mkAstNatUnaryF 9 (var 1) (var 6)) = true := by decide
  have hCodeArith : fc = 1 + Nat.pair 9 (sdMkAstNat φ) := by
    rw [hfc]; simp
  have hCode := (mkAstNatUnaryF_eval trPred 9 (var 1) (var 6)
    (wellScoped_var (d := 8) (k := 1) (by omega))
    (wellScoped_var (d := 8) (k := 6) (by omega))
    hCodeW x env8 cEnv (sdMkAstNat φ) fc hv1 hv6).2 hCodeArith
  unfold mkClauseQCGuardF at hG ⊢
  simp only [andF_eval ZFSetModel trPred]
  exact ⟨h7, h5, h6, h3, h2, h1, h0, hJ, hW6, hW1, hSucc, hCode⟩
