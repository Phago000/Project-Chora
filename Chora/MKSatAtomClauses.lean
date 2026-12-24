/-
Copyright (c) 2026 Project Chora. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Project Chora
-/
module
public import Chora.MKSatAux
/-! Object-language Tarski clauses for the MK binary set-variable atoms. -/
set_option linter.style.longLine false
set_option linter.unusedSimpArgs false
set_option linter.style.multiGoal false
set_option linter.longDeclaration false
@[expose] public section
universe u
/-- Guards for the `.e` and `.m` Tarski clauses at eight bound variables. -/
def mkClauseBinGuardF (isMem : Bool) : ChoraFormula :=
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
                      (andF (natLeF (var 0) (var 3))
                        (mkAstNatBinF (if isMem then 1 else 0)
                          (var 1) (var 0) (var 6))))))))))))
/-- Body of a binary variable-atom rule, before its eight outer quantifiers. -/
def mkClauseBinBodyF (isMem : Bool) : ChoraFormula :=
  impF (mkClauseBinGuardF isMem)
    (iffF (mkFormSatF (var 7) (var 6) (var 5) (var 4))
      (mkVarBinRhsF isMem (var 1) (var 0) (var 5) (var 4)))
/-- Object-language Tarski clause for `.e` (`false`) and `.m` (`true`). -/
def mkClauseBinObjRuleF (isMem : Bool) : ChoraFormula :=
  wrap2F (wrap2F (wrap2F (wrap2F (mkClauseBinBodyF isMem))))
theorem mkClauseBinGuardF_wellScoped (isMem : Bool) :
    WellScopedChora 8 0 (mkClauseBinGuardF isMem) = true := by
  cases isMem <;> decide
theorem mkClauseBinBodyF_wellScoped (isMem : Bool) :
    WellScopedChora 8 1 (mkClauseBinBodyF isMem) = true := by
  unfold mkClauseBinBodyF
  apply impF_wellScoped
  · exact wellScopedChora_mono_cd (Nat.zero_le 1)
      (mkClauseBinGuardF_wellScoped isMem)
  apply iffF_wellScoped
  · exact mkFormSatF_wellScoped (wellScoped_var (d := 8) (k := 7) (by omega))
      (wellScoped_var (d := 8) (k := 6) (by omega))
      (wellScoped_var (d := 8) (k := 5) (by omega))
      (wellScoped_var (d := 8) (k := 4) (by omega))
  · exact wellScopedChora_mono_cd (Nat.zero_le 1)
      (mkVarBinRhsF_wellScoped isMem (wellScoped_var (d := 8) (k := 1) (by omega))
        (wellScoped_var (d := 8) (by omega))
        (wellScoped_var (d := 8) (k := 5) (by omega))
        (wellScoped_var (d := 8) (k := 4) (by omega)))
theorem mkClauseBinObjRuleF_wellScoped (isMem : Bool) :
    WellScopedChora 0 1 (mkClauseBinObjRuleF isMem) = true := by
  unfold mkClauseBinObjRuleF
  exact wrap2F4_wellScoped (by simpa only [Nat.zero_add] using
    mkClauseBinBodyF_wellScoped isMem)
theorem mkClauseBinGuardF_noTr (isMem : Bool) :
    noTr (mkClauseBinGuardF isMem) = true := by
  cases isMem <;> decide
theorem mkClauseBinBodyF_noTr (isMem : Bool) :
    noTr (mkClauseBinBodyF isMem) = true := by
  unfold mkClauseBinBodyF
  apply impF_noTr
  · exact mkClauseBinGuardF_noTr isMem
  · apply iffF_noTr
    · exact mkFormSatF_noTr _ _ _ _
    · exact mkVarBinRhsF_noTr isMem _ _ _ _
theorem mkClauseBinObjRuleF_noTr (isMem : Bool) :
    noTr (mkClauseBinObjRuleF isMem) = true := by
  unfold mkClauseBinObjRuleF
  exact forallF_noTr (forallF_noTr (forallF_noTr (forallF_noTr
    (forallF_noTr (forallF_noTr (forallF_noTr (forallF_noTr
      (mkClauseBinBodyF_noTr isMem))))))))
theorem mkClauseBinGuardF_len_le (isMem : Bool) :
    (mkClauseBinGuardF isMem).len ≤ 10 ^ 12 := by
  have h7 := stdNatF_len_le (var 7)
  have h5 := baseF_len_le (var 5)
  have h6 := stdNatF_len_le (var 6)
  have h3 := stdNatF_len_le (var 3)
  have h2 := stdNatF_len_le (var 2)
  have h1 := stdNatF_len_le (var 1)
  have h0 := stdNatF_len_le (var 0)
  have hJ := isJointEnvOfDepthF_len_le (var 4) (var 3)
  have hW := wMkFormAtF_len_le true (var 6) (var 3) (var 2)
  have hN1 := natLeF_len_le (var 1) (var 3)
  have hN0 := natLeF_len_le (var 0) (var 3)
  cases isMem with
  | false =>
      have hT := mkAstNatBinF_len_le 0 (var 1) (var 0) (var 6)
      unfold mkClauseBinGuardF
      simp only [Bool.false_eq_true, ite_false, andF_len, var_len] at *
      omega
  | true =>
      have hT := mkAstNatBinF_len_le 1 (var 1) (var 0) (var 6)
      unfold mkClauseBinGuardF
      simp only [ite_true, andF_len, var_len] at *
      omega
theorem mkClauseBinBodyF_len_le (isMem : Bool) :
    (mkClauseBinBodyF isMem).len ≤ 10 ^ 13 := by
  have hG := mkClauseBinGuardF_len_le isMem
  have hSat := mkFormSatF_len_le (var 7) (var 6) (var 5) (var 4)
  have hRhs := mkVarBinRhsF_len_le isMem (var 1) (var 0) (var 5) (var 4)
  simp only [var_len] at hSat hRhs
  unfold mkClauseBinBodyF
  simp only [impF_len, iffF_len]
  omega
theorem mkClauseBinObjRuleF_len_le (isMem : Bool) :
    (mkClauseBinObjRuleF isMem).len ≤ 10 ^ 14 := by
  have hB := mkClauseBinBodyF_len_le isMem
  unfold mkClauseBinObjRuleF wrap2F
  simp only [forallF_len]
  omega
/-- The canonical eight-variable environment used by the binary clauses. -/
noncomputable def mkClauseBinEnv8 (lvl fc : ℕ) (a : ZFSet.{0})
    (E : HigherObj ZFSetModel.Carrier) (ds dc u v : ℕ) :
    Fin 8 → HigherObj ZFSetModel.Carrier :=
  choraPushEnv (baseObj ZFSetModel (ZFSetModel.natEmbed v))
    (choraPushEnv (baseObj ZFSetModel (ZFSetModel.natEmbed u))
      (choraPushEnv (baseObj ZFSetModel (ZFSetModel.natEmbed dc))
        (choraPushEnv (baseObj ZFSetModel (ZFSetModel.natEmbed ds))
          (choraPushEnv E
            (choraPushEnv (baseObj ZFSetModel a)
              (choraPushEnv (baseObj ZFSetModel (ZFSetModel.natEmbed fc))
                (choraPushEnv (baseObj ZFSetModel (ZFSetModel.natEmbed lvl))
                  Fin.elim0)))))))
/-- The eight variables in the canonical binary environment. -/
theorem mkClauseBinEnv8_evalVars (lvl fc : ℕ) (a : ZFSet.{0})
    (E : HigherObj ZFSetModel.Carrier) (ds dc u v : ℕ)
    (x : HigherObj ZFSetModel.Carrier) :
    ChoraEvalTerm ZFSetModel (var 7)
        (wellScoped_var (d := 8) (k := 7) (by omega)) x
        (mkClauseBinEnv8 lvl fc a E ds dc u v) =
      baseObj ZFSetModel (ZFSetModel.natEmbed lvl) ∧
    ChoraEvalTerm ZFSetModel (var 6)
        (wellScoped_var (d := 8) (k := 6) (by omega)) x
        (mkClauseBinEnv8 lvl fc a E ds dc u v) =
      baseObj ZFSetModel (ZFSetModel.natEmbed fc) ∧
    ChoraEvalTerm ZFSetModel (var 5)
        (wellScoped_var (d := 8) (k := 5) (by omega)) x
        (mkClauseBinEnv8 lvl fc a E ds dc u v) =
      baseObj ZFSetModel a ∧
    ChoraEvalTerm ZFSetModel (var 4)
        (wellScoped_var (d := 8) (k := 4) (by omega)) x
        (mkClauseBinEnv8 lvl fc a E ds dc u v) = E ∧
    ChoraEvalTerm ZFSetModel (var 3)
        (wellScoped_var (d := 8) (k := 3) (by omega)) x
        (mkClauseBinEnv8 lvl fc a E ds dc u v) =
      baseObj ZFSetModel (ZFSetModel.natEmbed ds) ∧
    ChoraEvalTerm ZFSetModel (var 2)
        (wellScoped_var (d := 8) (k := 2) (by omega)) x
        (mkClauseBinEnv8 lvl fc a E ds dc u v) =
      baseObj ZFSetModel (ZFSetModel.natEmbed dc) ∧
    ChoraEvalTerm ZFSetModel (var 1)
        (wellScoped_var (d := 8) (k := 1) (by omega)) x
        (mkClauseBinEnv8 lvl fc a E ds dc u v) =
      baseObj ZFSetModel (ZFSetModel.natEmbed u) ∧
    ChoraEvalTerm ZFSetModel (var 0)
        (wellScoped_var (d := 8) (by omega)) x
        (mkClauseBinEnv8 lvl fc a E ds dc u v) =
      baseObj ZFSetModel (ZFSetModel.natEmbed v) := by
  simp [mkClauseBinEnv8, choraEvalTerm_var_zero,
    choraEvalTerm_var_succ_auto]
/-- The binary guard holds in the canonical environment. -/
theorem mkClauseBinGuardF_eval_canon
    (trPred : HigherObj ZFSetModel.Carrier → HigherObj ZFSetModel.Carrier → Prop)
    (isMem : Bool) (lvl fc ds dc u v : ℕ) (a : ZFSet.{0})
    (E : HigherObj ZFSetModel.Carrier)
    (senv : Fin ds → ZFSet.{0})
    (hu : u ≤ ds) (hv : v ≤ ds)
    (hfc : fc = sdMkAstNat (if isMem then
      SDMKFormula.m (sdVarOfNat u) (sdVarOfNat v)
      else SDMKFormula.e (sdVarOfNat u) (sdVarOfNat v)))
    (hE1 : E.1 = 1) (hL : IsLayer12Like ZFSetModel E)
    (hObj : JointObjMatchesExact ZFSetModel E senv)
    (x : HigherObj ZFSetModel.Carrier) (cEnv : Fin 0 → MetaClass ZFSetModel.Carrier)
    (hG : WellScopedChora 8 0 (mkClauseBinGuardF isMem) = true) :
    ChoraEvalWith ZFSetModel trPred (mkClauseBinGuardF isMem)
      hG x (mkClauseBinEnv8 lvl fc a E ds dc u v) cEnv := by
  let env8 := mkClauseBinEnv8 lvl fc a E ds dc u v
  have hv7 : ChoraEvalTerm ZFSetModel (var 7)
      (wellScoped_var (d := 8) (k := 7) (by omega)) x env8 =
        baseObj ZFSetModel (ZFSetModel.natEmbed lvl) := by
    simp only [env8, mkClauseBinEnv8, choraEvalTerm_var_zero,
      choraEvalTerm_var_succ_auto]
  have hv6 : ChoraEvalTerm ZFSetModel (var 6)
      (wellScoped_var (d := 8) (k := 6) (by omega)) x env8 =
        baseObj ZFSetModel (ZFSetModel.natEmbed fc) := by
    simp only [env8, mkClauseBinEnv8, choraEvalTerm_var_zero,
      choraEvalTerm_var_succ_auto]
  have hv5 : ChoraEvalTerm ZFSetModel (var 5)
      (wellScoped_var (d := 8) (k := 5) (by omega)) x env8 =
        baseObj ZFSetModel a := by
    simp only [env8, mkClauseBinEnv8, choraEvalTerm_var_zero,
      choraEvalTerm_var_succ_auto]
  have hv3 : ChoraEvalTerm ZFSetModel (var 3)
      (wellScoped_var (d := 8) (k := 3) (by omega)) x env8 =
        baseObj ZFSetModel (ZFSetModel.natEmbed ds) := by
    simp only [env8, mkClauseBinEnv8, choraEvalTerm_var_zero,
      choraEvalTerm_var_succ_auto]
  have hv2 : ChoraEvalTerm ZFSetModel (var 2)
      (wellScoped_var (d := 8) (k := 2) (by omega)) x env8 =
        baseObj ZFSetModel (ZFSetModel.natEmbed dc) := by
    simp only [env8, mkClauseBinEnv8, choraEvalTerm_var_zero,
      choraEvalTerm_var_succ_auto]
  have hv1 : ChoraEvalTerm ZFSetModel (var 1)
      (wellScoped_var (d := 8) (k := 1) (by omega)) x env8 =
        baseObj ZFSetModel (ZFSetModel.natEmbed u) := by
    simp only [env8, mkClauseBinEnv8, choraEvalTerm_var_zero,
      choraEvalTerm_var_succ_auto]
  have hv0 : ChoraEvalTerm ZFSetModel (var 0)
      (wellScoped_var (d := 8) (by omega)) x env8 =
        baseObj ZFSetModel (ZFSetModel.natEmbed v) := by
    simp only [env8, mkClauseBinEnv8, choraEvalTerm_var_zero,
      choraEvalTerm_var_succ_auto]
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
    (wellScoped_var (d := 8) (k := 1) (by omega)) x env8 cEnv).2 ⟨u, hv1⟩
  have h0 := (stdNatF_eval ZFSetModel trPred (var 0)
    (stdNatF_wellScoped (wellScoped_var (d := 8) (by omega)))
    (wellScoped_var (d := 8) (by omega)) x env8 cEnv).2 ⟨v, hv0⟩
  have hv4 : ChoraEvalTerm ZFSetModel (var 4)
      (wellScoped_var (d := 8) (k := 4) (by omega)) x env8 = E := by
    simp only [env8, mkClauseBinEnv8, choraEvalTerm_var_zero,
      choraEvalTerm_var_succ_auto]
  have hEnvSem : IsJointEnvOfDepthSem ZFSetModel E ds :=
    (isJointEnvOfDepthSem_iff ZFSetModel E ds).2 ⟨hE1, hL, senv, hObj⟩
  have hJ := (isJointEnvOfDepthF_eval ZFSetModel trPred (var 4) (var 3)
    (wellScoped_var (d := 8) (k := 4) (by omega))
    (wellScoped_var (d := 8) (k := 3) (by omega))
    (isJointEnvOfDepthF_wellScoped
      (wellScoped_var (d := 8) (k := 4) (by omega))
      (wellScoped_var (d := 8) (k := 3) (by omega)))
    x env8 cEnv).2 ⟨ds, hv3, by simpa only [hv4] using hEnvSem⟩
  let Φ : SDMKFormula := if isMem then
    SDMKFormula.m (sdVarOfNat u) (sdVarOfNat v)
    else SDMKFormula.e (sdVarOfNat u) (sdVarOfNat v)
  have hwsu := sdVarOfNat_wellScoped hu
  have hwsv := sdVarOfNat_wellScoped hv
  have hws : SDMKFormula.WellScoped ds dc Φ = true := by
    dsimp only [Φ]
    cases isMem <;>
      simpa [SDMKFormula.WellScoped] using And.intro hwsu hwsv
  have hW := (wMkFormAtF_eval_nat ZFSetModel trPred true
    (var 6) (var 3) (var 2)
    (wellScoped_var (d := 8) (k := 6) (by omega))
    (wellScoped_var (d := 8) (k := 3) (by omega))
    (wellScoped_var (d := 8) (k := 2) (by omega))
    (wMkFormAtF_wellScoped true
      (wellScoped_var (d := 8) (k := 6) (by omega))
      (wellScoped_var (d := 8) (k := 3) (by omega))
      (wellScoped_var (d := 8) (k := 2) (by omega)))
    x env8 cEnv fc ds dc hv6 hv3 hv2).2 ⟨Φ, hws, Or.inl rfl, hfc⟩
  have hNU := (natLeF_eval_nat ZFSetModel trPred (var 1) (var 3)
    (natLeF_wellScoped (wellScoped_var (d := 8) (k := 1) (by omega))
      (wellScoped_var (d := 8) (k := 3) (by omega)))
    (wellScoped_var (d := 8) (k := 1) (by omega))
    (wellScoped_var (d := 8) (k := 3) (by omega))
    x env8 cEnv u ds hv1 hv3).2 hu
  have hNV := (natLeF_eval_nat ZFSetModel trPred (var 0) (var 3)
    (natLeF_wellScoped (wellScoped_var (d := 8) (by omega))
      (wellScoped_var (d := 8) (k := 3) (by omega)))
    (wellScoped_var (d := 8) (by omega))
    (wellScoped_var (d := 8) (k := 3) (by omega))
    x env8 cEnv v ds hv0 hv3).2 hv
  have hCodeW : WellScopedChora 8 0
      (mkAstNatBinF (if isMem then 1 else 0)
        (var 1) (var 0) (var 6)) = true := by
    cases isMem <;> decide
  have hCodeArith : fc = 1 + Nat.pair (if isMem then 1 else 0)
      (Nat.pair u v) := by
    rw [hfc]
    cases isMem <;>
      simp [sdMkAstNat_m, sdMkAstNat_e, sdVarNat_sdVarOfNat]
  have hCode := (mkAstNatBinF_eval trPred (if isMem then 1 else 0)
    (var 1) (var 0) (var 6)
    (wellScoped_var (d := 8) (k := 1) (by omega))
    (wellScoped_var (d := 8) (by omega))
    (wellScoped_var (d := 8) (k := 6) (by omega))
    hCodeW x env8 cEnv u v fc hv1 hv0 hv6).2 hCodeArith
  unfold mkClauseBinGuardF at hG ⊢
  simp only [andF_eval ZFSetModel trPred]
  exact ⟨h7, h5, h6, h3, h2, h1, h0, hJ, hW, hNU, hNV, hCode⟩
