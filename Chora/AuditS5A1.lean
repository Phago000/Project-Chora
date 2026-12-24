/-
Copyright (c) 2026 Project Chora. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Project Chora
-/
module

public import Chora.ZFSetModel
public import Chora.SeventhDayTarget
public import Chora.MKJointEnv
public import Chora.MKWellFormDef
public import Chora.MKAstZFDef

/-!
# Axiom audit for Stage 5A-1

This file prints the axiom footprint of every public declaration of the
five completed Stage 5A-1 modules and runs concrete regression probes.
-/

set_option linter.privateModule false
set_option linter.style.longLine false

#print axioms vnNat
#print axioms vnNat_zero
#print axioms vnNat_succ
#print axioms vnNat_zero_empty
#print axioms vnNat_zero_uniq
#print axioms vnNat_succ_iff
#print axioms vnNat_succ_uniq
#print axioms vnNat_mem_of_lt
#print axioms vnNat_injective
#print axioms vnNat_mem_irrefl
#print axioms ZFSetModel
#print axioms SDIdx
#print axioms SDIdx.toNat
#print axioms SDIdx.ofNat
#print axioms SDIdx.toNat_ofNat
#print axioms SDIdx.ofNat_toNat
#print axioms SDIdx.toNat_injective
#print axioms SDVar
#print axioms sdEncodeIdx
#print axioms sdEncodeVar
#print axioms sdWellScopedVar
#print axioms sdEncodeIdx_length
#print axioms sdEncodeIdx_length_pos
#print axioms sdEncodeVar_length_pos
#print axioms SDMKFormula
#print axioms SDMKFormula.encode
#print axioms SDMKFormula.len
#print axioms SDMKFormula.WellScoped
#print axioms SDMKFormula.noTr
#print axioms sdMkLenTree
#print axioms sdMkLenTree_eq_len
#print axioms sdEncodeIdx_append_injective
#print axioms sdEncodeVar_append_injective
#print axioms sdMkEncode_injective
#print axioms sdMkEncode_prefix_injective
#print axioms SDMKFormula.three_le_len
#print axioms sdMkAlphabetSet
#print axioms sdMkAlphabetSet_card
#print axioms sdMkFormulasLe
#print axioms finite_sdMkFormulasLe
#print axioms sdVarZF
#print axioms sdVarZF_injective
#print axioms sdMkAstZF
#print axioms sdMkAstZF_injective
#print axioms sdMkValidAtLevel
#print axioms sdMkValidAtLevel_wellScoped
#print axioms sdMkValidAtLevel_zero_iff
#print axioms sdMkValidAtLevel_succ_iff
#print axioms sdPushEnv
#print axioms sdPushClassEnv
#print axioms sdEvalVar
#print axioms SDMKEvalWith
#print axioms sdMkEvalWith_proof_irrel
#print axioms SDMKEval
#print axioms sdMkEval_proof_irrel
#print axioms sdMkEval_zero_iff
#print axioms sdMkEval_succ_iff
#print axioms SDMKName
#print axioms sdMkName_unique
#print axioms SDMKCandidates
#print axioms finite_sdMkCandidates
#print axioms SDMKHier
#print axioms sdMkHierSet_nonempty
#print axioms sdMkHierSet_bddAbove
#print axioms lt_sdMkHier_of_name
#print axioms sdMkHier_le_iff
#print axioms pred_sdMkHier_eq_zero_or_mem
#print axioms sdMkHier_mono_budget
#print axioms SDSeventhDayFn
#print axioms sdSeventhDayNumber
#print axioms jointEnvPred
#print axioms jointEnvObj
#print axioms ObjLookupSem
#print axioms ClsLookupSem
#print axioms clsEnvOf
#print axioms JointObjMatchesExact
#print axioms JointClsMatchesExact
#print axioms jointEnvObj_block1
#print axioms jointClsMatchesExact_clsEnvOf
#print axioms exists_baseObj_eq_of_block0
#print axioms jointObjMatchesExact_jointEnvObj
#print axioms jointClsMatchesExact_jointEnvObj
#print axioms isLayer12Like_jointEnvObj
#print axioms objLookupF
#print axioms clsLookupF
#print axioms objLookupF_wellScoped
#print axioms objLookupF_noTr
#print axioms objLookupF_len_le
#print axioms clsLookupF_wellScoped
#print axioms clsLookupF_noTr
#print axioms clsLookupF_len_le
#print axioms objLookupF_eval
#print axioms clsLookupF_eval
#print axioms jointDepthTotalF
#print axioms jointDepthBoundF
#print axioms jointDepthUniqueF
#print axioms isJointEnvOfDepthF
#print axioms IsJointEnvOfDepthSem
#print axioms jointDepthTotalF_wellScoped
#print axioms jointDepthBoundF_wellScoped
#print axioms jointDepthUniqueF_wellScoped
#print axioms isJointEnvOfDepthF_wellScoped
#print axioms jointDepthTotalF_noTr
#print axioms jointDepthBoundF_noTr
#print axioms jointDepthUniqueF_noTr
#print axioms isJointEnvOfDepthF_noTr
#print axioms jointDepthTotalF_len_le
#print axioms jointDepthBoundF_len_le
#print axioms jointDepthUniqueF_len_le
#print axioms isJointEnvOfDepthF_len_le
#print axioms jointDepthTotalF_eval
#print axioms jointDepthBoundF_eval
#print axioms jointDepthUniqueF_eval
#print axioms isJointEnvOfDepthF_eval
#print axioms isJointEnvOfDepthSem_iff
#print axioms jointObjMatchesExact_unique_depth
#print axioms jointObjMatchesExact_unique_val
#print axioms jointObjMatchesExact_unique_env
#print axioms jointEnvEmptyF
#print axioms JointEnvEmptySem
#print axioms jointEnvEmptyF_wellScoped
#print axioms jointEnvEmptyF_noTr
#print axioms jointEnvEmptyF_len_le
#print axioms jointEnvEmptyF_eval
#print axioms jointEnvEmptySem_iff_matches
#print axioms jointPushObjAtZeroF
#print axioms jointPushObjShiftF
#print axioms jointPushObjClsInvF
#print axioms jointPushObjF
#print axioms JointPushObjSem
#print axioms jointPushObjF_eval
#print axioms jointPushObjSem_matches
#print axioms clsLookupSem_jointEnvObj_iff
#print axioms jointPushObjSem_jointEnvObj
#print axioms jointPushClsObjInvF
#print axioms jointPushClsAtZeroF
#print axioms jointPushClsShiftF
#print axioms jointPushClsF
#print axioms JointPushClsSem
#print axioms jointPushClsF_eval
#print axioms jointPushClsSem_matches
#print axioms jointPushClsSem_jointEnvObj
#print axioms mkClassObj
#print axioms mem_baseObj_mkClassObj
#print axioms jointPushClsSem_jointEnvObj_class
#print axioms mkFormSatF
#print axioms MKFormSatSem
#print axioms mkFormSatF_wellScoped
#print axioms mkFormSatF_noTr
#print axioms mkFormSatF_len_le
#print axioms mkFormSatF_eval

/-! ## Module 4 and Module 5 axioms -/

/- MKAstZFBase.lean -/
#print axioms mkAstVarF
#print axioms mkAstNatBinF
#print axioms mkAstNatUnaryF
#print axioms mkAstZFConstPair2F
#print axioms mkAstZFConstUnaryF

/- MKAstZFHelpers.lean -/
#print axioms mkAstVarF_eval

/- MKAstZFHelpers2.lean -/
#print axioms mkAstNatBinF_eval

/- MKAstZFHelpers3.lean -/
#print axioms mkAstNatUnaryF_eval

/- MKAstZFHelpers4.lean -/
#print axioms mkAstZFConstPair2F_eval
#print axioms mkAstZFConstUnaryF_eval

/- MKAstZFMinAux.lean -/
#print axioms MkLookupSem
#print axioms MkAstMinBinVar
#print axioms MkAstMinMC
#print axioms MkAstMinUnary
#print axioms MkAstMinC
#print axioms eval_liftTerm_one
#print axioms eval_liftTerm_two

/- MKAstZFMinDefs.lean -/
#print axioms sdVarOfNat
#print axioms sdVarNat_sdVarOfNat
#print axioms mkAstBinConseqF
#print axioms mkAstBinVarConseqF
#print axioms mkAstBinVarBodyF
#print axioms mkAstBinVarRuleF
#print axioms mkAstMCConseqF
#print axioms mkAstMCBodyF
#print axioms mkAstMCRuleF
#print axioms mkAstUnaryConseqF
#print axioms mkAstUnaryBodyF
#print axioms mkAstUnaryRuleF
#print axioms mkAstCBodyF
#print axioms mkAstCInnerF
#print axioms mkAstCRuleF
#print axioms mkAstMinClosedF
#print axioms mkAstCanonG
#print axioms mkAstZFF

/- MKAstZFMinEvalBin.lean -/
#print axioms mkAstBinVarConseqF_eval
#print axioms mkAstBinVarBodyF_eval
#print axioms mkAstBinVarRuleF_eval

/- MKAstZFMinEvalC.lean -/
#print axioms mkAstCBodyF_eval
#print axioms mkAstCInnerF_eval
#print axioms mkAstCRuleF_eval

/- MKAstZFMinEvalComp.lean -/
#print axioms MkAstMinClosed
#print axioms mkAstMinClosedF_eval

/- MKAstZFMinEvalCore.lean -/
#print axioms sdVarNat_injective
#print axioms mkVarSem_nat_iff
#print axioms mkAstBinConseqF_eval

/- MKAstZFMinEvalMC.lean -/
#print axioms mkAstMCConseqF_eval
#print axioms mkAstMCBodyF_eval
#print axioms mkAstMCRuleF_eval

/- MKAstZFMinEvalUnary.lean -/
#print axioms mkAstUnaryConseqF_eval
#print axioms mkAstUnaryBodyF_eval
#print axioms mkAstUnaryRuleF_eval

/- MKAstZFMinLen.lean -/
#print axioms mkAstVarF_len_le
#print axioms mkAstNatBinF_len_le
#print axioms mkAstNatUnaryF_len_le
#print axioms mkAstZFConstPair2F_len_le
#print axioms mkAstZFConstUnaryF_len_le
#print axioms mkAstBinConseqF_len_le
#print axioms mkAstBinVarConseqF_len_le
#print axioms mkAstBinVarBodyF_len_le
#print axioms mkAstBinVarRuleF_len_le
#print axioms mkAstMCConseqF_len_le
#print axioms mkAstMCBodyF_len_le
#print axioms mkAstMCRuleF_len_le
#print axioms mkAstUnaryConseqF_len_le
#print axioms mkAstUnaryBodyF_len_le
#print axioms mkAstUnaryRuleF_len_le
#print axioms mkAstCBodyF_len_le
#print axioms mkAstCInnerF_len_le
#print axioms mkAstCRuleF_len_le
#print axioms mkAstMinClosedF_len_le
#print axioms mkAstZFF_len_le
#print axioms mkAstZFF_len_le_budget

/- MKAstZFMinMain.lean -/
#print axioms mkAstCanonG_mem_iff
#print axioms envLookupSem_mkAstCanonG_iff
#print axioms mkAstMinClosed_canonG
#print axioms mkAstMinClosed_mem_of_formula
#print axioms mkAstZFF_eval
#print axioms mkAstZFF_eval_of_formula

/- MKAstZFPair.lean -/
#print axioms zfModel
#print axioms sdPair
#print axioms higherMem_baseObj_iff
#print axioms zfSingletonMemF
#print axioms zfDoubletonMemF
#print axioms zfPairF
#print axioms zfPairF_wellScoped
#print axioms zfPairF_noTr
#print axioms zfPairF_len_le
#print axioms zfPairF_eval_zf

/- MKAstZFWrappers.lean -/
#print axioms MkVarSem
#print axioms MkNatBinSem
#print axioms MkNatUnarySem
#print axioms MkZFPair2Sem
#print axioms MkZFUnarySem
#print axioms mkAstVarF_sem
#print axioms mkAstNatBinF_sem
#print axioms mkAstNatUnaryF_sem
#print axioms zfPairF_sem
#print axioms mkAstZFConstPair2F_sem
#print axioms mkAstZFConstUnaryF_sem

/- MKWellFormClosedEval.lean -/
#print axioms mkValidClosedF_eval_nat

/- MKWellFormCode.lean -/
#print axioms sdVarNat
#print axioms sdVarNat_le_iff
#print axioms choraTermLen_sdVarNat
#print axioms sdChoraIdx
#print axioms sdChoraIdx_toNat
#print axioms sdChoraIdx_injective
#print axioms sdChoraVar
#print axioms sdChoraVar_injective
#print axioms sdChoraVar_astNat
#print axioms sdChoraVar_encode_len
#print axioms sdChoraVar_wellScoped_iff
#print axioms sdMkToChora
#print axioms sdMkToChora_injective
#print axioms sdMkToChora_len
#print axioms sdMkToChora_wellScoped_iff
#print axioms sdMkToChora_noTr
#print axioms sdMkAstNat
#print axioms sdMkAstNat_e
#print axioms sdMkAstNat_m
#print axioms sdMkAstNat_mc
#print axioms sdMkAstNat_n
#print axioms sdMkAstNat_c
#print axioms sdMkAstNat_q
#print axioms sdMkAstNat_qc
#print axioms sdMkAstNat_tr
#print axioms sdMkAstNat_injective
#print axioms one_le_sdMkAstNat
#print axioms sdMkLen_e
#print axioms sdMkLen_m
#print axioms sdMkLen_mc
#print axioms sdMkLen_n
#print axioms sdMkLen_c
#print axioms sdMkLen_q
#print axioms sdMkLen_qc
#print axioms sdMkLen_tr
#print axioms sdMkAstNat_lt_n
#print axioms sdMkAstNat_lt_c_left
#print axioms sdMkAstNat_lt_c_right
#print axioms sdMkAstNat_lt_q
#print axioms sdMkAstNat_lt_qc

/- MKWellFormDefs.lean -/
#print axioms mkFormTagAllowedF
#print axioms mkFormBinAnteF
#print axioms mkFormRuleBinTermF
#print axioms mkFormRuleConjF
#print axioms wMkFormF
#print axioms mkFormRuleBinTermF_wellScoped
#print axioms mkFormRuleConjF_wellScoped
#print axioms mkFormRuleBinTermF_noTr
#print axioms mkFormRuleConjF_noTr
#print axioms wMkFormF_wellScoped
#print axioms wMkFormF_noTr
#print axioms mkFormRuleBinTermF_len_le
#print axioms mkFormRuleConjF_len_le
#print axioms wMkFormF_len_le
#print axioms mkValidFalseBranchF
#print axioms mkValidTrueBranchF
#print axioms mkValidAtLevelOrF
#print axioms mkValidAtLevelBodyF
#print axioms mkValidClosedF
#print axioms mkValidBoundBodyF
#print axioms mkValidClosedLenLeF
#print axioms mkValidClosedF_wellScoped
#print axioms mkValidClosedLenLeF_wellScoped
#print axioms mkValidClosedF_noTr
#print axioms mkValidClosedLenLeF_noTr
#print axioms mkValidClosedF_len_le
#print axioms mkValidClosedLenLeF_len_le

/- MKWellFormEval.lean -/
#print axioms wMkFormF_eval
#print axioms wMkFormF_eval_nat

/- MKWellFormLenLeEval.lean -/
#print axioms mkValidClosedLenLeF_eval_nat

/- MKWellFormRuleEval.lean -/
#print axioms mkFormRuleConjF_eval

/- MKWellFormSem.lean -/
#print axioms MkFormClosedBinTerm
#print axioms MkFormClosed
#print axioms goodMkFormS
#print axioms goodMkFormS_mem_iff
#print axioms mkForm_closed_good
#print axioms mkForm_closed_mem

/-! ## Regression probes -/

example : ZFSetModel.natEmbed 0 = (∅ : ZFSet.{0}) ∧
    ZFSetModel.natEmbed 1 ≠ ZFSetModel.natEmbed 0 := by
  constructor
  · exact vnNat_zero.{0}
  · intro h
    have h1 := vnNat_injective.{0} h
    omega

example : sdMkAlphabetSet.card = 12 := sdMkAlphabetSet_card

/-- The parity-keyed environment probe on `ZFSetModel`. -/
example :
    let env : Fin 1 → ZFSetModel.Carrier := fun _ => vnNat.{0} 3
    let cEnv : Fin 1 → (ZFSetModel.Carrier → Prop) := fun _ z => z = vnNat.{0} 5
    let EC : HigherObj ZFSetModel.Carrier := jointEnvObj ZFSetModel env cEnv
    ObjLookupSem ZFSetModel EC 0 (vnNat.{0} 3) ∧
      ClsLookupSem ZFSetModel EC 0 (vnNat.{0} 5) ∧
      ¬ ClsLookupSem ZFSetModel EC 0 (vnNat.{0} 4) := by
  intro env cEnv EC
  constructor
  · exact (jointObjMatchesExact_jointEnvObj ZFSetModel env cEnv 0 (vnNat.{0} 3)).2
      ⟨by omega, rfl⟩
  constructor
  · exact (jointClsMatchesExact_jointEnvObj ZFSetModel env cEnv
      ⟨0, by omega⟩ (vnNat.{0} 5)).2 rfl
  · intro h
    have hh := (jointClsMatchesExact_jointEnvObj ZFSetModel env cEnv
      ⟨0, by omega⟩ (vnNat.{0} 4)).1 h
    have h45 : vnNat.{0} 4 = vnNat.{0} 5 := hh
    have := vnNat_injective.{0} h45
    omega

/-- Pushing an object on `ZFSetModel` keeps the class slot unchanged. -/
example :
    let env : Fin 1 → ZFSetModel.Carrier := fun _ => vnNat.{0} 3
    let cEnv : Fin 1 → (ZFSetModel.Carrier → Prop) := fun _ z => z = vnNat.{0} 5
    ∀ z, ClsLookupSem ZFSetModel
      (jointEnvObj ZFSetModel (Fin.cases (vnNat.{0} 7) env) cEnv) 0 z ↔
        z = vnNat.{0} 5 := by
  intro env cEnv z
  have H := jointPushObjSem_jointEnvObj ZFSetModel env cEnv (vnNat.{0} 7)
  rw [H.2.2 0 z]
  exact (jointClsMatchesExact_jointEnvObj ZFSetModel env cEnv
    ⟨0, by omega⟩ z)

/-- Probe 4: the length-bounded closed-code predicate rejects `.tr` at level 0. -/
example : ¬ ChoraEvalWith zfModel (fun _ _ => False)
    (mkValidClosedLenLeF .x (.b .z) (.b (.s .z)))
    (mkValidClosedLenLeF_wellScoped (dep := 2) (by decide) (by decide) (by decide))
    (baseObj zfModel (zfModel.natEmbed 0))
    (Fin.cases (baseObj zfModel (zfModel.natEmbed (sdMkAstNat (.tr .x .x))))
      (Fin.cases (baseObj zfModel (zfModel.natEmbed 0)) Fin.elim0)) Fin.elim0 := by
  intro hEval
  let h : WellScopedChora 2 0 (mkValidClosedLenLeF .x (.b .z) (.b (.s .z))) = true :=
    mkValidClosedLenLeF_wellScoped (dep := 2) (by decide) (by decide) (by decide)
  change ChoraEvalWith zfModel (fun _ _ => False)
    (mkValidClosedLenLeF .x (.b .z) (.b (.s .z))) h _ _ Fin.elim0 at hEval
  rw [mkValidClosedLenLeF_eval_nat zfModel (fun _ _ => False)
    (lvl := .x) (c := .b .z) (n := .b (.s .z))
    (hlvl := by decide) (hc := by decide) (hn := by decide) (h := h)
    (x := baseObj zfModel (zfModel.natEmbed 0))
    (env := Fin.cases (baseObj zfModel (zfModel.natEmbed (sdMkAstNat (.tr .x .x))))
      (Fin.cases (baseObj zfModel (zfModel.natEmbed 0)) Fin.elim0))
    (cEnv := Fin.elim0) (lvlv := 0) (cv := sdMkAstNat (.tr .x .x)) (nv := 0)
    (hlvlv := rfl) (hcv := rfl) (hnv := rfl)] at hEval
  rcases hEval with ⟨φ, hvalid, hws, hcast, hlen⟩
  have hφ := sdMkAstNat_injective hcast
  have hfalse : sdMkValidAtLevel 0 (.tr .x .x) = false := by decide
  rw [← hφ, hfalse] at hvalid
  simp at hvalid

/-- Probe 4: the length-bounded closed-code predicate accepts `.tr` at level 1. -/
example : ChoraEvalWith zfModel (fun _ _ => False)
    (mkValidClosedLenLeF .x (.b .z) (.b (.s .z)))
    (mkValidClosedLenLeF_wellScoped (dep := 2) (by decide) (by decide) (by decide))
    (baseObj zfModel (zfModel.natEmbed 1))
    (Fin.cases (baseObj zfModel (zfModel.natEmbed (sdMkAstNat (.tr .x .x))))
      (Fin.cases (baseObj zfModel (zfModel.natEmbed ((.tr .x .x : SDMKFormula).len)))
        Fin.elim0)) Fin.elim0 := by
  let h : WellScopedChora 2 0 (mkValidClosedLenLeF .x (.b .z) (.b (.s .z))) = true :=
    mkValidClosedLenLeF_wellScoped (dep := 2) (by decide) (by decide) (by decide)
  change ChoraEvalWith zfModel (fun _ _ => False)
    (mkValidClosedLenLeF .x (.b .z) (.b (.s .z))) h _ _ Fin.elim0
  rw [mkValidClosedLenLeF_eval_nat zfModel (fun _ _ => False)
    (lvl := .x) (c := .b .z) (n := .b (.s .z))
    (hlvl := by decide) (hc := by decide) (hn := by decide) (h := h)
    (x := baseObj zfModel (zfModel.natEmbed 1))
    (env := Fin.cases (baseObj zfModel (zfModel.natEmbed (sdMkAstNat (.tr .x .x))))
      (Fin.cases
        (baseObj zfModel (zfModel.natEmbed ((.tr .x .x : SDMKFormula).len)))
        Fin.elim0))
    (cEnv := Fin.elim0) (lvlv := 1) (cv := sdMkAstNat (.tr .x .x))
    (nv := ((.tr .x .x : SDMKFormula).len))
    (hlvlv := rfl) (hcv := rfl) (hnv := rfl)]
  exact ⟨.tr .x .x, by decide, by decide, rfl, le_rfl⟩

/-- Probe 5: `mkAstZFF` hits the tree of `.e .x .x` and satisfies its length budget. -/
example :
    EnvLookupSem zfModel mkAstCanonG (sdMkAstNat (.e .x .x)) (sdMkAstZF (.e .x .x)) ∧
    ChoraEvalWith zfModel (fun _ _ => False) (mkAstZFF .x (.b .z))
      (by decide : WellScopedChora 2 0 (mkAstZFF .x (.b .z)) = true)
      (baseObj zfModel (zfModel.natEmbed (sdMkAstNat (.e .x .x))))
      (fun _ => baseObj zfModel (sdMkAstZF (.e .x .x))) Fin.elim0 ∧
    (mkAstZFF .x .x).len ≤ 10 ^ 20 := by
  refine ⟨?_, ?_, mkAstZFF_len_le_budget⟩
  · exact mkAstMinClosed_mem_of_formula mkAstCanonG mkAstMinClosed_canonG (.e .x .x)
  · let h : WellScopedChora 2 0 (mkAstZFF .x (.b .z)) = true := by decide
    change ChoraEvalWith zfModel (fun _ _ => False) (mkAstZFF .x (.b .z)) h _ _ Fin.elim0
    rw [mkAstZFF_eval_of_formula (fun _ _ => False)
      (c := .x) (z := .b .z) (hc := by decide) (hz := by decide) (h := h)
      (x := baseObj zfModel (zfModel.natEmbed (sdMkAstNat (.e .x .x))))
      (env := fun _ => baseObj zfModel (sdMkAstZF (.e .x .x)))
      (cEnv := Fin.elim0) (φ := .e .x .x) (hφ := rfl)]
    rfl
