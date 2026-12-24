/-
Copyright (c) 2026 Project Chora. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Project Chora
-/
import Chora
/-! Stage 5C-1 axiom audit: every author-public declaration of the eight core modules. -/
set_option linter.privateModule false
set_option linter.style.longLine false
set_option linter.unusedSimpArgs false
#print axioms omegaPowAdd
#print axioms omegaPowAdd_toOrdinal
#print axioms omegaPowAdd_toOrdinal_pos
#print axioms minFacSplitAux
#print axioms minFacSplit
#print axioms minFacSplit_spec
#print axioms origCnfAux
#print axioms origCnf
#print axioms origCnf_zero
#print axioms origCnf_pos
#print axioms origCnf_toOrdinal_pos
#print axioms origCnf_toOrdinal_pos_succ
#print axioms origCnf_0
#print axioms origCnf_1
#print axioms origCnf_2
#print axioms origCnf_3
#print axioms origCnf_5
#print axioms origCnf_11
#print axioms origCnf_15
#print axioms origCnf_17
#print axioms origCnf_surjective
#print axioms nthPrime
#print axioms nthPrime_zero
#print axioms nthPrime_one
#print axioms nthPrime_prime
#print axioms nthPrime_strictMono
#print axioms nthPrime_injective
#print axioms origEncodeProd
#print axioms origEncode
#print axioms origEncode_succ
#print axioms origEncode_injective
#print axioms OrigSymbol
#print axioms symTuple
#print axioms symTuple_injective
#print axioms symCode
#print axioms symCode_injective
#print axioms OrigTerm
#print axioms OrigTermList
#print axioms OrigFormula
#print axioms OrigTermList.len
#print axioms toTokensTerm
#print axioms toTokensTermList
#print axioms toTokens
#print axioms isTermHead
#print axioms isFormulaHead
#print axioms toTokensTerm_head_mem
#print axioms toTokens_head_mem
#print axioms toTokensTerm_append_inj
#print axioms toTokensTermList_append_inj
#print axioms toTokens_append_inj
#print axioms toTokens_injective
#print axioms origMetaCode
#print axioms origMetaCode_injective
#print axioms finite_origFormulas_metaCode_lt
#print axioms hasThetaTerm
#print axioms hasThetaTermList
#print axioms hasTheta
#print axioms freeVarsTerm
#print axioms freeVarsTermList
#print axioms freeVars
#print axioms leastTI_pos
#print axioms card_lt_leastTI_of_lt_leastTI
#print axioms inaccOrd_lt_leastTI_all
#print axioms inaccOrd_pos_and_strictMono_all
#print axioms inaccOrd_strictMono_all
#print axioms inaccOrd_card_isInaccessible_all
#print axioms inaccOrd_card_ord_eq_all
#print axioms univFnFull
#print axioms univFnFull_toZFSet_ord
#print axioms univFnFull_toZFSet
#print axioms univFnFull_mem_vonNeumann
#print axioms univFnFull_eq_univFnRaw_of_lt_eps0
#print axioms univFnFull_eq_univFnRaw_toZFSet
#print axioms V_leastTI_FullModel
#print axioms uFnAt
#print axioms uFnAt_eq_univFnFull
#print axioms univFnFull_mem_of_lt
#print axioms univFnFull_U₂
#print axioms univFnFull_replacement_params
#print axioms univFnFull_U₃
#print axioms OrigEvalTerm
#print axioms OrigEvalWith
#print axioms origEvalTerm_agree_on_freeVars
#print axioms origEvalTerm_agree_on_freeVars_list_dummy
#print axioms origEvalTerm_noTheta_irrel
#print axioms origEvalTerm_noTheta_irrel_list_dummy
#print axioms origEvalTerm_mem_of_closed
#print axioms origEvalTerm_mem_of_closed_list_dummy
#print axioms origEvalWith_agree_on_freeVars
#print axioms origEvalWith_noTheta_irrel
#print axioms origAnd
#print axioms origOr
#print axioms origIff
#print axioms origForall
#print axioms origEqVar
#print axioms origSubVar
#print axioms origEmptyVar
#print axioms origEvalWith_origAnd
#print axioms origEvalWith_origOr
#print axioms origEvalWith_origIff
#print axioms origEvalWith_origForall
#print axioms origEvalWith_origEqVar
#print axioms origEvalWith_origSubVar
#print axioms origEvalWith_origEmptyVar
#print axioms origEvalWith_origEqVar_eq
#print axioms origEvalWith_origSubVar_subset
#print axioms origEvalWith_origEmptyVar_eq
#print axioms hasTheta_origAnd
#print axioms hasTheta_origOr
#print axioms hasTheta_origIff
#print axioms hasTheta_origForall
#print axioms hasTheta_origEqVar
#print axioms hasTheta_origSubVar
#print axioms hasTheta_origEmptyVar
#print axioms freeVars_origAnd
#print axioms freeVars_origOr
#print axioms freeVars_origIff
#print axioms freeVars_origForall
#print axioms freeVars_origEqVar
#print axioms freeVars_origSubVar
#print axioms freeVars_origEmptyVar
#print axioms origEq01
#print axioms origEq01_hasTheta
#print axioms origEq01_freeVars
#print axioms origEvalWith_origEq01
#print axioms literal_multivar_henkin_inconsistent
#print axioms origU
#print axioms origUFnAt
#print axioms witnessSet
#print axioms witnessSet_subset_origU
#print axioms witnessSet_mem_vonNeumann_leastTI
#print axioms witnessSet_mem_vonNeumann_kappaEps0
#print axioms origHenkinWitnessVals
#print axioms origHenkinAt
#print axioms origHenkinWitnessVals_subsingleton
#print axioms origHenkinAt_spec
#print axioms origHenkinAt_default
#print axioms origHenkinAt_closed_default
#print axioms origHenkinAt_mem_univ
#print axioms OrigEvalFull
#print axioms evalFull_iff_witness
#print axioms origHenkinAt_satisfies_henkin1
#print axioms origSuccAt
#print axioms origSuccVar
#print axioms origInductiveAt
#print axioms origInductiveVar
#print axioms origOmegaFormula
#print axioms origU_insert_mem
#print axioms omegaSet_inductive
#print axioms omegaSet_subset_of_inductive
#print axioms omegaSet_mem_origU
#print axioms origOmegaFormula_hasTheta
#print axioms origOmegaFormula_freeVars
#print axioms origOmegaFormula_eval_iff
#print axioms origHenkinAt_omega_example
#print axioms origNat1Var
#print axioms origNat2Var
#print axioms origHasU0
#print axioms origLevelSepFormula
#print axioms origLevelSepFormula_hasTheta
#print axioms origLevelSepFormula_freeVars
#print axioms origHenkinAt_level_dependent_example
#print axioms origSingletonAt
#print axioms origDoubletonAt
#print axioms origPairAt
#print axioms origRelMemb
#print axioms origWOUPairF
#print axioms origWOUIrreflF
#print axioms origWOUTransF
#print axioms origWOULinearF
#print axioms origWOUWellF
#print axioms origWOU0Formula
#print axioms IsStrictWellOrderOn
#print axioms origWOU0Formula_eval_iff
#print axioms origWOU0Formula_hasTheta
#print axioms origWOU0Formula_freeVars
#print axioms origWOSet
#print axioms origHenkinAt_wo_u0_example
#print axioms OrigExtendedReplacementParam
#print axioms origExtendedReplacementParam
#print axioms V_leastTI_FullModel_satisfies_origT
#print axioms OrigDefIn
#print axioms origDefIn_unique
#print axioms origDefIn_of_fv_subset_zero
#print axioms OrigCandidates
#print axioms finite_origCandidates
#print axioms OrigStepSum
#print axioms OrigLNGN
#print axioms mem_origCandidates_le_stepSum
#print axioms origStepSum_mono
#print axioms origEvalTerm_congr_uFn
#print axioms origEvalTerm_congr_uFn_list_dummy
#print axioms origEvalWith_congr_uFn
#print axioms origUFnAtIMin
#print axioms witnessSetIMin
#print axioms origHenkinWitnessValsIMin
#print axioms origHenkinAtIMin
#print axioms OrigEvalFullIMin
#print axioms OrigDefInIMin
#print axioms origUFnAt_eq_IMin
#print axioms witnessSet_eq_IMin
#print axioms origHenkinAt_eq_IMin
#print axioms origEvalFull_iff_IMin
#print axioms origDefIn_iff_IMin
example (h : ∃ κ : Ordinal.{0}, TI κ) : OrigExtendedReplacementParam h :=
  (V_leastTI_FullModel_satisfies_origT h).1
example : (origCnf 17).val.toOrdinal = Ordinal.omega0 := by
  rw [origCnf_17]
  exact CNFOrd.omega_toOrdinal
example : Function.Injective origMetaCode := origMetaCode_injective
example (U : ZFSet.{0}) (hU : U.IsTransitive) (a b : ZFSet.{0})
    (ha : a ∈ U) (hb : b ∈ U) (hab : a ≠ b)
    (uFn θ : ZFSet.{0} → ZFSet.{0}) (c : ZFSet.{0})
    (hh : ∀ env : ℕ → ZFSet.{0}, (∀ k, env k ∈ U) →
      (∃ x ∈ U, OrigEvalWith U uFn θ origEq01 (Function.update env 0 x)) →
      OrigEvalWith U uFn θ origEq01 (Function.update env 0 (θ c))) : False :=
  literal_multivar_henkin_inconsistent U hU a b ha hb hab uFn θ c hh
example (h : ∃ κ : Ordinal.{0}, TI κ) {α : Ordinal.{0}} (hα : α < leastTI h) :
    origHenkinAt h α (vnNat.{0} (origMetaCode origOmegaFormula)) =
      Ordinal.omega0.toZFSet :=
  origHenkinAt_omega_example h hα
example (h : ∃ κ : Ordinal.{0}, TI κ) :
    origHenkinAt h 0 (vnNat.{0} (origMetaCode origLevelSepFormula)) = vnNat.{0} 1 ∧
      origHenkinAt h 1 (vnNat.{0} (origMetaCode origLevelSepFormula)) = vnNat.{0} 2 :=
  origHenkinAt_level_dependent_example h
