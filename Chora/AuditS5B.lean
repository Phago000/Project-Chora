/-
Copyright (c) 2026 Project Chora. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Project Chora
-/
import Chora

/-! Stage 5B axiom audit: every author-public declaration of modules 1--7. -/

set_option linter.privateModule false
set_option linter.style.longLine false
set_option linter.unusedSimpArgs false

#print axioms RankModel
#print axioms ReflFormula
#print axioms ReflSentence
#print axioms ReflFormula.bot
#print axioms ReflFormula.top
#print axioms ReflFormula.disj
#print axioms ReflFormula.imp
#print axioms ReflFormula.iff
#print axioms ReflFormula.all
#print axioms ReflEval
#print axioms ReflSat
#print axioms liftFin
#print axioms liftFin_castSucc
#print axioms liftFin_last
#print axioms snoc_comp_liftFin
#print axioms ReflFormula.reindex
#print axioms eval_reindex
#print axioms reflEval_bot
#print axioms reflEval_top
#print axioms reflEval_disj
#print axioms reflEval_imp
#print axioms reflEval_iff
#print axioms reflEval_all
#print axioms truncPred
#print axioms mem_truncPred
#print axioms truncPred_subset_vonNeumann
#print axioms truncPred_sep_of_le
#print axioms TI
#print axioms TI_iff_pred
#print axioms leastTI
#print axioms leastTI_spec
#print axioms leastTI_le
#print axioms not_TI_of_lt_leastTI
#print axioms ChoraTI.BoundedOnRank
#print axioms ChoraTI.isInaccessible_of_bounded
#print axioms TI.pos
#print axioms TI.isSuccLimit
#print axioms TI.omega0_lt
#print axioms TI.bounded_on_set
#print axioms isInaccessible_of_bounded
#print axioms TI.boundedOnRank
#print axioms TI.isInaccessible
#print axioms TI.cof_eq_card
#print axioms TI.card_ord_eq
#print axioms TI.aleph0_lt_card
#print axioms inVForm
#print axioms inVAt
#print axioms isPairForm
#print axioms eval_isPairForm_iff
#print axioms triple
#print axioms pairAt
#print axioms replFuncBody3
#print axioms funcCondAt2
#print axioms postPremise4
#print axioms postBody4
#print axioms bPost2
#print axioms phiReplBody2
#print axioms SecondOrderReplacementInVα
#print axioms phiInacc
#print axioms eval_pairAt_model_iff
#print axioms InVE
#print axioms PairE
#print axioms FuncE
#print axioms PostE
#print axioms PhiInaccCond
#print axioms eval_inVAt_iff
#print axioms eval_pairAt_iff
#print axioms fin_snoc_vec2
#print axioms eval_replFuncBody3_iff
#print axioms eval_funcCondAt2_iff
#print axioms eval_postPremise4_iff
#print axioms eval_postBody4_iff
#print axioms fin_snoc_vec3
#print axioms eval_bPost2_iff
#print axioms eval_phiReplBody2_iff
#print axioms fin_snoc_one
#print axioms fin_snoc_fin0
#print axioms fin_snoc_pair
#print axioms eval_phiWitness_iff
#print axioms fin_snoc_const1
#print axioms eval_phiBound_iff
#print axioms eval_repl_sentence_iff
#print axioms eval_phiInacc_iff
#print axioms TI.exists_inacc_above
#print axioms TI.exists_inacc_cardinal_above
#print axioms eps0
#print axioms lt_opow_of_lt_eps0
#print axioms PreCNF.rep
#print axioms exists_cnfOrd_of_lt_eps0
#print axioms leastInaccAbove
#print axioms leastInaccAbove_spec
#print axioms leastInaccAbove_card_ord_eq
#print axioms inaccOrd
#print axioms inacc
#print axioms kappaEps0
#print axioms inaccOrd_lt_leastTI
#print axioms inaccOrd_pos_and_strictMono
#print axioms inaccOrd_strictMono
#print axioms cnf_toOrdinal_lt_eps0
#print axioms inacc_strictMono
#print axioms inacc_lt_kappaEps0
#print axioms kappaEps0_lt_leastTI
#print axioms kappaEps0_isInaccessible
#print axioms kappaEps0_card_ord_eq
#print axioms kappaEps0_isSuccLimit
#print axioms eps0_lt_kappaEps0
#print axioms inaccOrd_card_isInaccessible
#print axioms omega0_lt_inaccOrd
#print axioms omega0_lt_inacc
#print axioms inaccOrd_lt_kappaEps0
#print axioms inaccOrd_card_ord_eq
#print axioms inacc_card_ord_eq
#print axioms zfChoice
#print axioms zfChoice_mem
#print axioms zfChoice_empty
#print axioms zfChoice_mem_vonNeumann
#print axioms Grothendieck.omega0_lt_of_card_inaccessible
#print axioms Grothendieck.isSuccLimit_of_card_inaccessible
#print axioms Grothendieck.empty_mem
#print axioms Grothendieck.transitive
#print axioms Grothendieck.pair_mem
#print axioms Grothendieck.singleton_mem
#print axioms Grothendieck.union_mem
#print axioms Grothendieck.sUnion_mem
#print axioms Grothendieck.powerset_mem
#print axioms Grothendieck.omega_mem
#print axioms Grothendieck.sep_mem
#print axioms Grothendieck.regularity
#print axioms vonNeumann_secondOrder_replacement
#print axioms vonNeumann_secondOrder_replacement'
#print axioms kappaEps0_pos
#print axioms univFnRaw
#print axioms univFnRaw_mem_vonNeumann
#print axioms univFnRaw_toZFSet
#print axioms vonNeumannLNGNModel
#print axioms I_min
#print axioms V_kappa0_Model
#print axioms vonNeumannLNGNModel_coherent
#print axioms FOUExtendedReplacement
#print axioms LNGNInExtendedReplacement
#print axioms I_min_extended_replacement
#print axioms I_min_univ_extended_replacement
#print axioms I_min_coherent
#print axioms V_kappa0_coherent
#print axioms LNGNReferenceTheory
#print axioms I_min_models_reference_theory
#print axioms referenceLNGN_I_min_eq_V_kappa0
#print axioms referenceLNGN_ExactSum_I_min_eq_V_kappa0
#print axioms referenceLNGN_code_I_min_eq_V_kappa0
#print axioms concrete_lngn_inplace_kill
#print axioms concrete_lngn_inplace_exactSum_kill
#print axioms concrete_lngn_inplace_code_kill
#print axioms concrete_lngn_V_kappa0_kill
#print axioms concrete_lngn_V_kappa0_exactSum_kill
#print axioms concrete_lngn_V_kappa0_code_kill
#print axioms concrete_fou10_V_kappa0_kill

/-! Five regression probes for the Stage 5B public interfaces. -/

example (h : ∃ κ : Ordinal.{0}, TI κ) : CoherentLNGNModel (I_min h) :=
  I_min_coherent h

example (h : ∃ κ : Ordinal.{0}, TI κ) :
    FOUExtendedReplacement (I_min h).toUniverseModel :=
  I_min_extended_replacement h

example (h : ∃ κ : Ordinal.{0}, TI κ) :
    ReferenceLNGN (I_min h) < ChoraEngine (I_min h).toUniverseModel (10 ^ 100) :=
  concrete_lngn_inplace_kill h

example (h : ∃ κ : Ordinal.{0}, TI κ) :
    ReferenceLNGN (I_min h) <
      ChoraEngine (V_kappa0_Model h).toUniverseModel (10 ^ 100) :=
  concrete_lngn_V_kappa0_kill h

example (h : ∃ κ : Ordinal.{0}, TI κ) :
    ReferenceLNGN (I_min h) = ReferenceLNGN (V_kappa0_Model h) :=
  referenceLNGN_I_min_eq_V_kappa0 h
