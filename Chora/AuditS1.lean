/-
Copyright (c) 2026 Project Chora. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Project Chora
-/
module

public import Chora.LNGNSyntax
public import Chora.KnuthUp
public import Chora.FOUBenchmark
public import Chora.ReferenceLNGN

/-!
# Stage 1 public declaration audit

This module prints the axiom footprints of all authored public declarations in
the four Stage 1 core modules.  Compiler-generated equation lemmas, recursors,
and private proof helpers are not separate authored API.  The four requested
regression examples follow the audit.
-/
set_option linter.privateModule false

-- LNGNSyntax.lean
#print axioms LNGNIndex
#print axioms LNGNIndex.z
#print axioms LNGNIndex.s
#print axioms LNGNIndex.toNat
#print axioms LNGNTerm
#print axioms LNGNTerm.x
#print axioms LNGNTerm.b
#print axioms LNGNTerm.u
#print axioms LNGNTerm.theta
#print axioms LNGNFormula
#print axioms LNGNFormula.e
#print axioms LNGNFormula.m
#print axioms LNGNFormula.n
#print axioms LNGNFormula.c
#print axioms LNGNFormula.q
#print axioms LNGNFormula.encode
#print axioms LNGNFormula.len
#print axioms lngnAlphabetSet
#print axioms lngnAlphabetSet_card
#print axioms encodeIdx
#print axioms encodeTerm
#print axioms WellScopedTerm
#print axioms WellScoped
#print axioms lngnFormulasLe
#print axioms encodeIdx_prefix_inj
#print axioms encodeTerm_prefix_inj
#print axioms lngnEncode_prefix_inj
#print axioms lngnEncode_injective
#print axioms lngnEncode_mem_alphabet
#print axioms one_le_encodeTerm_len
#print axioms three_le_lngnLen
#print axioms finite_lngnFormulasLe
#print axioms code_lt_subset_lngnFormulasLe
#print axioms instDecidableEqLNGNIndex
#print axioms instReprLNGNIndex
#print axioms instDecidableEqLNGNTerm
#print axioms instReprLNGNTerm
#print axioms instDecidableEqLNGNFormula
#print axioms instReprLNGNFormula

-- KnuthUp.lean
#print axioms knuthUp
#print axioms hyper10
#print axioms knuthUp_zero
#print axioms knuthUp_succ_zero
#print axioms knuthUp_succ_succ
#print axioms knuthUp_one_eq_pow
#print axioms knuthUp_two_three_eq
#print axioms knuthUp_succ_mono_right
#print axioms knuthUp_ge_one
#print axioms knuthUp_mono_level
#print axioms googol_lt_hyper10

-- FOUBenchmark.lean
#print axioms pushEnv
#print axioms FOUEvalTerm
#print axioms FOUEval
#print axioms fouEvalTerm_proof_irrel
#print axioms fouEval_proof_irrel
#print axioms FOUName
#print axioms fouName_unique
#print axioms FOUCandidates
#print axioms finite_fouCandidates
#print axioms FOUStep
#print axioms lt_fouStep_of_name
#print axioms fouStep_le_iff
#print axioms pred_fouStep_eq_zero_or_mem
#print axioms fouStep_mono
#print axioms fouStep_iso_invariant
#print axioms FOU10
#print axioms fou10_iso_invariant

-- ReferenceLNGN.lean
#print axioms LNGNAdmissibleModel
#print axioms LNGNAdmissibleModel.cnfEmbed
#print axioms LNGNAdmissibleModel.univFnAt
#print axioms LNGNAdmissibleModel.thetaFnAt
#print axioms LNGNAdmissibleModel.univ_contains_nat
#print axioms LNGNAdmissibleModel.univFnAt_mem
#print axioms LNGNAdmissibleModel.univFnAt_agree
#print axioms LNGNAdmissibleModel.thetaFnAt_mem
#print axioms univCarrier
#print axioms LNGNEvalInTerm
#print axioms LNGNEvalIn
#print axioms LNGNDefIn
#print axioms lngnDefIn_unique
#print axioms LNGNRefCandidates
#print axioms finite_lngnRefCandidates
#print axioms LNGNRefStepSum
#print axioms LNGNRefStep
#print axioms ReferenceLNGN_ExactSum
#print axioms ReferenceLNGN
#print axioms mem_lngnRefCandidates_le_sum
#print axioms lt_lngnRefStep_of_defIn
#print axioms lngnRefStepSum_mono
#print axioms lngnRefStep_mono
#print axioms lngnRefStepSum_le_step
#print axioms referenceLNGN_exactSum_le
#print axioms LNGNCodeCandidates
#print axioms lngnCodeCandidates_subset
#print axioms finite_lngnCodeCandidates
#print axioms lngnCodeStepSum_le_refStepSum
#print axioms referenceLNGN_code_le_exactSum

-- Requested regression probes
example : knuthUp 2 2 3 = 16 := knuthUp_two_three_eq
example : 10 ^ 100 < hyper10 := googol_lt_hyper10
example : lngnAlphabetSet.card = 11 := lngnAlphabetSet_card
example : encodeTerm (LNGNTerm.u (.theta .x)) = ['u', 'h', 'x'] ∧
    (encodeTerm (LNGNTerm.u (.theta .x))).length = 3 := ⟨rfl, rfl⟩
