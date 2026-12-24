/-
Copyright (c) 2026 Project Chora. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Project Chora
-/
module

public import Chora.ChoraSyntax
public import Chora.ChoraAST
public import Chora.ChoraEval
public import Chora.ChoraEngine

/-!
# Stage 2 public declaration audit

This module prints the axiom footprints of all authored public declarations in
the four Stage 2 core modules.  Compiler-generated equation lemmas, recursors,
and private proof helpers are not separate authored API.  The five requested
regression probes follow the audit.
-/
set_option linter.privateModule false

-- ChoraSyntax.lean
#print axioms ChoraIndex
#print axioms ChoraIndex.z
#print axioms ChoraIndex.s
#print axioms ChoraIndex.toNat
#print axioms ChoraTerm
#print axioms ChoraTerm.x
#print axioms ChoraTerm.b
#print axioms ChoraFormula
#print axioms ChoraFormula.e
#print axioms ChoraFormula.m
#print axioms ChoraFormula.u
#print axioms ChoraFormula.h
#print axioms ChoraFormula.cMem
#print axioms ChoraFormula.tr
#print axioms ChoraFormula.n
#print axioms ChoraFormula.c
#print axioms ChoraFormula.q
#print axioms ChoraFormula.qClass
#print axioms instDecidableEqChoraIndex
#print axioms instReprChoraIndex
#print axioms instDecidableEqChoraTerm
#print axioms instReprChoraTerm
#print axioms instDecidableEqChoraFormula
#print axioms instReprChoraFormula
#print axioms choraAlphabetSet
#print axioms choraAlphabetSet_card
#print axioms encodeChoraIdx
#print axioms encodeChoraTerm
#print axioms ChoraFormula.encode
#print axioms ChoraFormula.len
#print axioms WellScopedChoraTerm
#print axioms WellScopedChora
#print axioms UnaryClosed
#print axioms noTr
#print axioms choraIdx_toNat_injective
#print axioms encodeChoraIdx_len
#print axioms encodeChoraTerm_len_x
#print axioms encodeChoraTerm_len_b
#print axioms one_le_encodeChoraTerm_len
#print axioms three_le_choraLen
#print axioms encodeChoraIdx_prefix_inj
#print axioms encodeChoraTerm_prefix_inj
#print axioms choraEncode_prefix_inj
#print axioms choraEncode_injective
#print axioms choraEncode_mem_alphabet
#print axioms choraFormulasLe
#print axioms finite_choraFormulasLe

-- ChoraAST.lean
#print axioms astNatTerm
#print axioms astNat
#print axioms astNatTerm_injective
#print axioms astNatTerm_surjective
#print axioms encodeChoraTerm_len_eq_astNatTerm
#print axioms one_le_astNat
#print axioms astNat_injective
#print axioms astNat_lt_n
#print axioms astNat_lt_c_left
#print axioms astNat_lt_c_right
#print axioms astNat_lt_q
#print axioms astNat_lt_qClass

-- ChoraEval.lean
#print axioms choraPushEnv
#print axioms ChoraEvalTerm
#print axioms ChoraEvalWith
#print axioms ChoraEval
#print axioms baseObj_injective
#print axioms liftMetaClassEquiv
#print axioms liftMetaClassEquiv_apply
#print axioms liftHigherObjEquiv_baseObj_natEmbed
#print axioms choraEvalTerm_proof_irrel
#print axioms choraEvalWith_proof_irrel
#print axioms choraEval_proof_irrel
#print axioms choraEval_zero_tr_false
#print axioms choraEval_succ_tr_iff
#print axioms choraEvalWith_noTr_irrel
#print axioms choraEval_noTr_level_irrel
#print axioms choraEvalTerm_iso
#print axioms choraEvalWith_iso
#print axioms choraEval_iso

-- ChoraEngine.lean
#print axioms ChoraName
#print axioms ChoraCandidates
#print axioms ChoraHier
#print axioms ChoraDiag
#print axioms ChoraEngine
#print axioms choraName_unique
#print axioms finite_choraCandidates
#print axioms one_le_choraHier
#print axioms lt_choraHier_of_name
#print axioms choraHier_le_iff
#print axioms pred_choraHier_eq_zero_or_mem
#print axioms choraHier_mono_len
#print axioms choraName_noTr_level_irrel
#print axioms lt_choraHier_of_noTr_name
#print axioms lt_choraDiag_of_noTr_name
#print axioms lt_choraEngine_of_noTr_pair
#print axioms choraName_iso_iff
#print axioms choraHier_iso_invariant
#print axioms choraDiag_iso_invariant
#print axioms choraEngine_iso_invariant

-- Requested regression probes
example : choraAlphabetSet.card = 14 := choraAlphabetSet_card
example : (ChoraFormula.cMem .z .x).encode = ['C', 'z', 'x'] ∧
    (ChoraFormula.cMem .z .x).len = 3 ∧ UnaryClosed (.cMem .z .x) = false :=
  ⟨rfl, rfl, rfl⟩
example : astNat (.e .x .x) < astNat (.n (.e .x .x)) := astNat_lt_n (.e .x .x)
example : ∀ (hws : UnaryClosed (.tr .x .x) = true) (a : HigherObj NatLTModel.Carrier),
    ¬ ChoraEval NatLTModel 0 (.tr .x .x) hws a Fin.elim0 Fin.elim0 := by
  intro hws a
  exact choraEval_zero_tr_false NatLTModel .x .x hws a Fin.elim0 Fin.elim0
example : ∀ (l : ℕ) (hws : UnaryClosed (.e .x .x) = true) (a : HigherObj NatLTModel.Carrier),
    ChoraEval NatLTModel l (.e .x .x) hws a Fin.elim0 Fin.elim0 := by
  intro l hws a
  have hws' : WellScopedChora 0 0 (.e .x .x) = true := hws
  change ChoraEval NatLTModel l (.e .x .x) hws' a Fin.elim0 Fin.elim0
  cases l <;> rfl
