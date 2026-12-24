/-
Copyright (c) 2026 Project Chora. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Project Chora
-/
module

public import Chora.UniverseModel
public import Chora.HigherTower
public import Chora.BaseDefinability
public import Chora.CNFOrd

/-!
# Stage 0 public declaration audit

This module prints the public logical-footprint report of every authored public declaration in the
four Stage 0 core modules.  It also contains the three requested negative and
regression examples.  It defines no public API of its own.
-/
set_option linter.privateModule false

-- UniverseModel.lean
#print axioms UniverseModel
#print axioms UniverseModel.natEmbed_mem_succ
#print axioms UniverseModel.natEmbed_zero_mem_one
#print axioms UniverseModel.natEmbed_one_mem_two
#print axioms UniverseModel.natEmbed_zero_mem_two
#print axioms UniverseModel.natEmbed_mem_of_lt
#print axioms natEmbed_mem_succ
#print axioms natEmbed_zero_mem_one
#print axioms natEmbed_one_mem_two
#print axioms natEmbed_zero_mem_two
#print axioms natEmbed_mem_of_lt
#print axioms ModelIso
#print axioms ModelIso.refl
#print axioms ModelIso.symm
#print axioms ModelIso.trans
#print axioms NatLTModel
#print axioms natLTModel_mem_iff
#print axioms natLTModel_univFn_spec
#print axioms natLTModel_thetaFn_spec
#print axioms universeModel_nonempty

-- HigherTower.lean
#print axioms Order1
#print axioms OmegaStep
#print axioms Order2
#print axioms HigherObj
#print axioms MetaClass
#print axioms higherMem
#print axioms higherUniv
#print axioms higherTheta
#print axioms higherMem_base
#print axioms higherMem_lift
#print axioms higherMem_step
#print axioms higherMem_to_base_of_pos
#print axioms higherMem_lift_ne
#print axioms higherMem_step_base_false
#print axioms higherMem_step_ne_block
#print axioms higherMem_step_ne_inner
#print axioms higherMem_same_container_block
#print axioms higherMem_pos_block_succ
#print axioms higherMem_pos_block_no_triangle
#print axioms baseObj
#print axioms fullBlockContainer
#print axioms mem_fullBlockContainer

-- BaseDefinability.lean
#print axioms SameBlockPred
#print axioms BasePred
#print axioms sameBlock_iff
#print axioms baseFormula_iff
#print axioms liftOrder1Equiv
#print axioms liftOrder1Equiv_zero
#print axioms liftOrder1Equiv_succ_apply
#print axioms liftOrder2Equiv
#print axioms liftOrder2Equiv_succ_apply
#print axioms liftOrder2Equiv_zero
#print axioms liftOrder1Equiv_one_apply
#print axioms liftHigherObjEquiv
#print axioms liftHigherObjEquiv_apply
#print axioms liftHigherObjEquiv_mk
#print axioms liftHigherObjEquiv_succ_mk
#print axioms liftHigherObjEquiv_mem
#print axioms liftHigherObjEquiv_univ
#print axioms liftHigherObjEquiv_theta

-- CNFOrd.lean
#print axioms PreCNF
#print axioms PreCNF.zero
#print axioms PreCNF.add
#print axioms PreCNF.cmp
#print axioms PreCNF.lt
#print axioms PreCNF.le
#print axioms PreCNF.headLe
#print axioms PreCNF.IsNF
#print axioms PreCNF.size
#print axioms PreCNF.toOrdinal
#print axioms omegaTower
#print axioms CNFOrd
#print axioms CNFOrd.instLT
#print axioms CNFOrd.instLE
#print axioms CNFOrd.instDecidableRelLt
#print axioms cnf_lt_iff_toOrdinal_lt
#print axioms cnf_toOrdinal_injective
#print axioms cnf_lt_trichotomy
#print axioms cnf_lt_trans
#print axioms cnf_wellFounded
#print axioms cnf_toOrdinal_lt_omegaTower
#print axioms PreCNF.succTree
#print axioms PreCNF.succTree_toOrdinal
#print axioms PreCNF.succTree_isNF
#print axioms CNFOrd.zero
#print axioms CNFOrd.one
#print axioms CNFOrd.omega
#print axioms CNFOrd.succ
#print axioms CNFOrd.ofNat
#print axioms CNFOrd.zero_toOrdinal
#print axioms CNFOrd.one_toOrdinal
#print axioms CNFOrd.omega_toOrdinal
#print axioms CNFOrd.succ_toOrdinal
#print axioms CNFOrd.ofNat_toOrdinal
#print axioms PreCNF.encode
#print axioms PreCNF.decodeAux
#print axioms PreCNF.decodeAux_encode
#print axioms cnfOfNat
#print axioms cnfOfNat_surjective
#print axioms instDecidableEqPreCNF
#print axioms instReprPreCNF

-- Negative and regression probes
private def omegaOmega : CNFOrd :=
  ⟨PreCNF.add (PreCNF.add (PreCNF.add PreCNF.zero PreCNF.zero) PreCNF.zero) PreCNF.zero, by decide⟩

example : ¬ BasePred NatLTModel ⟨1, ⟨0, fun _ => True⟩⟩ := by
  rw [baseFormula_iff]
  simp

example : higherMem NatLTModel ⟨1, ⟨0, fun n : ℕ => n = 0⟩⟩
    ⟨1, ⟨1, fun P : ℕ → Prop => P 0⟩⟩ := by
  exact (higherMem_step NatLTModel (m := 0) (k := 0)
    (fun n : ℕ => n = 0) (fun P : ℕ → Prop => P 0)).2 rfl

private theorem cnfOfNat_encode (x : CNFOrd) :
    cnfOfNat (PreCNF.encode x.val) = x := by
  have hdec := PreCNF.decodeAux_encode x.val (PreCNF.encode x.val) le_rfl
  simp [cnfOfNat, hdec, x.property]
  exact Subtype.ext rfl

-- Concrete witness numerals: 0, 1, 3 (ω), 13 (ω^ω).
example : ∃ n : ℕ, cnfOfNat n = CNFOrd.zero := ⟨0, rfl⟩
example : ∃ n : ℕ, cnfOfNat n = CNFOrd.one := ⟨1, rfl⟩
example : ∃ n : ℕ, cnfOfNat n = CNFOrd.omega := by
  refine ⟨3, ?_⟩
  change cnfOfNat (PreCNF.encode CNFOrd.omega.val) = CNFOrd.omega
  exact cnfOfNat_encode CNFOrd.omega
example : ∃ n : ℕ, cnfOfNat n = omegaOmega := by
  refine ⟨13, ?_⟩
  change cnfOfNat (PreCNF.encode omegaOmega.val) = omegaOmega
  exact cnfOfNat_encode omegaOmega
