/-
Copyright (c) 2026 Project Chora. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Project Chora
-/
module

public import Chora.CNFOrdDef
public import Chora.CoherentLNGN
public import Chora.FiniteSumDef

/-!
# Stage 3B-3 public declaration audit

This module prints the axiom footprints of every public declaration in the
Stage 3B-3 core modules and runs the five requested regression probes.
-/

set_option linter.privateModule false
set_option linter.style.longLine false
set_option linter.unusedSimpArgs false
set_option linter.style.multiGoal false

-- CNFOrdDefAux.lean
#print axioms PreCNF.decode
#print axioms PreCNF.decodeAux_total
#print axioms PreCNF.decode_encode
#print axioms PreCNF.encode_decode
#print axioms PreCNF.encode_injective
#print axioms PreCNF.cmp_self_aux
#print axioms PreCNF.lt_self_false
#print axioms PreCNF.lt_irrefl_aux
#print axioms taggedCodeF_pair
#print axioms taggedCodeF_pair_wellScoped
#print axioms taggedCodeF_pair_noTr
#print axioms taggedCodeF_pair_len_le
#print axioms taggedCodeF_pair_eval
#print axioms taggedCodeF_pair_eval_exists
#print axioms forallF_eval_canon2
#print axioms preCnfLtRule1F
#print axioms preCnfLtRule2F
#print axioms preCnfLtRule3F
#print axioms preCnfLtBodyF
#print axioms preCnfLtF
#print axioms PreCnfLtClosed
#print axioms preCnfLtRule1F_wellScoped
#print axioms preCnfLtRule1F_noTr
#print axioms preCnfLtRule1F_len_le
#print axioms preCnfLtRule1F_eval
#print axioms preCnfLtRule2F_wellScoped
#print axioms preCnfLtRule3F_wellScoped
#print axioms preCnfLtRule2F_noTr
#print axioms preCnfLtRule3F_noTr
#print axioms preCnfLtRule2F_len_le
#print axioms preCnfLtRule3F_len_le
#print axioms preCnfLtBodyF_len_le
#print axioms preCnfLtBodyF_wellScoped
#print axioms preCnfLtRule2F_eval
#print axioms preCnfLtRule3F_eval
-- CNFOrdDefLt.lean
#print axioms preCnfLtF_wellScoped
#print axioms preCnfLtF_noTr
#print axioms preCnfLtF_len_le
#print axioms decode_add_of_code
#print axioms preCnfLtF_eval
#print axioms preCnfLtF_eval_nat
-- CNFOrdDefValidBase.lean
#print axioms PreCNF.valid
#print axioms preCnfValidRule0F
#print axioms preCnfValidRule1F
#print axioms preCnfValidRule2F
#print axioms preCnfValidBodyF
#print axioms preCnfValidF
#print axioms PreCnfValidClosed
#print axioms preCnfValidF_wellScoped
#print axioms preCnfValidF_noTr
#print axioms preCnfValidF_len_le
#print axioms preCnfValidRule0F_eval
#print axioms preCnfValidRule1F_eval
-- CNFOrdDefValidRule2.lean
#print axioms preCnfValidRule2F_eval
-- CNFOrdDefValid.lean
#print axioms preCnfValidBodyF_eval
#print axioms preCnfValidF_eval
-- CNFOrdDef.lean
#print axioms cnfNormF
#print axioms cnfLtF
#print axioms cnfNormF_wellScoped
#print axioms cnfNormF_noTr
#print axioms cnfNormF_len_le
#print axioms cnfNormF_eval_nat
#print axioms cnfLtF_wellScoped
#print axioms cnfLtF_noTr
#print axioms cnfLtF_len_le
#print axioms cnfLtF_eval
#print axioms cnfLtF_eval_nat
-- CoherentLNGN.lean
#print axioms CoherentLNGNModel
#print axioms cnfGraphTotalF
#print axioms cnfGraphExtF
#print axioms cnfGraphClosedF
#print axioms cnfEmbedF
#print axioms univCarrierAtF
#print axioms truncApplyF
#print axioms truncWitnessF
#print axioms truncOpAtF
#print axioms univAtF
#print axioms thetaAtF
#print axioms cnfGraphTotalF_wellScoped
#print axioms cnfGraphExtF_wellScoped
#print axioms cnfGraphTotalF_noTr
#print axioms cnfGraphExtF_noTr
#print axioms cnfGraphTotalF_len_le
#print axioms cnfGraphExtF_len_le
#print axioms cnfGraphClosedF_wellScoped
#print axioms cnfGraphClosedF_noTr
#print axioms cnfGraphClosedF_len_le
#print axioms cnfEmbedF_wellScoped
#print axioms cnfEmbedF_noTr
#print axioms cnfEmbedF_len_le
#print axioms univCarrierAtF_wellScoped
#print axioms univCarrierAtF_noTr
#print axioms univCarrierAtF_len_le
#print axioms truncOpAtF_wellScoped
#print axioms truncOpAtF_noTr
#print axioms truncOpAtF_len_le
#print axioms univAtF_wellScoped
#print axioms thetaAtF_wellScoped
#print axioms univAtF_noTr
#print axioms thetaAtF_noTr
#print axioms univAtF_len_le
#print axioms thetaAtF_len_le
#print axioms cnfGraphTotalF_eval
#print axioms cnfGraphExtF_eval
#print axioms cnfEmbedF_eval
#print axioms cnfEmbedF_eval_nat
#print axioms univCarrierAtF_eval_nat
#print axioms univAtF_eval_in
#print axioms thetaAtF_eval_in
-- FiniteSumDef.lean
#print axioms finsetPrefixSum
#print axioms finsetPrefixSum_eq_filter_sum
#print axioms finsetPrefixSum_eq_sum_of_bound
#print axioms runSumRuleZeroF
#print axioms runSumRuleOneF
#print axioms runSumRuleTwoF
#print axioms runSumF
#print axioms finiteSumF
#print axioms finiteSumF_wellScoped
#print axioms finiteSumF_noTr
#print axioms finiteSumF_len_le
#print axioms finiteSumF_eval_finset

private def trFalse : HigherObj NatLTModel.Carrier → HigherObj NatLTModel.Carrier → Prop :=
  fun _ _ => False

-- Probe 1: preCnfValidF accepts the codes 0 and 1.
example : ChoraEvalWith NatLTModel trFalse (preCnfValidF .x)
    (preCnfValidF_wellScoped (d := 1) (x := .x) (by decide))
    (baseObj NatLTModel (NatLTModel.natEmbed 0))
    (fun _ => baseObj NatLTModel (NatLTModel.natEmbed 0)) Fin.elim0 := by
  let h : WellScopedChora 1 0 (preCnfValidF .x) = true :=
    preCnfValidF_wellScoped (d := 1) (x := .x) (by decide)
  change ChoraEvalWith NatLTModel trFalse (preCnfValidF .x) h _ _ Fin.elim0
  rw [preCnfValidF_eval NatLTModel trFalse .x (hx := by decide) (h := h)]
  exact ⟨0, rfl, by decide⟩

example : ChoraEvalWith NatLTModel trFalse (preCnfValidF .x)
    (preCnfValidF_wellScoped (d := 1) (x := .x) (by decide))
    (baseObj NatLTModel (NatLTModel.natEmbed 1))
    (fun _ => baseObj NatLTModel (NatLTModel.natEmbed 0)) Fin.elim0 := by
  let h : WellScopedChora 1 0 (preCnfValidF .x) = true :=
    preCnfValidF_wellScoped (d := 1) (x := .x) (by decide)
  change ChoraEvalWith NatLTModel trFalse (preCnfValidF .x) h _ _ Fin.elim0
  rw [preCnfValidF_eval NatLTModel trFalse .x (hx := by decide) (h := h)]
  exact ⟨1, rfl, by decide⟩

-- Probe 2: cnfLtF holds for 0 < 1 and fails for 1 < 0.
example : ChoraEvalWith NatLTModel trFalse (cnfLtF .x (.b .z))
    (cnfLtF_wellScoped (d := 2) (i := .x) (j := .b .z) (by decide) (by decide))
    (baseObj NatLTModel (NatLTModel.natEmbed 0))
    (fun _ => baseObj NatLTModel (NatLTModel.natEmbed 1)) Fin.elim0 := by
  let h : WellScopedChora 2 0 (cnfLtF .x (.b .z)) = true :=
    cnfLtF_wellScoped (d := 2) (i := .x) (j := .b .z) (by decide) (by decide)
  change ChoraEvalWith NatLTModel trFalse (cnfLtF .x (.b .z)) h _ _ Fin.elim0
  rw [cnfLtF_eval_nat NatLTModel trFalse .x (.b .z) (by decide) (by decide)
    (h := h) (pt := baseObj NatLTModel (NatLTModel.natEmbed 0))
    (env := fun _ => baseObj NatLTModel (NatLTModel.natEmbed 1)) (cEnv := Fin.elim0)
    (hiv := rfl) (hjv := rfl) (iv := 0) (jv := 1)]
  decide

example : ¬ ChoraEvalWith NatLTModel trFalse (cnfLtF .x (.b .z))
    (cnfLtF_wellScoped (d := 2) (i := .x) (j := .b .z) (by decide) (by decide))
    (baseObj NatLTModel (NatLTModel.natEmbed 1))
    (fun _ => baseObj NatLTModel (NatLTModel.natEmbed 0)) Fin.elim0 := by
  intro hEval
  let h : WellScopedChora 2 0 (cnfLtF .x (.b .z)) = true :=
    cnfLtF_wellScoped (d := 2) (i := .x) (j := .b .z) (by decide) (by decide)
  change ChoraEvalWith NatLTModel trFalse (cnfLtF .x (.b .z)) h _ _ Fin.elim0 at hEval
  rw [cnfLtF_eval_nat NatLTModel trFalse .x (.b .z) (by decide) (by decide)
    (h := h) (pt := baseObj NatLTModel (NatLTModel.natEmbed 1))
    (env := fun _ => baseObj NatLTModel (NatLTModel.natEmbed 0)) (cEnv := Fin.elim0)
    (hiv := rfl) (hjv := rfl) (iv := 1) (jv := 0)] at hEval
  exact absurd hEval (by decide)

-- Probe 5: the two concrete length bounds.
example : (cnfEmbedF .x .x).len ≤ 10 ^ 12 ∧ (finiteSumF .x .x).len ≤ 10 ^ 12 := by
  constructor
  · have h := cnfEmbedF_len_le .x .x
    rw [encodeChoraTerm_len_x] at h
    omega
  · have h := finiteSumF_len_le .x .x
    rw [encodeChoraTerm_len_x] at h
    omega

private def emptyPred : Order1 (Order2 NatLTModel.Carrier 0) (0 + 1) :=
  fun _ : ℕ => False

private def emptySetN : HigherObj NatLTModel.Carrier :=
  ⟨1, ⟨0, emptyPred⟩⟩

private def sum257Pred : Order1 (Order2 NatLTModel.Carrier 0) (0 + 1) :=
  fun k : ℕ => k = 2 ∨ k = 5 ∨ k = 7

private def sum257SetN : HigherObj NatLTModel.Carrier :=
  ⟨1, ⟨0, sum257Pred⟩⟩

-- Probe 3: the finite sum over the empty set hits exactly 0.
example : ChoraEvalWith NatLTModel trFalse (finiteSumF (.b .z) .x)
    (finiteSumF_wellScoped (d := 1) (A := .b .z) (res := .x) (by decide) (by decide))
    (baseObj NatLTModel (NatLTModel.natEmbed 0))
    (fun _ => emptySetN) Fin.elim0 := by
  let h : WellScopedChora 1 0 (finiteSumF (.b .z) .x) = true :=
    finiteSumF_wellScoped (d := 1) (A := .b .z) (res := .x) (by decide) (by decide)
  change ChoraEvalWith NatLTModel trFalse (finiteSumF (.b .z) .x) h _ _ Fin.elim0
  rw [finiteSumF_eval_finset NatLTModel trFalse (.b .z) .x (by decide) (by decide)
    (h := h) (x := baseObj NatLTModel (NatLTModel.natEmbed 0))
    (env := fun _ => emptySetN) (cEnv := Fin.elim0) (F := ∅)]
  · simp [ChoraEvalTerm]
  · intro k
    change higherMem NatLTModel (⟨0, NatLTModel.natEmbed k⟩ : HigherObj NatLTModel.Carrier)
      emptySetN ↔ k ∈ (∅ : Finset ℕ)
    simp only [emptySetN]
    rw [higherMem_lift (m := 0)]
    simp [emptyPred]

example : ¬ ChoraEvalWith NatLTModel trFalse (finiteSumF (.b .z) .x)
    (finiteSumF_wellScoped (d := 1) (A := .b .z) (res := .x) (by decide) (by decide))
    (baseObj NatLTModel (NatLTModel.natEmbed 1))
    (fun _ => emptySetN) Fin.elim0 := by
  intro hEval
  let h : WellScopedChora 1 0 (finiteSumF (.b .z) .x) = true :=
    finiteSumF_wellScoped (d := 1) (A := .b .z) (res := .x) (by decide) (by decide)
  change ChoraEvalWith NatLTModel trFalse (finiteSumF (.b .z) .x) h _ _ Fin.elim0 at hEval
  rw [finiteSumF_eval_finset NatLTModel trFalse (.b .z) .x (by decide) (by decide)
    (h := h) (x := baseObj NatLTModel (NatLTModel.natEmbed 1))
    (env := fun _ => emptySetN) (cEnv := Fin.elim0) (F := ∅)] at hEval
  · simp [ChoraEvalTerm] at hEval
    injection hEval with _ hNat
    change (1 : ℕ) = 0 at hNat
    omega
  · intro k
    change higherMem NatLTModel (⟨0, NatLTModel.natEmbed k⟩ : HigherObj NatLTModel.Carrier)
      emptySetN ↔ k ∈ (∅ : Finset ℕ)
    simp only [emptySetN]
    rw [higherMem_lift (m := 0)]
    simp [emptyPred]

-- Probe 4: the finite sum over {2,5,7} hits 14 and does not hit 13.
example : ChoraEvalWith NatLTModel trFalse (finiteSumF (.b .z) .x)
    (finiteSumF_wellScoped (d := 1) (A := .b .z) (res := .x) (by decide) (by decide))
    (baseObj NatLTModel (NatLTModel.natEmbed 14))
    (fun _ => sum257SetN) Fin.elim0 := by
  let h : WellScopedChora 1 0 (finiteSumF (.b .z) .x) = true :=
    finiteSumF_wellScoped (d := 1) (A := .b .z) (res := .x) (by decide) (by decide)
  change ChoraEvalWith NatLTModel trFalse (finiteSumF (.b .z) .x) h _ _ Fin.elim0
  rw [finiteSumF_eval_finset NatLTModel trFalse (.b .z) .x (by decide) (by decide)
    (h := h) (x := baseObj NatLTModel (NatLTModel.natEmbed 14))
    (env := fun _ => sum257SetN) (cEnv := Fin.elim0) (F := ({2, 5, 7} : Finset ℕ))]
  · simp [ChoraEvalTerm]
  · intro k
    change higherMem NatLTModel (⟨0, NatLTModel.natEmbed k⟩ : HigherObj NatLTModel.Carrier)
      sum257SetN ↔ k ∈ ({2, 5, 7} : Finset ℕ)
    simp only [sum257SetN]
    rw [higherMem_lift (m := 0)]
    simp [sum257Pred, NatLTModel]

example : ¬ ChoraEvalWith NatLTModel trFalse (finiteSumF (.b .z) .x)
    (finiteSumF_wellScoped (d := 1) (A := .b .z) (res := .x) (by decide) (by decide))
    (baseObj NatLTModel (NatLTModel.natEmbed 13))
    (fun _ => sum257SetN) Fin.elim0 := by
  intro hEval
  let h : WellScopedChora 1 0 (finiteSumF (.b .z) .x) = true :=
    finiteSumF_wellScoped (d := 1) (A := .b .z) (res := .x) (by decide) (by decide)
  change ChoraEvalWith NatLTModel trFalse (finiteSumF (.b .z) .x) h _ _ Fin.elim0 at hEval
  rw [finiteSumF_eval_finset NatLTModel trFalse (.b .z) .x (by decide) (by decide)
    (h := h) (x := baseObj NatLTModel (NatLTModel.natEmbed 13))
    (env := fun _ => sum257SetN) (cEnv := Fin.elim0) (F := ({2, 5, 7} : Finset ℕ))] at hEval
  · simp [ChoraEvalTerm] at hEval
    injection hEval with _ hNat
    change (13 : ℕ) = 14 at hNat
    omega
  · intro k
    change higherMem NatLTModel (⟨0, NatLTModel.natEmbed k⟩ : HigherObj NatLTModel.Carrier)
      sum257SetN ↔ k ∈ ({2, 5, 7} : Finset ℕ)
    simp only [sum257SetN]
    rw [higherMem_lift (m := 0)]
    simp [sum257Pred, NatLTModel]
