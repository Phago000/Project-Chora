/-
Copyright (c) 2026 Project Chora. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Project Chora
-/
module

public import Chora.KuratowskiEnv
public import Chora.Block2Record
public import Chora.LNGNAstCode
public import Chora.LNGNWellFormDef

/-!
# Stage 3B-1 public declaration audit

This module prints the axiom footprints of all 166 authored public declarations
in the four Stage 3B-1 core modules and runs the five requested `NatLTModel`
regression probes.
-/

set_option linter.privateModule false
set_option linter.style.longLine false
set_option linter.unusedSimpArgs false
set_option linter.style.multiGoal false

-- KuratowskiEnv.lean
#print axioms kPair
#print axioms kPairObj
#print axioms envPred
#print axioms envObj
#print axioms kPair_inj
#print axioms mem_kPairObj_iff
#print axioms mem_envObj_iff
#print axioms exists_baseObj_of_zero
#print axioms kPairAllF
#print axioms isKPairF
#print axioms IsKPairSem
#print axioms isKPairF_wellScoped
#print axioms isKPairF_noTr
#print axioms isKPairF_len_le
#print axioms isKPairSem_kPairObj
#print axioms isKPairSem_unique
#print axioms envLookupF
#print axioms EnvLookupSem
#print axioms envEmptyF
#print axioms EnvEmptySem
#print axioms envPushAtZeroF
#print axioms envPushShiftF
#print axioms envPushF
#print axioms EnvPushSem
#print axioms EnvMatchesExact
#print axioms isKPairF_eval
#print axioms envLookupF_wellScoped
#print axioms envLookupF_noTr
#print axioms envLookupF_len_le
#print axioms envLookupF_eval
#print axioms envEmptyF_wellScoped
#print axioms envEmptyF_noTr
#print axioms envEmptyF_len_le
#print axioms envEmptyF_eval
#print axioms envPushF_wellScoped
#print axioms envPushF_noTr
#print axioms envPushF_len_le
#print axioms envPushF_eval
#print axioms envMatchesExact_envObj
#print axioms envMatchesExact_empty_iff
#print axioms envMatchesExact_push_of_sem
#print axioms envPushSem_envObj_of_matches

-- Block2Record.lean
#print axioms isBlock1F
#print axioms IsLayer12Like
#print axioms isLayer12LikeF
#print axioms recFieldF
#print axioms recSlotF
#print axioms recKnownF
#print axioms recTotalF
#print axioms recUniqueF
#print axioms rec5F
#print axioms Rec5Sem
#print axioms mkRec5
#print axioms mkSatMetaClass
#print axioms isBlock1F_wellScoped
#print axioms isBlock1F_noTr
#print axioms isBlock1F_len_le
#print axioms isBlock1F_eval
#print axioms isLayer12LikeF_wellScoped
#print axioms isLayer12LikeF_noTr
#print axioms isLayer12LikeF_len_le
#print axioms isLayer12LikeF_eval
#print axioms isLayer12Like_envObj
#print axioms not_isLayer12Like_of_isKPairSem
#print axioms rec5F_wellScoped
#print axioms rec5F_noTr
#print axioms rec5F_len_le
#print axioms rec5F_eval
#print axioms rec5Sem_mkRec5
#print axioms rec5Sem_unique
#print axioms exists_rec5_mkSatMetaClass_iff

-- LNGNAstCode.lean
#print axioms lngnIdxOfNat
#print axioms lngnAstTerm
#print axioms lngnAst
#print axioms lngnIdxOfNat_toNat
#print axioms lngnIdx_toNat_injective
#print axioms encodeIdx_len
#print axioms encodeTerm_len_x
#print axioms encodeTerm_len_b
#print axioms encodeTerm_len_u
#print axioms encodeTerm_len_theta
#print axioms lngnLen_e
#print axioms lngnLen_m
#print axioms lngnLen_n
#print axioms lngnLen_c
#print axioms lngnLen_q
#print axioms one_le_lngnAstTerm
#print axioms lngnAstTerm_injective
#print axioms one_le_lngnAst
#print axioms lngnAst_injective
#print axioms lngnAstTerm_lt_u
#print axioms lngnAstTerm_lt_theta
#print axioms lngnAst_lt_n
#print axioms lngnAst_lt_c_left
#print axioms lngnAst_lt_c_right
#print axioms lngnAst_lt_q
#print axioms code3
#print axioms code3_injective
#print axioms code3F
#print axioms code3F_wellScoped
#print axioms code3F_noTr
#print axioms code3F_len_le
#print axioms code3F_eval
#print axioms taggedCodeF
#print axioms taggedCodeF_wellScoped
#print axioms taggedCodeF_noTr
#print axioms taggedCodeF_len_le
#print axioms taggedCodeF_eval
#print axioms lngnTripleMemF
#print axioms lngnTripleMemF_eval
#print axioms LngnTermClosedX
#print axioms LngnTermClosedB
#print axioms LngnTermClosedU
#print axioms LngnTermClosedH
#print axioms LngnTermClosed
#print axioms lngnTermRuleXF
#print axioms lngnTermRuleBF
#print axioms lngnTermRuleUF
#print axioms lngnTermRuleHF
#print axioms wLngnTermF
#print axioms lngnTripleMemF_wellScoped
#print axioms lngnTripleMemF_noTr
#print axioms lngnTripleMemF_len_le
#print axioms andF_eval_canon
#print axioms orF_eval_canon
#print axioms impF_eval_canon
#print axioms notF_eval_canon
#print axioms existsF_eval_canon
#print axioms forallF_eval_canon
#print axioms wf_andF_left
#print axioms wf_andF_right
#print axioms wf_impF_left
#print axioms wf_impF_right
#print axioms wf_existsF_body
#print axioms wf_forallF_body
#print axioms LngnTermClosedTag
#print axioms lngnTermRuleTagF
#print axioms lngnTermRuleTagF_eval
#print axioms wLngnTermF_wellScoped
#print axioms wLngnTermF_noTr
#print axioms wLngnTermF_len_le
#print axioms wLngnTermF_eval

-- LNGNWellFormDef.lean
#print axioms lngnPairCodeF
#print axioms lngnFormRuleEF
#print axioms lngnFormRuleMF
#print axioms lngnFormRuleNF
#print axioms lngnFormRuleCF
#print axioms lngnFormRuleQF
#print axioms wLngnFormF
#print axioms lngnClosedLenLeF
#print axioms LngnFormClosedE
#print axioms LngnFormClosedM
#print axioms LngnFormClosedN
#print axioms LngnFormClosedC
#print axioms LngnFormClosedQ
#print axioms LngnFormClosed
#print axioms wLngnFormF_wellScoped
#print axioms wLngnFormF_noTr
#print axioms wLngnFormF_len_le
#print axioms lngnClosedLenLeF_wellScoped
#print axioms lngnClosedLenLeF_noTr
#print axioms lngnClosedLenLeF_len_le
#print axioms wLngnFormF_eval
#print axioms lngnClosedLenLeF_eval
#print axioms wLngnFormF_eval_nat
#print axioms lngnClosedLenLeF_eval_nat

-- Requested regression probes

private def natLTEnv2 (a b : ℕ) : Fin 2 → HigherObj NatLTModel.Carrier :=
  Fin.cases (baseObj NatLTModel a)
    (Fin.cases (baseObj NatLTModel b) Fin.elim0)

example : EnvMatchesExact NatLTModel (envObj NatLTModel (Fin.cases (7 : ℕ) Fin.elim0))
    (Fin.cases (7 : ℕ) Fin.elim0) :=
  envMatchesExact_envObj NatLTModel (Fin.cases (7 : ℕ) Fin.elim0)

example : Rec5Sem NatLTModel
    (mkRec5 NatLTModel (1 : ℕ) (2 : ℕ) (3 : ℕ) (4 : ℕ) (5 : ℕ) (envObj NatLTModel Fin.elim0)) (1 : ℕ) (2 : ℕ) (3 : ℕ) (4 : ℕ) (5 : ℕ)
    (envObj NatLTModel Fin.elim0) :=
  rec5Sem_mkRec5 NatLTModel (1 : ℕ) (2 : ℕ) (3 : ℕ) (4 : ℕ) (5 : ℕ) (envObj NatLTModel Fin.elim0) rfl
    (isLayer12Like_envObj NatLTModel Fin.elim0)

example : ChoraEval NatLTModel 0
    (wLngnTermF (var 0) (var 1) (var 2))
    (wLngnTermF_wellScoped
      (wellScoped_var (d := 3) (by omega))
      (wellScoped_var (d := 3) (k := 1) (by omega))
      (wellScoped_var (d := 3) (k := 2) (by omega)))
    (baseObj NatLTModel (0 : ℕ))
    (natLTEnv (lngnAstTerm (.u (.theta .x))) 0 3) Fin.elim0 := by
  let hc : WellScopedChoraTerm 3 (var 0) = true := wellScoped_var (d := 3) (by omega)
  let hd : WellScopedChoraTerm 3 (var 1) = true :=
    wellScoped_var (d := 3) (k := 1) (by omega)
  let hl : WellScopedChoraTerm 3 (var 2) = true :=
    wellScoped_var (d := 3) (k := 2) (by omega)
  let h : WellScopedChora 3 0 (wLngnTermF (var 0) (var 1) (var 2)) = true :=
    wLngnTermF_wellScoped hc hd hl
  change ChoraEval NatLTModel 0 (wLngnTermF (var 0) (var 1) (var 2)) h
    (baseObj NatLTModel (0 : ℕ)) (natLTEnv (lngnAstTerm (.u (.theta .x))) 0 3) Fin.elim0
  refine (choraEval_zero_iff_evalWith NatLTModel _ h _ _ _).2 ?_
  rw [wLngnTermF_eval NatLTModel (fun _ _ => False)
    (var 0) (var 1) (var 2) hc hd hl h _ _ _]
  refine ⟨lngnAstTerm (.u (.theta .x)), 0, 3, rfl, rfl, rfl, ?_⟩
  exact ⟨.u (.theta .x), rfl, rfl, rfl⟩

example : ChoraEval NatLTModel 0
    (lngnClosedLenLeF (var 0) (var 1))
    (lngnClosedLenLeF_wellScoped
      (wellScoped_var (d := 2) (by omega))
      (wellScoped_var (d := 2) (k := 1) (by omega)))
    (baseObj NatLTModel (0 : ℕ))
    (natLTEnv2 (lngnAst (.e .x .x)) 3) Fin.elim0 := by
  let hc : WellScopedChoraTerm 2 (var 0) = true := wellScoped_var (d := 2) (by omega)
  let hn : WellScopedChoraTerm 2 (var 1) = true :=
    wellScoped_var (d := 2) (k := 1) (by omega)
  let h : WellScopedChora 2 0 (lngnClosedLenLeF (var 0) (var 1)) = true :=
    lngnClosedLenLeF_wellScoped hc hn
  change ChoraEval NatLTModel 0 (lngnClosedLenLeF (var 0) (var 1)) h
    (baseObj NatLTModel (0 : ℕ)) (natLTEnv2 (lngnAst (.e .x .x)) 3) Fin.elim0
  refine (choraEval_zero_iff_evalWith NatLTModel _ h _ _ _).2 ?_
  have hE := (lngnClosedLenLeF_eval_nat NatLTModel (fun _ _ => False)
    (var 0) (var 1) hc hn h (baseObj NatLTModel (0 : ℕ))
    (natLTEnv2 (lngnAst (.e .x .x)) 3) Fin.elim0
    (lngnAst (.e .x .x)) 3 rfl rfl).2
  exact hE ⟨.e .x .x, rfl, rfl, by rw [lngnLen_e, encodeTerm_len_x]⟩

example : ¬ ChoraEval NatLTModel 0
    (lngnClosedLenLeF (var 0) (var 1))
    (lngnClosedLenLeF_wellScoped
      (wellScoped_var (d := 2) (by omega))
      (wellScoped_var (d := 2) (k := 1) (by omega)))
    (baseObj NatLTModel (0 : ℕ))
    (natLTEnv2 (lngnAst (.e .x .x)) 2) Fin.elim0 := by
  let hc : WellScopedChoraTerm 2 (var 0) = true := wellScoped_var (d := 2) (by omega)
  let hn : WellScopedChoraTerm 2 (var 1) = true :=
    wellScoped_var (d := 2) (k := 1) (by omega)
  let h : WellScopedChora 2 0 (lngnClosedLenLeF (var 0) (var 1)) = true :=
    lngnClosedLenLeF_wellScoped hc hn
  intro hE
  have hW := (choraEval_zero_iff_evalWith NatLTModel _ h _ _ _).1 hE
  have hEval := (lngnClosedLenLeF_eval_nat NatLTModel (fun _ _ => False)
    (var 0) (var 1) hc hn h (baseObj NatLTModel (0 : ℕ))
    (natLTEnv2 (lngnAst (.e .x .x)) 2) Fin.elim0
    (lngnAst (.e .x .x)) 2 rfl rfl).1 hW
  rcases hEval with ⟨φ, hws, hcast, hle⟩
  have hφ : φ = .e .x .x := lngnAst_injective hcast.symm
  subst hφ
  rw [lngnLen_e, encodeTerm_len_x] at hle
  omega

example : (lngnClosedLenLeF .x .x).len ≤ 10 ^ 8 := by
  have h := lngnClosedLenLeF_len_le .x .x
  have hx : (encodeChoraTerm .x).length = 1 := by simp [encodeChoraTerm]
  rw [hx] at h
  omega
