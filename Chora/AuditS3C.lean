/-
Copyright (c) 2026 Project Chora. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Project Chora
-/
/-
Audit for Stage 3C.  Every author-declared public core symbol from the new
modules (including linear split modules) is listed below for an axiom check.
The five NatLTModel regression probes follow.
-/
module

public import Chora

set_option linter.privateModule false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

/- BinNatDef.lean -/
#print axioms natBits
#print axioms bitsVal
#print axioms binNatFromBits
#print axioms binNatF
#print axioms bitsVal_natBits
#print axioms natBits_length_le
#print axioms binNatF_wellScoped
#print axioms binNatF_noTr
#print axioms binNatF_len_le
#print axioms binNatF_len_le_div_eight
#print axioms binNatF_eval
/- ChoraAstCode.lean -/
#print axioms choraTermOfNat
#print axioms astNatTerm_choraTermOfNat
#print axioms choraTermOfNat_astNatTerm
#print axioms wellScopedChoraTerm_choraTermOfNat_iff
#print axioms encodeChoraTerm_len_choraTermOfNat
#print axioms choraTermLen
#print axioms choraTermLen_eq
#print axioms choraLen_e
#print axioms choraLen_m
#print axioms choraLen_u
#print axioms choraLen_h
#print axioms choraLen_cMem
#print axioms choraLen_tr
#print axioms choraLen_n
#print axioms choraLen_c
#print axioms choraLen_q
#print axioms choraLen_qClass
#print axioms choraTermOkF
#print axioms choraTermOkF_wellScoped
#print axioms choraTermOkF_noTr
#print axioms choraTermOkF_len_le
#print axioms addSuccF
#print axioms addSuccF_wellScoped
#print axioms addSuccF_noTr
#print axioms addSuccF_len_le
#print axioms pairTaggedVarF
#print axioms pairTaggedVarF_wellScoped
#print axioms pairTaggedVarF_noTr
#print axioms pairTaggedVarF_len_le
#print axioms choraTagPairF
#print axioms choraTagPairF_wellScoped
#print axioms choraTagPairF_noTr
#print axioms choraTagPairF_len_le
#print axioms choraCode4MemF
#print axioms choraCode4MemF_wellScoped
#print axioms choraCode4MemF_noTr
#print axioms choraCode4MemF_len_le
#print axioms stdNatF_eval_nat_true
#print axioms zeroF_eval_nat_eq
#print axioms constNatF_eval_nat_eq
#print axioms natLeF_eval_nat_rewrite
#print axioms succF_eval_nat_rewrite
#print axioms andF_eval_canonical
#print axioms orF_eval_canonical
#print axioms notF_eval_canonical
#print axioms addSuccF_eval
#print axioms pairTaggedVarF_eval
#print axioms choraTagPairF_eval
#print axioms choraCode4MemF_eval
#print axioms choraTermOkF_eval_nat
#print axioms choraTermOkF_eval
#print axioms choraTermOkF_eval_nat_exists
/- ChoraFormRulesAtomBase.lean -/
#print axioms choraFormBinAnteF
#print axioms choraFormBinConseqF
#print axioms choraFormCMemAnteF
#print axioms choraFormCMemConseqF
#print axioms choraFormRuleBinTermF
#print axioms choraFormRuleCMemF
#print axioms choraFormRuleBinTermF_wellScoped
#print axioms choraFormRuleCMemF_wellScoped
#print axioms choraFormRuleBinTermF_noTr
#print axioms choraFormRuleCMemF_noTr
#print axioms choraFormRuleBinTermF_len_le
#print axioms choraFormRuleCMemF_len_le
#print axioms ChoraFormClosedBinTerm
#print axioms ChoraFormClosedCMem
#print axioms choraFormBinAnte_eval
#print axioms choraFormCMemAnte_eval
#print axioms choraEvalTerm_var_two_pushes
#print axioms choraEvalTerm_var_three_pushes
/- ChoraFormRulesAtomConseqFwd.lean -/
#print axioms choraFormBinConseqF_eval_forward
/- ChoraFormRulesAtomConseqRev.lean -/
#print axioms choraFormBinConseqF_eval_reverse
/- ChoraFormRulesAtomCMemConseqFwd.lean -/
#print axioms choraFormCMemConseqF_eval_forward
/- ChoraFormRulesAtomCMemConseqRev.lean -/
#print axioms choraFormCMemConseqF_eval_reverse
/- ChoraFormRulesAtomBinEval.lean -/
#print axioms choraFormRuleBinTermF_eval
/- ChoraFormRulesAtomCMemEval.lean -/
#print axioms choraFormRuleCMemF_eval
/- ChoraFormRulesCompBase.lean -/
#print axioms choraFormRuleNF
#print axioms choraFormRuleCF
#print axioms choraFormRuleQF
#print axioms choraFormRuleQClassF
#print axioms choraFormRuleNF_wellScoped
#print axioms choraFormRuleCF_wellScoped
#print axioms choraFormRuleQF_wellScoped
#print axioms choraFormRuleQClassF_wellScoped
#print axioms choraFormRuleNF_noTr
#print axioms choraFormRuleCF_noTr
#print axioms choraFormRuleQF_noTr
#print axioms choraFormRuleQClassF_noTr
#print axioms choraFormRuleNF_len_le
#print axioms choraFormRuleCF_len_le
#print axioms choraFormRuleQF_len_le
#print axioms choraFormRuleQClassF_len_le
#print axioms ChoraFormClosedN
#print axioms ChoraFormClosedC
#print axioms ChoraFormClosedQ
#print axioms ChoraFormClosedQClass
#print axioms ChoraFormClosed
/- ChoraFormRulesCompNConseqFwd.lean -/
#print axioms choraFormNConseq_eval_forward
/- ChoraFormRulesCompNConseqRev.lean -/
#print axioms choraFormNConseq_eval_reverse
/- ChoraFormRulesCompN.lean -/
#print axioms choraFormRuleNF_eval
/- ChoraFormRulesCompTagConseqFwd.lean -/
#print axioms choraFormTagConseq_eval_forward
/- ChoraFormRulesCompTagConseqRev.lean -/
#print axioms choraFormTagConseq_eval_reverse
/- ChoraFormRulesCompCConseqFwd.lean -/
#print axioms choraFormCConseq_eval_forward
/- ChoraFormRulesCompCConseqRev.lean -/
#print axioms choraFormCConseq_eval_reverse
/- ChoraFormRulesCompC.lean -/
#print axioms choraFormRuleCF_eval
/- ChoraFormRulesCompQ.lean -/
#print axioms choraFormRuleQF_eval
/- ChoraFormRulesCompQClass.lean -/
#print axioms choraFormRuleQClassF_eval
/- ChoraAstLenDefs.lean -/
#print axioms wChoraFormF
#print axioms choraClosedLenLeF
#print axioms wChoraFormF_wellScoped
#print axioms wChoraFormF_noTr
#print axioms wChoraFormF_len_le
#print axioms choraClosedLenLeF_wellScoped
#print axioms choraClosedLenLeF_noTr
#print axioms choraClosedLenLeF_len_le
#print axioms choraClosedLenLeF_len_le_budget
/- ChoraAstLenSem.lean -/
#print axioms goodChoraFormS
#print axioms goodChoraFormS_mem_iff
#print axioms goodChoraFormS_closed
#print axioms choraForm_closed_mem
/- ChoraAstLenEval.lean -/
#print axioms wChoraFormF_eval
#print axioms wChoraFormF_eval_nat
/- ChoraAstLenClosedEval.lean -/
#print axioms choraClosedLenLeF_eval
#print axioms choraClosedLenLeF_eval_nat

private abbrev nL (n : ℕ) : NatLTModel.Carrier := n

private def auditEnv1 (a : ℕ) : Fin 1 → HigherObj NatLTModel.Carrier :=
  choraPushEnv (baseObj NatLTModel (nL a)) Fin.elim0

private def auditEnv2 (a b : ℕ) : Fin 2 → HigherObj NatLTModel.Carrier :=
  choraPushEnv (baseObj NatLTModel (nL a))
    (choraPushEnv (baseObj NatLTModel (nL b)) Fin.elim0)

private def auditEnv4 (a b c d : ℕ) : Fin 4 → HigherObj NatLTModel.Carrier :=
  choraPushEnv (baseObj NatLTModel (nL a))
    (choraPushEnv (baseObj NatLTModel (nL b))
      (choraPushEnv (baseObj NatLTModel (nL c))
        (choraPushEnv (baseObj NatLTModel (nL d)) Fin.elim0)))

private theorem binWell (n : ℕ) :
    WellScopedChora 1 0 (binNatF n (var 0)) = true :=
  binNatF_wellScoped (cd := 0) (d := 1) (wellScoped_var (d := 1) (by omega))

private theorem binVarEval (a : ℕ) :
    ChoraEvalTerm NatLTModel (var 0) (wellScoped_var (d := 1) (by omega))
      (baseObj NatLTModel (nL 0)) (auditEnv1 a) =
        baseObj NatLTModel (NatLTModel.natEmbed a) := by
  simp only [auditEnv1, choraEvalTerm_var_zero]
  rfl

private theorem binHit_iff (n a : ℕ) :
    ChoraEvalWith NatLTModel (fun _ _ => False) (binNatF n (var 0)) (binWell n)
      (baseObj NatLTModel (nL 0)) (auditEnv1 a) Fin.elim0 ↔ n = a := by
  rw [binNatF_eval NatLTModel (fun _ _ => False) n (var 0)
    (wellScoped_var (d := 1) (by omega)) (binWell n)
    (baseObj NatLTModel (nL 0)) (auditEnv1 a) Fin.elim0]
  rw [binVarEval a]
  constructor
  · intro h
    exact (NatLTModel.natEmbed_inj (baseObj_injective NatLTModel h)).symm
  · intro h
    rw [h]

private theorem formWell :
    WellScopedChora 4 0
      (wChoraFormF (var 0) (var 1) (var 2) (var 3)) = true :=
  wChoraFormF_wellScoped
    (wellScoped_var (d := 4) (by omega))
    (wellScoped_var (d := 4) (k := 1) (by omega))
    (wellScoped_var (d := 4) (k := 2) (by omega))
    (wellScoped_var (d := 4) (k := 3) (by omega))

private theorem formVarEval0 (a b c d : ℕ) :
    ChoraEvalTerm NatLTModel (var 0) (wellScoped_var (d := 4) (by omega))
      (baseObj NatLTModel (nL 0)) (auditEnv4 a b c d) =
        baseObj NatLTModel (NatLTModel.natEmbed a) := by
  simp only [auditEnv4, choraEvalTerm_var_zero]
  rfl

private theorem formVarEval1 (a b c d : ℕ) :
    ChoraEvalTerm NatLTModel (var 1) (wellScoped_var (d := 4) (k := 1) (by omega))
      (baseObj NatLTModel (nL 0)) (auditEnv4 a b c d) =
        baseObj NatLTModel (NatLTModel.natEmbed b) := by
  simp only [auditEnv4, choraEvalTerm_var_zero, choraEvalTerm_var_succ_auto]
  rfl

private theorem formVarEval2 (a b c d : ℕ) :
    ChoraEvalTerm NatLTModel (var 2) (wellScoped_var (d := 4) (k := 2) (by omega))
      (baseObj NatLTModel (nL 0)) (auditEnv4 a b c d) =
        baseObj NatLTModel (NatLTModel.natEmbed c) := by
  simp only [auditEnv4, choraEvalTerm_var_zero, choraEvalTerm_var_succ_auto]
  rfl

private theorem formVarEval3 (a b c d : ℕ) :
    ChoraEvalTerm NatLTModel (var 3) (wellScoped_var (d := 4) (k := 3) (by omega))
      (baseObj NatLTModel (nL 0)) (auditEnv4 a b c d) =
        baseObj NatLTModel (NatLTModel.natEmbed d) := by
  simp only [auditEnv4, choraEvalTerm_var_zero, choraEvalTerm_var_succ_auto]
  rfl

private theorem formAccept :
    ChoraEvalWith NatLTModel (fun _ _ => False)
      (wChoraFormF (var 0) (var 1) (var 2) (var 3)) formWell
      (baseObj NatLTModel (nL 0))
      (auditEnv4 (astNat (.cMem .z .x)) 0 1 3) Fin.elim0 := by
  apply (wChoraFormF_eval_nat NatLTModel (fun _ _ => False)
    (var 0) (var 1) (var 2) (var 3)
    (wellScoped_var (d := 4) (by omega))
    (wellScoped_var (d := 4) (k := 1) (by omega))
    (wellScoped_var (d := 4) (k := 2) (by omega))
    (wellScoped_var (d := 4) (k := 3) (by omega))
    formWell (baseObj NatLTModel (nL 0))
    (auditEnv4 (astNat (.cMem .z .x)) 0 1 3) Fin.elim0
    (astNat (.cMem .z .x)) 0 1 3
    (formVarEval0 _ _ _ _) (formVarEval1 _ _ _ _)
    (formVarEval2 _ _ _ _) (formVarEval3 _ _ _ _)).2
  refine ⟨.cMem .z .x, ?_, rfl, rfl⟩
  decide

private theorem formReject :
    ¬ ChoraEvalWith NatLTModel (fun _ _ => False)
      (wChoraFormF (var 0) (var 1) (var 2) (var 3)) formWell
      (baseObj NatLTModel (nL 0))
      (auditEnv4 (astNat (.cMem .z .x)) 0 0 3) Fin.elim0 := by
  intro hE
  rcases (wChoraFormF_eval_nat NatLTModel (fun _ _ => False)
    (var 0) (var 1) (var 2) (var 3)
    (wellScoped_var (d := 4) (by omega))
    (wellScoped_var (d := 4) (k := 1) (by omega))
    (wellScoped_var (d := 4) (k := 2) (by omega))
    (wellScoped_var (d := 4) (k := 3) (by omega))
    formWell (baseObj NatLTModel (nL 0))
    (auditEnv4 (astNat (.cMem .z .x)) 0 0 3) Fin.elim0
    (astNat (.cMem .z .x)) 0 0 3
    (formVarEval0 _ _ _ _) (formVarEval1 _ _ _ _)
    (formVarEval2 _ _ _ _) (formVarEval3 _ _ _ _)).1 hE with
    ⟨φ, hws, hcast, hlen⟩
  have hφ : φ = .cMem .z .x := by
    apply astNat_injective
    exact hcast.symm
  rw [hφ] at hws
  have hfalse : WellScopedChora 0 0 (.cMem .z .x) = false := by decide
  rw [hfalse] at hws
  contradiction

private theorem closedWell :
    WellScopedChora 2 0 (choraClosedLenLeF (var 0) (var 1)) = true :=
  choraClosedLenLeF_wellScoped
    (wellScoped_var (d := 2) (by omega))
    (wellScoped_var (d := 2) (k := 1) (by omega))

private theorem closedVarEval0 (a b : ℕ) :
    ChoraEvalTerm NatLTModel (var 0) (wellScoped_var (d := 2) (by omega))
      (baseObj NatLTModel (nL 0)) (auditEnv2 a b) =
        baseObj NatLTModel (NatLTModel.natEmbed a) := by
  simp only [auditEnv2, choraEvalTerm_var_zero]
  rfl

private theorem closedVarEval1 (a b : ℕ) :
    ChoraEvalTerm NatLTModel (var 1) (wellScoped_var (d := 2) (k := 1) (by omega))
      (baseObj NatLTModel (nL 0)) (auditEnv2 a b) =
        baseObj NatLTModel (NatLTModel.natEmbed b) := by
  simp only [auditEnv2, choraEvalTerm_var_zero, choraEvalTerm_var_succ_auto]
  rfl

private theorem closedAccept :
    ChoraEvalWith NatLTModel (fun _ _ => False)
      (choraClosedLenLeF (var 0) (var 1)) closedWell
      (baseObj NatLTModel (nL 0))
      (auditEnv2 (astNat (.tr .x .x)) 3) Fin.elim0 := by
  apply (choraClosedLenLeF_eval_nat NatLTModel (fun _ _ => False)
    (var 0) (var 1)
    (wellScoped_var (d := 2) (by omega))
    (wellScoped_var (d := 2) (k := 1) (by omega))
    closedWell (baseObj NatLTModel (nL 0))
    (auditEnv2 (astNat (.tr .x .x)) 3) Fin.elim0
    (astNat (.tr .x .x)) 3
    (closedVarEval0 _ _) (closedVarEval1 _ _)).2
  refine ⟨.tr .x .x, ?_, rfl, ?_⟩
  · decide
  · decide

private theorem closedReject :
    ¬ ChoraEvalWith NatLTModel (fun _ _ => False)
      (choraClosedLenLeF (var 0) (var 1)) closedWell
      (baseObj NatLTModel (nL 0))
      (auditEnv2 (astNat (.tr .x .x)) 2) Fin.elim0 := by
  intro hE
  rcases (choraClosedLenLeF_eval_nat NatLTModel (fun _ _ => False)
    (var 0) (var 1)
    (wellScoped_var (d := 2) (by omega))
    (wellScoped_var (d := 2) (k := 1) (by omega))
    closedWell (baseObj NatLTModel (nL 0))
    (auditEnv2 (astNat (.tr .x .x)) 2) Fin.elim0
    (astNat (.tr .x .x)) 2
    (closedVarEval0 _ _) (closedVarEval1 _ _)).1 hE with
    ⟨φ, hws, hcast, hlen⟩
  have hφ : φ = .tr .x .x := by
    apply astNat_injective
    exact hcast.symm
  rw [hφ] at hlen
  have hlen3 : (ChoraFormula.tr .x .x).len = 3 := by decide
  rw [hlen3] at hlen
  omega

example :
    ChoraEvalWith NatLTModel (fun _ _ => False)
      (binNatF 0 (var 0)) (binWell 0)
      (baseObj NatLTModel (nL 0)) (auditEnv1 0) Fin.elim0 ∧
    ChoraEvalWith NatLTModel (fun _ _ => False)
      (binNatF 42 (var 0)) (binWell 42)
      (baseObj NatLTModel (nL 0)) (auditEnv1 42) Fin.elim0 ∧
    ¬ ChoraEvalWith NatLTModel (fun _ _ => False)
      (binNatF 41 (var 0)) (binWell 41)
      (baseObj NatLTModel (nL 0)) (auditEnv1 42) Fin.elim0 := by
  constructor
  · exact (binHit_iff 0 0).2 rfl
  constructor
  · exact (binHit_iff 42 42).2 rfl
  · intro hE
    have h := (binHit_iff 41 42).1 hE
    omega

example :
    (binNatF (10 ^ 10) (var 0)).len ≤ (10 ^ 10) / 8 := by
  apply binNatF_len_le_div_eight le_rfl
  rw [var_len 0]
  omega

example :
    ChoraEvalWith NatLTModel (fun _ _ => False)
      (wChoraFormF (var 0) (var 1) (var 2) (var 3)) formWell
      (baseObj NatLTModel (nL 0))
      (auditEnv4 (astNat (.cMem .z .x)) 0 1 3) Fin.elim0 ∧
    ¬ ChoraEvalWith NatLTModel (fun _ _ => False)
      (wChoraFormF (var 0) (var 1) (var 2) (var 3)) formWell
      (baseObj NatLTModel (nL 0))
      (auditEnv4 (astNat (.cMem .z .x)) 0 0 3) Fin.elim0 :=
  ⟨formAccept, formReject⟩

example :
    ChoraEvalWith NatLTModel (fun _ _ => False)
      (choraClosedLenLeF (var 0) (var 1)) closedWell
      (baseObj NatLTModel (nL 0))
      (auditEnv2 (astNat (.tr .x .x)) 3) Fin.elim0 ∧
    ¬ ChoraEvalWith NatLTModel (fun _ _ => False)
      (choraClosedLenLeF (var 0) (var 1)) closedWell
      (baseObj NatLTModel (nL 0))
      (auditEnv2 (astNat (.tr .x .x)) 2) Fin.elim0 :=
  ⟨closedAccept, closedReject⟩

example :
    (choraClosedLenLeF (var 0) (var 1)).len ≤ 10 ^ 9 := by
  apply choraClosedLenLeF_len_le_budget
  · rw [var_len 0]
    omega
  · rw [var_len 1]
    omega
