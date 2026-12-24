/-
Copyright (c) 2026 Project Chora. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Project Chora
-/
/-
Audit for Stage 3B-4.  Every author-declared public core symbol is
listed below for an axiom check.  The five regression probes follow.
-/
module

public import Chora

set_option linter.privateModule false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

private abbrev nL (n : ℕ) : NatLTModel.Carrier := n

/- LNGNRefEnv -/
#print axioms lngnEvalInTerm_mem_univCarrier
#print axioms envInUF
#print axioms isEnvOfDepthInUF
#print axioms IsEnvOfDepthInUSem
#print axioms envInUF_wellScoped
#print axioms envInUF_noTr
#print axioms envInUF_len_le
#print axioms isEnvOfDepthInUF_wellScoped
#print axioms isEnvOfDepthInUF_noTr
#print axioms isEnvOfDepthInUF_len_le
#print axioms envInUF_eval
#print axioms isEnvOfDepthInUF_eval
#print axioms isEnvOfDepthInUSem_iff
#print axioms wLngnTermAtF
#print axioms wLngnFormAtF
#print axioms wLngnFormSuccAtF
#print axioms lngnTagPairF
#print axioms wLngnTermAtF_wellScoped
#print axioms wLngnTermAtF_noTr
#print axioms wLngnTermAtF_len_le
#print axioms wLngnTermAtF_eval
#print axioms wLngnFormAtF_wellScoped
#print axioms wLngnFormAtF_noTr
#print axioms wLngnFormAtF_len_le
#print axioms wLngnFormAtF_eval
#print axioms wLngnFormSuccAtF_wellScoped
#print axioms wLngnFormSuccAtF_noTr
#print axioms wLngnFormSuccAtF_len_le
#print axioms wLngnFormSuccAtF_eval
#print axioms lngnTagPairF_wellScoped
#print axioms lngnTagPairF_noTr
#print axioms lngnTagPairF_len_le
#print axioms lngnTagPairF_eval

/- LNGNRefSatRecords -/
#print axioms RefTermSatSem
#print axioms RefFormSatSem
#print axioms refTermSatF
#print axioms refFormSatF
#print axioms refTermSatF_wellScoped
#print axioms refFormSatF_wellScoped
#print axioms refTermSatF_noTr
#print axioms refFormSatF_noTr
#print axioms refTermSatF_len_le
#print axioms refFormSatF_len_le

/- LNGNRefSatEval -/
#print axioms refTermSatF_eval
#print axioms refTermSatF_eval_nat
#print axioms refFormSatF_eval
#print axioms refFormSatF_eval_nat

/- LNGNRefSatSemDefs -/
#print axioms refU
#print axioms refGuard
#print axioms RefTermTruth
#print axioms RefFormTruth
#print axioms RefFieldTruth
#print axioms refSatMetaClass
#print axioms RefSatTermX
#print axioms RefSatTermB
#print axioms RefSatTermU
#print axioms RefSatTermTheta
#print axioms RefSatFormE
#print axioms RefSatFormM
#print axioms RefSatFormN
#print axioms RefSatFormC
#print axioms RefSatFormQ
#print axioms RefSatTermClosed
#print axioms RefSatFormClosed
#print axioms RefSatClosed
#print axioms refTermSatSem_refSatMetaClass_iff
#print axioms refFormSatSem_refSatMetaClass_iff

/- LNGNRefSatSem -/
#print axioms refSatClosed_refSatMetaClass
#print axioms refSat_term_iff
#print axioms refSat_form_iff

/- LNGNRefTermGuard -/
#print axioms refTermGuardF
#print axioms refTermGuardF_wellScoped
#print axioms refTermGuardF_noTr
#print axioms refTermGuardF_len_le
#print axioms refTermGuardF_eval
#print axioms univCarrierAtF_eval_exists
#print axioms refTermGuardF_eval_exists

/- LNGNRefSatTermClauses -/
#print axioms refSatTermXClauseF
#print axioms refSatTermBClauseF
#print axioms refTermUnaryRHSF
#print axioms refSatTermUnaryClauseF
#print axioms refSatTermClosedF
#print axioms refSatTermClosedF_wellScoped
#print axioms refSatTermClosedF_noTr
#print axioms refSatTermClosedF_len_le
#print axioms refSatTermClosedF_eval

/- LNGNRefSatFormClausesDefs -/
#print axioms refFormGuardF
#print axioms refFormGuardF_wellScoped
#print axioms refFormGuardF_noTr
#print axioms refFormGuardF_len_le
#print axioms refFormAtomRHSF
#print axioms refFormQRHSF
#print axioms refSatFormAtomClauseF
#print axioms refSatFormNClauseF
#print axioms refSatFormCClauseF
#print axioms refSatFormQClauseF
#print axioms refSatFormClosedF
#print axioms refSatClosedF
#print axioms refSatClosedF_noTr
#print axioms refSatClosedF_len_le
#print axioms refSatClosedF_wellScoped

/- LNGNRefSatFormEval -/
#print axioms refFormGuardF_eval
#print axioms refFormGuardF_eval_exists
#print axioms refSatClosedF_eval

/- LNGNRefSatFormClauses -/

/- LNGNRefStepCore -/
#print axioms refDefInAtSF
#print axioms refCandAtSF
#print axioms refStepAtSF
#print axioms refIterBaseRuleF
#print axioms refIterStepRuleF
#print axioms refIter10AtSF
#print axioms refDefInAtSF_wellScoped
#print axioms refCandAtSF_wellScoped
#print axioms refStepAtSF_wellScoped
#print axioms refIterBaseRuleF_wellScoped
#print axioms refIterStepRuleF_wellScoped
#print axioms refIter10AtSF_wellScoped
#print axioms refDefInAtSF_noTr
#print axioms refCandAtSF_noTr
#print axioms refStepAtSF_noTr
#print axioms refIterBaseRuleF_noTr
#print axioms refIterStepRuleF_noTr
#print axioms refIter10AtSF_noTr
#print axioms refDefInAtSF_len_le
#print axioms refCandAtSF_len_le
#print axioms refStepAtSF_len_le
#print axioms refIterBaseRuleF_len_le
#print axioms refIterStepRuleF_len_le
#print axioms refIter10AtSF_len_le

/- LNGNRefStepCoreEval -/
#print axioms refDefInAtSF_eval_code
#print axioms refCandAtSF_eval_nat
#print axioms refStepAtSF_eval_nat
#print axioms refIterBaseRuleF_eval_iff
#print axioms refIterStepRuleF_eval_iff
#print axioms refIter10AtSF_eval_x

/- LNGNRefStepDef -/
#print axioms refLngnFormula
#print axioms refLngnFormula_unaryClosed
#print axioms refLngnFormula_noTr
#print axioms refLngnFormula_len_le
#print axioms refLngnFormula_name

/- LNGNRefDomination -/
#print axioms universal_lngn_ref_domination
#print axioms universal_lngn_exactSum_domination
#print axioms universal_lngn_code_domination

/-! Regression probes -/

example : UnaryClosed refLngnFormula = true := refLngnFormula_unaryClosed
example : noTr refLngnFormula = true := refLngnFormula_noTr
example : refLngnFormula.len ≤ 10 ^ 100 := refLngnFormula_len_le
example : ∀ (M : LNGNAdmissibleModel.{0}) (hM : CoherentLNGNModel M),
    ReferenceLNGN_ExactSum M < ChoraEngine M.toUniverseModel (10 ^ 100) ∧
      ReferenceLNGN M < ChoraEngine M.toUniverseModel (10 ^ 100) := by
  intro M hM
  exact ⟨universal_lngn_exactSum_domination M hM, universal_lngn_ref_domination M hM⟩

private def auditEnv25 : Fin 2 → NatLTModel.Carrier :=
  fun i => if i = 0 then nL 2 else nL 5

private def auditEnv12 : Fin 2 → NatLTModel.Carrier :=
  fun i => if i = 0 then nL 2 else nL 12

private def auditEnv3Of (env : Fin 2 → NatLTModel.Carrier) :
    Fin 3 → HigherObj NatLTModel.Carrier :=
  choraPushEnv (envObj NatLTModel env)
    (choraPushEnv (baseObj NatLTModel (nL 2))
      (choraPushEnv (baseObj NatLTModel (nL 10)) Fin.elim0))

private theorem audit_env25_sem :
    IsEnvOfDepthInUSem NatLTModel (envObj NatLTModel auditEnv25) 2 (nL 10) := by
  rw [isEnvOfDepthInUSem_iff]
  refine ⟨rfl, isLayer12Like_envObj NatLTModel _, ?_⟩
  refine ⟨auditEnv25, envMatchesExact_envObj NatLTModel _, ?_⟩
  intro j
  have hj : j = 0 ∨ j = 1 := by
    have hv : j.val = 0 ∨ j.val = 1 := by
      have hlt := j.isLt
      omega
    rcases hv with h | h
    · left; exact Fin.ext h
    · right; exact Fin.ext h
  rcases hj with rfl | rfl
  · change (2 : ℕ) < 10
    omega
  · change (5 : ℕ) < 10
    omega

private theorem audit_env12_sem :
    ¬ IsEnvOfDepthInUSem NatLTModel (envObj NatLTModel auditEnv12) 2 (nL 10) := by
  intro h
  rw [isEnvOfDepthInUSem_iff] at h
  rcases h with ⟨_, _, env, hmatch, hlt⟩
  have hlook : EnvLookupSem NatLTModel (envObj NatLTModel auditEnv12) 1 (nL 12) :=
    ((envMatchesExact_envObj NatLTModel auditEnv12) 1 (nL 12)).2 ⟨by omega, rfl⟩
  rcases (hmatch 1 (nL 12)).1 hlook with ⟨h1, heq⟩
  have hm := hlt ⟨1, h1⟩
  have h12 : NatLTModel.mem (nL 12) (nL 10) := by
    simpa [heq] using hm
  change (12 : ℕ) < 10 at h12
  omega

private theorem audit_env25_eval :
    ChoraEvalWith NatLTModel (fun _ _ => False)
      (isEnvOfDepthInUF (var 0) (var 1) (var 2))
      (isEnvOfDepthInUF_wellScoped (d := 3)
        (wellScoped_var (d := 3) (by omega))
        (wellScoped_var (d := 3) (k := 1) (by omega))
        (wellScoped_var (d := 3) (k := 2) (by omega)))
      (baseObj NatLTModel (nL 0)) (auditEnv3Of auditEnv25) Fin.elim0 := by
  apply (isEnvOfDepthInUF_eval NatLTModel (fun _ _ => False) (var 0) (var 1) (var 2)
    (wellScoped_var (d := 3) (by omega))
    (wellScoped_var (d := 3) (k := 1) (by omega))
    (wellScoped_var (d := 3) (k := 2) (by omega)) _ _ _ Fin.elim0).2
  refine ⟨2, nL 10, ?_, ?_, ?_⟩
  · simp [auditEnv3Of, choraEvalTerm_var_zero, choraEvalTerm_var_succ_auto, nL]
    rfl
  · simp [auditEnv3Of, choraEvalTerm_var_zero, choraEvalTerm_var_succ_auto, nL]
  · simpa [auditEnv3Of, choraEvalTerm_var_zero] using audit_env25_sem

private theorem audit_env12_eval :
    ¬ ChoraEvalWith NatLTModel (fun _ _ => False)
      (isEnvOfDepthInUF (var 0) (var 1) (var 2))
      (isEnvOfDepthInUF_wellScoped (d := 3)
        (wellScoped_var (d := 3) (by omega))
        (wellScoped_var (d := 3) (k := 1) (by omega))
        (wellScoped_var (d := 3) (k := 2) (by omega)))
      (baseObj NatLTModel (nL 0)) (auditEnv3Of auditEnv12) Fin.elim0 := by
  intro hE
  rcases (isEnvOfDepthInUF_eval NatLTModel (fun _ _ => False) (var 0) (var 1) (var 2)
    (wellScoped_var (d := 3) (by omega))
    (wellScoped_var (d := 3) (k := 1) (by omega))
    (wellScoped_var (d := 3) (k := 2) (by omega)) _ _ _ Fin.elim0).1 hE with
    ⟨dv, uv, hdv, huv, hsem⟩
  have hdv2 : dv = 2 := by
    have hv : ChoraEvalTerm NatLTModel (var 1)
        (wellScoped_var (d := 3) (k := 1) (by omega)) (baseObj NatLTModel (nL 0))
        (auditEnv3Of auditEnv12) = baseObj NatLTModel (NatLTModel.natEmbed 2) := by
      simp [auditEnv3Of, choraEvalTerm_var_zero, choraEvalTerm_var_succ_auto]
      rfl
    have hEq : baseObj NatLTModel (NatLTModel.natEmbed dv) =
        baseObj NatLTModel (NatLTModel.natEmbed 2) := by
      simpa using hdv.symm.trans hv
    have := baseObj_injective NatLTModel hEq
    simpa [NatLTModel] using this
  have huv10 : uv = nL 10 := by
    have hv : ChoraEvalTerm NatLTModel (var 2)
        (wellScoped_var (d := 3) (k := 2) (by omega)) (baseObj NatLTModel (nL 0))
        (auditEnv3Of auditEnv12) = baseObj NatLTModel (nL 10) := by
      simp [auditEnv3Of, choraEvalTerm_var_zero, choraEvalTerm_var_succ_auto]
    have hEq : baseObj NatLTModel uv = baseObj NatLTModel (nL 10) := by
      simpa using huv.symm.trans hv
    simpa using baseObj_injective NatLTModel hEq
  subst dv
  subst uv
  have hsem' : IsEnvOfDepthInUSem NatLTModel (envObj NatLTModel auditEnv12) 2 (nL 10) := by
    simpa [auditEnv3Of, choraEvalTerm_var_zero] using hsem
  exact audit_env12_sem hsem'
