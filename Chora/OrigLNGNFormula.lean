/-
Copyright (c) 2026 Project Chora. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Project Chora
-/
module
public import Chora.OrigSatClosedFwd
public import Chora.OrigSatClosedBridge
public import Chora.OrigIter10AuxIterEval
public import Chora.OrigIter10AuxLen
public import Chora.ChoraCDLift
public import Chora.ChoraEngine
/-!
# A Chora formula naming the original LNGN step sum

The closed formula `origLngnFormula` is the class-existential closure of the
original satisfaction closure together with the ten-fold step iteration over
`hyper10`.  Its forward direction recovers the original semantic closure from
an arbitrary class environment; its reverse direction instantiates the two
canonical satisfaction classes.
-/ 
set_option linter.style.longLine false
set_option linter.unusedSimpArgs false
set_option linter.style.multiGoal false
set_option linter.style.numericProjections false
set_option linter.longDeclaration false
set_option linter.unusedVariables false
@[expose] public section

theorem origSatClosedF_true_ws :
    WellScopedChora 0 2 (origSatClosedF.{1} true) = true := by
  have h := origSatClosedF_wellScoped.{1} true
  change WellScopedChora 0 2 (origSatClosedF.{1} true) = true at h
  exact h

theorem origSatClosedF_false_ws :
    WellScopedChora 0 1 (origSatClosedF.{1} false) = true := by
  have h := origSatClosedF_wellScoped.{1} false
  change WellScopedChora 0 1 (origSatClosedF.{1} false) = true at h
  exact h

/-- Inner existential: the theta-enabled closure and the iteration result. -/ 
noncomputable def origLngnInnerF : ChoraFormula :=
  existsClassF
    (andF (origSatClosedF.{1} true)
      (andF (stdNatF .x) (origIter10FromHyper10SF.{1} .x)))

/-- The closed formula naming `OrigLNGN h`. -/ 
noncomputable def origLngnFormula : ChoraFormula :=
  existsClassF (andF (origSatClosedF.{1} false) origLngnInnerF)

theorem origLngnInnerF_ws1 : WellScopedChora 0 1 origLngnInnerF = true := by
  unfold origLngnInnerF
  apply existsClassF_wellScoped
  apply andF_wellScoped
  · exact origSatClosedF_true_ws
  · apply andF_wellScoped
    · exact wellScopedChora_mono_cd (Nat.zero_le 2)
        (stdNatF_wellScoped (d := 0) (t := .x) rfl)
    · exact origIter10FromHyper10SF_wellScoped (d := 0) (cd := 2) (by decide) (by rfl)

theorem origLngnInnerF_noTr : noTr origLngnInnerF = true := by
  unfold origLngnInnerF
  apply existsClassF_noTr
  apply andF_noTr
  · exact origSatClosedF_noTr true
  · apply andF_noTr
    · exact stdNatF_noTr .x
    · exact origIter10FromHyper10SF_noTr .x

theorem origLngnFormula_unaryClosed : UnaryClosed origLngnFormula = true := by
  unfold origLngnFormula UnaryClosed
  apply existsClassF_wellScoped
  apply andF_wellScoped
  · exact origSatClosedF_false_ws
  · exact origLngnInnerF_ws1

theorem origLngnFormula_noTr : noTr origLngnFormula = true := by
  unfold origLngnFormula
  apply existsClassF_noTr
  apply andF_noTr
  · exact origSatClosedF_noTr false
  · exact origLngnInnerF_noTr

theorem origLngnFormula_len_le : origLngnFormula.len ≤ 10 ^ 100 := by
  have hfalse : (origSatClosedF.{1} false).len ≤ 10 ^ 85 := origSatClosedF_len_le false
  have htrue : (origSatClosedF.{1} true).len ≤ 10 ^ 85 := origSatClosedF_len_le true
  have hstd0 : (stdNatF .x).len ≤ 40 * (encodeChoraTerm ChoraTerm.x).length + 1400 :=
    stdNatF_len_le .x
  have hstd : (stdNatF .x).len ≤ 1440 := by
    rw [encodeChoraTerm_len_x] at hstd0
    omega
  have hiter0 := origIter10FromHyper10SF_len_le (res := .x)
  have hiter : (origIter10FromHyper10SF.{1} .x).len ≤ 12 * 10 ^ 85 := by
    rw [encodeChoraTerm_len_x] at hiter0
    omega
  unfold origLngnFormula origLngnInnerF
  simp only [existsClassF_len, andF_len]
  omega

/-- Evaluation of `origLngnFormula` at an arbitrary truth predicate. -/ 
theorem origLngnFormula_eval {h : ∃ κ : Ordinal.{0}, TI κ}
    {M : LNGNAdmissibleModel.{1}} (hDom : OrigDomModel h M)
    (trPred : HigherObj M.Carrier → HigherObj M.Carrier → Prop)
    (a : HigherObj M.Carrier) :
    ChoraEvalWith M.toUniverseModel trPred origLngnFormula origLngnFormula_unaryClosed
        a Fin.elim0 Fin.elim0 ↔
      a = baseObj M.toUniverseModel (M.natEmbed (OrigLNGN h)) := by
  have htrueWS : WellScopedChora 0 2 (origSatClosedF.{1} true) = true :=
    origSatClosedF_true_ws
  have hstdWS : WellScopedChora 0 2 (stdNatF .x) = true :=
    wellScopedChora_mono_cd (Nat.zero_le 2)
      (stdNatF_wellScoped (d := 0) (t := .x) rfl)
  have hiterWS : WellScopedChora 0 2 (origIter10FromHyper10SF.{1} .x) = true :=
    origIter10FromHyper10SF_wellScoped (d := 0) (cd := 2) (by decide) (by rfl)
  have handWS : WellScopedChora 0 2
      (andF (stdNatF .x) (origIter10FromHyper10SF.{1} .x)) = true :=
    andF_wellScoped hstdWS hiterWS
  have hinnerBodyWS : WellScopedChora 0 2
      (andF (origSatClosedF.{1} true)
        (andF (stdNatF .x) (origIter10FromHyper10SF.{1} .x))) = true :=
    andF_wellScoped htrueWS handWS
  have hinnerWS : WellScopedChora 0 1 origLngnInnerF = true := by
    unfold origLngnInnerF
    exact existsClassF_wellScoped hinnerBodyWS
  have houterBodyWS : WellScopedChora 0 1
      (andF (origSatClosedF.{1} false) origLngnInnerF) = true :=
    andF_wellScoped origSatClosedF_false_ws hinnerWS
  have hcd : 0 < 2 := by decide
  have hout : WellScopedChora 0 0
      (existsClassF (andF (origSatClosedF.{1} false) origLngnInnerF)) = true :=
    origLngnFormula_unaryClosed
  change ChoraEvalWith M.toUniverseModel trPred
      (existsClassF (andF (origSatClosedF.{1} false) origLngnInnerF)) hout
      a Fin.elim0 Fin.elim0 ↔ a = baseObj M.toUniverseModel (M.natEmbed (OrigLNGN h))
  rw [existsClassF_eval M.toUniverseModel trPred _ hout a Fin.elim0 Fin.elim0]
  constructor
  · rintro ⟨Sminus, H⟩
    rw [andF_eval_canon M.toUniverseModel trPred (origSatClosedF.{1} false) origLngnInnerF
      hout origSatClosedF_false_ws hinnerWS
      a Fin.elim0 (choraPushEnv Sminus Fin.elim0)] at H
    rcases H with ⟨hCS, Hinner⟩
    have hSm : OrigSatClosedInU hDom false Sminus Sminus := by
      exact origSatClosedInU_of_eval_false_any hDom trPred a
        (choraPushEnv Sminus Fin.elim0) hCS
    unfold origLngnInnerF at Hinner
    rw [existsClassF_eval M.toUniverseModel trPred _ hinnerWS a Fin.elim0
      (choraPushEnv Sminus Fin.elim0)] at Hinner
    rcases Hinner with ⟨Splus, H⟩
    rw [andF_eval_canon M.toUniverseModel trPred (origSatClosedF.{1} true)
      (andF (stdNatF .x) (origIter10FromHyper10SF.{1} .x)) hinnerWS htrueWS handWS
      a Fin.elim0 (choraPushEnv Splus (choraPushEnv Sminus Fin.elim0))] at H
    rcases H with ⟨hCT, Hand⟩
    rw [andF_eval_canon M.toUniverseModel trPred (stdNatF .x)
      (origIter10FromHyper10SF.{1} .x) handWS hstdWS hiterWS
      a Fin.elim0 (choraPushEnv Splus (choraPushEnv Sminus Fin.elim0))] at Hand
    rcases Hand with ⟨hStd, hIter⟩
    have hSp : OrigSatClosedInU hDom true Sminus Splus := by
      exact origSatClosedInU_of_eval_true_any hDom trPred a
        (choraPushEnv Splus (choraPushEnv Sminus Fin.elim0)) hSm hCT
    rcases (origStdNatF_eval_cd M.toUniverseModel trPred ChoraTerm.x hstdWS rfl
      a Fin.elim0 (choraPushEnv Splus (choraPushEnv Sminus Fin.elim0))).1 hStd with
      ⟨rv, hrv⟩
    have harv : a = baseObj M.toUniverseModel (M.natEmbed rv) := by
      exact hrv
    have hrvEq : rv = OrigLNGN h :=
      (origIter10FromHyper10SF_eval_nat M hDom trPred hcd .x rfl hiterWS a Fin.elim0
        (choraPushEnv Splus (choraPushEnv Sminus Fin.elim0)) Sminus
        (by simpa only [choraPushEnv_zero] using hSp) rv hrv).1 hIter
    rw [harv, hrvEq]
  · intro ha
    let Sminus : MetaClass M.Carrier := origSatMetaClass hDom false
    let Splus : MetaClass M.Carrier := origSatMetaClass hDom true
    let cEnv1 : Fin 1 → MetaClass M.Carrier := choraPushEnv Sminus Fin.elim0
    let cEnv2 : Fin 2 → MetaClass M.Carrier :=
      choraPushEnv Splus (choraPushEnv Sminus Fin.elim0)
    have hSm : OrigSatClosedInU hDom false Sminus Sminus := by
      simpa [Sminus] using origSatClosedInU_metaClass_false hDom Sminus
    have hSp : OrigSatClosedInU hDom true Sminus Splus := by
      simpa [Splus] using origSatClosedInU_metaClass_true hDom Sminus hSm
    have hEvalFalse : ChoraEvalWith M.toUniverseModel trPred (origSatClosedF.{1} false)
        origSatClosedF_false_ws a Fin.elim0 cEnv1 :=
      origSatClosedF_of_canon_false hDom trPred a cEnv1 (by rfl)
    have hEvalTrue : ChoraEvalWith M.toUniverseModel trPred (origSatClosedF.{1} true)
        origSatClosedF_true_ws a Fin.elim0 cEnv2 :=
      origSatClosedF_of_canon_true hDom trPred a cEnv2
        (by rfl) (by rfl)
    have hrv : ChoraEvalTerm M.toUniverseModel ChoraTerm.x rfl a Fin.elim0 =
        baseObj M.toUniverseModel (M.natEmbed (OrigLNGN h)) := by
      exact ha
    have hStd : ChoraEvalWith M.toUniverseModel trPred (stdNatF .x) hstdWS
        a Fin.elim0 cEnv2 :=
      (origStdNatF_eval_cd M.toUniverseModel trPred ChoraTerm.x hstdWS rfl
        a Fin.elim0 cEnv2).2 ⟨OrigLNGN h, hrv⟩
    have hSidx : cEnv2 ⟨0, hcd⟩ = Splus := by
      change choraPushEnv Splus (choraPushEnv Sminus Fin.elim0) (0 : Fin 2) = Splus
      rfl
    have hIter : ChoraEvalWith M.toUniverseModel trPred
        (origIter10FromHyper10SF.{1} .x) hiterWS a Fin.elim0 cEnv2 :=
      (origIter10FromHyper10SF_eval_nat M hDom trPred hcd .x rfl hiterWS a Fin.elim0
        cEnv2 Sminus (by simpa only [hSidx] using hSp) (OrigLNGN h) hrv).2 rfl
    change ChoraEvalWith M.toUniverseModel trPred
      (existsClassF (andF (origSatClosedF.{1} false) origLngnInnerF)) hout
      a Fin.elim0 Fin.elim0
    rw [existsClassF_eval M.toUniverseModel trPred _ hout a Fin.elim0 Fin.elim0]
    refine ⟨Sminus, ?_⟩
    rw [andF_eval_canon M.toUniverseModel trPred (origSatClosedF.{1} false) origLngnInnerF
      hout origSatClosedF_false_ws hinnerWS
      a Fin.elim0 cEnv1]
    refine ⟨hEvalFalse, ?_⟩
    unfold origLngnInnerF
    rw [existsClassF_eval M.toUniverseModel trPred _ hinnerWS a Fin.elim0 cEnv1]
    refine ⟨Splus, ?_⟩
    rw [andF_eval_canon M.toUniverseModel trPred (origSatClosedF.{1} true)
      (andF (stdNatF .x) (origIter10FromHyper10SF.{1} .x)) hinnerWS htrueWS handWS
      a Fin.elim0 cEnv2]
    refine ⟨hEvalTrue, ?_⟩
    rw [andF_eval_canon M.toUniverseModel trPred (stdNatF .x)
      (origIter10FromHyper10SF.{1} .x) handWS hstdWS hiterWS a Fin.elim0 cEnv2]
    exact ⟨hStd, hIter⟩

theorem origLngnFormula_name_of_domModel {h : ∃ κ : Ordinal.{0}, TI κ}
    {M : LNGNAdmissibleModel.{1}} (hDom : OrigDomModel h M) :
    ChoraName M.toUniverseModel 0 origLngnFormula (OrigLNGN h) := by
  refine ⟨origLngnFormula_unaryClosed, fun a => ?_⟩
  exact (choraEval_zero_iff_evalWith M.toUniverseModel origLngnFormula
    origLngnFormula_unaryClosed a Fin.elim0 Fin.elim0).trans
    (origLngnFormula_eval hDom (fun _ _ => False) a)
