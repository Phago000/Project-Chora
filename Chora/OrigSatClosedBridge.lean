/-
Copyright (c) 2026 Project Chora. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Project Chora
-/
module
public import Chora.OrigSatClosedCore
public import Chora.OrigSatClosedBridgeTerm
public import Chora.OrigSatClosedBridgeForm
public import Chora.OrigSatClosedBridgeForm2
/-!
# The canonical class satisfies the original satisfaction closure formula

The five term rule evaluations and the six formula rule evaluations are
combined into `OrigSatClosedLocal` for the canonical classes, and the
evaluation lemmas `origSatClosedF_eval_false_local` /
`origSatClosedF_eval_true_local` yield the reverse direction of the bridge:
`origSatClosedF useTheta` holds at the canonical class environment.
-/
set_option linter.style.longLine false
set_option linter.unusedSimpArgs false
set_option linter.style.multiGoal false
set_option linter.style.numericProjections false
set_option linter.longDeclaration false
set_option linter.unusedVariables false
@[expose] public section

theorem origSatClosedF_of_canon_false {h : ∃ κ : Ordinal.{0}, TI κ}
    {M : LNGNAdmissibleModel.{1}}
    (hDom : OrigDomModel h M)
    (trPred : HigherObj M.Carrier → HigherObj M.Carrier → Prop)
    (x : HigherObj M.Carrier) (cEnv : Fin 1 → MetaClass M.Carrier)
    (hc : cEnv 0 = origSatMetaClass hDom false) :
    ChoraEvalWith M.toUniverseModel trPred (origSatClosedF.{1} false)
      (origSatClosedF_wellScoped false) x Fin.elim0 cEnv := by
  rw [origSatClosedF_eval_false_local M.toUniverseModel trPred
    (origSatClosedF_wellScoped false) x cEnv]
  have hval : (⟨(ChoraIndex.z).toNat, by decide⟩ : Fin 1) = 0 := by
    apply Fin.ext; simp [ChoraIndex.toNat]
  have hcz : cEnv ⟨(ChoraIndex.z).toNat, by decide⟩ = origSatMetaClass hDom false := by
    rw [hval]; exact hc
  change (origSatTermRuleEval M.toUniverseModel trPred 1 .z origSatTermVarExtraF.{1}
        origSatTermVarRhsF x cEnv ∧
      origSatTermRuleEval M.toUniverseModel trPred 1 .z origSatTermConstExtraF.{1}
        origSatTermConstRhsF x cEnv ∧
      origSatTermRuleEval M.toUniverseModel trPred 1 .z (origSatTermFuncExtraF.{1} false)
        origSatTermFuncRhsF x cEnv ∧
      origSatTermRuleEval M.toUniverseModel trPred 1 .z (origSatTermUnivExtraF.{1} false)
        (origSatTermUnivRhsF .z) x cEnv) ∧
    (origSatFormRuleEval M.toUniverseModel trPred 1 .z origSatFormBotExtraGF.{1}
        origSatFormBotRhsF x cEnv ∧
      origSatFormRuleEval M.toUniverseModel trPred 1 .z (origSatFormMemExtraGF.{1} false)
        (origSatFormMemRhsF .z) x cEnv ∧
      origSatFormRuleEval M.toUniverseModel trPred 1 .z (origSatFormRelExtraGF.{1} false)
        origSatFormRelRhsF x cEnv ∧
      origSatFormRuleEval M.toUniverseModel trPred 1 .z (origSatFormNegExtraGF.{1} false)
        (origSatFormNegRhsF .z) x cEnv ∧
      origSatFormRuleEval M.toUniverseModel trPred 1 .z (origSatFormImpExtraGF.{1} false)
        (origSatFormImpRhsF .z) x cEnv ∧
      origSatFormRuleEval M.toUniverseModel trPred 1 .z (origSatFormExExtraGF.{1} false)
        (origSatFormExRhsF .z) x cEnv)
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · exact origSatTermVarRuleEval_canon hDom false trPred (cIdx := .z) (hcd := by decide)
      x cEnv hcz
  · exact origSatTermConstRuleEval_canon hDom false trPred (cIdx := .z) (hcd := by decide)
      x cEnv hcz
  · exact origSatTermFuncRuleEval_canon hDom false trPred (cIdx := .z) (hcd := by decide)
      x cEnv hcz
  · exact origSatTermUnivRuleEval_canon hDom false trPred (cIdx := .z) (hcd := by decide)
      x cEnv hcz
  · exact origSatFormBotRuleEval_canon hDom false trPred (cIdx := .z) (hcd := by decide)
      x cEnv hcz
  · exact origSatFormMemRuleEval_canon hDom false trPred (cIdx := .z) (hcd := by decide)
      x cEnv hcz
  · exact origSatFormRelRuleEval_canon hDom false trPred (cIdx := .z) (hcd := by decide)
      x cEnv hcz
  · exact origSatFormNegRuleEval_canon hDom false trPred (cIdx := .z) (hcd := by decide)
      x cEnv hcz
  · exact origSatFormImpRuleEval_canon hDom false trPred (cIdx := .z) (hcd := by decide)
      x cEnv hcz
  · exact origSatFormExRuleEval_canon hDom false trPred (cIdx := .z) (hcd := by decide)
      x cEnv hcz

theorem origSatClosedF_of_canon_true {h : ∃ κ : Ordinal.{0}, TI κ}
    {M : LNGNAdmissibleModel.{1}}
    (hDom : OrigDomModel h M)
    (trPred : HigherObj M.Carrier → HigherObj M.Carrier → Prop)
    (x : HigherObj M.Carrier) (cEnv : Fin 2 → MetaClass M.Carrier)
    (hc0 : cEnv 0 = origSatMetaClass hDom true)
    (hc1 : cEnv 1 = origSatMetaClass hDom false) :
    ChoraEvalWith M.toUniverseModel trPred (origSatClosedF.{1} true)
      (origSatClosedF_wellScoped true) x Fin.elim0 cEnv := by
  rw [origSatClosedF_eval_true_local M.toUniverseModel trPred
    (origSatClosedF_wellScoped true) x cEnv]
  have hval0 : (⟨(ChoraIndex.z).toNat, by decide⟩ : Fin 2) = 0 := by
    apply Fin.ext; simp [ChoraIndex.toNat]
  have hval1 : (⟨(ChoraIndex.s (ChoraIndex.z)).toNat, by decide⟩ : Fin 2) = 1 := by
    apply Fin.ext; simp [ChoraIndex.toNat]
  have hcz : cEnv ⟨(ChoraIndex.z).toNat, by decide⟩ = origSatMetaClass hDom true := by
    rw [hval0]; exact hc0
  have hcs : cEnv ⟨(ChoraIndex.s (ChoraIndex.z)).toNat, by decide⟩ =
      origSatMetaClass hDom false := by
    rw [hval1]; exact hc1
  have hSm : OrigSatClosedInU hDom false (cEnv 1) (cEnv 1) := by
    rw [hc1]; exact origSatClosedInU_metaClass_false hDom (origSatMetaClass hDom false)
  change ((origSatTermRuleEval M.toUniverseModel trPred 2 .z origSatTermVarExtraF.{1}
        origSatTermVarRhsF x cEnv ∧
      origSatTermRuleEval M.toUniverseModel trPred 2 .z origSatTermConstExtraF.{1}
        origSatTermConstRhsF x cEnv ∧
      origSatTermRuleEval M.toUniverseModel trPred 2 .z (origSatTermFuncExtraF.{1} true)
        origSatTermFuncRhsF x cEnv ∧
      origSatTermRuleEval M.toUniverseModel trPred 2 .z (origSatTermUnivExtraF.{1} true)
        (origSatTermUnivRhsF .z) x cEnv ∧
      origSatTermRuleEval M.toUniverseModel trPred 2 .z origSatTermThetaExtraF.{1}
        (origSatTermThetaRhsF .z) x cEnv) ∧
    (origSatFormRuleEval M.toUniverseModel trPred 2 .z origSatFormBotExtraGF.{1}
        origSatFormBotRhsF x cEnv ∧
      origSatFormRuleEval M.toUniverseModel trPred 2 .z (origSatFormMemExtraGF.{1} true)
        (origSatFormMemRhsF .z) x cEnv ∧
      origSatFormRuleEval M.toUniverseModel trPred 2 .z (origSatFormRelExtraGF.{1} true)
        origSatFormRelRhsF x cEnv ∧
      origSatFormRuleEval M.toUniverseModel trPred 2 .z (origSatFormNegExtraGF.{1} true)
        (origSatFormNegRhsF .z) x cEnv ∧
      origSatFormRuleEval M.toUniverseModel trPred 2 .z (origSatFormImpExtraGF.{1} true)
        (origSatFormImpRhsF .z) x cEnv ∧
      origSatFormRuleEval M.toUniverseModel trPred 2 .z (origSatFormExExtraGF.{1} true)
        (origSatFormExRhsF .z) x cEnv)) ∧
    ((origSatTermRuleEval M.toUniverseModel trPred 2 (.s .z) origSatTermVarExtraF.{1}
        origSatTermVarRhsF x cEnv ∧
      origSatTermRuleEval M.toUniverseModel trPred 2 (.s .z) origSatTermConstExtraF.{1}
        origSatTermConstRhsF x cEnv ∧
      origSatTermRuleEval M.toUniverseModel trPred 2 (.s .z) (origSatTermFuncExtraF.{1} false)
        origSatTermFuncRhsF x cEnv ∧
      origSatTermRuleEval M.toUniverseModel trPred 2 (.s .z) (origSatTermUnivExtraF.{1} false)
        (origSatTermUnivRhsF (.s .z)) x cEnv) ∧
    (origSatFormRuleEval M.toUniverseModel trPred 2 (.s .z) origSatFormBotExtraGF.{1}
        origSatFormBotRhsF x cEnv ∧
      origSatFormRuleEval M.toUniverseModel trPred 2 (.s .z) (origSatFormMemExtraGF.{1} false)
        (origSatFormMemRhsF (.s .z)) x cEnv ∧
      origSatFormRuleEval M.toUniverseModel trPred 2 (.s .z) (origSatFormRelExtraGF.{1} false)
        origSatFormRelRhsF x cEnv ∧
      origSatFormRuleEval M.toUniverseModel trPred 2 (.s .z) (origSatFormNegExtraGF.{1} false)
        (origSatFormNegRhsF (.s .z)) x cEnv ∧
      origSatFormRuleEval M.toUniverseModel trPred 2 (.s .z) (origSatFormImpExtraGF.{1} false)
        (origSatFormImpRhsF (.s .z)) x cEnv ∧
      origSatFormRuleEval M.toUniverseModel trPred 2 (.s .z) (origSatFormExExtraGF.{1} false)
        (origSatFormExRhsF (.s .z)) x cEnv))
  refine ⟨⟨⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩⟩,
    ⟨⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩⟩⟩
  · exact origSatTermVarRuleEval_canon hDom true trPred (cIdx := .z) (hcd := by decide)
      x cEnv hcz
  · exact origSatTermConstRuleEval_canon hDom true trPred (cIdx := .z) (hcd := by decide)
      x cEnv hcz
  · exact origSatTermFuncRuleEval_canon hDom true trPred (cIdx := .z) (hcd := by decide)
      x cEnv hcz
  · exact origSatTermUnivRuleEval_canon hDom true trPred (cIdx := .z) (hcd := by decide)
      x cEnv hcz
  · exact origSatTermThetaRuleEval_canon hDom trPred (cIdx := .z) (hcd := by decide)
      x cEnv hcz hSm
  · exact origSatFormBotRuleEval_canon hDom true trPred (cIdx := .z) (hcd := by decide)
      x cEnv hcz
  · exact origSatFormMemRuleEval_canon hDom true trPred (cIdx := .z) (hcd := by decide)
      x cEnv hcz
  · exact origSatFormRelRuleEval_canon hDom true trPred (cIdx := .z) (hcd := by decide)
      x cEnv hcz
  · exact origSatFormNegRuleEval_canon hDom true trPred (cIdx := .z) (hcd := by decide)
      x cEnv hcz
  · exact origSatFormImpRuleEval_canon hDom true trPred (cIdx := .z) (hcd := by decide)
      x cEnv hcz
  · exact origSatFormExRuleEval_canon hDom true trPred (cIdx := .z) (hcd := by decide)
      x cEnv hcz
  · exact origSatTermVarRuleEval_canon hDom false trPred (cIdx := .s .z) (hcd := by decide)
      x cEnv hcs
  · exact origSatTermConstRuleEval_canon hDom false trPred (cIdx := .s .z) (hcd := by decide)
      x cEnv hcs
  · exact origSatTermFuncRuleEval_canon hDom false trPred (cIdx := .s .z) (hcd := by decide)
      x cEnv hcs
  · exact origSatTermUnivRuleEval_canon hDom false trPred (cIdx := .s .z) (hcd := by decide)
      x cEnv hcs
  · exact origSatFormBotRuleEval_canon hDom false trPred (cIdx := .s .z) (hcd := by decide)
      x cEnv hcs
  · exact origSatFormMemRuleEval_canon hDom false trPred (cIdx := .s .z) (hcd := by decide)
      x cEnv hcs
  · exact origSatFormRelRuleEval_canon hDom false trPred (cIdx := .s .z) (hcd := by decide)
      x cEnv hcs
  · exact origSatFormNegRuleEval_canon hDom false trPred (cIdx := .s .z) (hcd := by decide)
      x cEnv hcs
  · exact origSatFormImpRuleEval_canon hDom false trPred (cIdx := .s .z) (hcd := by decide)
      x cEnv hcs
  · exact origSatFormExRuleEval_canon hDom false trPred (cIdx := .s .z) (hcd := by decide)
      x cEnv hcs
