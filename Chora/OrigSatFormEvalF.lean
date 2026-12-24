/-
Copyright (c) 2026 Project Chora. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Project Chora
-/
module
public import Chora.OrigSatFormClauses
public import Chora.OrigSatTermEvalF
/-!
# Evaluation of the formula rule formulas

`origSatFormRuleF_eval` evaluates a generic formula rule formula down to its
atom evaluations; the six clause `_eval` lemmas are the concrete instances
below.  All lower layers are handled black-box by the canonical connective
lemmas.
-/
set_option linter.style.longLine false
set_option linter.unusedSimpArgs false
set_option linter.style.multiGoal false
set_option linter.style.numericProjections false
set_option linter.longDeclaration false
set_option linter.unusedVariables false
@[expose] public section

universe u

/-- Atom-level evaluation content of a generic formula rule formula. -/
def origSatFormRuleEval (M : UniverseModel.{u})
    (trPred : HigherObj M.Carrier → HigherObj M.Carrier → Prop) (cd : ℕ)
    (cIdx : ChoraIndex)
    (extra rhs : ChoraTerm → ChoraTerm → ChoraTerm → ChoraTerm → ChoraTerm →
      ChoraTerm → ChoraFormula)
    (x : HigherObj M.Carrier) (cEnv : Fin cd → MetaClass M.Carrier) : Prop :=
  ∀ (A B C D E F : HigherObj M.Carrier)
    (hG : WellScopedChora 6 cd (origSatDomGuardOrigF.{u} (var 5) (var 4) (var 3)) = true)
    (hX : WellScopedChora 6 cd
      (extra (var 5) (var 4) (var 3) (var 2) (var 1) (var 0)) = true)
    (hS : WellScopedChora 6 cd
      (origFormSatAtF cIdx (var 5) (var 0) (var 3)) = true)
    (hR : WellScopedChora 6 cd
      (rhs (var 5) (var 4) (var 3) (var 2) (var 1) (var 0)) = true),
    ChoraEvalWith M trPred (origSatDomGuardOrigF.{u} (var 5) (var 4) (var 3)) hG x
        (origRuleEnv A B C D E F Fin.elim0) cEnv →
    ChoraEvalWith M trPred
        (extra (var 5) (var 4) (var 3) (var 2) (var 1) (var 0)) hX x
        (origRuleEnv A B C D E F Fin.elim0) cEnv →
    (ChoraEvalWith M trPred
        (origFormSatAtF cIdx (var 5) (var 0) (var 3)) hS x
        (origRuleEnv A B C D E F Fin.elim0) cEnv ↔
      ChoraEvalWith M trPred
        (rhs (var 5) (var 4) (var 3) (var 2) (var 1) (var 0)) hR x
        (origRuleEnv A B C D E F Fin.elim0) cEnv)

/-- Evaluation of the generic formula rule formula. -/
theorem origSatFormRuleF_eval (M : UniverseModel.{u})
    (trPred : HigherObj M.Carrier → HigherObj M.Carrier → Prop) {cd : ℕ}
    (cIdx : ChoraIndex) (hcd : cIdx.toNat < cd)
    (extra rhs : ChoraTerm → ChoraTerm → ChoraTerm → ChoraTerm → ChoraTerm →
      ChoraTerm → ChoraFormula)
    (h : WellScopedChora 0 cd (origSatFormRuleF.{u} cIdx extra rhs) = true)
    (x : HigherObj M.Carrier) (cEnv : Fin cd → MetaClass M.Carrier) :
    ChoraEvalWith M trPred (origSatFormRuleF.{u} cIdx extra rhs) h x Fin.elim0 cEnv ↔
      origSatFormRuleEval M trPred cd cIdx extra rhs x cEnv := by
  simp only [origSatFormRuleF, origSatFormMidF, origSatFormInnerF, origSatFormBodyF,
    origSatFormIffF] at h ⊢
  have h1 := wf_forallF_body h
  have h2 := wf_forallF_body h1
  have h3 := wf_forallF_body h2
  have h4 := wf_forallF_body h3
  have h5 := wf_forallF_body h4
  have h6 := wf_forallF_body h5
  have h6L := wf_impF_left h6
  have h6R := wf_impF_right h6
  have hA := wf_andF_left h6L
  have hB := wf_andF_right h6L
  have hIL := wf_andF_left h6R
  have hIR := wf_andF_right h6R
  have hSat := wf_impF_left hIL
  have hRhs := wf_impF_right hIL
  unfold origSatFormRuleEval
  simp only [forallF_eval_canon M trPred _ h h1,
    forallF_eval_canon M trPred _ h1 h2,
    forallF_eval_canon M trPred _ h2 h3,
    forallF_eval_canon M trPred _ h3 h4,
    forallF_eval_canon M trPred _ h4 h5,
    forallF_eval_canon M trPred _ h5 h6,
    impF_eval_canon M trPred _ _ h6 h6L h6R,
    andF_eval_canon M trPred _ _ h6L hA hB,
    origIffF_eval_canon M trPred _ _ h6R hSat hRhs]
  constructor
  · intro H A B C D E F hG hX hS hR hg hx
    exact H A B C D E F ⟨hg, hx⟩
  · intro H A B C D E F hconj
    exact H A B C D E F hA hB hSat hRhs hconj.1 hconj.2

theorem origSatFormBotRuleF_eval (M : UniverseModel.{u})
    (trPred : HigherObj M.Carrier → HigherObj M.Carrier → Prop) {cd : ℕ}
    (cIdx : ChoraIndex) (hcd : cIdx.toNat < cd)
    (h : WellScopedChora 0 cd (origSatFormBotRuleF.{u} cIdx) = true)
    (x : HigherObj M.Carrier) (cEnv : Fin cd → MetaClass M.Carrier) :
    ChoraEvalWith M trPred (origSatFormBotRuleF.{u} cIdx) h x Fin.elim0 cEnv ↔
      origSatFormRuleEval M trPred cd cIdx origSatFormBotExtraGF.{u}
        origSatFormBotRhsF x cEnv := by
  unfold origSatFormBotRuleF
  exact origSatFormRuleF_eval M trPred cIdx hcd _ _ h x cEnv

theorem origSatFormMemRuleF_eval (M : UniverseModel.{u})
    (trPred : HigherObj M.Carrier → HigherObj M.Carrier → Prop) {cd : ℕ}
    (useTheta : Bool) (cIdx : ChoraIndex) (hcd : cIdx.toNat < cd)
    (h : WellScopedChora 0 cd (origSatFormMemRuleF.{u} useTheta cIdx) = true)
    (x : HigherObj M.Carrier) (cEnv : Fin cd → MetaClass M.Carrier) :
    ChoraEvalWith M trPred (origSatFormMemRuleF.{u} useTheta cIdx) h x Fin.elim0 cEnv ↔
      origSatFormRuleEval M trPred cd cIdx (origSatFormMemExtraGF.{u} useTheta)
        (origSatFormMemRhsF cIdx) x cEnv := by
  unfold origSatFormMemRuleF
  exact origSatFormRuleF_eval M trPred cIdx hcd _ _ h x cEnv

theorem origSatFormRelRuleF_eval (M : UniverseModel.{u})
    (trPred : HigherObj M.Carrier → HigherObj M.Carrier → Prop) {cd : ℕ}
    (useTheta : Bool) (cIdx : ChoraIndex) (hcd : cIdx.toNat < cd)
    (h : WellScopedChora 0 cd (origSatFormRelRuleF.{u} useTheta cIdx) = true)
    (x : HigherObj M.Carrier) (cEnv : Fin cd → MetaClass M.Carrier) :
    ChoraEvalWith M trPred (origSatFormRelRuleF.{u} useTheta cIdx) h x Fin.elim0 cEnv ↔
      origSatFormRuleEval M trPred cd cIdx (origSatFormRelExtraGF.{u} useTheta)
        origSatFormRelRhsF x cEnv := by
  unfold origSatFormRelRuleF
  exact origSatFormRuleF_eval M trPred cIdx hcd _ _ h x cEnv

theorem origSatFormNegRuleF_eval (M : UniverseModel.{u})
    (trPred : HigherObj M.Carrier → HigherObj M.Carrier → Prop) {cd : ℕ}
    (useTheta : Bool) (cIdx : ChoraIndex) (hcd : cIdx.toNat < cd)
    (h : WellScopedChora 0 cd (origSatFormNegRuleF.{u} useTheta cIdx) = true)
    (x : HigherObj M.Carrier) (cEnv : Fin cd → MetaClass M.Carrier) :
    ChoraEvalWith M trPred (origSatFormNegRuleF.{u} useTheta cIdx) h x Fin.elim0 cEnv ↔
      origSatFormRuleEval M trPred cd cIdx (origSatFormNegExtraGF.{u} useTheta)
        (origSatFormNegRhsF cIdx) x cEnv := by
  unfold origSatFormNegRuleF
  exact origSatFormRuleF_eval M trPred cIdx hcd _ _ h x cEnv

theorem origSatFormImpRuleF_eval (M : UniverseModel.{u})
    (trPred : HigherObj M.Carrier → HigherObj M.Carrier → Prop) {cd : ℕ}
    (useTheta : Bool) (cIdx : ChoraIndex) (hcd : cIdx.toNat < cd)
    (h : WellScopedChora 0 cd (origSatFormImpRuleF.{u} useTheta cIdx) = true)
    (x : HigherObj M.Carrier) (cEnv : Fin cd → MetaClass M.Carrier) :
    ChoraEvalWith M trPred (origSatFormImpRuleF.{u} useTheta cIdx) h x Fin.elim0 cEnv ↔
      origSatFormRuleEval M trPred cd cIdx (origSatFormImpExtraGF.{u} useTheta)
        (origSatFormImpRhsF cIdx) x cEnv := by
  unfold origSatFormImpRuleF
  exact origSatFormRuleF_eval M trPred cIdx hcd _ _ h x cEnv

theorem origSatFormExRuleF_eval (M : UniverseModel.{u})
    (trPred : HigherObj M.Carrier → HigherObj M.Carrier → Prop) {cd : ℕ}
    (useTheta : Bool) (cIdx : ChoraIndex) (hcd : cIdx.toNat < cd)
    (h : WellScopedChora 0 cd (origSatFormExRuleF.{u} useTheta cIdx) = true)
    (x : HigherObj M.Carrier) (cEnv : Fin cd → MetaClass M.Carrier) :
    ChoraEvalWith M trPred (origSatFormExRuleF.{u} useTheta cIdx) h x Fin.elim0 cEnv ↔
      origSatFormRuleEval M trPred cd cIdx (origSatFormExExtraGF.{u} useTheta)
        (origSatFormExRhsF cIdx) x cEnv := by
  unfold origSatFormExRuleF
  exact origSatFormRuleF_eval M trPred cIdx hcd _ _ h x cEnv
