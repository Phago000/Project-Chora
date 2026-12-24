/-
Copyright (c) 2026 Project Chora. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Project Chora
-/
module
public import Chora.OrigSatTermClauses
/-!
# Evaluation of the term rule formulas

`origSatTermRuleF_eval` evaluates a generic term rule formula down to its atom
evaluations; the ten clause `_eval` lemmas are the concrete instances below.
All lower layers are handled black-box by the canonical connective lemmas.
-/
set_option linter.style.longLine false
set_option linter.unusedSimpArgs false
set_option linter.style.multiGoal false
set_option linter.style.numericProjections false
set_option linter.longDeclaration false
set_option linter.unusedVariables false
@[expose] public section

universe u

/-- Canonical `iffF` evaluation; proof irrelevance identifies the scope proofs. -/
theorem origIffF_eval_canon (M : UniverseModel.{u})
    (trPred : HigherObj M.Carrier → HigherObj M.Carrier → Prop) {d cd : ℕ}
    (φ ψ : ChoraFormula) (h : WellScopedChora d cd (iffF φ ψ) = true)
    (hφ : WellScopedChora d cd φ = true) (hψ : WellScopedChora d cd ψ = true)
    (a : HigherObj M.Carrier) (env : Fin d → HigherObj M.Carrier)
    (cEnv : Fin cd → MetaClass M.Carrier) :
    ChoraEvalWith M trPred (iffF φ ψ) h a env cEnv ↔
      (ChoraEvalWith M trPred φ hφ a env cEnv ↔
        ChoraEvalWith M trPred ψ hψ a env cEnv) :=
  iffF_eval M trPred φ ψ h a env cEnv

/-- The six-push evaluation environment. -/
abbrev origRuleEnv.{v} {C : Type v} (A B C' D E F : C) (env : Fin 0 → C) : Fin 6 → C :=
  choraPushEnv F (choraPushEnv E (choraPushEnv D (choraPushEnv C'
    (choraPushEnv B (choraPushEnv A env)))))

/-- Atom-level evaluation content of a generic term rule formula. -/
def origSatTermRuleEval (M : UniverseModel.{u})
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
      (origTermSatAtF cIdx (var 5) (var 0) (var 2) (var 3)) = true)
    (hR : WellScopedChora 6 cd
      (rhs (var 5) (var 4) (var 3) (var 2) (var 1) (var 0)) = true),
    ChoraEvalWith M trPred (origSatDomGuardOrigF.{u} (var 5) (var 4) (var 3)) hG x
        (origRuleEnv A B C D E F Fin.elim0) cEnv →
    ChoraEvalWith M trPred
        (extra (var 5) (var 4) (var 3) (var 2) (var 1) (var 0)) hX x
        (origRuleEnv A B C D E F Fin.elim0) cEnv →
    (ChoraEvalWith M trPred
        (origTermSatAtF cIdx (var 5) (var 0) (var 2) (var 3)) hS x
        (origRuleEnv A B C D E F Fin.elim0) cEnv ↔
      ChoraEvalWith M trPred
        (rhs (var 5) (var 4) (var 3) (var 2) (var 1) (var 0)) hR x
        (origRuleEnv A B C D E F Fin.elim0) cEnv)

/-- Evaluation of the generic term rule formula. -/
theorem origSatTermRuleF_eval (M : UniverseModel.{u})
    (trPred : HigherObj M.Carrier → HigherObj M.Carrier → Prop) {cd : ℕ}
    (cIdx : ChoraIndex) (hcd : cIdx.toNat < cd)
    (extra rhs : ChoraTerm → ChoraTerm → ChoraTerm → ChoraTerm → ChoraTerm →
      ChoraTerm → ChoraFormula)
    (h : WellScopedChora 0 cd (origSatTermRuleF.{u} cIdx extra rhs) = true)
    (x : HigherObj M.Carrier) (cEnv : Fin cd → MetaClass M.Carrier) :
    ChoraEvalWith M trPred (origSatTermRuleF.{u} cIdx extra rhs) h x Fin.elim0 cEnv ↔
      origSatTermRuleEval M trPred cd cIdx extra rhs x cEnv := by
  simp only [origSatTermRuleF, origSatTermMidF, origSatTermInnerF, origSatTermBodyF,
    origSatTermIffF] at h ⊢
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
  unfold origSatTermRuleEval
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

theorem origSatTermVarRuleF_eval (M : UniverseModel.{u})
    (trPred : HigherObj M.Carrier → HigherObj M.Carrier → Prop) {cd : ℕ}
    (cIdx : ChoraIndex) (hcd : cIdx.toNat < cd)
    (h : WellScopedChora 0 cd (origSatTermVarRuleF.{u} cIdx) = true)
    (x : HigherObj M.Carrier) (cEnv : Fin cd → MetaClass M.Carrier) :
    ChoraEvalWith M trPred (origSatTermVarRuleF.{u} cIdx) h x Fin.elim0 cEnv ↔
      origSatTermRuleEval M trPred cd cIdx origSatTermVarExtraF.{u}
        origSatTermVarRhsF x cEnv := by
  unfold origSatTermVarRuleF
  exact origSatTermRuleF_eval M trPred cIdx hcd _ _ h x cEnv

theorem origSatTermConstRuleF_eval (M : UniverseModel.{u})
    (trPred : HigherObj M.Carrier → HigherObj M.Carrier → Prop) {cd : ℕ}
    (cIdx : ChoraIndex) (hcd : cIdx.toNat < cd)
    (h : WellScopedChora 0 cd (origSatTermConstRuleF.{u} cIdx) = true)
    (x : HigherObj M.Carrier) (cEnv : Fin cd → MetaClass M.Carrier) :
    ChoraEvalWith M trPred (origSatTermConstRuleF.{u} cIdx) h x Fin.elim0 cEnv ↔
      origSatTermRuleEval M trPred cd cIdx origSatTermConstExtraF.{u}
        origSatTermConstRhsF x cEnv := by
  unfold origSatTermConstRuleF
  exact origSatTermRuleF_eval M trPred cIdx hcd _ _ h x cEnv

theorem origSatTermFuncRuleF_eval (M : UniverseModel.{u})
    (trPred : HigherObj M.Carrier → HigherObj M.Carrier → Prop) {cd : ℕ}
    (useTheta : Bool) (cIdx : ChoraIndex) (hcd : cIdx.toNat < cd)
    (h : WellScopedChora 0 cd (origSatTermFuncRuleF.{u} useTheta cIdx) = true)
    (x : HigherObj M.Carrier) (cEnv : Fin cd → MetaClass M.Carrier) :
    ChoraEvalWith M trPred (origSatTermFuncRuleF.{u} useTheta cIdx) h x Fin.elim0 cEnv ↔
      origSatTermRuleEval M trPred cd cIdx (origSatTermFuncExtraF.{u} useTheta)
        origSatTermFuncRhsF x cEnv := by
  unfold origSatTermFuncRuleF
  exact origSatTermRuleF_eval M trPred cIdx hcd _ _ h x cEnv

theorem origSatTermUnivRuleF_eval (M : UniverseModel.{u})
    (trPred : HigherObj M.Carrier → HigherObj M.Carrier → Prop) {cd : ℕ}
    (useTheta : Bool) (cIdx : ChoraIndex) (hcd : cIdx.toNat < cd)
    (h : WellScopedChora 0 cd (origSatTermUnivRuleF.{u} useTheta cIdx) = true)
    (x : HigherObj M.Carrier) (cEnv : Fin cd → MetaClass M.Carrier) :
    ChoraEvalWith M trPred (origSatTermUnivRuleF.{u} useTheta cIdx) h x Fin.elim0 cEnv ↔
      origSatTermRuleEval M trPred cd cIdx (origSatTermUnivExtraF.{u} useTheta)
        (origSatTermUnivRhsF cIdx) x cEnv := by
  unfold origSatTermUnivRuleF
  exact origSatTermRuleF_eval M trPred cIdx hcd _ _ h x cEnv

theorem origSatTermThetaRuleF_eval (M : UniverseModel.{u})
    (trPred : HigherObj M.Carrier → HigherObj M.Carrier → Prop) {cd : ℕ}
    (cIdx : ChoraIndex) (hcd : cIdx.toNat < cd)
    (h : WellScopedChora 0 cd (origSatTermThetaRuleF.{u} cIdx) = true)
    (x : HigherObj M.Carrier) (cEnv : Fin cd → MetaClass M.Carrier) :
    ChoraEvalWith M trPred (origSatTermThetaRuleF.{u} cIdx) h x Fin.elim0 cEnv ↔
      origSatTermRuleEval M trPred cd cIdx origSatTermThetaExtraF.{u}
        (origSatTermThetaRhsF cIdx) x cEnv := by
  unfold origSatTermThetaRuleF
  exact origSatTermRuleF_eval M trPred cIdx hcd _ _ h x cEnv
