/-
Copyright (c) 2026 Project Chora. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Project Chora
-/
module

public import Chora.MKAstZFMinEvalAtom
public import Chora.MKAstZFMinEvalUnary
public import Chora.MKAstZFMinEvalC

/-!
# Evaluation of the complete least-closure antecedent
-/

set_option linter.style.longLine false
set_option linter.unusedSimpArgs false
set_option linter.style.multiGoal false
set_option linter.longDeclaration false
@[expose] public section

universe u

/-- The eight semantic closure conditions of the canonical syntax graph. -/
def MkAstMinClosed (G : HigherObj zfModel.Carrier) : Prop :=
  MkAstMinBinVar 0 0 G ∧ MkAstMinBinVar 1 1 G ∧ MkAstMinBinVar 5 7 G ∧
  MkAstMinMC G ∧
  MkAstMinUnary 6 3 G ∧ MkAstMinUnary 8 5 G ∧ MkAstMinUnary 9 6 G ∧
  MkAstMinC G

/-- Evaluation of the eight-rule least-closure antecedent. -/
theorem mkAstMinClosedF_eval
    (trPred : HigherObj zfModel.Carrier → HigherObj zfModel.Carrier → Prop)
    {d : ℕ} (G : ChoraTerm)
    (hG : WellScopedChoraTerm d G = true)
    (h : WellScopedChora d 0 (mkAstMinClosedF G) = true)
    (x : HigherObj zfModel.Carrier) (env : Fin d → HigherObj zfModel.Carrier)
    (cEnv : Fin 0 → MetaClass zfModel.Carrier) :
    ChoraEvalWith zfModel trPred (mkAstMinClosedF G) h x env cEnv ↔
      MkAstMinClosed (ChoraEvalTerm zfModel G hG x env) := by
  unfold mkAstMinClosedF at h ⊢
  have h0 := wf_andF_left h
  have hr1 := wf_andF_right h
  have h1 := wf_andF_left hr1
  have hr2 := wf_andF_right hr1
  have h2 := wf_andF_left hr2
  have hr3 := wf_andF_right hr2
  have h3 := wf_andF_left hr3
  have hr4 := wf_andF_right hr3
  have h4 := wf_andF_left hr4
  have hr5 := wf_andF_right hr4
  have h5 := wf_andF_left hr5
  have hr6 := wf_andF_right hr5
  have h6 := wf_andF_left hr6
  have h7 := wf_andF_right hr6
  rw [andF_eval_canon (M := zfModel) (trPred := trPred) (h := h) (hφ := h0) (hψ := hr1)]
  rw [andF_eval_canon (M := zfModel) (trPred := trPred) (h := hr1) (hφ := h1) (hψ := hr2)]
  rw [andF_eval_canon (M := zfModel) (trPred := trPred) (h := hr2) (hφ := h2) (hψ := hr3)]
  rw [andF_eval_canon (M := zfModel) (trPred := trPred) (h := hr3) (hφ := h3) (hψ := hr4)]
  rw [andF_eval_canon (M := zfModel) (trPred := trPred) (h := hr4) (hφ := h4) (hψ := hr5)]
  rw [andF_eval_canon (M := zfModel) (trPred := trPred) (h := hr5) (hφ := h5) (hψ := hr6)]
  rw [andF_eval_canon (M := zfModel) (trPred := trPred) (h := hr6) (hφ := h6) (hψ := h7)]
  rw [mkAstBinVarRuleF_eval trPred 0 0 G hG h0 x env cEnv]
  rw [mkAstBinVarRuleF_eval trPred 1 1 G hG h1 x env cEnv]
  rw [mkAstBinVarRuleF_eval trPred 5 7 G hG h2 x env cEnv]
  rw [mkAstMCRuleF_eval trPred G hG h3 x env cEnv]
  rw [mkAstUnaryRuleF_eval trPred 6 3 G hG h4 x env cEnv]
  rw [mkAstUnaryRuleF_eval trPred 8 5 G hG h5 x env cEnv]
  rw [mkAstUnaryRuleF_eval trPred 9 6 G hG h6 x env cEnv]
  rw [mkAstCRuleF_eval trPred G hG h7 x env cEnv]
  unfold MkAstMinClosed
  rfl
