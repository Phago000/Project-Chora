/-
Copyright (c) 2026 Project Chora. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Project Chora
-/
module
public import Chora.OrigSatTermCodeEvalF
/-!
# Evaluation of the universe- and theta-shift code shapes

The wrapped code shapes `origCodeUnivF` and `origCodeThetaF` evaluate to the
exact code pair of a term and its shift.  The hypothesis `hsyn` says the
inner code is a term code; it is supplied in the clause evaluations by the
syntax-child evaluation.
-/
set_option linter.style.longLine false
set_option linter.unusedSimpArgs false
set_option linter.style.multiGoal false
set_option linter.style.numericProjections false
set_option linter.longDeclaration false
set_option linter.unusedVariables false
@[expose] public section

universe u

theorem origCodeUnivF_eval_cd (M : UniverseModel.{u})
    (trPred : HigherObj M.Carrier → HigherObj M.Carrier → Prop) {d cd : ℕ}
    (t code : ChoraTerm) (ht : WellScopedChoraTerm d t = true)
    (hcode : WellScopedChoraTerm d code = true)
    (h : WellScopedChora d cd (origCodeUnivF.{u} t code) = true)
    (x : HigherObj M.Carrier) (env : Fin d → HigherObj M.Carrier)
    (cEnv : Fin cd → MetaClass M.Carrier) (tv cv : ℕ)
    (hte : ChoraEvalTerm M t ht x env = baseObj M (M.natEmbed tv))
    (hcoe : ChoraEvalTerm M code hcode x env = baseObj M (M.natEmbed cv))
    (hsyn : ∃ s : OrigTerm, tv = origTermCode s) :
    ChoraEvalWith M trPred (origCodeUnivF.{u} t code) h x env cEnv ↔
      ∃ s : OrigTerm, tv = origTermCode s ∧ cv = origTermCode (.univ s) := by
  unfold origCodeUnivF
  rw [origCodeWrapSymF_eval_cd origSymUnivR origSymLpR origSymRpR M trPred t code ht hcode h
    x env cEnv tv cv hte hcoe]
  constructor
  · rintro ⟨s₁, s₂, s₃, T, h1, h2, h3, htv, hcv⟩
    rw [(origSymUnivPred_iff_symCode s₁).1 h1, (origSymLpPred_iff_symCode s₂).1 h2,
      (origSymRpPred_iff_symCode s₃).1 h3] at hcv
    rcases hsyn with ⟨s, hs⟩
    have hT : T = (toTokensTerm s).map symCode := origEncode_injective (htv.symm.trans hs)
    subst hT
    refine ⟨s, hs, ?_⟩
    rw [hcv]
    simp [origTermCode, toTokensTerm, List.map_append, List.append_assoc]
  · rintro ⟨s, hs, hcv⟩
    refine ⟨symCode .univ, symCode .lp, symCode .rp, (toTokensTerm s).map symCode,
      (origSymUnivPred_iff_symCode _).2 rfl, (origSymLpPred_iff_symCode _).2 rfl,
      (origSymRpPred_iff_symCode _).2 rfl, ?_, ?_⟩
    · exact hs
    · rw [hcv]
      simp [origTermCode, toTokensTerm, List.map_append, List.append_assoc]

theorem origCodeThetaF_eval_cd (M : UniverseModel.{u})
    (trPred : HigherObj M.Carrier → HigherObj M.Carrier → Prop) {d cd : ℕ}
    (t code : ChoraTerm) (ht : WellScopedChoraTerm d t = true)
    (hcode : WellScopedChoraTerm d code = true)
    (h : WellScopedChora d cd (origCodeThetaF.{u} t code) = true)
    (x : HigherObj M.Carrier) (env : Fin d → HigherObj M.Carrier)
    (cEnv : Fin cd → MetaClass M.Carrier) (tv cv : ℕ)
    (hte : ChoraEvalTerm M t ht x env = baseObj M (M.natEmbed tv))
    (hcoe : ChoraEvalTerm M code hcode x env = baseObj M (M.natEmbed cv))
    (hsyn : ∃ s : OrigTerm, tv = origTermCode s) :
    ChoraEvalWith M trPred (origCodeThetaF.{u} t code) h x env cEnv ↔
      ∃ s : OrigTerm, tv = origTermCode s ∧ cv = origTermCode (.theta s) := by
  unfold origCodeThetaF
  rw [origCodeWrapSymF_eval_cd origSymThetaR origSymLpR origSymRpR M trPred t code ht hcode h
    x env cEnv tv cv hte hcoe]
  constructor
  · rintro ⟨s₁, s₂, s₃, T, h1, h2, h3, htv, hcv⟩
    rw [(origSymThetaPred_iff_symCode s₁).1 h1, (origSymLpPred_iff_symCode s₂).1 h2,
      (origSymRpPred_iff_symCode s₃).1 h3] at hcv
    rcases hsyn with ⟨s, hs⟩
    have hT : T = (toTokensTerm s).map symCode := origEncode_injective (htv.symm.trans hs)
    subst hT
    refine ⟨s, hs, ?_⟩
    rw [hcv]
    simp [origTermCode, toTokensTerm, List.map_append, List.append_assoc]
  · rintro ⟨s, hs, hcv⟩
    refine ⟨symCode .theta, symCode .lp, symCode .rp, (toTokensTerm s).map symCode,
      (origSymThetaPred_iff_symCode _).2 rfl, (origSymLpPred_iff_symCode _).2 rfl,
      (origSymRpPred_iff_symCode _).2 rfl, ?_, ?_⟩
    · exact hs
    · rw [hcv]
      simp [origTermCode, toTokensTerm, List.map_append, List.append_assoc]
