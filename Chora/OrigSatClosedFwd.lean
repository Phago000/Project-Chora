/-
Copyright (c) 2026 Project Chora. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Project Chora
-/
module
public import Chora.OrigSatClosedFwdTerm
public import Chora.OrigSatClosedFwdForm
/-!
# Forward extraction of the original satisfaction closure

Evaluation of the original closure formula at an arbitrary class environment
implies the carrier-restricted closure predicate, with no assumption tying the
environment to the canonical satisfaction classes.
-/ 
set_option linter.style.longLine false
set_option linter.unusedSimpArgs false
set_option linter.style.multiGoal false
set_option linter.style.numericProjections false
set_option linter.longDeclaration false
set_option linter.unusedVariables false
@[expose] public section

theorem origSatClosedInU_of_eval_false_any {h : ∃ κ, TI κ} {M : LNGNAdmissibleModel}
    (hDom : OrigDomModel h M)
    (trPred : HigherObj M.Carrier → HigherObj M.Carrier → Prop)
    (x : HigherObj M.Carrier) (cEnv : Fin 1 → MetaClass M.Carrier)
    (hEval : ChoraEvalWith M.toUniverseModel trPred (origSatClosedF.{1} false)
      (origSatClosedF_wellScoped.{1} false) x Fin.elim0 cEnv) :
    OrigSatClosedInU hDom false (cEnv 0) (cEnv 0) := by
  have hLoc : OrigSatClosedLocal M.toUniverseModel trPred 1 false x cEnv :=
    (origSatClosedF_eval_false_local M.toUniverseModel trPred
      (origSatClosedF_wellScoped.{1} false) x cEnv).1 hEval
  have hLoc0 : OrigSatClosedAtLocal M.toUniverseModel trPred 1 false .z x cEnv := by
    simpa only [OrigSatClosedLocal] using hLoc
  have hcd : ChoraIndex.z.toNat < 1 := by decide
  have hfin : (⟨ChoraIndex.z.toNat, hcd⟩ : Fin 1) = 0 := by
    apply Fin.ext
    simp [ChoraIndex.toNat]
  have hTerm : OrigSatTermClosedInU hDom false (cEnv 0) := by
    have h := origSatTermClosedInU_of_strong hDom
      (origSatTermClosedInUStrong_of_local_false hDom trPred .z hcd x cEnv hLoc0.1)
    rwa [hfin] at h
  have hForm : OrigSatFormClosedInU hDom false (cEnv 0) := by
    have h := origSatFormClosedInU_of_local hDom trPred .z hcd x cEnv false hLoc0.2
    rwa [hfin] at h
  exact ⟨hTerm, hForm, fun h => by simp at h⟩

theorem origSatClosedInU_of_eval_true_any {h : ∃ κ, TI κ} {M : LNGNAdmissibleModel}
    (hDom : OrigDomModel h M)
    (trPred : HigherObj M.Carrier → HigherObj M.Carrier → Prop)
    (x : HigherObj M.Carrier) (cEnv : Fin 2 → MetaClass M.Carrier)
    (hMinus : OrigSatClosedInU hDom false (cEnv 1) (cEnv 1))
    (hEval : ChoraEvalWith M.toUniverseModel trPred (origSatClosedF.{1} true)
      (origSatClosedF_wellScoped.{1} true) x Fin.elim0 cEnv) :
    OrigSatClosedInU hDom true (cEnv 1) (cEnv 0) := by
  have hLoc : OrigSatClosedLocal M.toUniverseModel trPred 2 true x cEnv :=
    (origSatClosedF_eval_true_local M.toUniverseModel trPred
      (origSatClosedF_wellScoped.{1} true) x cEnv).1 hEval
  have hLoc0 : OrigSatClosedAtLocal M.toUniverseModel trPred 2 true .z x cEnv := by
    simpa only [OrigSatClosedLocal] using hLoc.1
  have hcd : ChoraIndex.z.toNat < 2 := by decide
  have hfin : (⟨ChoraIndex.z.toNat, hcd⟩ : Fin 2) = 0 := by
    apply Fin.ext
    simp [ChoraIndex.toNat]
  have hTerm : OrigSatTermClosedInU hDom true (cEnv 0) := by
    have h := origSatTermClosedInU_of_strong hDom
      (origSatTermClosedInUStrong_of_local_true hDom trPred .z hcd x cEnv hMinus hLoc0.1)
    rwa [hfin] at h
  have hForm : OrigSatFormClosedInU hDom true (cEnv 0) := by
    have h := origSatFormClosedInU_of_local hDom trPred .z hcd x cEnv true hLoc0.2
    rwa [hfin] at h
  exact ⟨hTerm, hForm, fun _ => ⟨hMinus.1, hMinus.2.1⟩⟩
