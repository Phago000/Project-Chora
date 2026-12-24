/-
Copyright (c) 2026 Project Chora. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Project Chora
-/
module

public import Chora.ChoraJumpDef

/-!
# Strict growth of the Chora hierarchy

The strict jump between consecutive levels yields strict monotonicity in the
level, self-domination of the diagonal hierarchy, strict growth of its finite
iterates, and the seven-step googol chain of the Chora engine.
-/

set_option linter.style.longLine false
@[expose] public section

universe u

/-- The shallow closed formula naming `n` at level zero. -/
def binNatClosedFormula (n : ℕ) : ChoraFormula := binNatF n .x

/-- The shallow closed formula names its binary index at level zero. -/
theorem binNatClosedFormula_name (M : UniverseModel.{u}) (n : ℕ) :
    ChoraName M 0 (binNatClosedFormula n) n := by
  let h : WellScopedChora 0 0 (binNatClosedFormula n) = true :=
    binNatF_wellScoped (d := 0) (cd := 0) rfl
  refine ⟨h, fun a => ?_⟩
  rw [choraEval_zero_iff_evalWith]
  have hb := binNatF_eval M (fun _ _ => False) (d := 0) (cd := 0) n .x rfl
    h a Fin.elim0 Fin.elim0
  simpa only [binNatClosedFormula, ChoraEvalTerm] using hb

/-- Every sufficiently large code bound lies strictly below its own hierarchy step. -/
theorem lt_choraHier_self (M : UniverseModel.{u}) (level : ℕ) {n : ℕ}
    (hn : 10 ^ 10 ≤ n) : n < ChoraHier M level n := by
  have hno : noTr (binNatClosedFormula n) = true := binNatF_noTr n .x
  have hxlen : (encodeChoraTerm ChoraTerm.x).length ≤ 10 := by
    norm_num [encodeChoraTerm]
  have hdiv := binNatF_len_le_div_eight (n := n) hn (t := ChoraTerm.x) hxlen
  have hlen : (binNatClosedFormula n).len ≤ n := by
    have hd : n / 8 ≤ n := by omega
    exact le_trans hdiv hd
  exact lt_choraHier_of_noTr_name M (level := level) (binNatClosedFormula n)
    hno hlen (binNatClosedFormula_name M n)

/-- The diagonal hierarchy strictly dominates the identity above the threshold. -/
theorem lt_choraDiag_self (M : UniverseModel.{u}) {n : ℕ}
    (hn : 10 ^ 10 ≤ n) : n < ChoraDiag M n :=
  lt_choraHier_self M n hn

/-- Levels are monotone in the code bound. -/
theorem choraHier_mono_level (M : UniverseModel.{u}) {n : ℕ}
    (hn : 10 ^ 10 ≤ n) {m₁ m₂ : ℕ} (h : m₁ ≤ m₂) :
    ChoraHier M m₁ n ≤ ChoraHier M m₂ n := by
  induction m₂, h using Nat.le_induction with
  | base => rfl
  | succ m hm ih =>
      exact le_trans ih (le_of_lt (choraHier_step_strict_lt M m n hn))

/-- Levels are strictly monotone in the code bound. -/
theorem choraHier_strict_mono_level (M : UniverseModel.{u}) {n : ℕ}
    (hn : 10 ^ 10 ≤ n) {m₁ m₂ : ℕ} (h : m₁ < m₂) :
    ChoraHier M m₁ n < ChoraHier M m₂ n := by
  have hstep := choraHier_step_strict_lt M m₁ n hn
  have hmono := choraHier_mono_level M hn (Nat.succ_le_of_lt h)
  exact lt_of_lt_of_le hstep hmono

/-- The diagonal is strictly monotone above the threshold. -/
theorem choraDiag_strict_mono_above (M : UniverseModel.{u}) {n₁ n₂ : ℕ}
    (hn₁ : 10 ^ 10 ≤ n₁) (h : n₁ < n₂) :
    ChoraDiag M n₁ < ChoraDiag M n₂ := by
  unfold ChoraDiag
  exact lt_of_lt_of_le (choraHier_strict_mono_level M hn₁ h)
    (choraHier_mono_len M n₂ (le_of_lt h))

/-- Iterates of the diagonal stay above the fixed threshold. -/
theorem choraDiag_iter_ge (M : UniverseModel.{u}) {n : ℕ}
    (hn : 10 ^ 10 ≤ n) (k : ℕ) :
    10 ^ 10 ≤ (ChoraDiag M)^[k] n := by
  induction k with
  | zero => simpa only [Function.iterate_zero_apply] using hn
  | succ k ih =>
      rw [Function.iterate_succ_apply']
      exact le_trans ih (le_of_lt (lt_choraDiag_self M ih))

/-- Every diagonal iterate step is strictly increasing. -/
theorem choraDiag_iter_step_lt (M : UniverseModel.{u}) {n : ℕ}
    (hn : 10 ^ 10 ≤ n) (k : ℕ) :
    (ChoraDiag M)^[k] n < (ChoraDiag M)^[k + 1] n := by
  rw [Function.iterate_succ_apply']
  exact lt_choraDiag_self M (choraDiag_iter_ge M hn k)

private theorem choraDiag_iter_le_of_le (M : UniverseModel.{u}) {n : ℕ}
    (hn : 10 ^ 10 ≤ n) {k₁ k₂ : ℕ} (h : k₁ ≤ k₂) :
    (ChoraDiag M)^[k₁] n ≤ (ChoraDiag M)^[k₂] n := by
  induction k₂, h using Nat.le_induction with
  | base => rfl
  | succ k hk ih =>
      exact le_trans ih (le_of_lt (choraDiag_iter_step_lt M hn k))

/-- Diagonal iterates are strictly monotone in the iteration count. -/
theorem choraDiag_iter_strict_mono (M : UniverseModel.{u}) {n : ℕ}
    (hn : 10 ^ 10 ≤ n) {k₁ k₂ : ℕ} (h : k₁ < k₂) :
    (ChoraDiag M)^[k₁] n < (ChoraDiag M)^[k₂] n := by
  have hstep := choraDiag_iter_step_lt M hn k₁
  have hle := choraDiag_iter_le_of_le M hn (Nat.succ_le_of_lt h)
  exact lt_of_lt_of_le hstep hle

/-- One diagonal step is strictly below the seven-step Chora engine. -/
theorem choraDiag_lt_choraEngine (M : UniverseModel.{u}) {n : ℕ}
    (hn : 10 ^ 10 ≤ n) : ChoraDiag M n < ChoraEngine M n := by
  have h := choraDiag_iter_strict_mono M hn (k₁ := 1) (k₂ := 7) (by norm_num)
  simpa only [ChoraEngine, Function.iterate_one] using h

/-- The complete explicit googol strict chain of the Chora engine. -/
theorem choraEngine_googol_strict_chain (M : UniverseModel.{u}) :
    10 ^ 100 < (ChoraDiag M)^[1] (10 ^ 100) ∧
    (ChoraDiag M)^[1] (10 ^ 100) < (ChoraDiag M)^[2] (10 ^ 100) ∧
    (ChoraDiag M)^[2] (10 ^ 100) < (ChoraDiag M)^[3] (10 ^ 100) ∧
    (ChoraDiag M)^[3] (10 ^ 100) < (ChoraDiag M)^[4] (10 ^ 100) ∧
    (ChoraDiag M)^[4] (10 ^ 100) < (ChoraDiag M)^[5] (10 ^ 100) ∧
    (ChoraDiag M)^[5] (10 ^ 100) < (ChoraDiag M)^[6] (10 ^ 100) ∧
    (ChoraDiag M)^[6] (10 ^ 100) < ChoraEngine M (10 ^ 100) := by
  have hn : 10 ^ 10 ≤ 10 ^ 100 := by norm_num
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa only [Function.iterate_zero_apply] using
      (choraDiag_iter_step_lt M hn 0)
  · exact choraDiag_iter_step_lt M hn 1
  · exact choraDiag_iter_step_lt M hn 2
  · exact choraDiag_iter_step_lt M hn 3
  · exact choraDiag_iter_step_lt M hn 4
  · exact choraDiag_iter_step_lt M hn 5
  · simpa only [ChoraEngine] using (choraDiag_iter_step_lt M hn 6)
