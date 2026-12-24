/-
Copyright (c) 2026 Project Chora. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Project Chora
-/
module
public import Chora.OrigSatClosedInU
public import Chora.OrigSatTermClauses
public import Chora.OrigSatFormClauses
public import Chora.OrigSatTermLenF
public import Chora.OrigSatFormLenF
/-!
# The original satisfaction closure formula: definitions and bounds

`origSatClosedF useTheta` is the conjunction of the term and formula clauses
built in `OrigSatTermClauses` and `OrigSatFormClauses`.  The theta clauses are
present only for `useTheta = true`.  The matching pure predicate is
`OrigSatClosedInU` (see `OrigSatClosedInU.lean`): its environment hypotheses
carry the containment `∀ k, env k ∈ univCarrier M (origCnf k)`.  The full
`OrigSatClosed` of `OrigSatBase2` is not equivalent to this formula (it allows
environments and unary witnesses outside the carrier).

This file contains the pure definitions, the well-scopedness, truth-freeness
and length bounds, and the one-way consequences for canonical class
environments.  The semantic evaluation bridge is in `OrigSatClosedBridge`.
-/
set_option linter.style.longLine false
set_option linter.unusedSimpArgs false
set_option linter.style.multiGoal false
set_option linter.style.numericProjections false
set_option linter.longDeclaration false
set_option linter.unusedVariables false
@[expose] public section

/-- Conjunction of term and formula clauses at the given class index. -/
noncomputable def origSatClosedFAt.{u} (useTheta : Bool) (cIdx : ChoraIndex) :
    ChoraFormula :=
  andF (origSatTermClosedFAt.{u} useTheta cIdx)
    (origSatFormClosedFAt.{u} useTheta cIdx)

/-- The parameterized original satisfaction closure formula. -/
noncomputable def origSatClosedF.{u} (useTheta : Bool) : ChoraFormula :=
  match useTheta with
  | false => origSatClosedFAt.{u} false .z
  | true => andF (origSatClosedFAt.{u} true .z) (origSatClosedFAt.{u} false (.s .z))

theorem origSatClosedFAt_wellScoped.{u} {cd : ℕ} {cIdx : ChoraIndex}
    (hcd : cIdx.toNat < cd) :
    WellScopedChora 0 cd (origSatClosedFAt.{u} false cIdx) = true := by
  unfold origSatClosedFAt
  exact andF_wellScoped (origSatTermClosedFAt_wellScoped hcd)
    (origSatFormClosedFAt_wellScoped hcd)

theorem origSatClosedFAt_true_wellScoped.{u} {cIdx : ChoraIndex}
    (hcd : cIdx.toNat < 2) :
    WellScopedChora 0 2 (origSatClosedFAt.{u} true cIdx) = true := by
  unfold origSatClosedFAt
  exact andF_wellScoped (origSatTermClosedFAt_true_wellScoped hcd)
    (origSatFormClosedFAt_wellScoped_true hcd)

theorem origSatClosedFAt_noTr.{u} (useTheta : Bool) (cIdx : ChoraIndex) :
    noTr (origSatClosedFAt.{u} useTheta cIdx) = true := by
  unfold origSatClosedFAt
  exact andF_noTr (origSatTermClosedFAt_noTr useTheta cIdx)
    (origSatFormClosedFAt_noTr useTheta cIdx)

theorem origSatClosedF_wellScoped.{u} (useTheta : Bool) :
    WellScopedChora 0 (if useTheta then 2 else 1) (origSatClosedF.{u} useTheta) = true := by
  cases useTheta with
  | false =>
      change WellScopedChora 0 1 (origSatClosedFAt.{u} false .z) = true
      exact origSatClosedFAt_wellScoped (by decide)
  | true =>
      change WellScopedChora 0 2
        (andF (origSatClosedFAt.{u} true .z) (origSatClosedFAt.{u} false (.s .z))) = true
      apply andF_wellScoped
      · exact origSatClosedFAt_true_wellScoped (by decide)
      · exact origSatClosedFAt_wellScoped (cIdx := .s .z) (by decide)

theorem origSatClosedF_noTr.{u} (useTheta : Bool) :
    noTr (origSatClosedF.{u} useTheta) = true := by
  cases useTheta with
  | false => exact origSatClosedFAt_noTr false .z
  | true =>
      change noTr (andF (origSatClosedFAt.{u} true .z)
        (origSatClosedFAt.{u} false (.s .z))) = true
      exact andF_noTr (origSatClosedFAt_noTr true .z)
        (origSatClosedFAt_noTr false (.s .z))

/-! ## Canonical membership and one-way `OrigSatClosed` consequences -/

variable {h : ∃ κ : Ordinal.{0}, TI κ} {M : LNGNAdmissibleModel.{1}}

/-- Canonical evaluated term values stay in the universe carrier when the
environment values do. -/
theorem origEvalTermM_mem_univCarrier (hDom : OrigDomModel h M) (useTheta : Bool)
    {k : ℕ} {env : ℕ → M.Carrier}
    (hInU : ∀ j : ℕ, M.mem (env j) (univCarrier M (origCnf k))) (t : OrigTerm) :
    M.mem (OrigEvalTermM hDom useTheta k env t) (univCarrier M (origCnf k)) := by
  have hαlt : origLevel k < leastTI h :=
    lt_trans (lt_trans (cnf_toOrdinal_lt_eps0 (origCnf k)) (eps0_lt_kappaEps0 h))
      (kappaEps0_lt_leastTI h)
  have h0 : (∅ : ZFSet.{0}) ∈ origU h (origLevel k) :=
    Grothendieck.empty_mem (inaccOrd_card_isInaccessible_all h (origLevel k) hαlt)
  have hu : ∀ x ∈ origU h (origLevel k), origUFnAt h (origLevel k) x ∈ origU h (origLevel k) := by
    intro x hx
    unfold origUFnAt
    by_cases hc : univFnFull h x ∈ origU h (origLevel k)
    · rw [ite_eq_left hc]; exact hc
    · rw [ite_eq_right hc]; exact h0
  have ht : ∀ x ∈ origU h (origLevel k),
      origThetaFn h useTheta k x ∈ origU h (origLevel k) := by
    intro x hx
    unfold origThetaFn
    by_cases hb : useTheta = true
    · rw [ite_eq_left hb]; exact origHenkinAt_mem_univ h hαlt x
    · rw [ite_eq_right hb]; exact h0
  have henv : ∀ j : ℕ, hDom.val (env j) ∈ origU h (origLevel k) := by
    intro j
    have hm := (hDom.val_mem_iff _ _).1 (hInU j)
    rwa [hDom.univCarrier_val] at hm
  have hmem : OrigEvalTerm (origU h (origLevel k)) (origUFnAt h (origLevel k))
      (origThetaFn h useTheta k) (fun j => hDom.val (env j)) t ∈ origU h (origLevel k) :=
    origEvalTerm_mem_of_closed (origU h (origLevel k)) (origUFnAt h (origLevel k))
      (origThetaFn h useTheta k) h0 hu ht (fun j => hDom.val (env j)) henv t
  rw [hDom.val_mem_iff, hDom.univCarrier_val]
  rw [val_OrigEvalTermM hDom useTheta k env t]
  exact hmem

/-- If the formula evaluates in a class environment whose main class is the
canonical false-theta class, then that class is fully `OrigSatClosed`. -/
theorem origSatClosed_of_eval_false (hDom : OrigDomModel h M)
    (trPred : HigherObj M.Carrier → HigherObj M.Carrier → Prop)
    (x : HigherObj M.Carrier) (cEnv : Fin 1 → MetaClass M.Carrier)
    (_hEval : ChoraEvalWith M.toUniverseModel trPred (origSatClosedF.{1} false)
      (origSatClosedF_wellScoped false) x Fin.elim0 cEnv)
    (hc : cEnv 0 = origSatMetaClass hDom false) :
    OrigSatClosed hDom false (cEnv 0) (cEnv 0) := by
  rw [hc]
  exact origSatClosed_metaClass_false hDom (origSatMetaClass hDom false)

/-- If the formula evaluates in a class environment whose main class is the
canonical true-theta class and whose half class is the canonical false-theta
class, then the pair is fully `OrigSatClosed`. -/
theorem origSatClosed_of_eval_true (hDom : OrigDomModel h M)
    (trPred : HigherObj M.Carrier → HigherObj M.Carrier → Prop)
    (x : HigherObj M.Carrier) (cEnv : Fin 2 → MetaClass M.Carrier)
    (_hEval : ChoraEvalWith M.toUniverseModel trPred (origSatClosedF.{1} true)
      (origSatClosedF_wellScoped true) x Fin.elim0 cEnv)
    (hc0 : cEnv 0 = origSatMetaClass hDom true)
    (hc1 : cEnv 1 = origSatMetaClass hDom false) :
    OrigSatClosed hDom true (cEnv 1) (cEnv 0) := by
  rw [hc0, hc1]
  exact origSatClosed_metaClass_true hDom
    (origSatClosed_metaClass_false hDom (origSatMetaClass hDom false))

/-- Forward direction: evaluation of the closure at a class environment that
agrees with the canonical class yields the restricted closure predicate. -/
theorem origSatClosedInU_of_eval_false (hDom : OrigDomModel h M)
    (trPred : HigherObj M.Carrier → HigherObj M.Carrier → Prop)
    (x : HigherObj M.Carrier) (cEnv : Fin 1 → MetaClass M.Carrier)
    (hEval : ChoraEvalWith M.toUniverseModel trPred (origSatClosedF.{1} false)
      (origSatClosedF_wellScoped false) x Fin.elim0 cEnv)
    (hc : cEnv 0 = origSatMetaClass hDom false) :
    OrigSatClosedInU hDom false (cEnv 0) (cEnv 0) :=
  origSatClosed_to_inU hDom false (origSatClosed_of_eval_false hDom trPred x cEnv hEval hc)

/-- Forward direction for the theta-enabled closure: evaluation at a class
environment whose two classes are the canonical ones yields the restricted
closure predicate. -/
theorem origSatClosedInU_of_eval_true (hDom : OrigDomModel h M)
    (trPred : HigherObj M.Carrier → HigherObj M.Carrier → Prop)
    (x : HigherObj M.Carrier) (cEnv : Fin 2 → MetaClass M.Carrier)
    (hEval : ChoraEvalWith M.toUniverseModel trPred (origSatClosedF.{1} true)
      (origSatClosedF_wellScoped true) x Fin.elim0 cEnv)
    (hc0 : cEnv 0 = origSatMetaClass hDom true)
    (hc1 : cEnv 1 = origSatMetaClass hDom false) :
    OrigSatClosedInU hDom true (cEnv 1) (cEnv 0) :=
  origSatClosed_to_inU hDom true (origSatClosed_of_eval_true hDom trPred x cEnv hEval hc0 hc1)

/-! ## Length bounds -/

theorem origSatTermClosedFAt_len_le (useTheta : Bool) (cIdx : ChoraIndex)
    (hcIdx : cIdx.toNat ≤ 1) :
    (origSatTermClosedFAt.{u} useTheta cIdx).len ≤ 10 ^ 83 := by
  cases useTheta with
  | false =>
      simp only [origSatTermClosedFAt, andF_len]
      have h1 := origSatTermVarRuleF_len_le cIdx hcIdx
      have h2 := origSatTermConstRuleF_len_le cIdx hcIdx
      have h3 := origSatTermFuncRuleF_len_le false cIdx hcIdx
      have h4 := origSatTermUnivRuleF_len_le false cIdx hcIdx
      omega
  | true =>
      simp only [origSatTermClosedFAt, andF_len]
      have h1 := origSatTermVarRuleF_len_le cIdx hcIdx
      have h2 := origSatTermConstRuleF_len_le cIdx hcIdx
      have h3 := origSatTermFuncRuleF_len_le true cIdx hcIdx
      have h4 := origSatTermUnivRuleF_len_le true cIdx hcIdx
      have h5 := origSatTermThetaRuleF_len_le cIdx hcIdx
      omega

theorem origSatFormClosedFAt_len_le (useTheta : Bool) (cIdx : ChoraIndex)
    (hcIdx : cIdx.toNat ≤ 1) :
    (origSatFormClosedFAt.{u} useTheta cIdx).len ≤ 10 ^ 83 := by
  have hb := origSatFormBotRuleF_len_le cIdx hcIdx
  cases useTheta with
  | false =>
      simp only [origSatFormClosedFAt, andF_len]
      have h1 := origSatFormMemRuleF_len_le false cIdx hcIdx
      have h2 := origSatFormRelRuleF_len_le false cIdx hcIdx
      have h3 := origSatFormNegRuleF_len_le false cIdx hcIdx
      have h4 := origSatFormImpRuleF_len_le false cIdx hcIdx
      have h5 := origSatFormExRuleF_len_le false cIdx hcIdx
      omega
  | true =>
      simp only [origSatFormClosedFAt, andF_len]
      have h1 := origSatFormMemRuleF_len_le true cIdx hcIdx
      have h2 := origSatFormRelRuleF_len_le true cIdx hcIdx
      have h3 := origSatFormNegRuleF_len_le true cIdx hcIdx
      have h4 := origSatFormImpRuleF_len_le true cIdx hcIdx
      have h5 := origSatFormExRuleF_len_le true cIdx hcIdx
      omega

theorem origSatClosedFAt_len_le (useTheta : Bool) (cIdx : ChoraIndex)
    (hcIdx : cIdx.toNat ≤ 1) :
    (origSatClosedFAt.{u} useTheta cIdx).len ≤ 10 ^ 84 := by
  unfold origSatClosedFAt
  simp only [andF_len]
  have ht := origSatTermClosedFAt_len_le useTheta cIdx hcIdx
  have hf := origSatFormClosedFAt_len_le useTheta cIdx hcIdx
  omega

theorem origSatClosedF_len_le.{u} (useTheta : Bool) :
    (origSatClosedF.{u} useTheta).len ≤ 10 ^ 85 := by
  cases useTheta with
  | false =>
      have h := origSatClosedFAt_len_le.{u} false .z (by decide)
      change (origSatClosedFAt.{u} false .z).len ≤ 10 ^ 85
      omega
  | true =>
      have h1 := origSatClosedFAt_len_le.{u} true .z (by decide)
      have h2 := origSatClosedFAt_len_le.{u} false (.s .z) (by decide)
      change (andF (origSatClosedFAt.{u} true .z) (origSatClosedFAt.{u} false (.s .z))).len ≤ 10 ^ 85
      simp only [andF_len]
      omega
