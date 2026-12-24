/-
Copyright (c) 2026 Project Chora. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Project Chora
-/
module

public import Chora.NatPairDef
public import Chora.HyperGraphDef
public import Chora.Hyper10Formula

/-!
# Stage 3A-2 public declaration audit

This module prints the axiom footprints of every authored public declaration in
the three Stage 3A-2 core modules and runs the five requested regression probes.
-/
set_option linter.privateModule false
set_option linter.style.longLine false

-- NatPairDef.lean
#print axioms natPairF
#print axioms mulF_terms_scope
#print axioms mulF_eval_auto
#print axioms natPairF_terms_scope
#print axioms natPairF_wellScoped
#print axioms natPairF_noTr
#print axioms natPairF_len_le
#print axioms natPairF_eval
#print axioms natPairF_eval_auto
#print axioms natPairF_eval_nat
#print axioms code4
#print axioms code4_injective
#print axioms code4F
#print axioms code4F_wellScoped
#print axioms code4F_noTr
#print axioms code4F_len_le
#print axioms code4F_eval
#print axioms code4F_terms_scope
#print axioms code4F_eval_auto
#print axioms code4F_eval_nat
#print axioms constNatF
#print axioms constNatF_wellScoped
#print axioms constNatF_noTr
#print axioms constNatF_len_le
#print axioms constNatF_eval
#print axioms constNatF_terms_scope
#print axioms constNatF_eval_auto
#print axioms hundredF
#print axioms hundredF_wellScoped
#print axioms hundredF_noTr
#print axioms hundredF_len_le
#print axioms hundredF_eval

-- HyperGraphDef.lean
#print axioms hyperRuleZeroF
#print axioms hyperRuleBaseF
#print axioms hyperRuleStepF
#print axioms hyperGraphF
#print axioms hyperClosedZero
#print axioms hyperClosedBase
#print axioms hyperClosedStep
#print axioms hyperClosed
#print axioms hyperRuleZeroF_wellScoped
#print axioms hyperRuleBaseF_wellScoped
#print axioms hyperRuleStepF_wellScoped
#print axioms hyperGraphF_wellScoped
#print axioms hyperRuleZeroF_noTr
#print axioms hyperRuleBaseF_noTr
#print axioms hyperRuleStepF_noTr
#print axioms hyperGraphF_noTr
#print axioms hyperRuleZeroF_len_le
#print axioms hyperRuleBaseF_len_le
#print axioms hyperRuleStepF_len_le
#print axioms hyperGraphF_len_le
#print axioms hyperRuleZeroF_eval
#print axioms hyperRuleBaseF_eval
#print axioms hyperRuleStepF_eval
#print axioms hyperGraphF_eval
#print axioms hyperGraphF_eval_nat

-- Hyper10Formula.lean
#print axioms googolFormula
#print axioms hyper10Formula
#print axioms googolFormula_unaryClosed
#print axioms hyper10Formula_unaryClosed
#print axioms googolFormula_noTr
#print axioms hyper10Formula_noTr
#print axioms googolFormula_len_le
#print axioms hyper10Formula_len_le
#print axioms googolFormula_name
#print axioms hyper10Formula_name
#print axioms hyper10_lt_choraEngine
#print axioms googol_lt_choraEngine

-- Requested regression probes

private def natLTEnv4 (a b c d : ℕ) : Fin 4 → HigherObj NatLTModel.Carrier :=
  Fin.cases (baseObj NatLTModel a)
    (Fin.cases (baseObj NatLTModel b)
      (Fin.cases (baseObj NatLTModel c)
        (Fin.cases (baseObj NatLTModel d) Fin.elim0)))

example : ChoraEval NatLTModel 0 (natPairF (var 0) (var 1) (var 2))
    (natPairF_wellScoped (wellScoped_var (d := 3) (by omega))
      (wellScoped_var (d := 3) (k := 1) (by omega))
      (wellScoped_var (d := 3) (k := 2) (by omega)))
    (baseObj NatLTModel (Nat.pair 2 3)) (natLTEnv 2 3 (Nat.pair 2 3))
    Fin.elim0 := by
  let ha : WellScopedChoraTerm 3 (var 0) = true :=
    wellScoped_var (d := 3) (by omega)
  let hb : WellScopedChoraTerm 3 (var 1) = true :=
    wellScoped_var (d := 3) (k := 1) (by omega)
  let hp : WellScopedChoraTerm 3 (var 2) = true :=
    wellScoped_var (d := 3) (k := 2) (by omega)
  let h := natPairF_wellScoped ha hb hp
  change ChoraEval NatLTModel 0 (natPairF (var 0) (var 1) (var 2))
    h (baseObj NatLTModel (Nat.pair 2 3)) (natLTEnv 2 3 (Nat.pair 2 3))
    Fin.elim0
  exact (choraEval_zero_iff_evalWith NatLTModel
    (natPairF (var 0) (var 1) (var 2)) h _ _ _).2
    ((natPairF_eval_nat NatLTModel (fun _ _ => False)
      (var 0) (var 1) (var 2) ha hb hp h _ _ _ 2 3 (Nat.pair 2 3)
      rfl rfl rfl).2 rfl)

example : ChoraEval NatLTModel 0
    (hyperGraphF (var 0) (var 1) (var 2) (var 3))
    (hyperGraphF_wellScoped (d := 4) (wellScoped_var (d := 4) (by omega))
      (wellScoped_var (d := 4) (k := 1) (by omega))
      (wellScoped_var (d := 4) (k := 2) (by omega))
      (wellScoped_var (d := 4) (k := 3) (by omega)))
    (baseObj NatLTModel (NatLTModel.natEmbed 16)) (natLTEnv4 2 2 3 16)
    Fin.elim0 := by
  let hk : WellScopedChoraTerm 4 (var 0) = true :=
    wellScoped_var (d := 4) (by omega)
  let ha : WellScopedChoraTerm 4 (var 1) = true :=
    wellScoped_var (d := 4) (k := 1) (by omega)
  let hb : WellScopedChoraTerm 4 (var 2) = true :=
    wellScoped_var (d := 4) (k := 2) (by omega)
  let hr : WellScopedChoraTerm 4 (var 3) = true :=
    wellScoped_var (d := 4) (k := 3) (by omega)
  let h := hyperGraphF_wellScoped hk ha hb hr
  change ChoraEval NatLTModel 0 (hyperGraphF (var 0) (var 1) (var 2) (var 3))
    h (baseObj NatLTModel (NatLTModel.natEmbed 16)) (natLTEnv4 2 2 3 16)
    Fin.elim0
  exact (choraEval_zero_iff_evalWith NatLTModel
    (hyperGraphF (var 0) (var 1) (var 2) (var 3)) h _ _ _).2
    ((hyperGraphF_eval_nat NatLTModel (fun _ _ => False)
      (var 0) (var 1) (var 2) (var 3) hk ha hb hr h _ _ _
      2 2 3 16 rfl rfl rfl rfl).2 knuthUp_two_three_eq)

example : ¬ ChoraEval NatLTModel 0
    (hyperGraphF (var 0) (var 1) (var 2) (var 3))
    (hyperGraphF_wellScoped (d := 4) (wellScoped_var (d := 4) (by omega))
      (wellScoped_var (d := 4) (k := 1) (by omega))
      (wellScoped_var (d := 4) (k := 2) (by omega))
      (wellScoped_var (d := 4) (k := 3) (by omega)))
    (baseObj NatLTModel (NatLTModel.natEmbed 15)) (natLTEnv4 2 2 3 15)
    Fin.elim0 := by
  intro hc
  let hk : WellScopedChoraTerm 4 (var 0) = true :=
    wellScoped_var (d := 4) (by omega)
  let ha : WellScopedChoraTerm 4 (var 1) = true :=
    wellScoped_var (d := 4) (k := 1) (by omega)
  let hb : WellScopedChoraTerm 4 (var 2) = true :=
    wellScoped_var (d := 4) (k := 2) (by omega)
  let hr : WellScopedChoraTerm 4 (var 3) = true :=
    wellScoped_var (d := 4) (k := 3) (by omega)
  let h := hyperGraphF_wellScoped hk ha hb hr
  change ChoraEval NatLTModel 0 (hyperGraphF (var 0) (var 1) (var 2) (var 3))
    h (baseObj NatLTModel (NatLTModel.natEmbed 15)) (natLTEnv4 2 2 3 15)
    Fin.elim0 at hc
  have hval := (choraEval_zero_iff_evalWith NatLTModel
    (hyperGraphF (var 0) (var 1) (var 2) (var 3)) h _ _ _).1 hc
  have he := (hyperGraphF_eval_nat NatLTModel (fun _ _ => False)
    (var 0) (var 1) (var 2) (var 3) hk ha hb hr h _ _ _
    2 2 3 15 rfl rfl rfl rfl).1 hval
  rw [knuthUp_two_three_eq] at he
  omega

example : ChoraName NatLTModel 0 googolFormula (10 ^ 100) :=
  googolFormula_name NatLTModel

example : ChoraName NatLTModel 0 hyper10Formula hyper10 :=
  hyper10Formula_name NatLTModel

example : hyper10 < ChoraEngine NatLTModel (10 ^ 100) :=
  hyper10_lt_choraEngine NatLTModel
