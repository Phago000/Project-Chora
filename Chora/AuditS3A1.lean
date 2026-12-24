/-
Copyright (c) 2026 Project Chora. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Project Chora
-/
module

public import Chora.ChoraDSL
public import Chora.StdNatDef
public import Chora.PairRelDef
public import Chora.ArithBootstrap

/-!
# Stage 3A-1 public declaration audit

This module prints the axiom footprints of every authored public declaration in
the four Stage 3A-1 core modules and runs the five requested regression probes.
-/
set_option linter.privateModule false

-- ChoraDSL.lean
#print axioms idxOfNat
#print axioms var
#print axioms liftIdx
#print axioms liftTerm
#print axioms idxOfNat_toNat
#print axioms liftIdx_toNat
#print axioms liftTerm_zero
#print axioms liftTerm_len_le
#print axioms var_len
#print axioms wellScoped_var
#print axioms wellScoped_liftTerm
#print axioms wellScoped_of_liftTerm_succ
#print axioms wellScoped_var_of_succ
#print axioms choraEvalTerm_var_zero
#print axioms choraEvalTerm_var_succ
#print axioms choraEvalTerm_var_succ_auto
#print axioms choraEvalTerm_liftTerm_zero
#print axioms choraEvalTerm_liftTerm_zero_auto
#print axioms choraEvalTerm_liftTerm_succ
#print axioms notF
#print axioms andF
#print axioms orF
#print axioms impF
#print axioms iffF
#print axioms existsF
#print axioms forallF
#print axioms existsClassF
#print axioms forallClassF
#print axioms notF_wellScoped
#print axioms andF_wellScoped
#print axioms orF_wellScoped
#print axioms impF_wellScoped
#print axioms iffF_wellScoped
#print axioms existsF_wellScoped
#print axioms forallF_wellScoped
#print axioms existsClassF_wellScoped
#print axioms forallClassF_wellScoped
#print axioms notF_noTr
#print axioms andF_noTr
#print axioms orF_noTr
#print axioms impF_noTr
#print axioms iffF_noTr
#print axioms existsF_noTr
#print axioms forallF_noTr
#print axioms existsClassF_noTr
#print axioms forallClassF_noTr
#print axioms notF_len
#print axioms andF_len
#print axioms orF_len
#print axioms impF_len
#print axioms iffF_len
#print axioms existsF_len
#print axioms forallF_len
#print axioms existsClassF_len
#print axioms forallClassF_len
#print axioms notF_eval
#print axioms andF_eval
#print axioms orF_eval
#print axioms impF_eval
#print axioms iffF_eval
#print axioms existsF_eval
#print axioms forallF_eval
#print axioms existsClassF_eval
#print axioms forallClassF_eval
#print axioms choraEval_zero_iff_evalWith

-- StdNatDef.lean
#print axioms sameBlockF
#print axioms baseF
#print axioms zeroF
#print axioms succF
#print axioms stdZeroMemberF
#print axioms stdClosedBodyF
#print axioms stdClosedF
#print axioms stdNatF
#print axioms natLtF
#print axioms natLeF
#print axioms memF_wellScoped
#print axioms eqF_wellScoped
#print axioms sameBlockF_wellScoped
#print axioms baseF_wellScoped
#print axioms zeroF_wellScoped
#print axioms succF_wellScoped
#print axioms stdZeroMemberF_wellScoped
#print axioms stdClosedF_wellScoped
#print axioms stdNatF_wellScoped
#print axioms natLtF_wellScoped
#print axioms natLeF_wellScoped
#print axioms sameBlockF_noTr
#print axioms baseF_noTr
#print axioms zeroF_noTr
#print axioms succF_noTr
#print axioms stdNatF_noTr
#print axioms natLtF_noTr
#print axioms natLeF_noTr
#print axioms memF_len
#print axioms eqF_len
#print axioms sameBlockF_len_le
#print axioms baseF_len_le
#print axioms zeroF_len_le
#print axioms succF_len_le
#print axioms stdNatF_len_le
#print axioms natLtF_len
#print axioms natLeF_len_le
#print axioms sameBlockF_eval
#print axioms baseF_eval
#print axioms zeroF_eval
#print axioms succF_eval
#print axioms zeroF_term_scope
#print axioms succF_terms_scope
#print axioms stdNatF_term_scope
#print axioms zeroF_eval_auto
#print axioms zeroF_eval_notF_auto
#print axioms notF_zeroF_eval_auto
#print axioms succF_eval_auto
#print axioms natEmbed_mem_iff
#print axioms natEmbed_le_iff
#print axioms stdNatF_eval
#print axioms succF_eval_nat_left
#print axioms natLtF_eval_nat
#print axioms natLeF_eval_nat
#print axioms stdNatF_eval_auto
#print axioms natLtF_terms_scope
#print axioms natLeF_terms_scope
#print axioms natLtF_eval_auto
#print axioms natLeF_eval_auto

-- PairRelDef.lean
#print axioms pairInF
#print axioms pairInF_wellScoped
#print axioms pairInF_noTr
#print axioms pairInF_len_le
#print axioms pairInF_eval
#print axioms pairInF_term_scopes
#print axioms pairInF_eval_auto
#print axioms symRelObj
#print axioms pairIn_symRelObj_iff
#print axioms nondecSymGraph
#print axioms nondecSymGraph_symm
#print axioms nondecSymGraph_at
#print axioms succObj_iff_base
#print axioms succCond_base
#print axioms succObj_eq_of_base_left
#print axioms nondec_pair_iff
#print axioms mulBranchForm
#print axioms nondec_mul_pair_iff
#print axioms natLTEnv

-- ArithBootstrap.lean
#print axioms addF
#print axioms mulF
#print axioms addF_wellScoped
#print axioms mulF_wellScoped
#print axioms addF_noTr
#print axioms mulF_noTr
#print axioms addF_len_le
#print axioms mulF_len_le
#print axioms addF_eval
#print axioms addF_eval_nat
#print axioms addF_terms_scope
#print axioms addF_eval_auto
#print axioms mulF_eval
#print axioms mulF_eval_nat
#print axioms natLT_addF_eval
#print axioms natLT_mulF_eval

-- Requested regression probes
example : ChoraEval NatLTModel 0 (stdNatF .x)
    (stdNatF_wellScoped (d := 0) (t := .x) rfl)
    (baseObj NatLTModel (7 : ℕ)) Fin.elim0 Fin.elim0 := by
  apply (choraEval_zero_iff_evalWith NatLTModel (stdNatF .x) _ _ _ _).2
  exact (stdNatF_eval NatLTModel (fun _ _ => False) .x
    (stdNatF_wellScoped (d := 0) (t := .x) rfl) rfl
    (baseObj NatLTModel (7 : ℕ)) Fin.elim0 Fin.elim0).2 ⟨7, rfl⟩
example : ChoraEval NatLTModel 0 (addF (var 0) (var 1) (var 2))
    (addF_wellScoped (d := 3) (wellScoped_var (d := 3) (by omega))
      (wellScoped_var (d := 3) (k := 1) (by omega))
      (wellScoped_var (d := 3) (k := 2) (by omega)))
    (baseObj NatLTModel (0 : ℕ)) (natLTEnv 2 3 5) Fin.elim0 :=
  (natLT_addF_eval 2 3 5).2 rfl
example : ¬ ChoraEval NatLTModel 0 (addF (var 0) (var 1) (var 2))
    (addF_wellScoped (d := 3) (wellScoped_var (d := 3) (by omega))
      (wellScoped_var (d := 3) (k := 1) (by omega))
      (wellScoped_var (d := 3) (k := 2) (by omega)))
    (baseObj NatLTModel (0 : ℕ)) (natLTEnv 2 3 6) Fin.elim0 := by
  intro h
  have h63 := (natLT_addF_eval 2 3 6).1 h
  omega
example : ChoraEval NatLTModel 0 (mulF (var 0) (var 1) (var 2))
    (mulF_wellScoped (d := 3) (wellScoped_var (d := 3) (by omega))
      (wellScoped_var (d := 3) (k := 1) (by omega))
      (wellScoped_var (d := 3) (k := 2) (by omega)))
    (baseObj NatLTModel (0 : ℕ)) (natLTEnv 0 5 0) Fin.elim0 :=
  (natLT_mulF_eval 0 5 0).2 rfl
example : ChoraEval NatLTModel 0 (mulF (var 0) (var 1) (var 2))
    (mulF_wellScoped (d := 3) (wellScoped_var (d := 3) (by omega))
      (wellScoped_var (d := 3) (k := 1) (by omega))
      (wellScoped_var (d := 3) (k := 2) (by omega)))
    (baseObj NatLTModel (0 : ℕ)) (natLTEnv 3 4 12) Fin.elim0 :=
  (natLT_mulF_eval 3 4 12).2 rfl
example : ¬ ChoraEval NatLTModel 0 (mulF (var 0) (var 1) (var 2))
    (mulF_wellScoped (d := 3) (wellScoped_var (d := 3) (by omega))
      (wellScoped_var (d := 3) (k := 1) (by omega))
      (wellScoped_var (d := 3) (k := 2) (by omega)))
    (baseObj NatLTModel (0 : ℕ)) (natLTEnv 3 4 11) Fin.elim0 := by
  intro h
  have h := (natLT_mulF_eval 3 4 11).1 h
  omega
example : noTr (addF .x .x .x) = true ∧ noTr (mulF .x .x .x) = true :=
  ⟨addF_noTr .x .x .x, mulF_noTr .x .x .x⟩
example : (mulF .x .x .x).len ≤ 10 ^ 5 := by
  have h := mulF_len_le .x .x .x
  have hx : (encodeChoraTerm .x).length = 1 := rfl
  rw [hx] at h
  change (mulF .x .x .x).len ≤ 100000
  omega
