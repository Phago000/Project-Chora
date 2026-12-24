/-
Copyright (c) 2026 Project Chora. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Project Chora
-/
module
public import Chora.OrigStepLenFreeInRules
public import Chora.OrigHenkinAtF
/-!
# Coarse length bounds for the components of the Henkin value formula

These linear bounds on the environment, witness-set and unary theta-free
formula components feed the coarse bound on `origHenkinAtF`.
-/
set_option linter.style.longLine false
set_option linter.unusedSimpArgs false
set_option linter.style.multiGoal false
set_option linter.style.numericProjections false
set_option linter.longDeclaration false
set_option linter.constructorNameAsVariable false
@[expose] public section

theorem hAtom_len (a b : ChoraTerm) :
    (ChoraFormula.h a b).len = (encodeChoraTerm a).length + (encodeChoraTerm b).length + 1 := by
  simp only [ChoraFormula.len, ChoraFormula.encode, List.length_cons, List.length_append]
  omega

theorem origNoThetaSyntaxF_len_le_lin.{u} (c : ChoraTerm) :
    (origNoThetaSyntaxF.{u} (var 1) (liftTerm 2 c) (var 0)).len ≤
      10 ^ 60 * ((encodeChoraTerm c).length + 10) + 10 ^ 60 := by
  unfold origNoThetaSyntaxF
  have h := origSyntaxGenF_len_le false (var 1) (liftTerm 2 c) (var 0)
  have hcl := origSyntaxClosedF_len_le_num.{u} false
  have h0 := var_len 0
  have h1 := var_len 1
  have hl := liftTerm_len_le 2 c
  have hm := origSyntaxMemF_len_le (liftTerm 1 (var 1)) (liftTerm 1 (liftTerm 2 c))
    (liftTerm 1 (var 0)) (var 0)
  have hl1 := liftTerm_len_le 1 (var 1)
  have hl2 := liftTerm_len_le 1 (liftTerm 2 c)
  have hl3 := liftTerm_len_le 1 (var 0)
  refine le_trans h ?_
  omega

theorem origNoThetaFormF_len_le_lin.{u} (c : ChoraTerm) :
    (origNoThetaFormF.{u} c).len ≤
      10 ^ 60 * ((encodeChoraTerm c).length + 20) + 10 ^ 60 := by
  have h := origNoThetaFormF_len_le c
  have h1 := constNatF_len_le 2 (var 1)
  have h0 := constNatF_len_le 0 (var 0)
  have hv1 := var_len 1
  have hv0 := var_len 0
  have hs := origNoThetaSyntaxF_len_le_lin.{u} c
  refine le_trans h ?_
  omega

theorem origFreeInF_len_le_lin.{u} (kind code k : ChoraTerm) :
    (origFreeInF.{u} kind code k).len ≤
      10 ^ 67 * ((encodeChoraTerm kind).length + (encodeChoraTerm code).length +
        (encodeChoraTerm k).length + 10) + 10 ^ 67 := by
  have h := origFreeInF_len_le kind code k
  have hcl := origFreeInClosedF_len_le_num.{u}
  have h0 := var_len 0
  have hk := stdNatF_len_le kind
  have hc := stdNatF_len_le code
  have hk2 := stdNatF_len_le k
  have hl1k := liftTerm_len_le 1 kind
  have hl1c := liftTerm_len_le 1 code
  have hl1m := liftTerm_len_le 1 k
  have hm := origSyntaxMemF_len_le (liftTerm 1 kind) (liftTerm 1 code) (liftTerm 1 k) (var 0)
  refine le_trans h ?_
  omega

theorem origUnaryNoThetaInF_len_le_lin.{u} (c i : ChoraTerm) :
    (origUnaryNoThetaInF.{u} c i).len ≤
      10 ^ 70 * ((encodeChoraTerm c).length + (encodeChoraTerm i).length + 20) := by
  unfold origUnaryNoThetaInF
  have h := origUnaryNoThetaInF_len_le c i
  have h0 := var_len 0
  have hc1 := constNatF_len_le 2 (var 0)
  have hlc := liftTerm_len_le 1 c
  have hli := liftTerm_len_le 1 i
  have hF := origFreeInF_len_le_lin (var 0) (liftTerm 1 c) (liftTerm 1 i)
  refine le_trans h ?_
  omega

theorem origUnaryNoThetaBodyF_len_le_lin.{u} (c i : ChoraTerm) :
    (origUnaryNoThetaBodyF.{u} c i).len ≤
      10 ^ 70 * ((encodeChoraTerm c).length + (encodeChoraTerm i).length + 30) := by
  unfold origUnaryNoThetaBodyF
  have h := origUnaryNoThetaBodyF_len_le c i
  have h0 := var_len 0
  have hstd0 : (stdNatF (var 0)).len ≤ 1480 := by
    have h' := stdNatF_len_le (var 0)
    rw [h0] at h'
    omega
  have hIn := origUnaryNoThetaInF_len_le_lin c (var 0)
  have heq := eqF_len (var 0) i
  refine le_trans h ?_
  omega

theorem origUnaryNoThetaF_len_le_lin.{u} (c i : ChoraTerm) :
    (origUnaryNoThetaF.{u} c i).len ≤
      10 ^ 71 * ((encodeChoraTerm c).length + (encodeChoraTerm i).length + 40) := by
  have h := origUnaryNoThetaF_len_le c i
  have hc1 := stdNatF_len_le c
  have hi1 := stdNatF_len_le i
  have hNF := origNoThetaFormF_len_le_lin.{u} c
  have hIn := origUnaryNoThetaInF_len_le_lin.{u} c i
  have hlc := liftTerm_len_le 1 c
  have hli := liftTerm_len_le 1 i
  have hBody := origUnaryNoThetaBodyF_len_le_lin.{u} (liftTerm 1 c) (liftTerm 1 i)
  refine le_trans h ?_
  omega

theorem origEnvAllF_len_le_lin (E x : ChoraTerm) :
    (origEnvAllF E x).len ≤
      10 ^ 10 * ((encodeChoraTerm E).length + (encodeChoraTerm x).length + 20) := by
  unfold origEnvAllF
  have h0 := var_len 0
  have hstd : (stdNatF (var 0)).len ≤ 1480 := by
    have h' := stdNatF_len_le (var 0)
    rw [h0] at h'
    omega
  have hL := envLookupF_len_le (liftTerm 1 E) (var 0) (liftTerm 1 x)
  have hlE := liftTerm_len_le 1 E
  have hlx := liftTerm_len_le 1 x
  simp only [forallF_len, impF_len]
  omega

theorem origEnvUniqueF_len_le_lin (E x : ChoraTerm) :
    (origEnvUniqueF E x).len ≤
      10 ^ 10 * ((encodeChoraTerm E).length + (encodeChoraTerm x).length + 20) := by
  unfold origEnvUniqueF
  have h1 := var_len 1
  have h0 := var_len 0
  have hL := envLookupF_len_le (liftTerm 2 E) (var 1) (var 0)
  have hlE := liftTerm_len_le 2 E
  have hl2x := liftTerm_len_le 2 x
  have heq := eqF_len (var 0) (liftTerm 2 x)
  simp only [forallF_len, impF_len]
  omega

theorem origHenkinAtEnvF_len_le_lin (u E x : ChoraTerm) :
    (origHenkinAtEnvF u E x).len ≤
      10 ^ 15 * ((encodeChoraTerm u).length + (encodeChoraTerm E).length +
        (encodeChoraTerm x).length + 20) := by
  unfold origHenkinAtEnvF
  have hT := isTotalFuncEnvInUF_len_le u E
  have hA := origEnvAllF_len_le_lin E x
  have hU := origEnvUniqueF_len_le_lin E x
  simp only [andF_len]
  omega

theorem origHenkinAtWitnessF_len_le_lin (kArg u fc W : ChoraTerm) :
    (origHenkinAtWitnessF kArg u fc W).len ≤
      10 ^ 72 * ((encodeChoraTerm kArg).length + (encodeChoraTerm u).length +
        (encodeChoraTerm fc).length + (encodeChoraTerm W).length + 50) := by
  unfold origHenkinAtWitnessF
  have h0 := var_len 0
  have h1 := var_len 1
  have hbase : (baseF (var 0)).len ≤ 108 := by
    have h' := baseF_len_le (var 0)
    rw [h0] at h'
    omega
  have hmW : (ChoraFormula.m (var 0) (liftTerm 1 W)).len ≤
      (encodeChoraTerm W).length + 10 := by
    rw [memF_len]
    have h' := liftTerm_len_le 1 W
    omega
  have hmu : (ChoraFormula.m (var 0) (liftTerm 1 u)).len ≤
      (encodeChoraTerm u).length + 10 := by
    rw [memF_len]
    have h' := liftTerm_len_le 1 u
    omega
  have hEnv := origHenkinAtEnvF_len_le_lin (liftTerm 2 u) (var 0) (var 1)
  have hlu := liftTerm_len_le 2 u
  have hlk := liftTerm_len_le 2 kArg
  have hlfc := liftTerm_len_le 2 fc
  have hSat := origFormSatAtF_len_le (.s .z) (liftTerm 2 kArg) (liftTerm 2 fc) (var 0)
  have hz : (ChoraIndex.s ChoraIndex.z).toNat ≤ 10 := by decide
  simp only [forallF_len, impF_len, iffF_len, andF_len, existsF_len]
  omega
