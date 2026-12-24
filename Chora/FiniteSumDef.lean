/-
Copyright (c) 2026 Project Chora. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Project Chora
-/
module

public import Chora.LNGNAstCode
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# A generic exact finite-sum formula

The external prefix sum adds each index of a finite set once.  The object
language formula `runSumF` is the least ternary relation closed by the three
usual recursion clauses; `finiteSumF` bounds the index set and asks for the
value.  Its evaluation is exactly the finite-set sum.
-/

set_option linter.style.longLine false
set_option linter.unusedSimpArgs false
set_option linter.style.multiGoal false
set_option linter.constructorNameAsVariable false
@[expose] public section

universe u

private theorem forallF_eval_canon2 (M : UniverseModel.{u})
    (trPred : HigherObj M.Carrier → HigherObj M.Carrier → Prop) {d cd : ℕ}
    (φ : ChoraFormula) (h : WellScopedChora d cd (forallF φ) = true)
    (h' : WellScopedChora (d + 1) cd φ = true)
    (x : HigherObj M.Carrier) (env : Fin d → HigherObj M.Carrier)
    (cEnv : Fin cd → MetaClass M.Carrier) :
    ChoraEvalWith M trPred (forallF φ) h x env cEnv ↔
      ∀ y : HigherObj M.Carrier,
        ChoraEvalWith M trPred φ h' x (choraPushEnv y env) cEnv := by
  rw [forallF_eval M trPred]

/-- Prefix sum of the elements of `F` below `k`. -/
def finsetPrefixSum (F : Finset ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => finsetPrefixSum F k + if k ∈ F then k else 0

theorem finsetPrefixSum_eq_filter_sum (F : Finset ℕ) (k : ℕ) :
    finsetPrefixSum F k = ((Finset.range k).filter (· ∈ F)).sum id := by
  induction k with
  | zero => simp [finsetPrefixSum]
  | succ k ih =>
      simp only [finsetPrefixSum, ih, Finset.sum_filter, Finset.sum_range_succ]
      simp

theorem finsetPrefixSum_eq_sum_of_bound (F : Finset ℕ) {B : ℕ}
    (hB : ∀ m ∈ F, m < B) : finsetPrefixSum F B = F.sum id := by
  rw [finsetPrefixSum_eq_filter_sum]
  have hfilter : (Finset.range B).filter (· ∈ F) = F := by
    ext m
    simp only [Finset.mem_filter, Finset.mem_range]
    constructor
    · intro h
      exact h.2
    · intro hm
      exact ⟨hB m hm, hm⟩
  rw [hfilter]

/-- Rule S0: the relation starts with `(0, 0)`. -/
def runSumRuleZeroF (T : ChoraTerm) : ChoraFormula :=
  forallF <| forallF <|
    impF (andF (zeroF (var 1)) (natPairF (var 1) (var 1) (var 0)))
      (.m (var 0) (liftTerm 2 T))

/-- Rule S1: one step adding a member of `A`. -/
def runSumRuleOneF (A B T : ChoraTerm) : ChoraFormula :=
  forallF <| forallF <| forallF <| forallF <| forallF <| forallF <|
    impF
      (andF (stdNatF (var 5)) <| andF (natLtF (var 5) (liftTerm 6 B)) <|
        andF (succF (var 5) (var 4)) <| andF (stdNatF (var 3)) <|
        andF (natPairF (var 5) (var 3) (var 1)) <|
        andF (.m (var 1) (liftTerm 6 T)) <|
        andF (.m (var 5) (liftTerm 6 A)) <|
        andF (addF (var 3) (var 5) (var 2)) (natPairF (var 4) (var 2) (var 0)))
      (.m (var 0) (liftTerm 6 T))

/-- Rule S2: one step skipping a non-member of `A`. -/
def runSumRuleTwoF (A B T : ChoraTerm) : ChoraFormula :=
  forallF <| forallF <| forallF <| forallF <| forallF <|
    impF
      (andF (stdNatF (var 4)) <| andF (natLtF (var 4) (liftTerm 5 B)) <|
        andF (succF (var 4) (var 3)) <| andF (stdNatF (var 2)) <|
        andF (natPairF (var 4) (var 2) (var 1)) <|
        andF (.m (var 1) (liftTerm 5 T)) <|
        andF (notF (.m (var 4) (liftTerm 5 A)))
          (natPairF (var 3) (var 2) (var 0)))
      (.m (var 0) (liftTerm 5 T))

/-- The least closed ternary sum relation. -/
def runSumF (A B res : ChoraTerm) : ChoraFormula :=
  forallF <| impF
    (andF (runSumRuleZeroF (var 0)) <|
      andF (runSumRuleOneF (liftTerm 1 A) (liftTerm 1 B) (var 0))
        (runSumRuleTwoF (liftTerm 1 A) (liftTerm 1 B) (var 0)))
    (existsF <| andF (natPairF (liftTerm 2 B) (liftTerm 2 res) (var 0))
      (.m (var 0) (var 1)))

/-- The generic finite-sum relation for a bounded index set. -/
def finiteSumF (A res : ChoraTerm) : ChoraFormula :=
  andF (stdNatF res) <|
    existsF <| andF (stdNatF (var 0)) <|
      andF (forallF <| impF
          (andF (stdNatF (var 0)) (.m (var 0) (liftTerm 2 A)))
          (natLtF (var 0) (var 1)))
        (runSumF (liftTerm 1 A) (var 0) (liftTerm 1 res))

private theorem runSumRuleZeroF_wellScoped {d : ℕ} {T : ChoraTerm}
    (hT : WellScopedChoraTerm d T = true) :
    WellScopedChora d 0 (runSumRuleZeroF T) = true := by
  unfold runSumRuleZeroF
  apply forallF_wellScoped; apply forallF_wellScoped
  apply impF_wellScoped
  · apply andF_wellScoped
    · exact zeroF_wellScoped (wellScoped_var (d := d + 2) (k := 1) (by omega))
    · exact natPairF_wellScoped (wellScoped_var (d := d + 2) (k := 1) (by omega))
        (wellScoped_var (d := d + 2) (k := 1) (by omega))
        (wellScoped_var (d := d + 2) (k := 0) (by omega))
  · exact memF_wellScoped (wellScoped_var (d := d + 2) (k := 0) (by omega))
      (wellScoped_liftTerm 2 hT)

private theorem runSumRuleOneF_wellScoped {d : ℕ} {A B T : ChoraTerm}
    (hA : WellScopedChoraTerm d A = true) (hB : WellScopedChoraTerm d B = true)
    (hT : WellScopedChoraTerm d T = true) :
    WellScopedChora d 0 (runSumRuleOneF A B T) = true := by
  unfold runSumRuleOneF
  apply forallF_wellScoped; apply forallF_wellScoped
  apply forallF_wellScoped; apply forallF_wellScoped
  apply forallF_wellScoped; apply forallF_wellScoped
  apply impF_wellScoped
  apply andF_wellScoped
  · exact stdNatF_wellScoped (wellScoped_var (d := d + 6) (k := 5) (by omega))
  apply andF_wellScoped
  · exact natLtF_wellScoped (wellScoped_var (d := d + 6) (k := 5) (by omega))
      (wellScoped_liftTerm 6 hB)
  apply andF_wellScoped
  · exact succF_wellScoped (wellScoped_var (d := d + 6) (k := 5) (by omega))
      (wellScoped_var (d := d + 6) (k := 4) (by omega))
  apply andF_wellScoped
  · exact stdNatF_wellScoped (wellScoped_var (d := d + 6) (k := 3) (by omega))
  apply andF_wellScoped
  · exact natPairF_wellScoped (wellScoped_var (d := d + 6) (k := 5) (by omega))
      (wellScoped_var (d := d + 6) (k := 3) (by omega))
      (wellScoped_var (d := d + 6) (k := 1) (by omega))
  apply andF_wellScoped
  · exact memF_wellScoped (wellScoped_var (d := d + 6) (k := 1) (by omega))
      (wellScoped_liftTerm 6 hT)
  apply andF_wellScoped
  · exact memF_wellScoped (wellScoped_var (d := d + 6) (k := 5) (by omega))
      (wellScoped_liftTerm 6 hA)
  · apply andF_wellScoped
    · exact addF_wellScoped (wellScoped_var (d := d + 6) (k := 3) (by omega))
        (wellScoped_var (d := d + 6) (k := 5) (by omega))
        (wellScoped_var (d := d + 6) (k := 2) (by omega))
    · exact natPairF_wellScoped (wellScoped_var (d := d + 6) (k := 4) (by omega))
        (wellScoped_var (d := d + 6) (k := 2) (by omega))
        (wellScoped_var (d := d + 6) (k := 0) (by omega))
  · exact memF_wellScoped (wellScoped_var (d := d + 6) (k := 0) (by omega))
      (wellScoped_liftTerm 6 hT)

private theorem runSumRuleTwoF_wellScoped {d : ℕ} {A B T : ChoraTerm}
    (hA : WellScopedChoraTerm d A = true) (hB : WellScopedChoraTerm d B = true)
    (hT : WellScopedChoraTerm d T = true) :
    WellScopedChora d 0 (runSumRuleTwoF A B T) = true := by
  unfold runSumRuleTwoF
  apply forallF_wellScoped; apply forallF_wellScoped
  apply forallF_wellScoped; apply forallF_wellScoped
  apply forallF_wellScoped
  apply impF_wellScoped
  apply andF_wellScoped
  · exact stdNatF_wellScoped (wellScoped_var (d := d + 5) (k := 4) (by omega))
  apply andF_wellScoped
  · exact natLtF_wellScoped (wellScoped_var (d := d + 5) (k := 4) (by omega))
      (wellScoped_liftTerm 5 hB)
  apply andF_wellScoped
  · exact succF_wellScoped (wellScoped_var (d := d + 5) (k := 4) (by omega))
      (wellScoped_var (d := d + 5) (k := 3) (by omega))
  apply andF_wellScoped
  · exact stdNatF_wellScoped (wellScoped_var (d := d + 5) (k := 2) (by omega))
  apply andF_wellScoped
  · exact natPairF_wellScoped (wellScoped_var (d := d + 5) (k := 4) (by omega))
      (wellScoped_var (d := d + 5) (k := 2) (by omega))
      (wellScoped_var (d := d + 5) (k := 1) (by omega))
  apply andF_wellScoped
  · exact memF_wellScoped (wellScoped_var (d := d + 5) (k := 1) (by omega))
      (wellScoped_liftTerm 5 hT)
  · apply andF_wellScoped
    · exact notF_wellScoped (memF_wellScoped
        (wellScoped_var (d := d + 5) (k := 4) (by omega))
        (wellScoped_liftTerm 5 hA))
    · exact natPairF_wellScoped (wellScoped_var (d := d + 5) (k := 3) (by omega))
        (wellScoped_var (d := d + 5) (k := 2) (by omega))
        (wellScoped_var (d := d + 5) (k := 0) (by omega))
  · exact memF_wellScoped (wellScoped_var (d := d + 5) (k := 0) (by omega))
      (wellScoped_liftTerm 5 hT)

private theorem runSumRuleZeroF_noTr (T : ChoraTerm) :
    noTr (runSumRuleZeroF T) = true := by
  simp [runSumRuleZeroF, forallF, impF, andF, noTr, zeroF_noTr, natPairF_noTr]

private theorem runSumRuleOneF_noTr (A B T : ChoraTerm) :
    noTr (runSumRuleOneF A B T) = true := by
  simp [runSumRuleOneF, forallF, impF, andF, noTr, stdNatF_noTr, natLtF_noTr,
    succF_noTr, natPairF_noTr, addF_noTr]

private theorem runSumRuleTwoF_noTr (A B T : ChoraTerm) :
    noTr (runSumRuleTwoF A B T) = true := by
  simp [runSumRuleTwoF, forallF, impF, andF, notF, noTr, stdNatF_noTr,
    natLtF_noTr, succF_noTr, natPairF_noTr]

private theorem runSumRuleZeroF_len_le (T : ChoraTerm) :
    (runSumRuleZeroF T).len ≤ 2000000 * ((encodeChoraTerm T).length + 1) := by
  have hz := zeroF_len_le (var 1)
  have hp := natPairF_len_le (var 1) (var 1) (var 0)
  have hm := memF_len (var 0) (liftTerm 2 T)
  have hl := liftTerm_len_le 2 T
  have h0 := var_len 0; have h1 := var_len 1
  simp only [runSumRuleZeroF, forallF_len, impF_len, andF_len]
  omega

private theorem runSumRuleOneF_len_le (A B T : ChoraTerm) :
    (runSumRuleOneF A B T).len ≤
      2000000 * ((encodeChoraTerm A).length + (encodeChoraTerm B).length +
        (encodeChoraTerm T).length) + 5000000 := by
  have hs5 := stdNatF_len_le (var 5)
  have hs3 := stdNatF_len_le (var 3)
  have hlt := natLtF_len (var 5) (liftTerm 6 B)
  have hsu := succF_len_le (var 5) (var 4)
  have hp1 := natPairF_len_le (var 5) (var 3) (var 1)
  have hp2 := natPairF_len_le (var 4) (var 2) (var 0)
  have hm1 := memF_len (var 1) (liftTerm 6 T)
  have hm2 := memF_len (var 5) (liftTerm 6 A)
  have hm3 := memF_len (var 0) (liftTerm 6 T)
  have hadd := addF_len_le (var 3) (var 5) (var 2)
  have hlA := liftTerm_len_le 6 A
  have hlB := liftTerm_len_le 6 B
  have hlT := liftTerm_len_le 6 T
  have h0 := var_len 0; have h1 := var_len 1; have h2 := var_len 2
  have h3 := var_len 3; have h4 := var_len 4; have h5 := var_len 5
  simp only [runSumRuleOneF, forallF_len, impF_len, andF_len]
  omega

private theorem runSumRuleTwoF_len_le (A B T : ChoraTerm) :
    (runSumRuleTwoF A B T).len ≤
      2000000 * ((encodeChoraTerm A).length + (encodeChoraTerm B).length +
        (encodeChoraTerm T).length) + 5000000 := by
  have hs4 := stdNatF_len_le (var 4)
  have hs2 := stdNatF_len_le (var 2)
  have hlt := natLtF_len (var 4) (liftTerm 5 B)
  have hsu := succF_len_le (var 4) (var 3)
  have hp1 := natPairF_len_le (var 4) (var 2) (var 1)
  have hp2 := natPairF_len_le (var 3) (var 2) (var 0)
  have hm1 := memF_len (var 1) (liftTerm 5 T)
  have hm2 := memF_len (var 4) (liftTerm 5 A)
  have hm3 := memF_len (var 0) (liftTerm 5 T)
  have hnot := notF_len (.m (var 4) (liftTerm 5 A))
  have hlA := liftTerm_len_le 5 A
  have hlB := liftTerm_len_le 5 B
  have hlT := liftTerm_len_le 5 T
  have h0 := var_len 0; have h1 := var_len 1; have h2 := var_len 2
  have h3 := var_len 3; have h4 := var_len 4
  simp only [runSumRuleTwoF, forallF_len, impF_len, andF_len, hnot]
  omega

private theorem runSumF_wellScoped {d : ℕ} {A B res : ChoraTerm}
    (hA : WellScopedChoraTerm d A = true) (hB : WellScopedChoraTerm d B = true)
    (hres : WellScopedChoraTerm d res = true) :
    WellScopedChora d 0 (runSumF A B res) = true := by
  unfold runSumF
  apply forallF_wellScoped
  apply impF_wellScoped
  · apply andF_wellScoped
    · exact runSumRuleZeroF_wellScoped (wellScoped_var (d := d + 1) (by omega))
    apply andF_wellScoped
    · exact runSumRuleOneF_wellScoped (wellScoped_liftTerm 1 hA)
        (wellScoped_liftTerm 1 hB) (wellScoped_var (d := d + 1) (by omega))
    · exact runSumRuleTwoF_wellScoped (wellScoped_liftTerm 1 hA)
        (wellScoped_liftTerm 1 hB) (wellScoped_var (d := d + 1) (by omega))
  · apply existsF_wellScoped
    apply andF_wellScoped
    · exact natPairF_wellScoped (wellScoped_liftTerm 2 hB)
        (wellScoped_liftTerm 2 hres) (wellScoped_var (d := d + 2) (by omega))
    · exact memF_wellScoped (wellScoped_var (d := d + 2) (by omega))
        (wellScoped_var (d := d + 2) (k := 1) (by omega))

private theorem runSumF_noTr (A B res : ChoraTerm) :
    noTr (runSumF A B res) = true := by
  simp [runSumF, forallF, impF, andF, existsF, noTr, runSumRuleZeroF_noTr,
    runSumRuleOneF_noTr, runSumRuleTwoF_noTr, natPairF_noTr]

private theorem runSumF_len_le (A B res : ChoraTerm) :
    (runSumF A B res).len ≤
      10000000 * ((encodeChoraTerm A).length + (encodeChoraTerm B).length +
        (encodeChoraTerm res).length) + 50000000 := by
  have h0 := runSumRuleZeroF_len_le (var 0)
  have h1 := runSumRuleOneF_len_le (liftTerm 1 A) (liftTerm 1 B) (var 0)
  have h2 := runSumRuleTwoF_len_le (liftTerm 1 A) (liftTerm 1 B) (var 0)
  have hp := natPairF_len_le (liftTerm 2 B) (liftTerm 2 res) (var 0)
  have hm := memF_len (var 0) (var 1)
  have hA1 := liftTerm_len_le 1 A
  have hB1 := liftTerm_len_le 1 B
  have hres1 := liftTerm_len_le 1 res
  have hB2 := liftTerm_len_le 2 B
  have hres2 := liftTerm_len_le 2 res
  have hv0 := var_len 0
  have hv1 := var_len 1
  simp only [runSumF, forallF_len, impF_len, andF_len, existsF_len]
  omega

theorem finiteSumF_wellScoped {d : ℕ} {A res : ChoraTerm}
    (hA : WellScopedChoraTerm d A = true) (hres : WellScopedChoraTerm d res = true) :
    WellScopedChora d 0 (finiteSumF A res) = true := by
  unfold finiteSumF
  apply andF_wellScoped
  · exact stdNatF_wellScoped hres
  apply existsF_wellScoped
  apply andF_wellScoped
  · exact stdNatF_wellScoped (wellScoped_var (d := d + 1) (by omega))
  apply andF_wellScoped
  · apply forallF_wellScoped
    apply impF_wellScoped
    · apply andF_wellScoped
      · exact stdNatF_wellScoped (wellScoped_var (d := d + 2) (by omega))
      · exact memF_wellScoped (wellScoped_var (d := d + 2) (by omega))
          (wellScoped_liftTerm 2 hA)
    · exact natLtF_wellScoped (wellScoped_var (d := d + 2) (by omega))
        (wellScoped_var (d := d + 2) (k := 1) (by omega))
  · exact runSumF_wellScoped (wellScoped_liftTerm 1 hA)
      (wellScoped_var (d := d + 1) (by omega)) (wellScoped_liftTerm 1 hres)

theorem finiteSumF_noTr (A res : ChoraTerm) : noTr (finiteSumF A res) = true := by
  simp [finiteSumF, andF, existsF, forallF, impF, noTr, stdNatF_noTr,
    runSumF_noTr, natLtF_noTr]

theorem finiteSumF_len_le (A res : ChoraTerm) :
    (finiteSumF A res).len ≤
      200000000 * ((encodeChoraTerm A).length + (encodeChoraTerm res).length) +
        200000000 := by
  have hres := stdNatF_len_le res
  have hvar := stdNatF_len_le (var 0)
  have h0 := var_len 0
  have h1 := var_len 1
  have hrs := runSumF_len_le (liftTerm 1 A) (var 0) (liftTerm 1 res)
  have hA1 := liftTerm_len_le 1 A
  have hres1 := liftTerm_len_le 1 res
  have hmem := memF_len (var 0) (liftTerm 2 A)
  have hA2 := liftTerm_len_le 2 A
  have hlt := natLtF_len (var 0) (var 1)
  simp only [finiteSumF, andF_len, existsF_len, forallF_len, impF_len, hlt, hmem]
  omega

private def RunSumClosed (M : UniverseModel.{u}) (A : HigherObj M.Carrier) (Bv : ℕ)
    (T : HigherObj M.Carrier) : Prop :=
  (∀ z0 p : ℕ, z0 = 0 → Nat.pair z0 z0 = p →
      higherMem M (baseObj M (M.natEmbed p)) T) ∧
  (∀ k k' acc acc' p p' : ℕ, k' = k + 1 → k < Bv → acc' = acc + k →
      Nat.pair k acc = p → Nat.pair k' acc' = p' →
      higherMem M (baseObj M (M.natEmbed p)) T →
      higherMem M (baseObj M (M.natEmbed k)) A →
      higherMem M (baseObj M (M.natEmbed p')) T) ∧
  (∀ k k' acc p p' : ℕ, k' = k + 1 → k < Bv →
      Nat.pair k acc = p → Nat.pair k' acc = p' →
      higherMem M (baseObj M (M.natEmbed p)) T →
      ¬ higherMem M (baseObj M (M.natEmbed k)) A →
      higherMem M (baseObj M (M.natEmbed p')) T)

private theorem runSumRuleZeroF_eval (M : UniverseModel.{u})
    (trPred : HigherObj M.Carrier → HigherObj M.Carrier → Prop) {d : ℕ}
    (Tterm : ChoraTerm) (hT : WellScopedChoraTerm d Tterm = true)
    (h : WellScopedChora d 0 (runSumRuleZeroF Tterm) = true)
    (x : HigherObj M.Carrier) (env : Fin d → HigherObj M.Carrier)
    (cEnv : Fin 0 → MetaClass M.Carrier) :
    ChoraEvalWith M trPred (runSumRuleZeroF Tterm) h x env cEnv ↔
      ∀ z0 p : ℕ, z0 = 0 → Nat.pair z0 z0 = p →
        higherMem M (baseObj M (M.natEmbed p)) (ChoraEvalTerm M Tterm hT x env) := by
  let body : ChoraFormula := impF
    (andF (zeroF (var 1)) (natPairF (var 1) (var 1) (var 0)))
    (.m (var 0) (liftTerm 2 Tterm))
  have h' : WellScopedChora d 0 (forallF (forallF body)) = true := by
    simpa only [runSumRuleZeroF, body] using h
  have h1 : WellScopedChora (d + 1) 0 (forallF body) = true := wf_forallF_body h'
  have h2 : WellScopedChora (d + 2) 0 body = true := wf_forallF_body h1
  have h2' : WellScopedChora (d + 2) 0
      (impF (andF (zeroF (var 1)) (natPairF (var 1) (var 1) (var 0)))
        (.m (var 0) (liftTerm 2 Tterm))) = true := h2
  have hAnt := wf_impF_left h2'
  have hConcl := wf_impF_right h2'
  have hZero := wf_andF_left hAnt
  have hPair := wf_andF_right hAnt
  have hvar1 : WellScopedChoraTerm (d + 2) (var 1) = true :=
    wellScoped_var (d := d + 2) (by omega)
  have hvar0 : WellScopedChoraTerm (d + 2) (var 0) = true :=
    wellScoped_var (d := d + 2) (by omega)
  rw [choraEvalWith_proof_irrel M trPred (runSumRuleZeroF Tterm) h h' x env cEnv]
  change ChoraEvalWith M trPred (forallF (forallF body)) h' x env cEnv ↔ _
  simp only [forallF_eval_canon2 M trPred (forallF body) h' h1]
  simp only [forallF_eval_canon2 M trPred body h1 h2]
  simp only [body, impF_eval_canon M trPred
    (andF (zeroF (var 1)) (natPairF (var 1) (var 1) (var 0)))
    (.m (var 0) (liftTerm 2 Tterm)) h2 hAnt hConcl]
  simp only [andF_eval_canon M trPred (zeroF (var 1))
    (natPairF (var 1) (var 1) (var 0)) hAnt hZero hPair]
  simp only [zeroF_eval M trPred (var 1) hZero hvar1]
  simp only [natPairF_eval M trPred (var 1) (var 1) (var 0) hvar1 hvar1 hvar0]
  simp only [ChoraEvalWith]
  simp only [choraEvalTerm_var_zero, choraEvalTerm_var_succ_auto,
    choraEvalTerm_liftTerm_succ, choraEvalTerm_liftTerm_zero_auto,
    choraEvalTerm_proof_irrel M d Tterm _ hT]
  constructor
  · intro H z0 p hz hp
    subst hz
    exact H (baseObj M (M.natEmbed 0)) (baseObj M (M.natEmbed p))
      ⟨rfl, 0, 0, p, rfl, rfl, rfl, hp⟩
  · intro H y y1 hante
    rcases hante with ⟨hy0, m, n, q, hm, hn, hy1, hpair⟩
    have hm0 : m = 0 :=
      (M.natEmbed_inj (baseObj_injective M (hy0.symm.trans hm))).symm
    have hn0 : n = 0 :=
      (M.natEmbed_inj (baseObj_injective M (hy0.symm.trans hn))).symm
    subst hm0
    subst hn0
    rw [hy1]
    exact H 0 q rfl hpair

private theorem runSumRuleOneF_eval (M : UniverseModel.{u})
    (trPred : HigherObj M.Carrier → HigherObj M.Carrier → Prop) {d : ℕ}
    (A B Tterm : ChoraTerm) (hA : WellScopedChoraTerm d A = true)
    (hB : WellScopedChoraTerm d B = true) (hT : WellScopedChoraTerm d Tterm = true)
    (h : WellScopedChora d 0 (runSumRuleOneF A B Tterm) = true)
    (x : HigherObj M.Carrier) (env : Fin d → HigherObj M.Carrier)
    (cEnv : Fin 0 → MetaClass M.Carrier) (Bv : ℕ)
    (hBv : ChoraEvalTerm M B hB x env = baseObj M (M.natEmbed Bv)) :
    ChoraEvalWith M trPred (runSumRuleOneF A B Tterm) h x env cEnv ↔
      ∀ k k' acc acc' p p' : ℕ, k' = k + 1 → k < Bv → acc' = acc + k →
        Nat.pair k acc = p → Nat.pair k' acc' = p' →
        higherMem M (baseObj M (M.natEmbed p)) (ChoraEvalTerm M Tterm hT x env) →
        higherMem M (baseObj M (M.natEmbed k)) (ChoraEvalTerm M A hA x env) →
        higherMem M (baseObj M (M.natEmbed p')) (ChoraEvalTerm M Tterm hT x env) := by
  let body : ChoraFormula := impF
    (andF (stdNatF (var 5)) <| andF (natLtF (var 5) (liftTerm 6 B)) <|
      andF (succF (var 5) (var 4)) <| andF (stdNatF (var 3)) <|
      andF (natPairF (var 5) (var 3) (var 1)) <|
      andF (.m (var 1) (liftTerm 6 Tterm)) <|
      andF (.m (var 5) (liftTerm 6 A)) <|
      andF (addF (var 3) (var 5) (var 2)) (natPairF (var 4) (var 2) (var 0)))
    (.m (var 0) (liftTerm 6 Tterm))
  have h' : WellScopedChora d 0
      (forallF (forallF (forallF (forallF (forallF (forallF body)))))) = true := by
    simpa only [runSumRuleOneF, body] using h
  have h1 := wf_forallF_body h'
  have h2 := wf_forallF_body h1
  have h3 := wf_forallF_body h2
  have h4 := wf_forallF_body h3
  have h5 := wf_forallF_body h4
  have h6 := wf_forallF_body h5
  have hAnt := wf_impF_left h6
  have hConcl := wf_impF_right h6
  have hStd5 := wf_andF_left hAnt
  have rest1 := wf_andF_right hAnt
  have hLt5 := wf_andF_left rest1
  have rest2 := wf_andF_right rest1
  have hSucc := wf_andF_left rest2
  have rest3 := wf_andF_right rest2
  have hStd3 := wf_andF_left rest3
  have rest4 := wf_andF_right rest3
  have hPair1 := wf_andF_left rest4
  have rest5 := wf_andF_right rest4
  have hMem1 := wf_andF_left rest5
  have rest6 := wf_andF_right rest5
  have hMemA := wf_andF_left rest6
  have rest7 := wf_andF_right rest6
  have hAdd := wf_andF_left rest7
  have hPair2 := wf_andF_right rest7
  rw [choraEvalWith_proof_irrel M trPred (runSumRuleOneF A B Tterm) h h' x env cEnv]
  change ChoraEvalWith M trPred
    (forallF (forallF (forallF (forallF (forallF (forallF body)))))) h' x env cEnv ↔ _
  simp only [forallF_eval_canon2 M trPred _ h' h1]
  simp only [forallF_eval_canon2 M trPred _ h1 h2]
  simp only [forallF_eval_canon2 M trPred _ h2 h3]
  simp only [forallF_eval_canon2 M trPred _ h3 h4]
  simp only [forallF_eval_canon2 M trPred _ h4 h5]
  simp only [forallF_eval_canon2 M trPred _ h5 h6]
  simp only [body, impF_eval_canon M trPred _ _ h6 hAnt hConcl]
  simp only [andF_eval_canon M trPred _ _ hAnt hStd5 rest1]
  simp only [andF_eval_canon M trPred _ _ rest1 hLt5 rest2]
  simp only [andF_eval_canon M trPred _ _ rest2 hSucc rest3]
  simp only [andF_eval_canon M trPred _ _ rest3 hStd3 rest4]
  simp only [andF_eval_canon M trPred _ _ rest4 hPair1 rest5]
  simp only [andF_eval_canon M trPred _ _ rest5 hMem1 rest6]
  simp only [andF_eval_canon M trPred _ _ rest6 hMemA rest7]
  simp only [andF_eval_canon M trPred _ _ rest7 hAdd hPair2]
  simp only [stdNatF_eval_auto M trPred (var 5) hStd5,
    stdNatF_eval_auto M trPred (var 3) hStd3,
    natLtF_eval_auto M trPred (var 5) (liftTerm 6 B) hLt5,
    succF_eval_auto M trPred (var 5) (var 4) hSucc,
    natPairF_eval_auto M trPred (var 5) (var 3) (var 1) hPair1,
    natPairF_eval_auto M trPred (var 4) (var 2) (var 0) hPair2,
    addF_eval_auto M trPred (var 3) (var 5) (var 2) hAdd]
  simp only [ChoraEvalWith]
  simp only [choraEvalTerm_var_zero, choraEvalTerm_var_succ_auto,
    choraEvalTerm_liftTerm_succ, choraEvalTerm_liftTerm_zero_auto,
    choraEvalTerm_proof_irrel M d A _ hA,
    choraEvalTerm_proof_irrel M d B _ hB,
    choraEvalTerm_proof_irrel M d Tterm _ hT, hBv]
  constructor
  · intro H k k' acc acc' p p' hkk hkb hacc hp hp' hTmem hAmem
    refine H (baseObj M (M.natEmbed k)) (baseObj M (M.natEmbed k'))
      (baseObj M (M.natEmbed acc)) (baseObj M (M.natEmbed acc'))
      (baseObj M (M.natEmbed p)) (baseObj M (M.natEmbed p')) ?_
    refine ⟨⟨k, rfl⟩, ?_, ?_, ⟨acc, rfl⟩,
      ⟨k, acc, p, rfl, rfl, rfl, hp⟩, hTmem, hAmem, ?_,
      ⟨k', acc', p', rfl, rfl, rfl, hp'⟩⟩
    · simpa [higherMem, baseObj] using (natEmbed_mem_iff M k Bv).2 hkb
    · refine ⟨rfl, rfl, ?_⟩
      intro z
      rw [hkk]
      exact succObj_iff_base M k z
    · refine ⟨acc, k, acc', rfl, rfl, rfl, ?_⟩
      exact hacc.symm
  · intro H y y1 y2 y3 y4 y5 hante
    rcases hante with ⟨⟨_, _⟩, hmemB, hsucc, ⟨_, _⟩,
      ⟨m1, n1, q1, hyM1, hy2N1, hy4Q1, hpair1⟩, hmemT, hmemA,
      ⟨m2, n2, p2, hy2M2, hyM2, hy3P2, hadd⟩,
      ⟨m3, n3, q3, hy1M3, hy3N3, hy5Q3, hpair2⟩⟩
    have hmemB' := hmemB
    rw [hyM1] at hmemB'
    have hkb : m1 < Bv :=
      (natEmbed_mem_iff M m1 Bv).1 (by simpa [higherMem, baseObj] using hmemB')
    have hsucc' := hsucc
    rw [hyM1] at hsucc'
    have hy1eq : y1 = baseObj M (M.natEmbed (m1 + 1)) :=
      succObj_eq_of_base_left M (k := m1) (u := baseObj M (M.natEmbed m1))
        (v := y1) rfl hsucc'
    have hm3 : m3 = m1 + 1 :=
      M.natEmbed_inj (baseObj_injective M (hy1M3.symm.trans hy1eq))
    have hm2 : m2 = n1 :=
      M.natEmbed_inj (baseObj_injective M (hy2M2.symm.trans hy2N1))
    have hn2 : n2 = m1 :=
      M.natEmbed_inj (baseObj_injective M (hyM2.symm.trans hyM1))
    have hn3 : n3 = p2 :=
      (M.natEmbed_inj (baseObj_injective M (hy3P2.symm.trans hy3N3))).symm
    have hadd' : n1 + m1 = p2 := by
      have h := hadd
      rw [hm2, hn2] at h
      exact h
    have hpair2' : Nat.pair (m1 + 1) p2 = q3 := by
      have h := hpair2
      rw [hm3, hn3] at h
      exact h
    rw [hy4Q1] at hmemT
    rw [hyM1] at hmemA
    have hres := H m1 m3 n1 p2 q1 q3 hm3 hkb hadd'.symm hpair1
      (by simpa [hm3] using hpair2')
      hmemT hmemA
    rw [hy5Q3]
    exact hres

private theorem runSumRuleTwoF_eval (M : UniverseModel.{u})
    (trPred : HigherObj M.Carrier → HigherObj M.Carrier → Prop) {d : ℕ}
    (A B Tterm : ChoraTerm) (hA : WellScopedChoraTerm d A = true)
    (hB : WellScopedChoraTerm d B = true) (hT : WellScopedChoraTerm d Tterm = true)
    (h : WellScopedChora d 0 (runSumRuleTwoF A B Tterm) = true)
    (x : HigherObj M.Carrier) (env : Fin d → HigherObj M.Carrier)
    (cEnv : Fin 0 → MetaClass M.Carrier) (Bv : ℕ)
    (hBv : ChoraEvalTerm M B hB x env = baseObj M (M.natEmbed Bv)) :
    ChoraEvalWith M trPred (runSumRuleTwoF A B Tterm) h x env cEnv ↔
      ∀ k k' acc p p' : ℕ, k' = k + 1 → k < Bv →
        Nat.pair k acc = p → Nat.pair k' acc = p' →
        higherMem M (baseObj M (M.natEmbed p)) (ChoraEvalTerm M Tterm hT x env) →
        ¬ higherMem M (baseObj M (M.natEmbed k)) (ChoraEvalTerm M A hA x env) →
        higherMem M (baseObj M (M.natEmbed p')) (ChoraEvalTerm M Tterm hT x env) := by
  let body : ChoraFormula := impF
    (andF (stdNatF (var 4)) <| andF (natLtF (var 4) (liftTerm 5 B)) <|
      andF (succF (var 4) (var 3)) <| andF (stdNatF (var 2)) <|
      andF (natPairF (var 4) (var 2) (var 1)) <|
      andF (.m (var 1) (liftTerm 5 Tterm)) <|
      andF (notF (.m (var 4) (liftTerm 5 A)))
        (natPairF (var 3) (var 2) (var 0)))
    (.m (var 0) (liftTerm 5 Tterm))
  have h' : WellScopedChora d 0
      (forallF (forallF (forallF (forallF (forallF body))))) = true := by
    simpa only [runSumRuleTwoF, body] using h
  have h1 := wf_forallF_body h'
  have h2 := wf_forallF_body h1
  have h3 := wf_forallF_body h2
  have h4 := wf_forallF_body h3
  have h5 := wf_forallF_body h4
  have hAnt := wf_impF_left h5
  have hConcl := wf_impF_right h5
  have hStd4 := wf_andF_left hAnt
  have rest1 := wf_andF_right hAnt
  have hLt4 := wf_andF_left rest1
  have rest2 := wf_andF_right rest1
  have hSucc := wf_andF_left rest2
  have rest3 := wf_andF_right rest2
  have hStd2 := wf_andF_left rest3
  have rest4 := wf_andF_right rest3
  have hPair1 := wf_andF_left rest4
  have rest5 := wf_andF_right rest4
  have hMem1 := wf_andF_left rest5
  have rest6 := wf_andF_right rest5
  have hNot := wf_andF_left rest6
  have hPair2 := wf_andF_right rest6
  rw [choraEvalWith_proof_irrel M trPred (runSumRuleTwoF A B Tterm) h h' x env cEnv]
  change ChoraEvalWith M trPred
    (forallF (forallF (forallF (forallF (forallF body))))) h' x env cEnv ↔ _
  simp only [forallF_eval_canon2 M trPred _ h' h1]
  simp only [forallF_eval_canon2 M trPred _ h1 h2]
  simp only [forallF_eval_canon2 M trPred _ h2 h3]
  simp only [forallF_eval_canon2 M trPred _ h3 h4]
  simp only [forallF_eval_canon2 M trPred _ h4 h5]
  simp only [body, impF_eval_canon M trPred _ _ h5 hAnt hConcl]
  simp only [andF_eval_canon M trPred _ _ hAnt hStd4 rest1]
  simp only [andF_eval_canon M trPred _ _ rest1 hLt4 rest2]
  simp only [andF_eval_canon M trPred _ _ rest2 hSucc rest3]
  simp only [andF_eval_canon M trPred _ _ rest3 hStd2 rest4]
  simp only [andF_eval_canon M trPred _ _ rest4 hPair1 rest5]
  simp only [andF_eval_canon M trPred _ _ rest5 hMem1 rest6]
  simp only [andF_eval_canon M trPred _ _ rest6 hNot hPair2]
  simp only [stdNatF_eval_auto M trPred (var 4) hStd4,
    stdNatF_eval_auto M trPred (var 2) hStd2,
    natLtF_eval_auto M trPred (var 4) (liftTerm 5 B) hLt4,
    succF_eval_auto M trPred (var 4) (var 3) hSucc,
    natPairF_eval_auto M trPred (var 4) (var 2) (var 1) hPair1,
    natPairF_eval_auto M trPred (var 3) (var 2) (var 0) hPair2,
    notF_eval M trPred]
  simp only [ChoraEvalWith]
  simp only [choraEvalTerm_var_zero, choraEvalTerm_var_succ_auto,
    choraEvalTerm_liftTerm_succ, choraEvalTerm_liftTerm_zero_auto,
    choraEvalTerm_proof_irrel M d A _ hA,
    choraEvalTerm_proof_irrel M d B _ hB,
    choraEvalTerm_proof_irrel M d Tterm _ hT, hBv]
  constructor
  · intro H k k' acc p p' hkk hkb hp hp' hTmem hnotA
    refine H (baseObj M (M.natEmbed k)) (baseObj M (M.natEmbed k'))
      (baseObj M (M.natEmbed acc)) (baseObj M (M.natEmbed p))
      (baseObj M (M.natEmbed p')) ?_
    refine ⟨⟨k, rfl⟩, ?_, ?_, ⟨acc, rfl⟩,
      ⟨k, acc, p, rfl, rfl, rfl, hp⟩, hTmem, ?_,
      ⟨k', acc, p', rfl, rfl, rfl, hp'⟩⟩
    · simpa [higherMem, baseObj] using (natEmbed_mem_iff M k Bv).2 hkb
    · refine ⟨rfl, rfl, ?_⟩
      intro z
      rw [hkk]
      exact succObj_iff_base M k z
    · simpa using hnotA
  · intro H y y1 y2 y3 y4 hante
    rcases hante with ⟨⟨_, _⟩, hmemB, hsucc, ⟨_, _⟩,
      ⟨m1, n1, q1, hyM1, hy2N1, hy3Q1, hpair1⟩, hmemT, hnotA,
      ⟨m3, n3, q3, hy1M3, hy2N3, hy4Q3, hpair2⟩⟩
    have hmemB' := hmemB
    rw [hyM1] at hmemB'
    have hkb : m1 < Bv :=
      (natEmbed_mem_iff M m1 Bv).1 (by simpa [higherMem, baseObj] using hmemB')
    have hsucc' := hsucc
    rw [hyM1] at hsucc'
    have hy1eq : y1 = baseObj M (M.natEmbed (m1 + 1)) :=
      succObj_eq_of_base_left M (k := m1) (u := baseObj M (M.natEmbed m1))
        (v := y1) rfl hsucc'
    have hm3 : m3 = m1 + 1 :=
      M.natEmbed_inj (baseObj_injective M (hy1M3.symm.trans hy1eq))
    have hn3 : n3 = n1 :=
      (M.natEmbed_inj (baseObj_injective M (hy2N1.symm.trans hy2N3))).symm
    have hpair2' : Nat.pair m3 n1 = q3 := by
      have h := hpair2
      rw [hn3] at h
      exact h
    rw [hy3Q1] at hmemT
    rw [hyM1] at hnotA
    have hres := H m1 m3 n1 q1 q3 hm3 hkb hpair1 hpair2' hmemT hnotA
    rw [hy4Q3]
    exact hres

private theorem runSumBodyF_eval (M : UniverseModel.{u})
    (trPred : HigherObj M.Carrier → HigherObj M.Carrier → Prop) {d : ℕ}
    (A B Tterm : ChoraTerm) (hA : WellScopedChoraTerm d A = true)
    (hB : WellScopedChoraTerm d B = true) (hT : WellScopedChoraTerm d Tterm = true)
    (h : WellScopedChora d 0
      (andF (runSumRuleZeroF Tterm)
        (andF (runSumRuleOneF A B Tterm) (runSumRuleTwoF A B Tterm))) = true)
    (x : HigherObj M.Carrier) (env : Fin d → HigherObj M.Carrier)
    (cEnv : Fin 0 → MetaClass M.Carrier) (Bv : ℕ)
    (hBv : ChoraEvalTerm M B hB x env = baseObj M (M.natEmbed Bv)) :
    ChoraEvalWith M trPred
      (andF (runSumRuleZeroF Tterm)
        (andF (runSumRuleOneF A B Tterm) (runSumRuleTwoF A B Tterm))) h x env cEnv ↔
      RunSumClosed M (ChoraEvalTerm M A hA x env) Bv (ChoraEvalTerm M Tterm hT x env) := by
  have hR0 := wf_andF_left h
  have hrest := wf_andF_right h
  have hR1 := wf_andF_left hrest
  have hR2 := wf_andF_right hrest
  simp only [andF_eval_canon M trPred _ _ h hR0 hrest]
  simp only [andF_eval_canon M trPred _ _ hrest hR1 hR2]
  simp only [runSumRuleZeroF_eval M trPred Tterm hT hR0,
    runSumRuleOneF_eval M trPred A B Tterm hA hB hT hR1 x env cEnv Bv hBv,
    runSumRuleTwoF_eval M trPred A B Tterm hA hB hT hR2 x env cEnv Bv hBv]
  rfl

private theorem runSum_closed_mem_prefix (M : UniverseModel.{u})
    (A : HigherObj M.Carrier) (Bv : ℕ) (T : HigherObj M.Carrier)
    (hT : RunSumClosed M A Bv T) (F : Finset ℕ)
    (hAF : ∀ k : ℕ, higherMem M (baseObj M (M.natEmbed k)) A ↔ k ∈ F) :
    ∀ k : ℕ, k ≤ Bv →
      higherMem M (baseObj M (M.natEmbed (Nat.pair k (finsetPrefixSum F k)))) T := by
  intro k hk
  induction k with
  | zero =>
      have h := hT.1 0 (Nat.pair 0 0) rfl rfl
      simpa [finsetPrefixSum] using h
  | succ k ih =>
      have hklt : k < Bv := by omega
      have ihk := ih (by omega)
      by_cases hkF : k ∈ F
      · have hpref : finsetPrefixSum F (k + 1) = finsetPrefixSum F k + k := by
          simp [finsetPrefixSum, hkF]
        exact hT.2.1 k (k + 1) (finsetPrefixSum F k) (finsetPrefixSum F (k + 1))
          (Nat.pair k (finsetPrefixSum F k))
          (Nat.pair (k + 1) (finsetPrefixSum F (k + 1)))
          rfl hklt hpref rfl rfl ihk ((hAF k).2 hkF)
      · have hpref : finsetPrefixSum F (k + 1) = finsetPrefixSum F k := by
          simp [finsetPrefixSum, hkF]
        have hpair' : Nat.pair (k + 1) (finsetPrefixSum F k) =
            Nat.pair (k + 1) (finsetPrefixSum F (k + 1)) := by rw [hpref]
        exact hT.2.2 k (k + 1) (finsetPrefixSum F k)
          (Nat.pair k (finsetPrefixSum F k))
          (Nat.pair (k + 1) (finsetPrefixSum F (k + 1)))
          rfl hklt rfl hpair' ihk (by
            intro hmem
            exact hkF ((hAF k).1 hmem))

private def runSumGoodT (M : UniverseModel.{u}) (F : Finset ℕ) : HigherObj M.Carrier :=
  ⟨1, ⟨0, fun z : M.Carrier =>
    ∃ k : ℕ, z = M.natEmbed (Nat.pair k (finsetPrefixSum F k))⟩⟩

private theorem mem_runSumGoodT (M : UniverseModel.{u}) (F : Finset ℕ) (p : ℕ) :
    higherMem M (baseObj M (M.natEmbed p)) (runSumGoodT M F) ↔
      ∃ k : ℕ, p = Nat.pair k (finsetPrefixSum F k) := by
  simp [runSumGoodT, baseObj, higherMem, M.natEmbed_inj.eq_iff]

private theorem runSumGoodT_closed (M : UniverseModel.{u})
    (A : HigherObj M.Carrier) (Bv : ℕ) (F : Finset ℕ)
    (hAF : ∀ k : ℕ, higherMem M (baseObj M (M.natEmbed k)) A ↔ k ∈ F) :
    RunSumClosed M A Bv (runSumGoodT M F) := by
  refine ⟨?_, ?_, ?_⟩
  · intro z0 p hz hp
    subst hz
    rw [mem_runSumGoodT]
    exact ⟨0, by simpa [finsetPrefixSum] using hp.symm⟩
  · intro k k' acc acc' p p' hkk hkB hacc hp hp' hmem hkA
    rw [mem_runSumGoodT] at hmem ⊢
    rcases hmem with ⟨j, hj⟩
    rcases Nat.pair_eq_pair.mp (hp.trans hj) with ⟨hkj, haccj⟩
    subst hkj
    subst haccj
    have hkF : k ∈ F := (hAF k).1 hkA
    have hpref : finsetPrefixSum F (k + 1) = finsetPrefixSum F k + k := by
      simp [finsetPrefixSum, hkF]
    refine ⟨k', ?_⟩
    rw [← hp']
    simp [hkk, hpref, hacc]
  · intro k k' acc p p' hkk hkB hp hp' hmem hnotA
    rw [mem_runSumGoodT] at hmem ⊢
    rcases hmem with ⟨j, hj⟩
    rcases Nat.pair_eq_pair.mp (hp.trans hj) with ⟨hkj, haccj⟩
    subst hkj
    subst haccj
    have hkF : k ∉ F := by
      intro hkF
      exact hnotA ((hAF k).2 hkF)
    have hpref : finsetPrefixSum F (k + 1) = finsetPrefixSum F k := by
      simp [finsetPrefixSum, hkF]
    refine ⟨k', ?_⟩
    rw [← hp']
    simp [hkk, hpref]

private theorem runSumTargetF_eval (M : UniverseModel.{u})
    (trPred : HigherObj M.Carrier → HigherObj M.Carrier → Prop) {d : ℕ}
    (B res : ChoraTerm) (hB : WellScopedChoraTerm d B = true)
    (hres : WellScopedChoraTerm d res = true)
    (h : WellScopedChora (d + 1) 0
      (existsF (andF (natPairF (liftTerm 2 B) (liftTerm 2 res) (var 0))
        (.m (var 0) (var 1)))) = true)
    (T : HigherObj M.Carrier) (x : HigherObj M.Carrier)
    (env : Fin d → HigherObj M.Carrier) (cEnv : Fin 0 → MetaClass M.Carrier)
    (Bv : ℕ)
    (hBv : ChoraEvalTerm M B hB x env = baseObj M (M.natEmbed Bv)) :
    ChoraEvalWith M trPred
      (existsF (andF (natPairF (liftTerm 2 B) (liftTerm 2 res) (var 0))
        (.m (var 0) (var 1)))) h x (choraPushEnv T env) cEnv ↔
      ∃ rv : ℕ, ChoraEvalTerm M res hres x env = baseObj M (M.natEmbed rv) ∧
        higherMem M (baseObj M (M.natEmbed (Nat.pair Bv rv))) T := by
  have hbody := wf_existsF_body h
  have hPair := wf_andF_left hbody
  have hMem := wf_andF_right hbody
  have hB2 : WellScopedChoraTerm (d + 2) (liftTerm 2 B) = true :=
    wellScoped_liftTerm 2 hB
  have hres2 : WellScopedChoraTerm (d + 2) (liftTerm 2 res) = true :=
    wellScoped_liftTerm 2 hres
  have hvar0 : WellScopedChoraTerm (d + 2) (var 0) = true :=
    wellScoped_var (d := d + 2) (by omega)
  simp only [existsF_eval_canon M trPred _ h hbody]
  simp only [andF_eval_canon M trPred _ _ hbody hPair hMem]
  simp only [natPairF_eval M trPred (liftTerm 2 B) (liftTerm 2 res) (var 0)
    hB2 hres2 hvar0]
  simp only [ChoraEvalWith]
  simp only [choraEvalTerm_var_zero, choraEvalTerm_var_succ_auto,
    choraEvalTerm_liftTerm_succ, choraEvalTerm_liftTerm_zero_auto,
    choraEvalTerm_proof_irrel M d B _ hB,
    choraEvalTerm_proof_irrel M d res _ hres, hBv]
  constructor
  · rintro ⟨y, ⟨m, n, q, hmB, hresv, hyq, hpair⟩, hmem⟩
    have hm : m = Bv := M.natEmbed_inj (baseObj_injective M hmB.symm)
    subst hm
    rw [hyq] at hmem
    exact ⟨n, hresv, by rw [hpair]; exact hmem⟩
  · rintro ⟨rv, hresv, hmem⟩
    exact ⟨baseObj M (M.natEmbed (Nat.pair Bv rv)),
      ⟨Bv, rv, Nat.pair Bv rv, rfl, hresv, rfl, rfl⟩, hmem⟩

private theorem runSumF_eval_finset (M : UniverseModel.{u})
    (trPred : HigherObj M.Carrier → HigherObj M.Carrier → Prop) {d : ℕ}
    (A B res : ChoraTerm) (hA : WellScopedChoraTerm d A = true)
    (hB : WellScopedChoraTerm d B = true) (hres : WellScopedChoraTerm d res = true)
    (h : WellScopedChora d 0 (runSumF A B res) = true)
    (x : HigherObj M.Carrier) (env : Fin d → HigherObj M.Carrier)
    (cEnv : Fin 0 → MetaClass M.Carrier) (F : Finset ℕ)
    (hAF : ∀ k : ℕ,
      higherMem M (baseObj M (M.natEmbed k)) (ChoraEvalTerm M A hA x env) ↔ k ∈ F)
    (Bv : ℕ)
    (hBv : ChoraEvalTerm M B hB x env = baseObj M (M.natEmbed Bv)) :
    ChoraEvalWith M trPred (runSumF A B res) h x env cEnv ↔
      ChoraEvalTerm M res hres x env =
        baseObj M (M.natEmbed (finsetPrefixSum F Bv)) := by
  let target : ChoraFormula := existsF <|
    andF (natPairF (liftTerm 2 B) (liftTerm 2 res) (var 0)) (.m (var 0) (var 1))
  let body : ChoraFormula := andF (runSumRuleZeroF (var 0)) <|
    andF (runSumRuleOneF (liftTerm 1 A) (liftTerm 1 B) (var 0))
      (runSumRuleTwoF (liftTerm 1 A) (liftTerm 1 B) (var 0))
  have h' : WellScopedChora d 0 (forallF (impF body target)) = true := by
    simpa only [runSumF, body, target] using h
  have hImp := wf_forallF_body h'
  have hBody := wf_impF_left hImp
  have hTarget := wf_impF_right hImp
  have hA1 : WellScopedChoraTerm (d + 1) (liftTerm 1 A) = true :=
    wellScoped_liftTerm 1 hA
  have hB1 : WellScopedChoraTerm (d + 1) (liftTerm 1 B) = true :=
    wellScoped_liftTerm 1 hB
  have hvar0 : WellScopedChoraTerm (d + 1) (var 0) = true :=
    wellScoped_var (d := d + 1) (by omega)
  have hBv1 : ∀ T : HigherObj M.Carrier,
      ChoraEvalTerm M (liftTerm 1 B) hB1 x (choraPushEnv T env) =
        baseObj M (M.natEmbed Bv) := by
    intro T
    simp [choraEvalTerm_liftTerm_succ, choraEvalTerm_liftTerm_zero_auto,
      choraEvalTerm_proof_irrel M d B _ hB, hBv]
  have hBodyEq : ∀ T : HigherObj M.Carrier,
      ChoraEvalWith M trPred body hBody x (choraPushEnv T env) cEnv ↔
        RunSumClosed M (ChoraEvalTerm M A hA x env) Bv T := by
    intro T
    have hEq := runSumBodyF_eval M trPred (liftTerm 1 A) (liftTerm 1 B)
      (var 0) hA1 hB1 hvar0 hBody x (choraPushEnv T env) cEnv Bv (hBv1 T)
    rw [hEq]
    simp only [choraEvalTerm_var_zero, choraEvalTerm_liftTerm_succ,
      choraEvalTerm_liftTerm_zero_auto,
      choraEvalTerm_proof_irrel M d A _ hA]
  have hTargetEq : ∀ T : HigherObj M.Carrier,
      ChoraEvalWith M trPred target hTarget x (choraPushEnv T env) cEnv ↔
        ∃ rv : ℕ, ChoraEvalTerm M res hres x env = baseObj M (M.natEmbed rv) ∧
          higherMem M (baseObj M (M.natEmbed (Nat.pair Bv rv))) T := by
    intro T
    exact runSumTargetF_eval M trPred B res hB hres hTarget T x env cEnv Bv hBv
  rw [choraEvalWith_proof_irrel M trPred (runSumF A B res) h h' x env cEnv]
  change ChoraEvalWith M trPred (forallF (impF body target)) h' x env cEnv ↔ _
  simp only [forallF_eval_canon2 M trPred (impF body target) h' hImp]
  constructor
  · intro H
    let Tgood := runSumGoodT M F
    have hcl : RunSumClosed M (ChoraEvalTerm M A hA x env) Bv Tgood :=
      runSumGoodT_closed M (ChoraEvalTerm M A hA x env) Bv F hAF
    have hImpT := H Tgood
    rw [impF_eval_canon M trPred body target hImp hBody hTarget] at hImpT
    rw [hBodyEq Tgood, hTargetEq Tgood] at hImpT
    rcases hImpT hcl with ⟨rv, hresv, hmem⟩
    rw [mem_runSumGoodT] at hmem
    rcases hmem with ⟨j, hj⟩
    rcases Nat.pair_eq_pair.mp hj with ⟨hBj, hrv⟩
    subst hBj
    rw [hresv, hrv]
  · intro hresEq T
    rw [impF_eval_canon M trPred body target hImp hBody hTarget]
    intro hBodyEval
    have hClosure : RunSumClosed M (ChoraEvalTerm M A hA x env) Bv T :=
      (hBodyEq T).1 hBodyEval
    have hmem := runSum_closed_mem_prefix M (ChoraEvalTerm M A hA x env) Bv T
      hClosure F hAF Bv le_rfl
    exact (hTargetEq T).2 ⟨finsetPrefixSum F Bv, hresEq, hmem⟩

private theorem finiteSumBoundedF_eval (M : UniverseModel.{u})
    (trPred : HigherObj M.Carrier → HigherObj M.Carrier → Prop) {d : ℕ}
    (A : ChoraTerm) (hA : WellScopedChoraTerm d A = true)
    (h : WellScopedChora (d + 1) 0
      (forallF (impF (andF (stdNatF (var 0)) (.m (var 0) (liftTerm 2 A)))
        (natLtF (var 0) (var 1)))) = true)
    (x : HigherObj M.Carrier) (env : Fin d → HigherObj M.Carrier)
    (cEnv : Fin 0 → MetaClass M.Carrier) (F : Finset ℕ)
    (hAF : ∀ k : ℕ,
      higherMem M (baseObj M (M.natEmbed k)) (ChoraEvalTerm M A hA x env) ↔ k ∈ F)
    (B : HigherObj M.Carrier) (Bv : ℕ)
    (hB : B = baseObj M (M.natEmbed Bv)) :
    ChoraEvalWith M trPred
      (forallF (impF (andF (stdNatF (var 0)) (.m (var 0) (liftTerm 2 A)))
        (natLtF (var 0) (var 1)))) h x (choraPushEnv B env) cEnv ↔
      ∀ k : ℕ, k ∈ F → k < Bv := by
  have hImp := wf_forallF_body h
  have hAnt := wf_impF_left hImp
  have hConcl := wf_impF_right hImp
  have hAnt1 := wf_andF_left hAnt
  have hAnt2 := wf_andF_right hAnt
  simp only [forallF_eval_canon2 M trPred _ h hImp]
  simp only [impF_eval_canon M trPred _ _ hImp hAnt hConcl]
  simp only [andF_eval_canon M trPred _ _ hAnt hAnt1 hAnt2]
  simp only [stdNatF_eval_auto M trPred (var 0) hAnt1,
    natLtF_eval_auto M trPred (var 0) (var 1) hConcl]
  simp only [ChoraEvalWith]
  simp only [choraEvalTerm_var_zero, choraEvalTerm_var_succ_auto,
    choraEvalTerm_liftTerm_succ, choraEvalTerm_liftTerm_zero_auto,
    choraEvalTerm_proof_irrel M d A _ hA, hB]
  constructor
  · intro H k hk
    have hmem := H (baseObj M (M.natEmbed k))
      ⟨⟨k, rfl⟩, (hAF k).2 hk⟩
    exact (natEmbed_mem_iff M k Bv).1 (by simpa [higherMem, baseObj] using hmem)
  · intro H y hante
    rcases hante with ⟨⟨k, hk⟩, hmemA⟩
    rw [hk] at hmemA
    have hkF : k ∈ F := (hAF k).1 hmemA
    rw [hk]
    exact (natEmbed_mem_iff M k Bv).2 (H k hkF)

theorem finiteSumF_eval_finset (M : UniverseModel.{u})
    (trPred : HigherObj M.Carrier → HigherObj M.Carrier → Prop) {d : ℕ}
    (A res : ChoraTerm) (hA : WellScopedChoraTerm d A = true)
    (hres : WellScopedChoraTerm d res = true)
    (h : WellScopedChora d 0 (finiteSumF A res) = true)
    (x : HigherObj M.Carrier) (env : Fin d → HigherObj M.Carrier)
    (cEnv : Fin 0 → MetaClass M.Carrier) (F : Finset ℕ)
    (hAF : ∀ k : ℕ,
      higherMem M (baseObj M (M.natEmbed k)) (ChoraEvalTerm M A hA x env) ↔ k ∈ F) :
    ChoraEvalWith M trPred (finiteSumF A res) h x env cEnv ↔
      ChoraEvalTerm M res hres x env = baseObj M (M.natEmbed (F.sum id)) := by
  have hcan : WellScopedChora d 0
      (andF (stdNatF res) (existsF (andF (stdNatF (var 0))
        (andF (forallF (impF (andF (stdNatF (var 0))
            (.m (var 0) (liftTerm 2 A))) (natLtF (var 0) (var 1))))
          (runSumF (liftTerm 1 A) (var 0) (liftTerm 1 res)))))) = true := by
    simpa only [finiteSumF] using h
  have hStdRes := wf_andF_left hcan
  have hEx := wf_andF_right hcan
  have hExBody := wf_existsF_body hEx
  have hStdB := wf_andF_left hExBody
  have hRest := wf_andF_right hExBody
  have hBound := wf_andF_left hRest
  have hRun := wf_andF_right hRest
  have h0_1 : WellScopedChoraTerm (d + 1) (var 0) = true :=
    wellScoped_var (d := d + 1) (by omega)
  have hA1 : WellScopedChoraTerm (d + 1) (liftTerm 1 A) = true :=
    wellScoped_liftTerm 1 hA
  have hres1 : WellScopedChoraTerm (d + 1) (liftTerm 1 res) = true :=
    wellScoped_liftTerm 1 hres
  rw [choraEvalWith_proof_irrel M trPred (finiteSumF A res) h hcan x env cEnv]
  change ChoraEvalWith M trPred
    (andF (stdNatF res) (existsF (andF (stdNatF (var 0))
      (andF (forallF (impF (andF (stdNatF (var 0))
          (.m (var 0) (liftTerm 2 A))) (natLtF (var 0) (var 1))))
        (runSumF (liftTerm 1 A) (var 0) (liftTerm 1 res)))))) hcan x env cEnv ↔ _
  simp only [andF_eval_canon M trPred _ _ hcan hStdRes hEx]
  simp only [existsF_eval_canon M trPred _ hEx hExBody]
  simp only [andF_eval_canon M trPred _ _ hExBody hStdB hRest]
  simp only [andF_eval_canon M trPred _ _ hRest hBound hRun]
  simp only [stdNatF_eval M trPred res hStdRes hres]
  simp only [stdNatF_eval M trPred (var 0) hStdB h0_1]
  simp only [choraEvalTerm_var_zero]
  constructor
  · rintro ⟨⟨rv, hresv⟩, B, ⟨Bv, hBv⟩, hBoundE, hRunE⟩
    have hBound' : ∀ k : ℕ, k ∈ F → k < Bv :=
      (finiteSumBoundedF_eval M trPred A hA hBound x env cEnv F hAF B Bv hBv).1 hBoundE
    have hbEval : ChoraEvalTerm M (var 0) h0_1 x (choraPushEnv B env) =
        baseObj M (M.natEmbed Bv) := by
      simp [choraEvalTerm_var_zero, hBv]
    have hAF1 : ∀ k : ℕ,
        higherMem M (baseObj M (M.natEmbed k))
          (ChoraEvalTerm M (liftTerm 1 A) hA1 x (choraPushEnv B env)) ↔ k ∈ F := by
      intro k
      simpa [choraEvalTerm_liftTerm_succ, choraEvalTerm_liftTerm_zero_auto,
        choraEvalTerm_proof_irrel M d A _ hA] using hAF k
    have hRun' := (runSumF_eval_finset M trPred (liftTerm 1 A) (var 0)
      (liftTerm 1 res) hA1 h0_1 hres1 hRun x (choraPushEnv B env) cEnv F hAF1
      Bv hbEval).1 hRunE
    have hres' : ChoraEvalTerm M res hres x env =
        baseObj M (M.natEmbed (finsetPrefixSum F Bv)) := by
      simpa [choraEvalTerm_liftTerm_succ, choraEvalTerm_liftTerm_zero_auto,
        choraEvalTerm_proof_irrel M d res _ hres] using hRun'
    have hsum := finsetPrefixSum_eq_sum_of_bound F hBound'
    rw [hres', hsum]
  · intro hresEq
    let Bv := F.sup id + 1
    let B := baseObj M (M.natEmbed Bv)
    have hbound : ∀ m ∈ F, m < Bv := by
      intro m hm
      have hle : m ≤ F.sup id := by
        simpa using Finset.le_sup (f := id) hm
      omega
    have hsumBv : finsetPrefixSum F Bv = F.sum id :=
      finsetPrefixSum_eq_sum_of_bound F hbound
    have hbEval : ChoraEvalTerm M (var 0) h0_1 x (choraPushEnv B env) =
        baseObj M (M.natEmbed Bv) := by
      simp [B, choraEvalTerm_var_zero]
    have hAF1 : ∀ k : ℕ,
        higherMem M (baseObj M (M.natEmbed k))
          (ChoraEvalTerm M (liftTerm 1 A) hA1 x (choraPushEnv B env)) ↔ k ∈ F := by
      intro k
      simpa [choraEvalTerm_liftTerm_succ, choraEvalTerm_liftTerm_zero_auto,
        choraEvalTerm_proof_irrel M d A _ hA] using hAF k
    have hBoundE : ChoraEvalWith M trPred
        (forallF (impF (andF (stdNatF (var 0)) (.m (var 0) (liftTerm 2 A)))
          (natLtF (var 0) (var 1)))) hBound x (choraPushEnv B env) cEnv :=
      (finiteSumBoundedF_eval M trPred A hA hBound x env cEnv F hAF B Bv rfl).2
        (fun k hk => hbound k hk)
    have hresLift : ChoraEvalTerm M (liftTerm 1 res) hres1 x (choraPushEnv B env) =
        baseObj M (M.natEmbed (finsetPrefixSum F Bv)) := by
      have hlift : ChoraEvalTerm M (liftTerm 1 res) hres1 x (choraPushEnv B env) =
          ChoraEvalTerm M res hres x env := by
        simp [choraEvalTerm_liftTerm_succ, choraEvalTerm_liftTerm_zero_auto,
          choraEvalTerm_proof_irrel M d res _ hres]
      rw [hlift, hresEq, hsumBv]
    have hRunE : ChoraEvalWith M trPred
        (runSumF (liftTerm 1 A) (var 0) (liftTerm 1 res)) hRun
        x (choraPushEnv B env) cEnv :=
      (runSumF_eval_finset M trPred (liftTerm 1 A) (var 0) (liftTerm 1 res)
        hA1 h0_1 hres1 hRun x (choraPushEnv B env) cEnv F hAF1 Bv hbEval).2 hresLift
    exact ⟨⟨F.sum id, hresEq⟩, B, ⟨Bv, rfl⟩, hBoundE, hRunE⟩
