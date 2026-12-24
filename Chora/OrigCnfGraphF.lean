/-
Copyright (c) 2026 Project Chora. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Project Chora
-/
module

public import Chora.OrigCnfAddF

/-!
# The coded graph of the original prime-factorisation recursion

`origCnfF.{u} i c` is the least graph closed under the two branches of the
definition of `origCnf`: the zero base and the `minFacSplit` recursion combined
with `omegaPowAddCodeF`.  The closure is expressed with a universal set
quantifier over a pairing code, so the graph is a genuine first-order object.
-/
set_option linter.style.longLine false
set_option linter.unusedSimpArgs false
set_option linter.style.multiGoal false
set_option linter.style.numericProjections false
set_option linter.longDeclaration false
@[expose] public section


/-- Membership of `Nat.pair i c` in the graph `G`. -/
noncomputable def origCnfPairMemF (i c G : ChoraTerm) : ChoraFormula :=
  existsF (andF (natPairF (liftTerm 1 i) (liftTerm 1 c) (var 0))
    (.m (var 0) (liftTerm 1 G)))

theorem origCnfPairMemF_wellScoped {d : ℕ} {i c G : ChoraTerm}
    (hi : WellScopedChoraTerm d i = true)
    (hc : WellScopedChoraTerm d c = true)
    (hG : WellScopedChoraTerm d G = true) :
    WellScopedChora d 0 (origCnfPairMemF i c G) = true := by
  unfold origCnfPairMemF
  apply existsF_wellScoped
  apply andF_wellScoped
  · exact natPairF_wellScoped (wellScoped_liftTerm 1 hi) (wellScoped_liftTerm 1 hc)
      (wellScoped_var (d := d + 1) (by omega))
  · exact memF_wellScoped (wellScoped_var (d := d + 1) (by omega))
      (wellScoped_liftTerm 1 hG)

theorem origCnfPairMemF_noTr (i c G : ChoraTerm) :
    noTr (origCnfPairMemF i c G) = true := by
  simp [origCnfPairMemF, existsF, andF, noTr, natPairF_noTr]

theorem origCnfPairMemF_len_le (i c G : ChoraTerm) :
    (origCnfPairMemF i c G).len ≤ 10000 *
      ((encodeChoraTerm i).length + (encodeChoraTerm c).length +
        (encodeChoraTerm G).length) + 2000000 := by
  have hp := natPairF_len_le (liftTerm 1 i) (liftTerm 1 c) (var 0)
  have hm := memF_len (var 0) (liftTerm 1 G)
  have hi := liftTerm_len_le 1 i
  have hc := liftTerm_len_le 1 c
  have hG := liftTerm_len_le 1 G
  have h0 := var_len 0
  simp only [origCnfPairMemF, existsF_len, andF_len, hm]
  omega

/-- The split of `m` with the two predecessor indices made explicit. -/
noncomputable def origCnfSplitRelF.{u} (m v0 j0 : ChoraTerm) : ChoraFormula :=
  existsF (existsF (andF
    (minFacSplitR.{u}.form (liftTerm 2 m) (var 1) (var 0))
    (andF (succF (liftTerm 2 v0) (var 1))
      (succF (liftTerm 2 j0) (var 0)))))

theorem origCnfSplitRelF_wellScoped {d : ℕ} {m v0 j0 : ChoraTerm}
    (hm : WellScopedChoraTerm d m = true)
    (hv : WellScopedChoraTerm d v0 = true)
    (hj : WellScopedChoraTerm d j0 = true) :
    WellScopedChora d 0 (origCnfSplitRelF.{u} m v0 j0) = true := by
  unfold origCnfSplitRelF
  apply existsF_wellScoped
  apply existsF_wellScoped
  apply andF_wellScoped
  · exact minFacSplitR.{u}.ws (wellScoped_liftTerm 2 hm)
      (wellScoped_var (d := d + 2) (by omega))
      (wellScoped_var (d := d + 2) (by omega))
  · apply andF_wellScoped
    · exact succF_wellScoped (wellScoped_liftTerm 2 hv)
        (wellScoped_var (d := d + 2) (by omega))
    · exact succF_wellScoped (wellScoped_liftTerm 2 hj)
        (wellScoped_var (d := d + 2) (by omega))

theorem origCnfSplitRelF_noTr (m v0 j0 : ChoraTerm) :
    noTr (origCnfSplitRelF.{u} m v0 j0) = true := by
  simp [origCnfSplitRelF, existsF, andF, noTr, minFacSplitR.noTr, succF_noTr]

theorem origCnfSplitRelF_len_le (m v0 j0 : ChoraTerm) :
    (origCnfSplitRelF.{u} m v0 j0).len ≤ 400000000000000 *
      ((encodeChoraTerm m).length + (encodeChoraTerm v0).length +
        (encodeChoraTerm j0).length) + 400000000000000000 := by
  have hm := minFacSplitR.{u}.len (liftTerm 2 m) (var 1) (var 0)
  have hv := succF_len_le (liftTerm 2 v0) (var 1)
  have hj := succF_len_le (liftTerm 2 j0) (var 0)
  have hmm := liftTerm_len_le 2 m
  have hvv := liftTerm_len_le 2 v0
  have hjj := liftTerm_len_le 2 j0
  have h0 := var_len 0
  have h1 := var_len 1
  rw [show minFacSplitR.{u}.C = 200000000000000 from rfl,
    show minFacSplitR.{u}.K = 300000000000300000 from rfl] at hm
  simp only [origCnfSplitRelF, existsF_len, andF_len]
  omega

/-- `succF i m` followed by the split of `m`. -/
noncomputable def origCnfSplitFromF.{u} (i v0 j0 : ChoraTerm) : ChoraFormula :=
  existsF (andF (succF (liftTerm 1 i) (var 0))
    (origCnfSplitRelF.{u} (var 0) (liftTerm 1 v0) (liftTerm 1 j0)))

theorem origCnfSplitFromF_wellScoped {d : ℕ} {i v0 j0 : ChoraTerm}
    (hi : WellScopedChoraTerm d i = true)
    (hv : WellScopedChoraTerm d v0 = true)
    (hj : WellScopedChoraTerm d j0 = true) :
    WellScopedChora d 0 (origCnfSplitFromF.{u} i v0 j0) = true := by
  unfold origCnfSplitFromF
  apply existsF_wellScoped
  apply andF_wellScoped
  · exact succF_wellScoped (wellScoped_liftTerm 1 hi)
      (wellScoped_var (d := d + 1) (by omega))
  · exact origCnfSplitRelF_wellScoped (wellScoped_var (d := d + 1) (by omega))
      (wellScoped_liftTerm 1 hv) (wellScoped_liftTerm 1 hj)

theorem origCnfSplitFromF_noTr (i v0 j0 : ChoraTerm) :
    noTr (origCnfSplitFromF.{u} i v0 j0) = true := by
  simp [origCnfSplitFromF, existsF, andF, noTr, succF_noTr,
    origCnfSplitRelF_noTr]

theorem origCnfSplitFromF_len_le (i v0 j0 : ChoraTerm) :
    (origCnfSplitFromF.{u} i v0 j0).len ≤ 3000000000000000 *
      ((encodeChoraTerm i).length + (encodeChoraTerm v0).length +
        (encodeChoraTerm j0).length) + 3000000000000000000 := by
  have hs := succF_len_le (liftTerm 1 i) (var 0)
  have hr := origCnfSplitRelF_len_le (var 0) (liftTerm 1 v0) (liftTerm 1 j0)
  have hi := liftTerm_len_le 1 i
  have hv := liftTerm_len_le 1 v0
  have hj := liftTerm_len_le 1 j0
  have h0 := var_len 0
  simp only [origCnfSplitFromF, existsF_len, andF_len]
  omega

/-- The two recursive child values of a split of `i + 1`. -/
noncomputable def origCnfChildrenF (v0 j0 c G : ChoraTerm) : ChoraFormula :=
  existsF (existsF (andF
    (origCnfPairMemF (liftTerm 2 v0) (var 1) (liftTerm 2 G))
    (andF (origCnfPairMemF (liftTerm 2 j0) (var 0) (liftTerm 2 G))
      (omegaPowAddCodeF (var 1) (var 0) (liftTerm 2 c)))))

theorem origCnfChildrenF_wellScoped {d : ℕ} {v0 j0 c G : ChoraTerm}
    (hv : WellScopedChoraTerm d v0 = true)
    (hj : WellScopedChoraTerm d j0 = true)
    (hc : WellScopedChoraTerm d c = true)
    (hG : WellScopedChoraTerm d G = true) :
    WellScopedChora d 0 (origCnfChildrenF v0 j0 c G) = true := by
  unfold origCnfChildrenF
  apply existsF_wellScoped
  apply existsF_wellScoped
  apply andF_wellScoped
  · exact origCnfPairMemF_wellScoped (wellScoped_liftTerm 2 hv)
      (wellScoped_var (d := d + 2) (by omega)) (wellScoped_liftTerm 2 hG)
  · apply andF_wellScoped
    · exact origCnfPairMemF_wellScoped (wellScoped_liftTerm 2 hj)
        (wellScoped_var (d := d + 2) (by omega)) (wellScoped_liftTerm 2 hG)
    · exact omegaPowAddCodeF_wellScoped (wellScoped_var (d := d + 2) (by omega))
        (wellScoped_var (d := d + 2) (by omega)) (wellScoped_liftTerm 2 hc)

theorem origCnfChildrenF_noTr (v0 j0 c G : ChoraTerm) :
    noTr (origCnfChildrenF v0 j0 c G) = true := by
  simp [origCnfChildrenF, existsF, andF, noTr, origCnfPairMemF_noTr,
    omegaPowAddCodeF_noTr]

theorem origCnfChildrenF_len_le (v0 j0 c G : ChoraTerm) :
    (origCnfChildrenF v0 j0 c G).len ≤ 20000000000000000 *
      ((encodeChoraTerm v0).length + (encodeChoraTerm j0).length +
        (encodeChoraTerm c).length + (encodeChoraTerm G).length) +
      30000000000000000 := by
  have h1 := origCnfPairMemF_len_le (liftTerm 2 v0) (var 1) (liftTerm 2 G)
  have h2 := origCnfPairMemF_len_le (liftTerm 2 j0) (var 0) (liftTerm 2 G)
  have h3 := omegaPowAddCodeF_len_le (var 1) (var 0) (liftTerm 2 c)
  have hm := liftTerm_len_le 2 v0
  have hj := liftTerm_len_le 2 j0
  have hc := liftTerm_len_le 2 c
  have hG := liftTerm_len_le 2 G
  have h0 := var_len 0
  have h1l := var_len 1
  simp only [origCnfChildrenF, existsF_len, andF_len]
  omega

/-- The premise of the zero branch. -/
noncomputable def origCnfBaseBodyF (i c : ChoraTerm) : ChoraFormula :=
  andF (stdNatF i) (andF (stdNatF c)
    (andF (zeroF i) (zeroF c)))

theorem origCnfBaseBodyF_wellScoped {d : ℕ} {i c : ChoraTerm}
    (hi : WellScopedChoraTerm d i = true)
    (hc : WellScopedChoraTerm d c = true) :
    WellScopedChora d 0 (origCnfBaseBodyF i c) = true := by
  unfold origCnfBaseBodyF
  apply andF_wellScoped
  · exact stdNatF_wellScoped hi
  · apply andF_wellScoped
    · exact stdNatF_wellScoped hc
    · apply andF_wellScoped
      · exact zeroF_wellScoped hi
      · exact zeroF_wellScoped hc

theorem origCnfBaseBodyF_noTr (i c : ChoraTerm) :
    noTr (origCnfBaseBodyF i c) = true := by
  simp [origCnfBaseBodyF, andF, noTr, stdNatF_noTr, zeroF_noTr]

theorem origCnfBaseBodyF_len_le (i c : ChoraTerm) :
    (origCnfBaseBodyF i c).len ≤ 1000000000 *
      ((encodeChoraTerm i).length + (encodeChoraTerm c).length) + 1000000000 := by
  have h1 := stdNatF_len_le i
  have h2 := stdNatF_len_le c
  have h3 := zeroF_len_le i
  have h4 := zeroF_len_le c
  simp only [origCnfBaseBodyF, andF_len]
  omega

/-- The zero branch of the graph. -/
noncomputable def origCnfBaseRuleF (G : ChoraTerm) : ChoraFormula :=
  forallF (forallF (impF
    (origCnfBaseBodyF (var 1) (var 0))
    (origCnfPairMemF (var 1) (var 0) (liftTerm 2 G))))

theorem origCnfBaseRuleF_wellScoped {d : ℕ} {G : ChoraTerm}
    (hG : WellScopedChoraTerm d G = true) :
    WellScopedChora d 0 (origCnfBaseRuleF G) = true := by
  unfold origCnfBaseRuleF
  apply forallF_wellScoped
  apply forallF_wellScoped
  apply impF_wellScoped
  · exact origCnfBaseBodyF_wellScoped (wellScoped_var (d := d + 2) (by omega))
      (wellScoped_var (d := d + 2) (by omega))
  · exact origCnfPairMemF_wellScoped (wellScoped_var (d := d + 2) (by omega))
      (wellScoped_var (d := d + 2) (by omega)) (wellScoped_liftTerm 2 hG)

theorem origCnfBaseRuleF_noTr (G : ChoraTerm) :
    noTr (origCnfBaseRuleF G) = true := by
  simp [origCnfBaseRuleF, forallF, impF, noTr, origCnfBaseBodyF_noTr,
    origCnfPairMemF_noTr]

theorem origCnfBaseRuleF_len_le (G : ChoraTerm) :
    (origCnfBaseRuleF G).len ≤ 10000000000 *
      ((encodeChoraTerm G).length) + 10000000000 := by
  have hb := origCnfBaseBodyF_len_le (var 1) (var 0)
  have hp := origCnfPairMemF_len_le (var 1) (var 0) (liftTerm 2 G)
  have h0 := var_len 0
  have h1 := var_len 1
  have hG := liftTerm_len_le 2 G
  simp only [origCnfBaseRuleF, forallF_len, impF_len]
  omega

/-- The premise of the recursive branch. -/
noncomputable def origCnfStepBodyF.{u} (i c G : ChoraTerm) : ChoraFormula :=
  andF (stdNatF i) (andF (stdNatF c)
    (existsF (existsF (andF (stdNatF (var 1)) (andF (stdNatF (var 0))
      (andF
        (origCnfSplitFromF.{u} (liftTerm 2 i) (var 1) (var 0))
        (origCnfChildrenF (var 1) (var 0) (liftTerm 2 c) (liftTerm 2 G))))))))

theorem origCnfStepBodyF_wellScoped {d : ℕ} {i c G : ChoraTerm}
    (hi : WellScopedChoraTerm d i = true)
    (hc : WellScopedChoraTerm d c = true)
    (hG : WellScopedChoraTerm d G = true) :
    WellScopedChora d 0 (origCnfStepBodyF.{u} i c G) = true := by
  unfold origCnfStepBodyF
  apply andF_wellScoped
  · exact stdNatF_wellScoped hi
  · apply andF_wellScoped
    · exact stdNatF_wellScoped hc
    · apply existsF_wellScoped
      apply existsF_wellScoped
      apply andF_wellScoped
      · exact stdNatF_wellScoped (wellScoped_var (d := d + 2) (k := 1) (by omega))
      apply andF_wellScoped
      · exact stdNatF_wellScoped (wellScoped_var (d := d + 2) (by omega))
      apply andF_wellScoped
      · exact origCnfSplitFromF_wellScoped (wellScoped_liftTerm 2 hi)
          (wellScoped_var (d := d + 2) (k := 1) (by omega))
          (wellScoped_var (d := d + 2) (by omega))
      · exact origCnfChildrenF_wellScoped (wellScoped_var (d := d + 2) (k := 1) (by omega))
          (wellScoped_var (d := d + 2) (by omega))
          (wellScoped_liftTerm 2 hc) (wellScoped_liftTerm 2 hG)

theorem origCnfStepBodyF_noTr (i c G : ChoraTerm) :
    noTr (origCnfStepBodyF.{u} i c G) = true := by
  simp [origCnfStepBodyF, andF, existsF, noTr, stdNatF_noTr,
    origCnfSplitFromF_noTr, origCnfChildrenF_noTr]

theorem origCnfStepBodyF_len_le (i c G : ChoraTerm) :
    (origCnfStepBodyF.{u} i c G).len ≤ 100000000000000000 *
      ((encodeChoraTerm i).length + (encodeChoraTerm c).length +
        (encodeChoraTerm G).length) + 4000000000000000000 := by
  have hs := stdNatF_len_le i
  have ht := stdNatF_len_le c
  have h1 := origCnfSplitFromF_len_le (liftTerm 2 i) (var 1) (var 0)
  have h2 := origCnfChildrenF_len_le (var 1) (var 0) (liftTerm 2 c) (liftTerm 2 G)
  have h3 := stdNatF_len_le (var 1)
  have h4 := stdNatF_len_le (var 0)
  have hi := liftTerm_len_le 2 i
  have hc := liftTerm_len_le 2 c
  have hG := liftTerm_len_le 2 G
  have h0 := var_len 0
  have h1l := var_len 1
  simp only [origCnfStepBodyF, andF_len, existsF_len]
  omega

/-- The recursive branch of the graph. -/
noncomputable def origCnfStepRuleF.{u} (G : ChoraTerm) : ChoraFormula :=
  forallF (forallF (impF
    (origCnfStepBodyF.{u} (var 1) (var 0) (liftTerm 2 G))
    (origCnfPairMemF (var 1) (var 0) (liftTerm 2 G))))

theorem origCnfStepRuleF_wellScoped {d : ℕ} {G : ChoraTerm}
    (hG : WellScopedChoraTerm d G = true) :
    WellScopedChora d 0 (origCnfStepRuleF.{u} G) = true := by
  unfold origCnfStepRuleF
  apply forallF_wellScoped
  apply forallF_wellScoped
  apply impF_wellScoped
  · exact origCnfStepBodyF_wellScoped (wellScoped_var (d := d + 2) (by omega))
      (wellScoped_var (d := d + 2) (by omega)) (wellScoped_liftTerm 2 hG)
  · exact origCnfPairMemF_wellScoped (wellScoped_var (d := d + 2) (by omega))
      (wellScoped_var (d := d + 2) (by omega)) (wellScoped_liftTerm 2 hG)

theorem origCnfStepRuleF_noTr (G : ChoraTerm) :
    noTr (origCnfStepRuleF.{u} G) = true := by
  simp [origCnfStepRuleF, forallF, impF, noTr, origCnfStepBodyF_noTr,
    origCnfPairMemF_noTr]

theorem origCnfStepRuleF_len_le (G : ChoraTerm) :
    (origCnfStepRuleF.{u} G).len ≤ 10000000000000000000 *
      ((encodeChoraTerm G).length) + 10000000000000000000 := by
  have hb := origCnfStepBodyF_len_le (var 1) (var 0) (liftTerm 2 G)
  have hp := origCnfPairMemF_len_le (var 1) (var 0) (liftTerm 2 G)
  have h0 := var_len 0
  have h1 := var_len 1
  have hG := liftTerm_len_le 2 G
  simp only [origCnfStepRuleF, forallF_len, impF_len]
  omega

/-- A graph is closed under the two branches of `origCnf`. -/
noncomputable def origCnfClosedF.{u} (G : ChoraTerm) : ChoraFormula :=
  andF (origCnfBaseRuleF G) (origCnfStepRuleF.{u} G)

theorem origCnfClosedF_wellScoped {d : ℕ} {G : ChoraTerm}
    (hG : WellScopedChoraTerm d G = true) :
    WellScopedChora d 0 (origCnfClosedF.{u} G) = true := by
  unfold origCnfClosedF
  exact andF_wellScoped (origCnfBaseRuleF_wellScoped hG)
    (origCnfStepRuleF_wellScoped hG)

theorem origCnfClosedF_noTr (G : ChoraTerm) :
    noTr (origCnfClosedF.{u} G) = true := by
  simp [origCnfClosedF, andF, noTr, origCnfBaseRuleF_noTr, origCnfStepRuleF_noTr]

theorem origCnfClosedF_len_le (G : ChoraTerm) :
    (origCnfClosedF.{u} G).len ≤ 20000000000000000000 *
      ((encodeChoraTerm G).length) + 20000000000000000000 := by
  have h1 := origCnfBaseRuleF_len_le G
  have h2 := origCnfStepRuleF_len_le G
  simp only [origCnfClosedF, andF_len]
  omega

/-- The least graph closed under the `origCnf` branches. -/
noncomputable def origCnfF.{u} (i c : ChoraTerm) : ChoraFormula :=
  andF (stdNatF i) (andF (stdNatF c)
    (forallF (impF (origCnfClosedF.{u} (var 0))
      (origCnfPairMemF (liftTerm 1 i) (liftTerm 1 c) (var 0)))))

theorem origCnfF_wellScoped {d : ℕ} {i c : ChoraTerm}
    (hi : WellScopedChoraTerm d i = true)
    (hc : WellScopedChoraTerm d c = true) :
    WellScopedChora d 0 (origCnfF.{u} i c) = true := by
  unfold origCnfF
  apply andF_wellScoped
  · exact stdNatF_wellScoped hi
  · apply andF_wellScoped
    · exact stdNatF_wellScoped hc
    · apply forallF_wellScoped
      apply impF_wellScoped
      · exact origCnfClosedF_wellScoped (wellScoped_var (d := d + 1) (by omega))
      · exact origCnfPairMemF_wellScoped (wellScoped_liftTerm 1 hi)
          (wellScoped_liftTerm 1 hc) (wellScoped_var (d := d + 1) (by omega))

theorem origCnfF_noTr (i c : ChoraTerm) : noTr (origCnfF.{u} i c) = true := by
  simp [origCnfF, andF, forallF, impF, noTr, stdNatF_noTr,
    origCnfClosedF_noTr, origCnfPairMemF_noTr]

theorem origCnfF_len_le (i c : ChoraTerm) :
    (origCnfF.{u} i c).len ≤ 1000000000000000000000000 *
      ((encodeChoraTerm i).length + (encodeChoraTerm c).length) +
      1000000000000000000000000 := by
  have h1 := stdNatF_len_le i
  have h2 := stdNatF_len_le c
  have hcl := origCnfClosedF_len_le (var 0)
  have hp := origCnfPairMemF_len_le (liftTerm 1 i) (liftTerm 1 c) (var 0)
  have h0 := var_len 0
  have hi := liftTerm_len_le 1 i
  have hc := liftTerm_len_le 1 c
  simp only [origCnfF, andF_len, forallF_len, impF_len]
  omega
