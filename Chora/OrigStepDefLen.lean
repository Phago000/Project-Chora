/-
Copyright (c) 2026 Project Chora. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Project Chora
-/
module
public import Chora.OrigFreeInDefsAuxF
public import Mathlib.Tactic.IntervalCases
/-!
# Coarse numeric length bounds for the syntax guard

The Wave 1 length bounds for the original-syntax closure are symbolic in the
`.C` and `.K` coefficients of the component relations.  This module derives
coarse numeric bounds for those coefficients, layer by layer, using only the
projection equations of the relation combinators; it never reduces the full
relation definitions.  The resulting numeric bound on
`origSyntaxGuardZeroF` feeds the numeric `origIter10FromHyper10SF_len_le`.
-/
set_option linter.style.longLine false
set_option linter.unusedSimpArgs false
set_option linter.style.multiGoal false
set_option linter.style.numericProjections false
set_option linter.longDeclaration false
set_option maxRecDepth 100000
@[expose] public section

theorem relConst_C (k : ℕ) : (relConst.{u} k).C = 10 := rfl
theorem relConst_K (k : ℕ) : (relConst.{u} k).K = 400 * k + 200 := rfl
theorem relSucc_C : (relSucc.{u}).C = 10 := rfl
theorem relSucc_K : (relSucc.{u}).K = 300 := rfl
theorem relFalse3_C : (relFalse3.{u}).C = 3 := rfl
theorem relFalse3_K : (relFalse3.{u}).K = 10 := rfl
theorem rel1Iff_C {R₁ R₂ : ℕ → Prop} (r : ChoraRel1.{u} R₁) (h : ∀ a, R₁ a ↔ R₂ a) :
    (rel1Iff r h).C = r.C := rfl
theorem rel1Iff_K {R₁ R₂ : ℕ → Prop} (r : ChoraRel1.{u} R₁) (h : ∀ a, R₁ a ↔ R₂ a) :
    (rel1Iff r h).K = r.K := rfl
theorem rel2Iff_C {R₁ R₂ : ℕ → ℕ → Prop} (r : ChoraRel2.{u} R₁)
    (h : ∀ a b, R₁ a b ↔ R₂ a b) : (rel2Iff r h).C = r.C := rfl
theorem rel2Iff_K {R₁ R₂ : ℕ → ℕ → Prop} (r : ChoraRel2.{u} R₁)
    (h : ∀ a b, R₁ a b ↔ R₂ a b) : (rel2Iff r h).K = r.K := rfl
theorem rel1And_C {R₁ R₂ : ℕ → Prop} (r₁ : ChoraRel1.{u} R₁) (r₂ : ChoraRel1.{u} R₂) :
    (rel1And r₁ r₂).C = r₁.C + r₂.C + 1000 := rfl
theorem rel1And_K {R₁ R₂ : ℕ → Prop} (r₁ : ChoraRel1.{u} R₁) (r₂ : ChoraRel1.{u} R₂) :
    (rel1And r₁ r₂).K = r₁.K + r₂.K + 100000 := rfl
theorem rel2And_C {R₁ R₂ : ℕ → ℕ → Prop} (r₁ : ChoraRel2.{u} R₁) (r₂ : ChoraRel2.{u} R₂) :
    (rel2And r₁ r₂).C = r₁.C + r₂.C + 1000 := rfl
theorem rel2And_K {R₁ R₂ : ℕ → ℕ → Prop} (r₁ : ChoraRel2.{u} R₁) (r₂ : ChoraRel2.{u} R₂) :
    (rel2And r₁ r₂).K = r₁.K + r₂.K + 100000 := rfl
theorem rel3And_C {R₁ R₂ : ℕ → ℕ → ℕ → Prop} (r₁ : ChoraRel3.{u} R₁)
    (r₂ : ChoraRel3.{u} R₂) : (rel3And r₁ r₂).C = r₁.C + r₂.C + 1000 := rfl
theorem rel3And_K {R₁ R₂ : ℕ → ℕ → ℕ → Prop} (r₁ : ChoraRel3.{u} R₁)
    (r₂ : ChoraRel3.{u} R₂) : (rel3And r₁ r₂).K = r₁.K + r₂.K + 100000 := rfl
theorem relExists2to1_C {R : ℕ → ℕ → Prop} (r : ChoraRel2.{u} R) :
    (relExists2to1 r).C = r.C * 100 := rfl
theorem relExists2to1_K {R : ℕ → ℕ → Prop} (r : ChoraRel2.{u} R) :
    (relExists2to1 r).K = r.K * 100 + 100000 := rfl
theorem relExists3to2_C {R : ℕ → ℕ → ℕ → Prop} (r : ChoraRel3.{u} R) :
    (relExists3to2 r).C = r.C * 100 := rfl
theorem relExists3to2_K {R : ℕ → ℕ → ℕ → Prop} (r : ChoraRel3.{u} R) :
    (relExists3to2 r).K = r.K * 100 + 200000 := rfl
theorem relComp2_C {R₁ R₂ : ℕ → ℕ → Prop} (r₁ : ChoraRel2.{u} R₁) (r₂ : ChoraRel2.{u} R₂) :
    (relComp2 r₁ r₂).C = r₁.C * 100 + r₂.C * 100 := rfl
theorem relComp2_K {R₁ R₂ : ℕ → ℕ → Prop} (r₁ : ChoraRel2.{u} R₁) (r₂ : ChoraRel2.{u} R₂) :
    (relComp2 r₁ r₂).K = r₁.K * 100 + r₂.K * 100 + 300000 := rfl
theorem relForall3to2_C {R₁ R₂ : ℕ → ℕ → ℕ → Prop} (p : ChoraRel3.{u} R₁)
    (q : ChoraRel3.{u} R₂) : (relForall3to2 p q).C = p.C * 100 + q.C * 100 := rfl
theorem relForall3to2_K {R₁ R₂ : ℕ → ℕ → ℕ → Prop} (p : ChoraRel3.{u} R₁)
    (q : ChoraRel3.{u} R₂) : (relForall3to2 p q).K = p.K * 100 + q.K * 100 + 500000 := rfl
theorem relPairIn1_C {R : ℕ → Prop} (r : ChoraRel1.{u} R) :
    (relPairIn1 r).C = 1000000 + r.C * 100 := rfl
theorem relPairIn1_K {R : ℕ → Prop} (r : ChoraRel1.{u} R) :
    (relPairIn1 r).K = r.K * 100 + 5000000 := rfl
theorem rel1Of2Right_C {R : ℕ → Prop} (r : ChoraRel1.{u} R) :
    (rel1Of2Right r).C = r.C := rfl
theorem rel1Of2Right_K {R : ℕ → Prop} (r : ChoraRel1.{u} R) :
    (rel1Of2Right r).K = r.K := rfl
theorem rel1Of3Right_C {R : ℕ → Prop} (r : ChoraRel1.{u} R) :
    (rel1Of3Right r).C = r.C := rfl
theorem rel1Of3Right_K {R : ℕ → Prop} (r : ChoraRel1.{u} R) :
    (rel1Of3Right r).K = r.K := rfl
theorem rel2Of3ConstLeft_C {R : ℕ → ℕ → Prop} (r : ChoraRel2.{u} R) :
    (rel2Of3ConstLeft r).C = r.C := rfl
theorem rel2Of3ConstLeft_K {R : ℕ → ℕ → Prop} (r : ChoraRel2.{u} R) :
    (rel2Of3ConstLeft r).K = r.K := rfl
theorem rel2Of3ConstMid_C {R : ℕ → ℕ → Prop} (r : ChoraRel2.{u} R) :
    (rel2Of3ConstMid r).C = r.C := rfl
theorem rel2Of3ConstMid_K {R : ℕ → ℕ → Prop} (r : ChoraRel2.{u} R) :
    (rel2Of3ConstMid r).K = r.K := rfl
theorem rel2Swap_C {R : ℕ → ℕ → Prop} (r : ChoraRel2.{u} R) :
    (rel2Swap r).C = r.C := rfl
theorem rel2Swap_K {R : ℕ → ℕ → Prop} (r : ChoraRel2.{u} R) :
    (rel2Swap r).K = r.K := rfl
theorem relMinClosure012_C {R₀ : ℕ → Prop} {R₁ : ℕ → ℕ → Prop}
    {R₂ : ℕ → ℕ → ℕ → Prop}
    (r0 : ChoraRel1.{u} R₀) (r1 : ChoraRel2.{u} R₁) (r2 : ChoraRel3.{u} R₂) :
    (relMinClosure012 r0 r1 r2).C = 100 := rfl
theorem relMinClosure012_K {R₀ : ℕ → Prop} {R₁ : ℕ → ℕ → Prop}
    {R₂ : ℕ → ℕ → ℕ → Prop}
    (r0 : ChoraRel1.{u} R₀) (r1 : ChoraRel2.{u} R₁) (r2 : ChoraRel3.{u} R₂) :
    (relMinClosure012 r0 r1 r2).K =
      (closed0F r0 (var 0)).len + (closed1F r1 (var 0)).len +
        (closed2F r2 (var 0)).len + 100000 := rfl

theorem padicSuccR_C : (padicSuccR.{u}).C = 100000000000000000 := rfl
theorem padicSuccR_K : (padicSuccR.{u}).K = 100000000000000000000 := rfl
theorem step1R_C : (step1R.{u}).C = 1000000000000 := rfl
theorem step1R_K : (step1R.{u}).K = 1000000000000000 := rfl
theorem isPrimeR_C : (isPrimeR.{u}).C = 10000 := rfl
theorem isPrimeR_K : (isPrimeR.{u}).K = 1000000 := rfl
theorem dividesSuccAtR_C : (dividesSuccAtR.{u}).C = 1010 := rfl
theorem dividesSuccAtR_K : (dividesSuccAtR.{u}).K = 101000 := rfl
theorem powThreeAtR_C : (powThreeAtR.{u}).C = 10000000100 := rfl
theorem powThreeAtR_K : (powThreeAtR.{u}).K = 1100000000000 := rfl
theorem doubleAtR_C : (doubleAtR.{u}).C = 510 := rfl
theorem doubleAtR_K : (doubleAtR.{u}).K = 60000 := rfl
theorem choraRel3_C_mk {R : ℕ → ℕ → ℕ → Prop}
    (f : ChoraTerm → ChoraTerm → ChoraTerm → ChoraFormula)
    (w : ∀ {d : ℕ} {a b c : ChoraTerm}, WellScopedChoraTerm d a = true →
      WellScopedChoraTerm d b = true → WellScopedChoraTerm d c = true →
      WellScopedChora d 0 (f a b c) = true)
    (n : ∀ a b c, noTr (f a b c) = true)
    (C K : ℕ)
    (l : ∀ a b c, (f a b c).len ≤ C * ((encodeChoraTerm a).length +
      (encodeChoraTerm b).length + (encodeChoraTerm c).length) + K)
    (ev : ∀ (M : UniverseModel.{u}) (trPred : HigherObj M.Carrier → HigherObj M.Carrier → Prop)
      {d : ℕ} (a b c : ChoraTerm) (ha : WellScopedChoraTerm d a = true)
      (hb : WellScopedChoraTerm d b = true) (hc : WellScopedChoraTerm d c = true)
      (x : HigherObj M.Carrier) (env : Fin d → HigherObj M.Carrier) (v wv z : ℕ),
      (ChoraEvalTerm M a ha x env = baseObj M (M.natEmbed v)) →
      (ChoraEvalTerm M b hb x env = baseObj M (M.natEmbed wv)) →
      (ChoraEvalTerm M c hc x env = baseObj M (M.natEmbed z)) →
      (ChoraEvalWith M trPred (f a b c) (w ha hb hc) x env Fin.elim0 ↔ R v wv z)) :
    (ChoraRel3.mk f w n C K l ev).C = C := rfl

theorem choraRel3_K_mk {R : ℕ → ℕ → ℕ → Prop}
    (f : ChoraTerm → ChoraTerm → ChoraTerm → ChoraFormula)
    (w : ∀ {d : ℕ} {a b c : ChoraTerm}, WellScopedChoraTerm d a = true →
      WellScopedChoraTerm d b = true → WellScopedChoraTerm d c = true →
      WellScopedChora d 0 (f a b c) = true)
    (n : ∀ a b c, noTr (f a b c) = true)
    (C K : ℕ)
    (l : ∀ a b c, (f a b c).len ≤ C * ((encodeChoraTerm a).length +
      (encodeChoraTerm b).length + (encodeChoraTerm c).length) + K)
    (ev : ∀ (M : UniverseModel.{u}) (trPred : HigherObj M.Carrier → HigherObj M.Carrier → Prop)
      {d : ℕ} (a b c : ChoraTerm) (ha : WellScopedChoraTerm d a = true)
      (hb : WellScopedChoraTerm d b = true) (hc : WellScopedChoraTerm d c = true)
      (x : HigherObj M.Carrier) (env : Fin d → HigherObj M.Carrier) (v wv z : ℕ),
      (ChoraEvalTerm M a ha x env = baseObj M (M.natEmbed v)) →
      (ChoraEvalTerm M b hb x env = baseObj M (M.natEmbed wv)) →
      (ChoraEvalTerm M c hc x env = baseObj M (M.natEmbed z)) →
      (ChoraEvalWith M trPred (f a b c) (w ha hb hc) x env Fin.elim0 ↔ R v wv z)) :
    (ChoraRel3.mk f w n C K l ev).K = K := rfl

theorem nthLeAtR_C : (nthLeAtR.{u}).C = nthPrimeR.{u}.C + 1000 := by
  unfold nthLeAtR
  exact choraRel3_C_mk _ _ _ _ _ _ _
theorem nthLeAtR_K : (nthLeAtR.{u}).K = nthPrimeR.{u}.K + 100000 := by
  unfold nthLeAtR
  exact choraRel3_K_mk _ _ _ _ _ _ _
theorem nthSuccAtR_C : (nthSuccAtR.{u}).C = nthPrimeR.{u}.C + 1000 := by
  unfold nthSuccAtR
  exact choraRel3_C_mk _ _ _ _ _ _ _
theorem nthSuccAtR_K : (nthSuccAtR.{u}).K = nthPrimeR.{u}.K + 100000 := by
  unfold nthSuccAtR
  exact choraRel3_K_mk _ _ _ _ _ _ _
theorem origSeqElemR_C : (origSeqElemR.{u}).C =
    nthSuccR.{u}.C * 1000 + padicSuccR.{u}.C * 1000 := by
  unfold origSeqElemR
  exact choraRel3_C_mk _ _ _ _ _ _ _
theorem origSeqElemR_K : (origSeqElemR.{u}).K =
    nthSuccR.{u}.K * 1000 + padicSuccR.{u}.K * 1000 + 1000000000 := by
  unfold origSeqElemR
  exact choraRel3_K_mk _ _ _ _ _ _ _

theorem baseR_C : (baseR.{u}).C = 10 := by rw [baseR, relConst_C]
theorem baseR_K : (baseR.{u}).K = 400 * Nat.pair 0 2 + 200 := by
  rw [baseR, relConst_K]

theorem nthClosR_C : (nthClosR.{u}).C = 100 := by
  delta nthClosR; rw [relMinClosure012_C]
theorem nthClosR_K : (nthClosR.{u}).K =
    (closed0F baseR.{u} (var 0)).len + (closed1F step1R.{u} (var 0)).len +
      (closed2F relFalse3.{u} (var 0)).len + 100000 := by
  delta nthClosR; rw [relMinClosure012_K]
theorem nthPatR_C : (nthPatR.{u}).C = 1000000 + nthClosR.{u}.C * 100 := by
  delta nthPatR; rw [relPairIn1_C]
theorem nthPatR_K : (nthPatR.{u}).K = nthClosR.{u}.K * 100 + 5000000 := by
  delta nthPatR; rw [relPairIn1_K]
theorem nthPrimeR_C : (nthPrimeR.{u}).C = nthPatR.{u}.C := by
  delta nthPrimeR; rw [rel2Iff_C]
theorem nthPrimeR_K : (nthPrimeR.{u}).K = nthPatR.{u}.K := by
  delta nthPrimeR; rw [rel2Iff_K]
theorem nthPrimeLeR_C : (nthPrimeLeR.{u}).C = nthLeAtR.{u}.C * 100 := by
  delta nthPrimeLeR; rw [rel2Iff_C, relExists3to2_C]
theorem nthPrimeLeR_K : (nthPrimeLeR.{u}).K = nthLeAtR.{u}.K * 100 + 200000 := by
  delta nthPrimeLeR; rw [rel2Iff_K, relExists3to2_K]
theorem dividesSucc2R_C : (dividesSucc2R.{u}).C = dividesSuccAtR.{u}.C * 100 := by
  delta dividesSucc2R; rw [rel2Iff_C, relExists3to2_C]
theorem dividesSucc2R_K : (dividesSucc2R.{u}).K = dividesSuccAtR.{u}.K * 100 + 200000 := by
  delta dividesSucc2R; rw [rel2Iff_K, relExists3to2_K]
theorem facTwoSuccR_C : (facTwoSuccR.{u}).C =
    (padicSuccR.{u}.C + (relConst.{u} 2).C + 1000) * 100 := by
  delta facTwoSuccR
  rw [rel2Iff_C, relExists3to2_C, rel3And_C, rel1Of3Right_C, relConst_C]
theorem facTwoSuccR_K : (facTwoSuccR.{u}).K =
    (padicSuccR.{u}.K + (relConst.{u} 2).K + 100000) * 100 + 200000 := by
  delta facTwoSuccR
  rw [rel2Iff_K, relExists3to2_K, rel3And_K, rel1Of3Right_K, relConst_K]
theorem validForallR_C : (validForallR.{u}).C =
    (isPrimeR.{u}.C + dividesSucc2R.{u}.C + 1000) * 100 +
      (nthPrimeLeR.{u}.C * 100) := by
  delta validForallR
  rw [relForall3to2_C, rel3And_C, rel1Of3Right_C, rel2Of3ConstMid_C,
    rel2Of3ConstLeft_C]
theorem validForallR_K : (validForallR.{u}).K =
    (isPrimeR.{u}.K + dividesSucc2R.{u}.K + 100000) * 100 +
      (nthPrimeLeR.{u}.K * 100) + 500000 := by
  let p :=
    rel3And (rel1Of3Right isPrimeR.{u}) (rel2Of3ConstMid dividesSucc2R.{u})
  let q := rel2Of3ConstLeft nthPrimeLeR.{u}
  have hF : (validForallR.{u}).K = p.K * 100 + q.K * 100 + 500000 := by
    delta validForallR
    exact relForall3to2_K p q
  have hp0 : p.K = (rel1Of3Right isPrimeR.{u}).K +
      (rel2Of3ConstMid dividesSucc2R.{u}).K + 100000 := rel3And_K _ _
  have hp1 : (rel1Of3Right isPrimeR.{u}).K = isPrimeR.{u}.K :=
    rel1Of3Right_K isPrimeR.{u}
  have hp2 : (rel2Of3ConstMid dividesSucc2R.{u}).K = dividesSucc2R.{u}.K :=
    rel2Of3ConstMid_K dividesSucc2R.{u}
  have hq0 : q.K = (rel2Of3ConstLeft nthPrimeLeR.{u}).K := rfl
  have hq1 : (rel2Of3ConstLeft nthPrimeLeR.{u}).K = nthPrimeLeR.{u}.K :=
    rel2Of3ConstLeft_K nthPrimeLeR.{u}
  have hp : p.K = isPrimeR.{u}.K + dividesSucc2R.{u}.K + 100000 := by
    omega
  have hq : q.K = nthPrimeLeR.{u}.K := by
    omega
  rw [hF, hp, hq]
theorem origSeqValidR_C : (origSeqValidR.{u}).C =
    facTwoSuccR.{u}.C + validForallR.{u}.C + 1000 := by
  delta origSeqValidR
  rw [rel2Iff_C, rel2And_C, rel2Iff_C]
theorem origSeqValidR_K : (origSeqValidR.{u}).K =
    facTwoSuccR.{u}.K + validForallR.{u}.K + 100000 := by
  delta origSeqValidR
  rw [rel2Iff_K, rel2And_K, rel2Iff_K]
theorem threePowR_C : (threePowR.{u}).C = powThreeAtR.{u}.C * 100 := by
  delta threePowR; rw [rel2Iff_C, relExists3to2_C]
theorem threePowR_K : (threePowR.{u}).K = powThreeAtR.{u}.K * 100 + 200000 := by
  delta threePowR; rw [rel2Iff_K, relExists3to2_K]
theorem doubleR_C : (doubleR.{u}).C = doubleAtR.{u}.C * 100 := by
  delta doubleR; rw [rel2Iff_C, relExists3to2_C]
theorem doubleR_K : (doubleR.{u}).K = doubleAtR.{u}.K * 100 + 200000 := by
  delta doubleR; rw [rel2Iff_K, relExists3to2_K]
theorem origSeq1R_C : (origSeq1R.{u}).C =
    relSucc.{u}.C * 100 + (threePowR.{u}.C * 100 + doubleR.{u}.C * 100) * 100 := by
  delta origSeq1R
  rw [rel2Iff_C, rel2Swap_C, relComp2_C, rel2Swap_C, relComp2_C, relSucc_C]
theorem origSeq1R_K : (origSeq1R.{u}).K =
    relSucc.{u}.K * 100 + (threePowR.{u}.K * 100 + doubleR.{u}.K * 100 + 300000) * 100 +
      300000 := by
  delta origSeq1R
  rw [rel2Iff_K, rel2Swap_K, relComp2_K, rel2Swap_K, relComp2_K, relSucc_K]
theorem nthSuccR_C : (nthSuccR.{u}).C = nthSuccAtR.{u}.C * 100 := by
  delta nthSuccR; rw [rel2Iff_C, relExists3to2_C]
theorem nthSuccR_K : (nthSuccR.{u}).K = nthSuccAtR.{u}.K * 100 + 200000 := by
  delta nthSuccR; rw [rel2Iff_K, relExists3to2_K]
theorem origSeqElemAtConstR_C (idx : ℕ) : (origSeqElemAtConstR.{u} idx).C =
    (padicSuccR.{u}.C + (relConst.{u} (nthPrime (idx + 1))).C + 1000) * 100 := by
  delta origSeqElemAtConstR
  rw [rel2Iff_C, relExists3to2_C, rel3And_C, rel1Of3Right_C, relConst_C]
theorem origSeqElemAtConstR_K (idx : ℕ) : (origSeqElemAtConstR.{u} idx).K =
    (padicSuccR.{u}.K + (relConst.{u} (nthPrime (idx + 1))).K + 100000) * 100 + 200000 := by
  delta origSeqElemAtConstR
  rw [rel2Iff_K, relExists3to2_K, rel3And_K, rel1Of3Right_K, relConst_K]
theorem seqElemConstR_C (idx val : ℕ) : (seqElemConstR.{u} idx val).C =
    ((origSeqElemAtConstR.{u} idx).C + (relConst.{u} val).C + 1000) * 100 := by
  delta seqElemConstR
  rw [rel1Iff_C, relExists2to1_C, rel2And_C, rel1Of2Right_C, relConst_C]
theorem seqElemConstR_K (idx val : ℕ) : (seqElemConstR.{u} idx val).K =
    ((origSeqElemAtConstR.{u} idx).K + (relConst.{u} val).K + 100000) * 100 + 100000 := by
  delta seqElemConstR
  rw [rel1Iff_K, relExists2to1_K, rel2And_K, rel1Of2Right_K, relConst_K]
theorem elemAtIdxR_C (idx : ℕ) : (elemAtIdxR.{u} idx).C =
    (origSeqElemAtConstR.{u} idx).C := by
  delta elemAtIdxR; rw [rel2Swap_C]
theorem elemAtIdxR_K (idx : ℕ) : (elemAtIdxR.{u} idx).K =
    (origSeqElemAtConstR.{u} idx).K := by
  delta elemAtIdxR; rw [rel2Swap_K]
theorem origSymTuple4R_C : (origSymTuple4R.{u}).C =
    (origSeqValidR.{u}.C + (relConst.{u} 4).C + 1000) * 100 := by
  delta origSymTuple4R
  rw [rel1Iff_C, relExists2to1_C, rel2And_C, rel1Of2Right_C, relConst_C]
theorem origSymTuple4R_K : (origSymTuple4R.{u}).K =
    (origSeqValidR.{u}.K + (relConst.{u} 4).K + 100000) * 100 + 100000 := by
  delta origSymTuple4R
  rw [rel1Iff_K, relExists2to1_K, rel2And_K, rel1Of2Right_K, relConst_K]
theorem origSymConstTagR_C (tag : ℕ) : (origSymConstTagR.{u} tag).C =
    origSymTuple4R.{u}.C + ((seqElemConstR.{u} 0 tag).C +
      ((seqElemConstR.{u} 1 0).C + ((seqElemConstR.{u} 2 0).C +
        (seqElemConstR.{u} 3 0).C + 1000) + 1000) + 1000) + 1000 := by
  delta origSymConstTagR
  rw [rel1And_C, rel1And_C, rel1And_C, rel1And_C]
theorem origSymConstTagR_K (tag : ℕ) : (origSymConstTagR.{u} tag).K =
    origSymTuple4R.{u}.K + ((seqElemConstR.{u} 0 tag).K +
      ((seqElemConstR.{u} 1 0).K + ((seqElemConstR.{u} 2 0).K +
        (seqElemConstR.{u} 3 0).K + 100000) + 100000) + 100000) + 100000 := by
  delta origSymConstTagR
  rw [rel1And_K, rel1And_K, rel1And_K, rel1And_K]

theorem closed0F_len_le_num {R : ℕ → Prop} (r0 : ChoraRel1.{u} R) (G : ChoraTerm)
    (hC : r0.C ≤ 10 ^ 6) (hK : r0.K ≤ 10 ^ 6) (hG : (encodeChoraTerm G).length ≤ 10) :
    (closed0F r0 G).len ≤ 10 ^ 9 := by
  unfold closed0F
  refine le_trans (relAllNatF_len_le _) ?_
  have h := r0.len (var 0)
  rw [var_len 0] at h
  have hj : (encodeChoraTerm (var 0)).length = 2 := var_len 0
  have hm : r0.C * (0 + 2) ≤ 10 ^ 6 * 2 := Nat.mul_le_mul hC (by omega)
  simp only [impF_len, memF_len, var_len 0] at h ⊢
  have hl := liftTerm_len_le 1 G
  omega

theorem closed1F_len_le_num {R : ℕ → ℕ → Prop} (r1 : ChoraRel2.{u} R) (G : ChoraTerm)
    (hC : r1.C ≤ 10 ^ 12) (hK : r1.K ≤ 10 ^ 15) (hG : (encodeChoraTerm G).length ≤ 10) :
    (closed1F r1 G).len ≤ 10 ^ 24 := by
  unfold closed1F closed1InnerF
  refine le_trans (relAllNatF_len_le _) ?_
  have h := relAllNatF_len_le (impF (r1.form (liftTerm 1 (var 0)) (var 0))
    (impF (.m (liftTerm 1 (var 0)) (liftTerm 1 (liftTerm 1 G)))
      (.m (var 0) (liftTerm 1 (liftTerm 1 G)))))
  simp only [impF_len, memF_len, var_len 0] at h ⊢
  have hr := r1.len (liftTerm 1 (var 0)) (var 0)
  rw [var_len 0] at hr
  have hj : (encodeChoraTerm (var 0)).length = 2 := var_len 0
  have hl := liftTerm_len_le 1 (var 0)
  have hll := liftTerm_len_le 1 (liftTerm 1 G)
  have hlg := liftTerm_len_le 1 G
  have he : (encodeChoraTerm (liftTerm 1 (var 0))).length ≤ 3 := by omega
  have hm : r1.C * ((encodeChoraTerm (liftTerm 1 (var 0))).length + (0 + 2)) ≤
      10 ^ 12 * 5 := Nat.mul_le_mul hC (by omega)
  omega

theorem rel3_form_len_le {R : ℕ → ℕ → ℕ → Prop} (r : ChoraRel3.{u} R)
    (a b c : ChoraTerm) (hC : r.C ≤ 10 ^ 6) (hK : r.K ≤ 10 ^ 6)
    (ha : (encodeChoraTerm a).length ≤ 10) (hb : (encodeChoraTerm b).length ≤ 10)
    (hc : (encodeChoraTerm c).length ≤ 10) : (r.form a b c).len ≤ 10 ^ 8 := by
  have hr := r.len a b c
  have hm : r.C * ((encodeChoraTerm a).length + (encodeChoraTerm b).length +
      (encodeChoraTerm c).length) ≤ 10 ^ 6 * 30 := Nat.mul_le_mul hC (by omega)
  omega

theorem closed2F_len_le_num {R : ℕ → ℕ → ℕ → Prop} (r2 : ChoraRel3.{u} R) (G : ChoraTerm)
    (hC : r2.C ≤ 10 ^ 6) (hK : r2.K ≤ 10 ^ 6) (hG : (encodeChoraTerm G).length ≤ 10) :
    (closed2F r2 G).len ≤ 10 ^ 20 := by
  unfold closed2F closed2MidF closed2InnerF
  have hInner := relAllNatF_len_le (impF
    (r2.form (liftTerm 1 (liftTerm 1 (var 0))) (liftTerm 1 (var 0)) (var 0))
    (impF (.m (liftTerm 1 (liftTerm 1 (var 0)))
        (liftTerm 1 (liftTerm 1 (liftTerm 1 G))))
      (impF (.m (liftTerm 1 (var 0)) (liftTerm 1 (liftTerm 1 (liftTerm 1 G))))
        (.m (var 0) (liftTerm 1 (liftTerm 1 (liftTerm 1 G)))))))
  have hMid := relAllNatF_len_le (relAllNatF (impF
    (r2.form (liftTerm 1 (liftTerm 1 (var 0))) (liftTerm 1 (var 0)) (var 0))
    (impF (.m (liftTerm 1 (liftTerm 1 (var 0)))
        (liftTerm 1 (liftTerm 1 (liftTerm 1 G))))
      (impF (.m (liftTerm 1 (var 0)) (liftTerm 1 (liftTerm 1 (liftTerm 1 G))))
        (.m (var 0) (liftTerm 1 (liftTerm 1 (liftTerm 1 G))))))))
  have hOuter := relAllNatF_len_le (relAllNatF (relAllNatF (impF
    (r2.form (liftTerm 1 (liftTerm 1 (var 0))) (liftTerm 1 (var 0)) (var 0))
    (impF (.m (liftTerm 1 (liftTerm 1 (var 0)))
        (liftTerm 1 (liftTerm 1 (liftTerm 1 G))))
      (impF (.m (liftTerm 1 (var 0)) (liftTerm 1 (liftTerm 1 (liftTerm 1 G))))
        (.m (var 0) (liftTerm 1 (liftTerm 1 (liftTerm 1 G)))))))))
  simp only [impF_len, memF_len, var_len 0] at hInner ⊢
  have hj : (encodeChoraTerm (var 0)).length = 2 := var_len 0
  have hl := liftTerm_len_le 1 (var 0)
  have hll := liftTerm_len_le 1 (liftTerm 1 (var 0))
  have hlg := liftTerm_len_le 1 G
  have hlgg := liftTerm_len_le 1 (liftTerm 1 G)
  have hlggg := liftTerm_len_le 1 (liftTerm 1 (liftTerm 1 G))
  have hvar1 : (encodeChoraTerm (liftTerm 1 (var 0))).length ≤ 10 := by omega
  have hvar2 : (encodeChoraTerm (liftTerm 1 (liftTerm 1 (var 0)))).length ≤ 10 := by omega
  have hr := rel3_form_len_le r2 (liftTerm 1 (liftTerm 1 (var 0))) (liftTerm 1 (var 0)) (var 0)
    hC hK hvar2 hvar1 (by omega)
  omega

theorem nthClosR_CK : (nthClosR.{u}).C ≤ 10 ^ 25 ∧ (nthClosR.{u}).K ≤ 10 ^ 25 := by
  have h0 := closed0F_len_le_num baseR.{u} (var 0) (by rw [baseR_C]; norm_num)
    (by rw [baseR_K]; norm_num [Nat.pair]) (by rw [var_len 0]; omega)
  have h1 := closed1F_len_le_num step1R.{u} (var 0) (by rw [step1R_C]; norm_num)
    (by rw [step1R_K]; norm_num) (by rw [var_len 0]; omega)
  have h2 := closed2F_len_le_num relFalse3.{u} (var 0) (by rw [relFalse3_C]; norm_num)
    (by rw [relFalse3_K]; norm_num) (by rw [var_len 0]; omega)
  rw [nthClosR_C, nthClosR_K]
  constructor
  · norm_num
  · linarith

theorem nthPatR_CK : (nthPatR.{u}).C ≤ 10 ^ 29 ∧ (nthPatR.{u}).K ≤ 10 ^ 29 := by
  have h := nthClosR_CK
  rw [nthPatR_C, nthPatR_K]
  omega

theorem nthPrimeR_CK : (nthPrimeR.{u}).C ≤ 10 ^ 29 ∧ (nthPrimeR.{u}).K ≤ 10 ^ 29 := by
  have h := nthPatR_CK
  rw [nthPrimeR_C, nthPrimeR_K]
  omega

theorem nthLeAtR_CK : (nthLeAtR.{u}).C ≤ 10 ^ 30 ∧ (nthLeAtR.{u}).K ≤ 10 ^ 30 := by
  have h := nthPrimeR_CK
  rw [nthLeAtR_C, nthLeAtR_K]
  omega

theorem nthSuccAtR_CK : (nthSuccAtR.{u}).C ≤ 10 ^ 30 ∧ (nthSuccAtR.{u}).K ≤ 10 ^ 30 := by
  have h := nthPrimeR_CK
  rw [nthSuccAtR_C, nthSuccAtR_K]
  omega

theorem nthPrimeLeR_CK : (nthPrimeLeR.{u}).C ≤ 10 ^ 33 ∧ (nthPrimeLeR.{u}).K ≤ 10 ^ 33 := by
  have h := nthLeAtR_CK
  rw [nthPrimeLeR_C, nthPrimeLeR_K]
  omega

theorem dividesSucc2R_CK : (dividesSucc2R.{u}).C ≤ 10 ^ 12 ∧
    (dividesSucc2R.{u}).K ≤ 10 ^ 12 := by
  rw [dividesSucc2R_C, dividesSucc2R_K, dividesSuccAtR_C, dividesSuccAtR_K]
  omega

theorem facTwoSuccR_CK : (facTwoSuccR.{u}).C ≤ 10 ^ 25 ∧
    (facTwoSuccR.{u}).K ≤ 10 ^ 25 := by
  rw [facTwoSuccR_C, facTwoSuccR_K, padicSuccR_C, padicSuccR_K, relConst_C, relConst_K]
  omega

theorem validForallR_CK : (validForallR.{u}).C ≤ 10 ^ 37 ∧
    (validForallR.{u}).K ≤ 10 ^ 37 := by
  have hnpl := nthPrimeLeR_CK
  have hdiv := dividesSucc2R_CK
  rw [validForallR_C, validForallR_K, isPrimeR_C, isPrimeR_K]
  omega

theorem origSeqValidR_CK : (origSeqValidR.{u}).C ≤ 10 ^ 38 ∧
    (origSeqValidR.{u}).K ≤ 10 ^ 38 := by
  have hf := facTwoSuccR_CK
  have hv := validForallR_CK
  rw [origSeqValidR_C, origSeqValidR_K]
  omega

theorem threePowR_CK : (threePowR.{u}).C ≤ 10 ^ 18 ∧ (threePowR.{u}).K ≤ 10 ^ 18 := by
  rw [threePowR_C, threePowR_K, powThreeAtR_C, powThreeAtR_K]
  omega

theorem doubleR_CK : (doubleR.{u}).C ≤ 10 ^ 12 ∧ (doubleR.{u}).K ≤ 10 ^ 12 := by
  rw [doubleR_C, doubleR_K, doubleAtR_C, doubleAtR_K]
  omega

theorem origSeq1R_CK : (origSeq1R.{u}).C ≤ 10 ^ 34 ∧ (origSeq1R.{u}).K ≤ 10 ^ 34 := by
  have hp := threePowR_CK
  have hd := doubleR_CK
  rw [origSeq1R_C, origSeq1R_K, relSucc_C, relSucc_K]
  omega

theorem nthSuccR_CK : (nthSuccR.{u}).C ≤ 10 ^ 33 ∧ (nthSuccR.{u}).K ≤ 10 ^ 33 := by
  have h := nthSuccAtR_CK
  rw [nthSuccR_C, nthSuccR_K]
  omega

theorem origSeqElemR_CK : (origSeqElemR.{u}).C ≤ 10 ^ 37 ∧
    (origSeqElemR.{u}).K ≤ 10 ^ 37 := by
  have hs := nthSuccR_CK
  rw [origSeqElemR_C, origSeqElemR_K, padicSuccR_C, padicSuccR_K]
  omega

theorem relConst_lt_bd (idx : ℕ) (hidx : idx ≤ 3) :
    (relConst.{u} (nthPrime (idx + 1))).C ≤ 10 ^ 6 ∧
      (relConst.{u} (nthPrime (idx + 1))).K ≤ 10 ^ 6 := by
  rw [relConst_C, relConst_K]
  have hn : nthPrime (idx + 1) ≤ 1000 := by
    interval_cases idx <;>
      simp [nthPrime, nthPrime_one, Nat.nth_prime_two_eq_five,
        Nat.nth_prime_three_eq_seven, Nat.nth_prime_four_eq_eleven]
  omega

theorem origSeqElemAtConstR_CK (idx : ℕ) (hidx : idx ≤ 3) :
    (origSeqElemAtConstR.{u} idx).C ≤ 10 ^ 25 ∧
      (origSeqElemAtConstR.{u} idx).K ≤ 10 ^ 25 := by
  have hc := relConst_lt_bd idx hidx
  rw [origSeqElemAtConstR_C, origSeqElemAtConstR_K, padicSuccR_C, padicSuccR_K]
  omega

theorem seqElemConstR_CK (idx val : ℕ) (hidx : idx ≤ 3) (hval : val ≤ 100) :
    (seqElemConstR.{u} idx val).C ≤ 10 ^ 29 ∧ (seqElemConstR.{u} idx val).K ≤ 10 ^ 29 := by
  have he := origSeqElemAtConstR_CK idx hidx
  rw [seqElemConstR_C, seqElemConstR_K, relConst_C, relConst_K]
  omega

theorem elemAtIdxR_CK (idx : ℕ) (hidx : idx ≤ 3) :
    (elemAtIdxR.{u} idx).C ≤ 10 ^ 34 ∧ (elemAtIdxR.{u} idx).K ≤ 10 ^ 34 := by
  have he := origSeqElemAtConstR_CK idx hidx
  rw [elemAtIdxR_C, elemAtIdxR_K]
  omega

theorem origSymTuple4R_CK : (origSymTuple4R.{u}).C ≤ 10 ^ 42 ∧
    (origSymTuple4R.{u}).K ≤ 10 ^ 42 := by
  have hv := origSeqValidR_CK
  rw [origSymTuple4R_C, origSymTuple4R_K, relConst_C, relConst_K]
  omega

theorem origSymConstTagR_CK (tag : ℕ) (htag : tag ≤ 100) :
    (origSymConstTagR.{u} tag).C ≤ 10 ^ 45 ∧ (origSymConstTagR.{u} tag).K ≤ 10 ^ 45 := by
  have ht := origSymTuple4R_CK
  have h0 := seqElemConstR_CK 0 tag (by omega) (by omega)
  have h1 := seqElemConstR_CK 1 0 (by omega) (by omega)
  have h2 := seqElemConstR_CK 2 0 (by omega) (by omega)
  have h3 := seqElemConstR_CK 3 0 (by omega) (by omega)
  rw [origSymConstTagR_C, origSymConstTagR_K]
  omega
