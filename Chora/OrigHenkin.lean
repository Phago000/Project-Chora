/-
Copyright (c) 2026 Project Chora. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Project Chora
-/
module
public import Chora.OrigEval
/-!
# The layerwise Henkin function and `Henkin₁`
For each inaccessible level `origU h α = V_{inaccOrd h α}` we define the set of
values satisfying a one-free-variable formula and select a witness by the global
well-ordering of `ZFSet` (no `Classical.choose`).  The induced `origHenkinAt`
satisfies the one-step Henkin condition for every formula without `θ` whose free
variables are contained in a single variable.
-/
set_option linter.style.longLine false
set_option linter.unusedSimpArgs false
set_option linter.style.multiGoal false
set_option linter.style.numericProjections false
@[expose] public section
attribute [local instance] Classical.propDecidable
noncomputable def origU (h : ∃ κ : Ordinal.{0}, TI κ) (α : Ordinal.{0}) : ZFSet.{0} :=
  ZFSet.vonNeumann (inaccOrd h α)
noncomputable def origUFnAt (h : ∃ κ : Ordinal.{0}, TI κ) (α : Ordinal.{0})
    (x : ZFSet.{0}) : ZFSet.{0} :=
  if univFnFull h x ∈ origU h α then univFnFull h x else ∅
noncomputable def witnessSet (h : ∃ κ : Ordinal.{0}, TI κ) (α : Ordinal.{0})
    (P : OrigFormula) (_i : ℕ) : ZFSet.{0} :=
  ZFSet.sep (fun x => OrigEvalWith (origU h α) (origUFnAt h α) (fun _ => ∅) P
    (fun _ => x)) (origU h α)
theorem witnessSet_subset_origU (h : ∃ κ : Ordinal.{0}, TI κ) (α : Ordinal.{0})
    (P : OrigFormula) (i : ℕ) : witnessSet h α P i ⊆ origU h α := by
  intro x hx
  exact (ZFSet.mem_sep.mp hx).1
theorem witnessSet_mem_vonNeumann_leastTI (h : ∃ κ : Ordinal.{0}, TI κ) {α : Ordinal.{0}}
    (hα : α < leastTI h) (P : OrigFormula) (i : ℕ) :
    witnessSet h α P i ∈ ZFSet.vonNeumann (leastTI h) := by
  have hmem : origU h α ∈ ZFSet.vonNeumann (leastTI h) := by
    rw [origU, ZFSet.mem_vonNeumann, ZFSet.rank_vonNeumann]
    exact inaccOrd_lt_leastTI_all h α hα
  have := Grothendieck.sep_mem hmem
    (fun x => OrigEvalWith (origU h α) (origUFnAt h α) (fun _ => ∅) P (fun _ => x))
  simpa [witnessSet] using this
theorem witnessSet_mem_vonNeumann_kappaEps0 (h : ∃ κ : Ordinal.{0}, TI κ)
    {α : Ordinal.{0}} (hα : α < eps0) (P : OrigFormula) (i : ℕ) :
    witnessSet h α P i ∈ ZFSet.vonNeumann (kappaEps0 h) := by
  have hmem : origU h α ∈ ZFSet.vonNeumann (kappaEps0 h) := by
    rw [origU, ZFSet.mem_vonNeumann, ZFSet.rank_vonNeumann]
    exact inaccOrd_lt_kappaEps0 h hα
  have := Grothendieck.sep_mem hmem
    (fun x => OrigEvalWith (origU h α) (origUFnAt h α) (fun _ => ∅) P (fun _ => x))
  simpa [witnessSet] using this
noncomputable def origHenkinWitnessVals (h : ∃ κ : Ordinal.{0}, TI κ)
    (α : Ordinal.{0}) (c : ZFSet.{0}) : Set ZFSet.{0} :=
  { y : ZFSet.{0} | ∃ (P : OrigFormula) (i : ℕ),
      hasTheta P = false ∧ freeVars P = {i} ∧
      c = vnNat.{0} (origMetaCode P) ∧
      y = zfChoice (witnessSet h α P i) }
noncomputable def origHenkinAt (h : ∃ κ : Ordinal.{0}, TI κ) (α : Ordinal.{0})
    (c : ZFSet.{0}) : ZFSet.{0} :=
  if hne : (origHenkinWitnessVals h α c).Nonempty then
    WellFounded.min (WellOrderingRel.isWellOrder (α := ZFSet.{0})).wf
      (origHenkinWitnessVals h α c) hne
  else ∅
theorem origHenkinWitnessVals_subsingleton (h : ∃ κ : Ordinal.{0}, TI κ)
    (α : Ordinal.{0}) (c : ZFSet.{0}) :
    (origHenkinWitnessVals h α c).Subsingleton := by
  intro y hy z hz
  rcases hy with ⟨P, i, hP, hfv, hc, hy⟩
  rcases hz with ⟨Q, j, hQ, hfvQ, hcQ, hz⟩
  have hcode : origMetaCode P = origMetaCode Q := vnNat_injective (hc.symm.trans hcQ)
  have hPQ : P = Q := origMetaCode_injective hcode
  subst hPQ
  have hij : i = j := Finset.singleton_injective (hfv.symm.trans hfvQ)
  subst hij
  rw [hy, hz]
theorem origHenkinAt_spec (h : ∃ κ : Ordinal.{0}, TI κ) (α : Ordinal.{0})
    {P : OrigFormula} {i : ℕ} (hP : hasTheta P = false) (hfv : freeVars P = {i}) :
    origHenkinAt h α (vnNat.{0} (origMetaCode P)) =
      zfChoice (witnessSet h α P i) := by
  have hmem : zfChoice (witnessSet h α P i) ∈
      origHenkinWitnessVals h α (vnNat.{0} (origMetaCode P)) :=
    ⟨P, i, hP, hfv, rfl, rfl⟩
  have hne : (origHenkinWitnessVals h α (vnNat.{0} (origMetaCode P))).Nonempty :=
    ⟨_, hmem⟩
  unfold origHenkinAt
  rw [dite_eq_left hne]
  have hmin := WellFounded.min_mem (WellOrderingRel.isWellOrder (α := ZFSet.{0})).wf
    (origHenkinWitnessVals h α (vnNat.{0} (origMetaCode P))) hne
  exact (origHenkinWitnessVals_subsingleton h α _) hmin hmem
theorem origHenkinAt_default (h : ∃ κ : Ordinal.{0}, TI κ) (α : Ordinal.{0})
    (c : ZFSet.{0}) (hne : ¬ (origHenkinWitnessVals h α c).Nonempty) :
    origHenkinAt h α c = ∅ := by
  unfold origHenkinAt
  rw [dite_eq_right hne]
private theorem origHenkinWitnessVals_empty_of_closed (h : ∃ κ : Ordinal.{0}, TI κ)
    (α : Ordinal.{0}) (P : OrigFormula)
    (hclosed : freeVars P = ∅ ∨ 2 ≤ (freeVars P).card ∨ hasTheta P = true) :
    ¬ (origHenkinWitnessVals h α (vnNat.{0} (origMetaCode P))).Nonempty := by
  rintro ⟨y, Q, i, hQ, hfvQ, hc, _⟩
  have hcode : origMetaCode P = origMetaCode Q := vnNat_injective hc
  have hQP : P = Q := origMetaCode_injective hcode
  subst hQP
  rcases hclosed with h0 | h2 | ht
  · rw [hfvQ] at h0
    simp at h0
  · rw [hfvQ] at h2
    simp at h2
  · rw [hQ] at ht
    exact absurd ht (by decide)
theorem origHenkinAt_closed_default (h : ∃ κ : Ordinal.{0}, TI κ) (α : Ordinal.{0})
    (P : OrigFormula)
    (hclosed : freeVars P = ∅ ∨ 2 ≤ (freeVars P).card ∨ hasTheta P = true) :
    origHenkinAt h α (vnNat.{0} (origMetaCode P)) = ∅ := by
  exact origHenkinAt_default h α _ (origHenkinWitnessVals_empty_of_closed h α P hclosed)
private theorem zfChoice_mem_of_subset {U x : ZFSet.{0}} (hsub : x ⊆ U)
    (hempty : (∅ : ZFSet.{0}) ∈ U) : zfChoice x ∈ U := by
  by_cases hne : ∃ y, y ∈ x
  · exact hsub (zfChoice_mem hne)
  · have hx : x = ∅ := (ZFSet.eq_empty x).mpr (fun y hy => hne ⟨y, hy⟩)
    rw [hx, zfChoice_empty]
    exact hempty
theorem origHenkinAt_mem_univ (h : ∃ κ : Ordinal.{0}, TI κ) {α : Ordinal.{0}}
    (hα : α < leastTI h) (c : ZFSet.{0}) : origHenkinAt h α c ∈ origU h α := by
  have hempty : (∅ : ZFSet.{0}) ∈ origU h α :=
    Grothendieck.empty_mem (inaccOrd_card_isInaccessible_all h α hα)
  unfold origHenkinAt
  by_cases hne : (origHenkinWitnessVals h α c).Nonempty
  · rw [dite_eq_left hne]
    have hmin := WellFounded.min_mem (WellOrderingRel.isWellOrder (α := ZFSet.{0})).wf
      (origHenkinWitnessVals h α c) hne
    rcases hmin with ⟨P, i, hP, hfv, hc, hy⟩
    rw [hy]
    exact zfChoice_mem_of_subset (witnessSet_subset_origU h α P i) hempty
  · rw [dite_eq_right hne]
    exact hempty
noncomputable def OrigEvalFull (h : ∃ κ : Ordinal.{0}, TI κ) (α : Ordinal.{0})
    (P : OrigFormula) (env : ℕ → ZFSet.{0}) : Prop :=
  OrigEvalWith (origU h α) (origUFnAt h α) (origHenkinAt h α) P env
theorem evalFull_iff_witness (h : ∃ κ : Ordinal.{0}, TI κ) {α : Ordinal.{0}}
    {P : OrigFormula} (hP : hasTheta P = false) (x : ZFSet.{0}) :
    OrigEvalFull h α P (fun _ => x) ↔
      OrigEvalWith (origU h α) (origUFnAt h α) (fun _ => ∅) P (fun _ => x) :=
  origEvalWith_noTheta_irrel (origU h α) (origUFnAt h α) P (origHenkinAt h α)
    (fun _ => ∅) (fun _ => x) hP
theorem origHenkinAt_satisfies_henkin1 (h : ∃ κ : Ordinal.{0}, TI κ) :
    ∀ {α : Ordinal.{0}} (_hα : α < leastTI h) (i : ℕ) (P : OrigFormula)
      (env : ℕ → ZFSet.{0}),
      hasTheta P = false → freeVars P ⊆ {i} →
      (∃ x ∈ origU h α, OrigEvalFull h α P (Function.update env i x)) →
      OrigEvalFull h α P
        (Function.update env i (origHenkinAt h α (vnNat.{0} (origMetaCode P)))) := by
  intro α _hα i P env hP hsub hx
  rcases hx with ⟨x, hxU, hxE⟩
  by_cases hfv : freeVars P = ∅
  · have hagg := origEvalWith_agree_on_freeVars (origU h α) (origUFnAt h α)
      (origHenkinAt h α) P (Function.update env i x)
      (Function.update env i (origHenkinAt h α (vnNat.{0} (origMetaCode P))))
      (fun k hk => by simp [hfv] at hk)
    exact hagg.mp hxE
  · have hsingle : freeVars P = {i} := by
      apply Finset.Subset.antisymm hsub
      intro k hk
      rw [Finset.mem_singleton] at hk
      subst k
      obtain ⟨j, hj⟩ := Finset.ne_empty_iff_nonempty.mp hfv
      have hji : j = i := Finset.mem_singleton.mp (hsub hj)
      simpa [hji] using hj
    have hspec := origHenkinAt_spec h α hP hsingle
    have hxconst : OrigEvalFull h α P (fun _ => x) := by
      have hagg := origEvalWith_agree_on_freeVars (origU h α) (origUFnAt h α)
        (origHenkinAt h α) P (Function.update env i x) (fun _ => x)
        (fun k hk => by
          rw [hsingle] at hk
          rw [Finset.mem_singleton] at hk
          subst k
          simp)
      exact hagg.mp hxE
    have hxwit : x ∈ witnessSet h α P i := by
      refine ZFSet.mem_sep.mpr ⟨hxU, ?_⟩
      exact (evalFull_iff_witness h hP x).mp hxconst
    have hchoice_mem : zfChoice (witnessSet h α P i) ∈ witnessSet h α P i :=
      zfChoice_mem ⟨x, hxwit⟩
    have hchoiceEval : OrigEvalWith (origU h α) (origUFnAt h α) (fun _ => ∅) P
        (fun _ => zfChoice (witnessSet h α P i)) :=
      (ZFSet.mem_sep.mp hchoice_mem).2
    have hchoiceFull : OrigEvalFull h α P (fun _ => zfChoice (witnessSet h α P i)) :=
      (evalFull_iff_witness h hP _).mpr hchoiceEval
    have hgoal : OrigEvalFull h α P
        (Function.update env i (zfChoice (witnessSet h α P i))) := by
      have hagg := origEvalWith_agree_on_freeVars (origU h α) (origUFnAt h α)
        (origHenkinAt h α) P (fun _ => zfChoice (witnessSet h α P i))
        (Function.update env i (zfChoice (witnessSet h α P i)))
        (fun k hk => by
          rw [hsingle] at hk
          rw [Finset.mem_singleton] at hk
          subst k
          simp)
      exact hagg.mp hchoiceFull
    rw [hspec]
    exact hgoal
