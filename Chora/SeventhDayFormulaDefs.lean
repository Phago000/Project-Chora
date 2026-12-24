/-
Copyright (c) 2026 Project Chora. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Project Chora
-/
module
public import Chora.SeventhDayIterClosed
public import Chora.MKSatCompLen
/-! Definition and structural bounds of the final seventh-day formula. -/
set_option linter.style.longLine false
set_option linter.unusedSimpArgs false
set_option linter.style.multiGoal false
set_option linter.longDeclaration false
@[expose] public section
universe u
theorem sdIter2Rel_SDStepNatRel (x y : ℕ) :
    sdIter2Rel SDStepNatRel x y ↔
      y = SDSeventhDayFn.{0} (SDSeventhDayFn.{0} x) := by
  unfold sdIter2Rel SDStepNatRel SDSeventhDayFn
  constructor
  · rintro ⟨m, hm, hy⟩
    subst m
    exact hy
  · intro h
    exact ⟨SDMKHier x x, rfl, h⟩
theorem sdIter3Rel_SDStepNatRel (x y : ℕ) :
    sdIter3Rel SDStepNatRel x y ↔
      y = SDSeventhDayFn.{0} (SDSeventhDayFn.{0} (SDSeventhDayFn.{0} x)) := by
  unfold sdIter3Rel
  constructor
  · rintro ⟨m, hm, hy⟩
    have hm' : m = SDSeventhDayFn.{0} (SDSeventhDayFn.{0} x) :=
      (sdIter2Rel_SDStepNatRel x m).1 hm
    have hy' : y = SDSeventhDayFn.{0} m := by
      simpa only [SDStepNatRel, SDSeventhDayFn] using hy
    rw [hm'] at hy'
    exact hy'
  · intro h
    refine ⟨SDSeventhDayFn.{0} (SDSeventhDayFn.{0} x), ?_, ?_⟩
    · exact (sdIter2Rel_SDStepNatRel x _).2 rfl
    · simpa only [SDStepNatRel, SDSeventhDayFn] using h
theorem sdIter4Rel_SDStepNatRel (x y : ℕ) :
    sdIter4Rel SDStepNatRel x y ↔
      y = SDSeventhDayFn.{0} (SDSeventhDayFn.{0} (SDSeventhDayFn.{0} (SDSeventhDayFn.{0} x))) := by
  unfold sdIter4Rel
  constructor
  · rintro ⟨m, hm, hy⟩
    have hm' : m = SDSeventhDayFn.{0} (SDSeventhDayFn.{0} x) :=
      (sdIter2Rel_SDStepNatRel x m).1 hm
    have hy' : y = SDSeventhDayFn.{0} (SDSeventhDayFn.{0} m) :=
      (sdIter2Rel_SDStepNatRel m y).1 hy
    rw [hm'] at hy'
    exact hy'
  · intro h
    refine ⟨SDSeventhDayFn.{0} (SDSeventhDayFn.{0} x), ?_, ?_⟩
    · exact (sdIter2Rel_SDStepNatRel x _).2 rfl
    · exact (sdIter2Rel_SDStepNatRel _ y).2 (by
        simpa only [SDSeventhDayFn] using h)
theorem sdIter7Rel_SDStepNatRel (x y : ℕ) :
    sdIter7Rel SDStepNatRel x y ↔
      y = SDSeventhDayFn.{0} (SDSeventhDayFn.{0} (SDSeventhDayFn.{0} (SDSeventhDayFn.{0}
        (SDSeventhDayFn.{0} (SDSeventhDayFn.{0} (SDSeventhDayFn.{0} x)))))) := by
  unfold sdIter7Rel
  constructor
  · rintro ⟨m, hm, hy⟩
    have hm' := (sdIter4Rel_SDStepNatRel x m).1 hm
    have hy' := (sdIter3Rel_SDStepNatRel m y).1 hy
    rw [hm'] at hy'
    exact hy'
  · intro h
    refine ⟨SDSeventhDayFn.{0} (SDSeventhDayFn.{0} (SDSeventhDayFn.{0} (SDSeventhDayFn.{0} x))), ?_, ?_⟩
    · exact (sdIter4Rel_SDStepNatRel x _).2 rfl
    · exact (sdIter3Rel_SDStepNatRel _ y).2 (by
        simpa only [SDSeventhDayFn] using h)
def seventhDayFormula : ChoraFormula :=
  existsClassF (andF sdMkSatClosedF (sdIter7FromGoogolSF .x))
theorem seventhDayFormula_unaryClosed : UnaryClosed seventhDayFormula = true := by
  unfold seventhDayFormula UnaryClosed
  apply existsClassF_wellScoped
  apply andF_wellScoped
  · exact sdMkSatClosedF_wellScoped
  · exact sdIter7FromGoogolSF_wellScoped (d := 0) (by decide)
theorem seventhDayFormula_noTr : noTr seventhDayFormula = true := by
  unfold seventhDayFormula
  apply existsClassF_noTr
  apply andF_noTr
  · exact sdMkSatClosedF_noTr
  · exact sdIter7FromGoogolSF_noTr .x
theorem seventhDayFormula_len_le : seventhDayFormula.len ≤ 10 ^ 100 := by
  have hC := sdMkSatClosedF_len_le
  have hI := sdIter7FromGoogolSF_len_le .x
  have hx : (encodeChoraTerm (.x : ChoraTerm)).length = 1 := rfl
  unfold seventhDayFormula
  simp only [existsClassF_len, andF_len] at *
  omega
