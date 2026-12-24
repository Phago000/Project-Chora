/-
Copyright (c) 2026 Project Chora. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Project Chora
-/
module
public import Chora.OrigHenkinAtFValid
public import Chora.OrigSatClosedInU
/-!
# Main evaluation theorem for the object-language Henkin value formula
-/
set_option linter.style.longLine false
set_option linter.unusedSimpArgs false
set_option linter.style.multiGoal false
set_option linter.style.numericProjections false
set_option linter.longDeclaration false
set_option linter.constructorNameAsVariable false
set_option linter.unusedVariables false
@[expose] public section

theorem theta_eq_zero_of_noUnary {h : ∃ κ : Ordinal.{0}, TI κ}
    {M : LNGNAdmissibleModel.{1}} (hDom : OrigDomModel h M) {kv fcv : ℕ}
    (hn : ¬ ∃ i : ℕ, OrigUnaryNoThetaSem fcv i) :
    origThetaM hDom kv (M.natEmbed fcv) = M.natEmbed 0 := by
  by_contra hne
  have hval0 : hDom.val (M.natEmbed 0) = (∅ : ZFSet.{0}) := by
    rw [hDom.val_natEmbed, vnNat_zero]
  have h0mem : (∅ : ZFSet.{0}) ∈ ZFSet.vonNeumann (hDom.gamma) :=
    (hDom.val_mem_range (∅ : ZFSet.{0})).1 ⟨M.natEmbed 0, hval0⟩
  have hpre0 : origValPre hDom (∅ : ZFSet.{0}) = M.natEmbed 0 :=
    origValPre_eq hDom h0mem hval0
  have hthetaNe : origHenkinAt h (origLevel kv) (vnNat.{0} fcv) ≠ ∅ := by
    intro he
    apply hne
    have hth : origThetaM hDom kv (M.natEmbed fcv) =
        origValPre hDom (origHenkinAt h (origLevel kv) (vnNat.{0} fcv)) := by
      unfold origThetaM
      rw [hDom.val_natEmbed]
    rw [hth, he, hpre0]
  have hne' : (origHenkinWitnessVals h (origLevel kv) (vnNat.{0} fcv)).Nonempty := by
    by_contra hno
    apply hthetaNe
    unfold origHenkinAt
    rw [dite_eq_right hno]
  have hmin := WellFounded.min_mem (WellOrderingRel.isWellOrder (α := ZFSet.{0})).wf
    (origHenkinWitnessVals h (origLevel kv) (vnNat.{0} fcv)) hne'
  rcases hmin with ⟨P, i, hP, hfv, hc, _hy⟩
  have hcode : fcv = origMetaCode P := vnNat_injective hc
  exact hn ⟨i, P, hP, hcode, fun k => by rw [hfv]; simp⟩

theorem origHenkinAtF_eval {h : ∃ κ : Ordinal.{0}, TI κ}
    {M : LNGNAdmissibleModel.{1}} (hDom : OrigDomModel h M)
    (trPred : HigherObj M.Carrier → HigherObj M.Carrier → Prop) {d : ℕ}
    (kArg u fc w : ChoraTerm) (hk : WellScopedChoraTerm d kArg = true)
    (hu : WellScopedChoraTerm d u = true) (hfc : WellScopedChoraTerm d fc = true)
    (hw : WellScopedChoraTerm d w = true)
    (h : WellScopedChora d 2 (origHenkinAtF.{1} kArg u fc w) = true)
    (a : HigherObj M.Carrier) (env : Fin d → HigherObj M.Carrier)
    (cEnv : Fin 2 → MetaClass M.Carrier)
    (hSm : OrigSatClosedInU hDom false (cEnv 1) (cEnv 1))
    (kv fcv : ℕ) (wv : M.Carrier)
    (hkv : ChoraEvalTerm M.toUniverseModel kArg hk a env =
      baseObj M.toUniverseModel (M.natEmbed kv))
    (huv : ChoraEvalTerm M.toUniverseModel u hu a env =
      baseObj M.toUniverseModel (univCarrier M (origCnf kv)))
    (hfcv : ChoraEvalTerm M.toUniverseModel fc hfc a env =
      baseObj M.toUniverseModel (M.natEmbed fcv))
    (hwv : ChoraEvalTerm M.toUniverseModel w hw a env = baseObj M.toUniverseModel wv) :
    ChoraEvalWith M.toUniverseModel trPred (origHenkinAtF.{1} kArg u fc w) h a env cEnv ↔
      wv = origThetaM hDom kv (M.natEmbed fcv) := by
  unfold origHenkinAtF at h ⊢
  have hC : (WellScopedChora d 2 (origHenkinAtValidF.{1} kArg u fc w) &&
      WellScopedChora d 2 (origHenkinAtInvalidF.{1} kArg u fc w)) = true := h
  have hVal : WellScopedChora d 2 (origHenkinAtValidF.{1} kArg u fc w) = true :=
    ((Bool.and_eq_true _ _).mp hC).1
  have hInv : WellScopedChora d 2 (origHenkinAtInvalidF.{1} kArg u fc w) = true :=
    ((Bool.and_eq_true _ _).mp hC).2
  rw [orF_eval_canon M.toUniverseModel trPred (origHenkinAtValidF.{1} kArg u fc w)
    (origHenkinAtInvalidF.{1} kArg u fc w) h hVal hInv a env cEnv]
  constructor
  · rintro (hV | hI)
    · exact ((origHenkinAtValidF_eval hDom trPred kArg u fc w hk hu hfc hw hVal a env cEnv
        hSm kv fcv wv hkv huv hfcv hwv).1 hV).2
    · rcases (origHenkinAtInvalidF_eval M.toUniverseModel trPred kArg u fc w hfc hw hInv
        a env cEnv (M.natEmbed fcv) wv hfcv hwv).1 hI with ⟨hno, hw0⟩
      have hzero : origThetaM hDom kv (M.natEmbed fcv) = M.natEmbed 0 := by
        apply theta_eq_zero_of_noUnary hDom
        rintro ⟨i, hsem⟩
        exact hno ⟨fcv, rfl, i, hsem⟩
      rw [hzero, hw0]
  · intro hwθ
    by_cases hun : ∃ i : ℕ, OrigUnaryNoThetaSem fcv i
    · left
      exact (origHenkinAtValidF_eval hDom trPred kArg u fc w hk hu hfc hw hVal a env cEnv
        hSm kv fcv wv hkv huv hfcv hwv).2 ⟨hun, hwθ⟩
    · right
      have hzero : origThetaM hDom kv (M.natEmbed fcv) = M.natEmbed 0 :=
        theta_eq_zero_of_noUnary hDom hun
      have hw0 : wv = M.natEmbed 0 := by rw [hwθ, hzero]
      refine (origHenkinAtInvalidF_eval M.toUniverseModel trPred kArg u fc w hfc hw hInv
        a env cEnv (M.natEmbed fcv) wv hfcv hwv).2 ⟨?_, hw0⟩
      rintro ⟨nc, hnc, i, hsem⟩
      have hnc' : nc = fcv := (M.natEmbed_inj hnc).symm
      subst hnc'
      exact hun ⟨i, hsem⟩
