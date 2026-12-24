/-
Copyright (c) 2026 Project Chora. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Project Chora
-/
module
public import Chora.OrigLNGNSemantics
/-!
# Uniform domains for the original models

We extend the full `leastTI` universe model by the five LNGN operations and
record the common interface shared with the minimal original model.  The
interface is deliberately proof-valued; data accessors are noncomputable and
use only the ambient classical choice.
-/
set_option linter.style.longLine false
set_option linter.unusedSimpArgs false
set_option linter.style.multiGoal false
set_option linter.style.numericProjections false
@[expose] public section
open Ordinal
attribute [local instance] Classical.propDecidable

/-- The full model at `leastTI`, equipped with the original LNGN operations. -/
noncomputable def V_leastTI_FullLNGN (h : ∃ κ : Ordinal.{0}, TI κ) :
    LNGNAdmissibleModel.{1} :=
  let U := V_leastTI_FullModel h
  let cnfEmb : CNFOrd → U.Carrier := fun α =>
    ⟨(α.val.toOrdinal).toZFSet, by
      rw [ZFSet.mem_vonNeumann, Ordinal.rank_toZFSet]
      exact lt_of_lt_of_le
        (lt_trans (cnf_toOrdinal_lt_eps0 α) (eps0_lt_kappaEps0 h))
        (le_of_lt (kappaEps0_lt_leastTI h))⟩
  let univAt : CNFOrd → U.Carrier → U.Carrier := fun α a =>
    if (U.univFn a).val ∈ ZFSet.vonNeumann (inacc h α) then U.univFn a
    else U.natEmbed 0
  let thetaAt : CNFOrd → U.Carrier → U.Carrier := fun α a =>
    if (U.thetaFn a).val ∈ ZFSet.vonNeumann (inacc h α) then U.thetaFn a
    else U.natEmbed 0
  { toUniverseModel := U
    cnfEmbed := cnfEmb
    univFnAt := univAt
    thetaFnAt := thetaAt
    univ_contains_nat := by
      intro α k
      change (U.natEmbed k).val ∈ (U.univFn (cnfEmb α)).val
      change vnNat.{0} k ∈ univFnFull h (α.val.toOrdinal).toZFSet
      rw [univFnFull_toZFSet h α, ZFSet.mem_vonNeumann]
      rw [show (vnNat.{0} k).rank = (k : Ordinal.{0}) by simp [vnNat]]
      exact lt_trans (Ordinal.natCast_lt_omega0 k) (omega0_lt_inacc h α)
    univFnAt_mem := by
      intro α x _hx
      change (univAt α x).val ∈ (U.univFn (cnfEmb α)).val
      rw [show (U.univFn (cnfEmb α)).val =
        ZFSet.vonNeumann (inacc h α) from univFnFull_toZFSet h α]
      dsimp only [univAt]
      by_cases hx : (U.univFn x).val ∈ ZFSet.vonNeumann (inacc h α)
      · rw [ite_eq_left hx]
        exact hx
      · rw [ite_eq_right hx]
        change (vnNat.{0} 0) ∈ ZFSet.vonNeumann (inacc h α)
        rw [ZFSet.mem_vonNeumann]
        rw [show (vnNat.{0} 0).rank = (0 : Ordinal.{0}) by simp [vnNat]]
        exact lt_trans Ordinal.omega0_pos (omega0_lt_inacc h α)
    univFnAt_agree := by
      intro α β hβα
      change (if (U.univFn (cnfEmb β)).val ∈ ZFSet.vonNeumann (inacc h α) then
          U.univFn (cnfEmb β) else U.natEmbed 0) = U.univFn (cnfEmb β)
      have hmem : (U.univFn (cnfEmb β)).val ∈ ZFSet.vonNeumann (inacc h α) := by
        change univFnFull h (β.val.toOrdinal).toZFSet ∈
          ZFSet.vonNeumann (inacc h α)
        rw [univFnFull_toZFSet h β, ZFSet.mem_vonNeumann, ZFSet.rank_vonNeumann]
        exact inacc_strictMono h hβα
      rw [ite_eq_left hmem]
    thetaFnAt_mem := by
      intro α x _hx
      change (thetaAt α x).val ∈ (U.univFn (cnfEmb α)).val
      rw [show (U.univFn (cnfEmb α)).val =
        ZFSet.vonNeumann (inacc h α) from univFnFull_toZFSet h α]
      dsimp only [thetaAt]
      by_cases hx : (U.thetaFn x).val ∈ ZFSet.vonNeumann (inacc h α)
      · rw [ite_eq_left hx]
        exact hx
      · rw [ite_eq_right hx]
        change (vnNat.{0} 0) ∈ ZFSet.vonNeumann (inacc h α)
        rw [ZFSet.mem_vonNeumann]
        rw [show (vnNat.{0} 0).rank = (0 : Ordinal.{0}) by simp [vnNat]]
        exact lt_trans Ordinal.omega0_pos (omega0_lt_inacc h α) }

/-- The full model is coherent. -/
theorem V_leastTI_FullLNGN_coherent (h : ∃ κ : Ordinal.{0}, TI κ) :
    CoherentLNGNModel (V_leastTI_FullLNGN h) := by
  classical
  let M := V_leastTI_FullLNGN h
  let U := V_leastTI_FullModel h
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro α x
    change x.val ∈ (α.val.toOrdinal).toZFSet ↔
      ∃ β : CNFOrd, β < α ∧ x = M.cnfEmbed β
    constructor
    · intro hx
      rcases Ordinal.mem_toZFSet_iff.mp hx with ⟨δ, hδ, hδx⟩
      rcases exists_cnfOrd_of_lt_eps0 δ
        (lt_trans hδ (cnf_toOrdinal_lt_eps0 α)) with ⟨β, hβδ⟩
      have hβα : β < α :=
        (cnf_lt_iff_toOrdinal_lt β α).2 (by rw [hβδ]; exact hδ)
      refine ⟨β, hβα, ?_⟩
      apply Subtype.ext
      change x.val = (β.val.toOrdinal).toZFSet
      rw [← hδx, ← hβδ]
    · rintro ⟨β, hβα, rfl⟩
      change (β.val.toOrdinal).toZFSet ∈ (α.val.toOrdinal).toZFSet
      rw [Ordinal.mem_toZFSet_iff]
      exact ⟨β.val.toOrdinal, (cnf_lt_iff_toOrdinal_lt β α).1 hβα, rfl⟩
  · intro α a ha
    apply Subtype.ext
    apply ZFSet.ext
    intro z
    constructor
    · intro hz
      have hzV : z ∈ ZFSet.vonNeumann (leastTI h) :=
        (ZFSet.isTransitive_vonNeumann (leastTI h)).subset_of_mem a.property hz
      have hx := (ha ⟨z, hzV⟩).1 hz
      rcases hx with ⟨β, hβα, hβeq⟩
      change z ∈ (α.val.toOrdinal).toZFSet
      rw [Ordinal.mem_toZFSet_iff]
      refine ⟨β.val.toOrdinal, (cnf_lt_iff_toOrdinal_lt β α).1 hβα, ?_⟩
      exact (congrArg Subtype.val hβeq).symm
    · intro hz
      change z ∈ (α.val.toOrdinal).toZFSet at hz
      rcases Ordinal.mem_toZFSet_iff.mp hz with ⟨δ, hδ, hδz⟩
      rcases exists_cnfOrd_of_lt_eps0 δ
        (lt_trans hδ (cnf_toOrdinal_lt_eps0 α)) with ⟨β, hβδ⟩
      have hβα : β < α :=
        (cnf_lt_iff_toOrdinal_lt β α).2 (by rw [hβδ]; exact hδ)
      have hzV : z ∈ ZFSet.vonNeumann (leastTI h) := by
        rw [← hδz, ZFSet.mem_vonNeumann, Ordinal.rank_toZFSet]
        exact lt_of_lt_of_le
          (lt_trans (lt_trans hδ (cnf_toOrdinal_lt_eps0 α)) (eps0_lt_kappaEps0 h))
          (le_of_lt (kappaEps0_lt_leastTI h))
      refine (ha ⟨z, hzV⟩).2 ⟨β, hβα, ?_⟩
      apply Subtype.ext
      change z = (β.val.toOrdinal).toZFSet
      rw [← hδz, ← hβδ]
  · intro α x _hx hy
    have hval : (U.univFn (M.cnfEmbed α)).val =
        ZFSet.vonNeumann (inacc h α) := univFnFull_toZFSet h α
    have hy' : (U.univFn x).val ∈ ZFSet.vonNeumann (inacc h α) := by
      rw [← hval]
      exact hy
    change (if (U.univFn x).val ∈ ZFSet.vonNeumann (inacc h α) then
        U.univFn x else U.natEmbed 0) = U.univFn x
    rw [ite_eq_left hy']
  · intro α x _hx hy
    have hval : (U.univFn (M.cnfEmbed α)).val =
        ZFSet.vonNeumann (inacc h α) := univFnFull_toZFSet h α
    have hy' : (U.univFn x).val ∉ ZFSet.vonNeumann (inacc h α) := by
      intro hmem
      apply hy
      change (U.univFn x).val ∈ (U.univFn (M.cnfEmbed α)).val
      rw [hval]
      exact hmem
    change (if (U.univFn x).val ∈ ZFSet.vonNeumann (inacc h α) then
        U.univFn x else U.natEmbed 0) = U.natEmbed 0
    rw [ite_eq_right hy']
  · intro α x _hx hy
    have hval : (U.univFn (M.cnfEmbed α)).val =
        ZFSet.vonNeumann (inacc h α) := univFnFull_toZFSet h α
    have hy' : (U.thetaFn x).val ∈ ZFSet.vonNeumann (inacc h α) := by
      rw [← hval]
      exact hy
    change (if (U.thetaFn x).val ∈ ZFSet.vonNeumann (inacc h α) then
        U.thetaFn x else U.natEmbed 0) = U.thetaFn x
    rw [ite_eq_left hy']
  · intro α x _hx hy
    have hval : (U.univFn (M.cnfEmbed α)).val =
        ZFSet.vonNeumann (inacc h α) := univFnFull_toZFSet h α
    have hy' : (U.thetaFn x).val ∉ ZFSet.vonNeumann (inacc h α) := by
      intro hmem
      apply hy
      change (U.thetaFn x).val ∈ (U.univFn (M.cnfEmbed α)).val
      rw [hval]
      exact hmem
    change (if (U.thetaFn x).val ∈ ZFSet.vonNeumann (inacc h α) then
        U.thetaFn x else U.natEmbed 0) = U.natEmbed 0
    rw [ite_eq_right hy']

/-- The data carried by an original-domain presentation. -/
structure OrigDomModelData (h : ∃ κ : Ordinal.{0}, TI κ)
    (M : LNGNAdmissibleModel.{1}) : Type 1 where
  coherent : CoherentLNGNModel M
  gamma : Ordinal.{0}
  gamma_ge : kappaEps0 h ≤ gamma
  gamma_le : gamma ≤ leastTI h
  val : M.Carrier → ZFSet.{0}
  val_injective : Function.Injective val
  val_mem_iff : ∀ a b : M.Carrier, M.mem a b ↔ val a ∈ val b
  val_natEmbed : ∀ k : ℕ, val (M.natEmbed k) = vnNat.{0} k
  val_thetaFn : ∀ a : M.Carrier, val (M.thetaFn a) = zfChoice (val a)
  val_mem_range : ∀ x : ZFSet.{0},
    (∃ a : M.Carrier, val a = x) ↔ x ∈ ZFSet.vonNeumann gamma
  univCarrier_val : ∀ α : CNFOrd,
    val (univCarrier M α) = origU h α.val.toOrdinal
  univFnAt_val : ∀ (α : CNFOrd) (a : M.Carrier),
    val a ∈ origU h α.val.toOrdinal →
      val (M.univFnAt α a) = origUFnAt h α.val.toOrdinal (val a)
  witnessSet_val : ∀ (α : CNFOrd) (P : OrigFormula) (i : ℕ),
    ∃ a : M.Carrier, val a = witnessSet h α.val.toOrdinal P i

/-- The uniform original-domain interface. -/
def OrigDomModel (h : ∃ κ : Ordinal.{0}, TI κ)
    (M : LNGNAdmissibleModel.{1}) : Prop :=
  Nonempty (OrigDomModelData h M)

namespace OrigDomModel
variable {h : ∃ κ : Ordinal.{0}, TI κ} {M : LNGNAdmissibleModel.{1}}

/-- Noncomputable access to the bundled domain data. -/
noncomputable def data (d : OrigDomModel h M) : OrigDomModelData h M :=
  Classical.choice d

theorem coherent (d : OrigDomModel h M) : CoherentLNGNModel M :=
  (data d).coherent

noncomputable def gamma (d : OrigDomModel h M) : Ordinal.{0} :=
  (data d).gamma

noncomputable def val (d : OrigDomModel h M) : M.Carrier → ZFSet.{0} :=
  (data d).val

theorem gamma_ge (d : OrigDomModel h M) : kappaEps0 h ≤ gamma d :=
  (data d).gamma_ge

theorem gamma_le (d : OrigDomModel h M) : gamma d ≤ leastTI h :=
  (data d).gamma_le

theorem val_injective (d : OrigDomModel h M) : Function.Injective (val d) :=
  (data d).val_injective

theorem val_mem_iff (d : OrigDomModel h M) (a b : M.Carrier) :
    M.mem a b ↔ val d a ∈ val d b :=
  (data d).val_mem_iff a b

theorem val_natEmbed (d : OrigDomModel h M) (k : ℕ) :
    val d (M.natEmbed k) = vnNat.{0} k :=
  (data d).val_natEmbed k

theorem val_thetaFn (d : OrigDomModel h M) (a : M.Carrier) :
    val d (M.thetaFn a) = zfChoice (val d a) :=
  (data d).val_thetaFn a

theorem val_mem_range (d : OrigDomModel h M) (x : ZFSet.{0}) :
    (∃ a : M.Carrier, val d a = x) ↔ x ∈ ZFSet.vonNeumann (gamma d) :=
  (data d).val_mem_range x

theorem univCarrier_val (d : OrigDomModel h M) (α : CNFOrd) :
    val d (univCarrier M α) = origU h α.val.toOrdinal :=
  (data d).univCarrier_val α

theorem univFnAt_val (d : OrigDomModel h M) (α : CNFOrd) (a : M.Carrier)
    (ha : val d a ∈ origU h α.val.toOrdinal) :
    val d (M.univFnAt α a) = origUFnAt h α.val.toOrdinal (val d a) :=
  (data d).univFnAt_val α a ha

theorem witnessSet_val (d : OrigDomModel h M) (α : CNFOrd)
    (P : OrigFormula) (i : ℕ) :
    ∃ a : M.Carrier, val d a = witnessSet h α.val.toOrdinal P i :=
  (data d).witnessSet_val α P i

theorem thetaFnAt_val (d : OrigDomModel h M) (α : CNFOrd) (a : M.Carrier)
    (ha : val d a ∈ origU h α.val.toOrdinal) :
    val d (M.thetaFnAt α a) = zfChoice (val d a) := by
  have hx : M.mem a (univCarrier M α) := by
    rw [d.val_mem_iff, d.univCarrier_val]
    exact ha
  have hθ : M.mem (M.thetaFn a) (univCarrier M α) := by
    rw [d.val_mem_iff, d.univCarrier_val, d.val_thetaFn]
    exact zfChoice_mem_vonNeumann
      (lt_trans Ordinal.omega0_pos (omega0_lt_inacc h α)) ha
  rw [d.coherent.thetaFnAt_in α a hx hθ, d.val_thetaFn]

end OrigDomModel

/-- The full model at `leastTI` presents an original domain. -/
theorem origDomModel_V_leastTI_FullLNGN (h : ∃ κ : Ordinal.{0}, TI κ) :
    OrigDomModel h (V_leastTI_FullLNGN h) := by
  classical
  let M := V_leastTI_FullLNGN h
  let U := V_leastTI_FullModel h
  let val : M.Carrier → ZFSet.{0} := fun a => a.val
  let D : OrigDomModelData h M :=
    { coherent := V_leastTI_FullLNGN_coherent h
      gamma := leastTI h
      gamma_ge := le_of_lt (kappaEps0_lt_leastTI h)
      gamma_le := le_rfl
      val := val
      val_injective := by intro a b hab; exact Subtype.ext hab
      val_mem_iff := by intro a b; rfl
      val_natEmbed := by intro k; rfl
      val_thetaFn := by intro a; rfl
      val_mem_range := by
        intro x
        constructor
        · rintro ⟨a, rfl⟩
          exact a.property
        · intro hx
          exact ⟨⟨x, hx⟩, rfl⟩
      univCarrier_val := by
        intro α
        change univFnFull h (α.val.toOrdinal).toZFSet =
          ZFSet.vonNeumann (inaccOrd h α.val.toOrdinal)
        rw [univFnFull_toZFSet_ord]
      univFnAt_val := by
        intro α a _ha
        dsimp only [M, val, V_leastTI_FullLNGN]
        by_cases hc : univFnFull h a.val ∈
            ZFSet.vonNeumann (inaccOrd h α.val.toOrdinal)
        · rw [ite_eq_left (by exact hc)]
          unfold origUFnAt
          rw [ite_eq_left (by exact hc)]
          rfl
        · rw [ite_eq_right (by exact hc)]
          unfold origUFnAt
          rw [ite_eq_right (by exact hc)]
          change vnNat.{0} 0 = (∅ : ZFSet.{0})
          rw [vnNat_zero]
      witnessSet_val := by
        intro α P i
        have hα : α.val.toOrdinal < leastTI h :=
          lt_trans (lt_trans (cnf_toOrdinal_lt_eps0 α) (eps0_lt_kappaEps0 h))
            (kappaEps0_lt_leastTI h)
        exact ⟨⟨witnessSet h α.val.toOrdinal P i,
          witnessSet_mem_vonNeumann_leastTI h hα P i⟩, rfl⟩ }
  exact ⟨D⟩

/-- The minimal original model presents an original domain. -/
theorem origDomModel_I_min (h : ∃ κ : Ordinal.{0}, TI κ) :
    OrigDomModel h (I_min h) := by
  classical
  let M := I_min h
  let val : M.Carrier → ZFSet.{0} := fun a => a.val
  let D : OrigDomModelData h M :=
    { coherent := I_min_coherent h
      gamma := kappaEps0 h
      gamma_ge := le_rfl
      gamma_le := le_of_lt (kappaEps0_lt_leastTI h)
      val := val
      val_injective := by intro a b hab; exact Subtype.ext hab
      val_mem_iff := by intro a b; rfl
      val_natEmbed := by intro k; rfl
      val_thetaFn := by intro a; rfl
      val_mem_range := by
        intro x
        constructor
        · rintro ⟨a, rfl⟩
          exact a.property
        · intro hx
          exact ⟨⟨x, hx⟩, rfl⟩
      univCarrier_val := by
        intro α
        change univFnRaw h (α.val.toOrdinal).toZFSet =
          ZFSet.vonNeumann (inaccOrd h α.val.toOrdinal)
        rw [univFnRaw_toZFSet]
        rfl
      univFnAt_val := by
        intro α a ha
        have hα : α.val.toOrdinal < eps0 := cnf_toOrdinal_lt_eps0 α
        dsimp only [M, val, I_min, vonNeumannLNGNModel]
        by_cases hc : univFnRaw h a.val ∈
            ZFSet.vonNeumann (inacc h α)
        · rw [ite_eq_left hc]
          rw [origUFnAt_eq_IMin h hα ha]
          unfold origUFnAtIMin
          rw [ite_eq_left (by exact hc)]
        · rw [ite_eq_right hc]
          rw [origUFnAt_eq_IMin h hα ha]
          unfold origUFnAtIMin
          rw [ite_eq_right (by exact hc)]
          change vnNat.{0} 0 = (∅ : ZFSet.{0})
          rw [vnNat_zero]
      witnessSet_val := by
        intro α P i
        have hα : α.val.toOrdinal < eps0 := cnf_toOrdinal_lt_eps0 α
        exact ⟨⟨witnessSet h α.val.toOrdinal P i,
          witnessSet_mem_vonNeumann_kappaEps0 h hα P i⟩, rfl⟩ }
  exact ⟨D⟩
