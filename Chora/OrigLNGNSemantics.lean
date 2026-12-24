/-
Copyright (c) 2026 Project Chora. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Project Chora
-/
module
public import Chora.OrigHenkinWitnesses
public import Chora.OrigCNFSyntax
/-!
# Full-ordinal satisfaction and the original LNGN function
This module packages the full-ordinal universe hierarchy and the Henkin
principle, defines the original `OrigDefIn` / `OrigCandidates` / `OrigLNGN`
construction, and bridges the local semantics to the minimal model `I_min`.
-/
set_option linter.style.longLine false
set_option linter.unusedSimpArgs false
set_option linter.style.multiGoal false
set_option linter.style.numericProjections false
@[expose] public section
attribute [local instance] Classical.propDecidable
/-- Full second-order replacement for definable functional relations on levels. -/
def OrigExtendedReplacementParam (h : ∃ κ : Ordinal.{0}, TI κ) : Prop :=
  ∀ (α : Ordinal.{0}), α < leastTI h → ∀ (P : OrigFormula) (A : ZFSet.{0})
      (i j : ℕ) (env : ℕ → ZFSet.{0}),
    A ∈ origU h α → i ≠ j → (∀ k, env k ∈ origU h α) →
    (∀ x ∈ A, ∃! y : ZFSet.{0}, y ∈ origU h α ∧
      OrigEvalFull h α P (Function.update (Function.update env i x) j y)) →
    ∃ B : ZFSet.{0}, B ∈ origU h α ∧
      ∀ y : ZFSet.{0}, y ∈ B ↔ ∃ x ∈ A, y ∈ origU h α ∧
        OrigEvalFull h α P (Function.update (Function.update env i x) j y)
theorem origExtendedReplacementParam (h : ∃ κ : Ordinal.{0}, TI κ) :
    OrigExtendedReplacementParam h := by
  intro α hα P A i j env hA hij henv hfun
  have hA' : A ∈ univFnFull h α.toZFSet := by
    simpa [origU, univFnFull_toZFSet_ord] using hA
  let params : Fin 0 → ZFSet.{0} := fun k => k.elim0
  let R : ZFSet.{0} → (Fin 0 → ZFSet.{0}) → ZFSet.{0} → Prop :=
    fun x _ y => y ∈ origU h α ∧
      OrigEvalFull h α P (Function.update (Function.update env i x) j y)
  have hres := univFnFull_replacement_params h hα hA' params (fun k => k.elim0) R
    (fun x hx => hfun x hx)
    (fun x hx y hy => by simpa [origU, univFnFull_toZFSet_ord] using hy.1)
  obtain ⟨B, hB, hBspec⟩ := hres
  refine ⟨B, ?_, ?_⟩
  · simpa [origU, univFnFull_toZFSet_ord] using hB
  · intro y
    have := hBspec y
    simpa [R, params] using this
/-- The conjunction of the full-ordinal theory satisfied by `V_{leastTI}`. -/
theorem V_leastTI_FullModel_satisfies_origT (h : ∃ κ : Ordinal.{0}, TI κ) :
    OrigExtendedReplacementParam h ∧
    (∀ {α : Ordinal.{0}} (_hα : α < leastTI h) (i : ℕ) (P : OrigFormula)
      (env : ℕ → ZFSet.{0}),
      hasTheta P = false → freeVars P ⊆ {i} →
      (∃ x ∈ origU h α, OrigEvalFull h α P (Function.update env i x)) →
      OrigEvalFull h α P
        (Function.update env i (origHenkinAt h α (vnNat.{0} (origMetaCode P))))) ∧
    (∀ {β α : Ordinal.{0}}, β < α → α < leastTI h →
      univFnFull h β.toZFSet ∈ univFnFull h α.toZFSet ∧
        uFnAt h α β = univFnFull h β.toZFSet) ∧
    (∀ (α : Ordinal.{0}) (_hα : α < leastTI h),
      (inaccOrd h α).card.IsInaccessible ∧
      (inaccOrd h α).card.ord = inaccOrd h α ∧
      univFnFull h α.toZFSet = ZFSet.vonNeumann (inaccOrd h α) ∧
      (∅ : ZFSet.{0}) ∈ univFnFull h α.toZFSet ∧
      (∀ x ∈ univFnFull h α.toZFSet, ∀ y ∈ x, y ∈ univFnFull h α.toZFSet) ∧
      (∀ x ∈ univFnFull h α.toZFSet, ∀ y ∈ univFnFull h α.toZFSet,
        ({x, y} : ZFSet.{0}) ∈ univFnFull h α.toZFSet) ∧
      (∀ x ∈ univFnFull h α.toZFSet, ZFSet.sUnion x ∈ univFnFull h α.toZFSet) ∧
      (∀ x ∈ univFnFull h α.toZFSet, x.powerset ∈ univFnFull h α.toZFSet) ∧
      (∀ x ∈ univFnFull h α.toZFSet, ∀ P : ZFSet.{0} → Prop,
        ZFSet.sep P x ∈ univFnFull h α.toZFSet) ∧
      (∀ {n : ℕ} {A : ZFSet.{0}}, A ∈ univFnFull h α.toZFSet →
        ∀ (params : Fin n → ZFSet.{0}),
          (∀ i, params i ∈ univFnFull h α.toZFSet) →
        ∀ R : ZFSet.{0} → (Fin n → ZFSet.{0}) → ZFSet.{0} → Prop,
          (∀ x ∈ A, ∃! y, R x params y) →
          (∀ x ∈ A, ∀ y, R x params y → y ∈ univFnFull h α.toZFSet) →
          ∃ B : ZFSet.{0}, B ∈ univFnFull h α.toZFSet ∧
            ∀ y : ZFSet.{0}, y ∈ B ↔ ∃ x ∈ A, R x params y)) ∧
    (origHenkinAt h 1 (vnNat.{0} (origMetaCode origWOU0Formula)) ∈ origU h 1 ∧
      IsStrictWellOrderOn
        (origHenkinAt h 1 (vnNat.{0} (origMetaCode origWOU0Formula))) (origU h 0)) := by
  refine ⟨origExtendedReplacementParam h, ?_, ?_, ?_, origHenkinAt_wo_u0_example h⟩
  · intro α hα i P env
    exact origHenkinAt_satisfies_henkin1 h hα i P env
  · intro β α hβα hα
    exact univFnFull_U₂ h hβα hα
  · intro α _hα
    exact univFnFull_U₃ h α _hα
private theorem empty_mem_origU_sem (h : ∃ κ : Ordinal.{0}, TI κ) {α : Ordinal.{0}}
    (hα : α < leastTI h) : (∅ : ZFSet.{0}) ∈ origU h α :=
  Grothendieck.empty_mem (inaccOrd_card_isInaccessible_all h α hα)
private theorem vnNat_mem_origU_sem (h : ∃ κ : Ordinal.{0}, TI κ) {α : Ordinal.{0}}
    (hα : α < leastTI h) (m : ℕ) : vnNat.{0} m ∈ origU h α := by
  rw [origU, ZFSet.mem_vonNeumann]
  rw [show (vnNat.{0} m).rank = (m : Ordinal.{0}) by simp [vnNat]]
  exact lt_trans (Ordinal.natCast_lt_omega0 m)
    (Grothendieck.omega0_lt_of_card_inaccessible (inaccOrd_card_isInaccessible_all h α hα))
private theorem origCnf_level_lt_leastTI (h : ∃ κ : Ordinal.{0}, TI κ) (i : ℕ) :
    (origCnf i).val.toOrdinal < leastTI h :=
  lt_trans (lt_trans (cnf_toOrdinal_lt_eps0 (origCnf i)) (eps0_lt_kappaEps0 h))
    (kappaEps0_lt_leastTI h)
/-- A number is defined by the formula `P` at level `i`. -/
noncomputable def OrigDefIn (h : ∃ κ : Ordinal.{0}, TI κ) (i : ℕ) (P : OrigFormula)
    (m : ℕ) : Prop :=
  let α := (origCnf i).val.toOrdinal
  let U := origU h α
  (∀ env : ℕ → ZFSet.{0}, (∀ k, env k ∈ U) →
    ∃! a : ZFSet.{0}, a ∈ U ∧ OrigEvalFull h α P (Function.update env 0 a)) ∧
  (∀ env : ℕ → ZFSet.{0}, (∀ k, env k ∈ U) →
    OrigEvalFull h α P (Function.update env 0 (vnNat.{0} m)))
theorem origDefIn_unique (h : ∃ κ : Ordinal.{0}, TI κ) (i : ℕ) (P : OrigFormula) :
    Set.Subsingleton {m : ℕ | OrigDefIn h i P m} := by
  intro m1 hm1 m2 hm2
  unfold OrigDefIn at hm1 hm2
  let α := (origCnf i).val.toOrdinal
  have hα : α < leastTI h := origCnf_level_lt_leastTI h i
  have h0 : (∅ : ZFSet.{0}) ∈ origU h α := empty_mem_origU_sem h hα
  have hm1e := hm1.2 (fun _ => (∅ : ZFSet.{0})) (fun _ => h0)
  have hm2e := hm2.2 (fun _ => (∅ : ZFSet.{0})) (fun _ => h0)
  have h1 : vnNat.{0} m1 ∈ origU h α ∧
      OrigEvalFull h α P (Function.update (fun _ => (∅ : ZFSet.{0})) 0 (vnNat.{0} m1)) :=
    ⟨vnNat_mem_origU_sem h hα m1, hm1e⟩
  have h2 : vnNat.{0} m2 ∈ origU h α ∧
      OrigEvalFull h α P (Function.update (fun _ => (∅ : ZFSet.{0})) 0 (vnNat.{0} m2)) :=
    ⟨vnNat_mem_origU_sem h hα m2, hm2e⟩
  rcases hm2.1 (fun _ => (∅ : ZFSet.{0})) (fun _ => h0) with ⟨a, _, huniq⟩
  have e1 := huniq (vnNat.{0} m1) h1
  have e2 := huniq (vnNat.{0} m2) h2
  exact vnNat_injective (e1.trans e2.symm)
theorem origDefIn_of_fv_subset_zero (h : ∃ κ : Ordinal.{0}, TI κ) (i : ℕ)
    (P : OrigFormula) (m : ℕ) (hfv : freeVars P ⊆ ({0} : Finset ℕ)) :
    OrigDefIn h i P m ↔
      vnNat.{0} m ∈ origU h ((origCnf i).val.toOrdinal) ∧
      ∀ a ∈ origU h ((origCnf i).val.toOrdinal),
        OrigEvalFull h ((origCnf i).val.toOrdinal) P
            (Function.update (fun _ => (∅ : ZFSet.{0})) 0 a) ↔ a = vnNat.{0} m := by
  let α := (origCnf i).val.toOrdinal
  have hα : α < leastTI h := origCnf_level_lt_leastTI h i
  have h0 : (∅ : ZFSet.{0}) ∈ origU h α := empty_mem_origU_sem h hα
  have hagg : ∀ (env : ℕ → ZFSet.{0}) (a : ZFSet.{0}),
      (∀ k, env k ∈ origU h α) →
      (OrigEvalFull h α P (Function.update env 0 a) ↔
        OrigEvalFull h α P (Function.update (fun _ => (∅ : ZFSet.{0})) 0 a)) := by
    intro env a henv
    apply origEvalWith_agree_on_freeVars
    intro k hk
    have hk0 : k = 0 := Finset.mem_singleton.mp (hfv hk)
    subst hk0
    simp
  unfold OrigDefIn
  constructor
  · intro hD
    refine ⟨vnNat_mem_origU_sem h hα m, ?_⟩
    have hZeroEval : OrigEvalFull h α P
        (Function.update (fun _ => (∅ : ZFSet.{0})) 0 (vnNat.{0} m)) :=
      hD.2 (fun _ => (∅ : ZFSet.{0})) (fun _ => h0)
    intro a ha
    constructor
    · intro hEvalA
      rcases hD.1 (fun _ => (∅ : ZFSet.{0})) (fun _ => h0) with ⟨b, _, huniq⟩
      have hA : a = b := huniq a ⟨ha, hEvalA⟩
      have hm : vnNat.{0} m = b :=
        huniq (vnNat.{0} m) ⟨vnNat_mem_origU_sem h hα m, hZeroEval⟩
      exact hA.trans hm.symm
    · intro heq
      subst heq
      exact hZeroEval
  · rintro ⟨hmem, hiff⟩
    constructor
    · intro env henv
      refine ⟨vnNat.{0} m, ⟨hmem, ?_⟩, ?_⟩
      · have hconst : OrigEvalFull h α P
            (Function.update (fun _ => (∅ : ZFSet.{0})) 0 (vnNat.{0} m)) :=
          (hiff (vnNat.{0} m) hmem).mpr rfl
        exact (hagg env (vnNat.{0} m) henv).2 hconst
      · intro a ha
        have hEvalConst : OrigEvalFull h α P
            (Function.update (fun _ => (∅ : ZFSet.{0})) 0 a) :=
          (hagg env a henv).1 ha.2
        exact (hiff a ha.1).mp hEvalConst
    · intro env henv
      have hconst : OrigEvalFull h α P
          (Function.update (fun _ => (∅ : ZFSet.{0})) 0 (vnNat.{0} m)) :=
        (hiff (vnNat.{0} m) hmem).mpr rfl
      exact (hagg env (vnNat.{0} m) henv).2 hconst
noncomputable def OrigCandidates (h : ∃ κ : Ordinal.{0}, TI κ) (n : ℕ) : Set ℕ :=
  { m | ∃ i < n, ∃ P : OrigFormula, origMetaCode P < n ∧ OrigDefIn h i P m }
theorem finite_origCandidates (h : ∃ κ : Ordinal.{0}, TI κ) (n : ℕ) :
    (OrigCandidates h n).Finite := by
  have hI : ({i : ℕ | i < n} : Set ℕ).Finite := Set.finite_lt_nat n
  have hF : ({P : OrigFormula | origMetaCode P < n} : Set OrigFormula).Finite :=
    finite_origFormulas_metaCode_lt n
  have hU : (⋃ i ∈ ({i : ℕ | i < n} : Set ℕ),
      ⋃ P ∈ ({P : OrigFormula | origMetaCode P < n} : Set OrigFormula),
        {m : ℕ | OrigDefIn h i P m}).Finite :=
    hI.biUnion (fun i _ =>
      hF.biUnion (fun P _ => Set.Subsingleton.finite (origDefIn_unique h i P)))
  refine hU.subset ?_
  intro m hm
  rcases hm with ⟨i, hi, P, hP, hdef⟩
  simp only [Set.mem_iUnion]
  exact ⟨i, hi, P, hP, hdef⟩
noncomputable def OrigStepSum (h : ∃ κ : Ordinal.{0}, TI κ) (n : ℕ) : ℕ :=
  (finite_origCandidates h n).toFinset.sum id
noncomputable def OrigLNGN (h : ∃ κ : Ordinal.{0}, TI κ) : ℕ :=
  (OrigStepSum h)^[10] hyper10
theorem mem_origCandidates_le_stepSum (h : ∃ κ : Ordinal.{0}, TI κ) (n : ℕ)
    {m : ℕ} (hm : m ∈ OrigCandidates h n) : m ≤ OrigStepSum h n := by
  have hmem : m ∈ (finite_origCandidates h n).toFinset :=
    (Set.Finite.mem_toFinset (finite_origCandidates h n)).2 hm
  unfold OrigStepSum
  exact Finset.single_le_sum (fun x _ => Nat.zero_le x) hmem
theorem origStepSum_mono (h : ∃ κ : Ordinal.{0}, TI κ) : Monotone (OrigStepSum h) := by
  intro n m hnm
  have hsub : OrigCandidates h n ⊆ OrigCandidates h m := by
    intro x hx
    rcases hx with ⟨i, hi, P, hP, hdef⟩
    exact ⟨i, lt_of_lt_of_le hi hnm, P, lt_of_lt_of_le hP hnm, hdef⟩
  have hfin : (finite_origCandidates h n).toFinset ⊆
      (finite_origCandidates h m).toFinset :=
    (Set.Finite.toFinset_subset_toFinset).2 hsub
  unfold OrigStepSum
  exact Finset.sum_le_sum_of_subset_of_nonneg hfin (by intro x _ _; exact Nat.zero_le x)
mutual
theorem origEvalTerm_congr_uFn (U : ZFSet.{0})
    (uFn₁ uFn₂ tFn : ZFSet.{0} → ZFSet.{0}) (h0 : (∅ : ZFSet.{0}) ∈ U)
    (hu₁ : ∀ x ∈ U, uFn₁ x ∈ U) (hu₂ : ∀ x ∈ U, uFn₂ x ∈ U)
    (ht : ∀ x ∈ U, tFn x ∈ U)
    (hueq : ∀ x ∈ U, uFn₁ x = uFn₂ x) :
    ∀ (t : OrigTerm) (env : ℕ → ZFSet.{0}), (∀ i, env i ∈ U) →
      OrigEvalTerm U uFn₁ tFn env t = OrigEvalTerm U uFn₂ tFn env t := by
  intro t env henv
  cases t with
  | var i => rfl
  | const i => rfl
  | univ t =>
      have hrec := origEvalTerm_congr_uFn U uFn₁ uFn₂ tFn h0 hu₁ hu₂ ht hueq t env henv
      have hmem := origEvalTerm_mem_of_closed U uFn₁ tFn h0 hu₁ ht env henv t
      calc
        OrigEvalTerm U uFn₁ tFn env (.univ t)
            = uFn₁ (OrigEvalTerm U uFn₁ tFn env t) := rfl
        _ = uFn₂ (OrigEvalTerm U uFn₂ tFn env t) := by rw [hueq _ hmem, hrec]
        _ = OrigEvalTerm U uFn₂ tFn env (.univ t) := rfl
  | theta t =>
      have hrec := origEvalTerm_congr_uFn U uFn₁ uFn₂ tFn h0 hu₁ hu₂ ht hueq t env henv
      exact congrArg tFn hrec
  | func i args => rfl
theorem origEvalTerm_congr_uFn_list_dummy : ∀ (_ts : OrigTermList), True := by
  intro _
  trivial
end
theorem origEvalWith_congr_uFn (U : ZFSet.{0})
    (uFn₁ uFn₂ tFn : ZFSet.{0} → ZFSet.{0}) (h0 : (∅ : ZFSet.{0}) ∈ U)
    (hu₁ : ∀ x ∈ U, uFn₁ x ∈ U) (hu₂ : ∀ x ∈ U, uFn₂ x ∈ U)
    (ht : ∀ x ∈ U, tFn x ∈ U)
    (hueq : ∀ x ∈ U, uFn₁ x = uFn₂ x) :
    ∀ (P : OrigFormula) (env : ℕ → ZFSet.{0}), (∀ i, env i ∈ U) →
      (OrigEvalWith U uFn₁ tFn P env ↔ OrigEvalWith U uFn₂ tFn P env) := by
  intro P
  induction P with
  | bot =>
      intro env _
      simp [OrigEvalWith]
  | mem t₁ t₂ =>
      intro env henv
      simp only [OrigEvalWith]
      rw [origEvalTerm_congr_uFn U uFn₁ uFn₂ tFn h0 hu₁ hu₂ ht hueq t₁ env henv,
        origEvalTerm_congr_uFn U uFn₁ uFn₂ tFn h0 hu₁ hu₂ ht hueq t₂ env henv]
  | rel i args =>
      intro env _
      simp [OrigEvalWith]
  | neg P ih =>
      intro env henv
      simp only [OrigEvalWith]
      rw [ih env henv]
  | imp P Q ihP ihQ =>
      intro env henv
      simp only [OrigEvalWith]
      rw [ihP env henv, ihQ env henv]
  | ex i P ih =>
      intro env henv
      simp only [OrigEvalWith]
      constructor
      · rintro ⟨y, hy, hE⟩
        refine ⟨y, hy, ?_⟩
        refine (ih (Function.update env i y) ?_).1 hE
        intro k
        by_cases hki : k = i
        · subst hki
          simpa using hy
        · simpa [Function.update, hki] using henv k
      · rintro ⟨y, hy, hE⟩
        refine ⟨y, hy, ?_⟩
        refine (ih (Function.update env i y) ?_).2 hE
        intro k
        by_cases hki : k = i
        · subst hki
          simpa using hy
        · simpa [Function.update, hki] using henv k
noncomputable def origUFnAtIMin (h : ∃ κ : Ordinal.{0}, TI κ) (α : Ordinal.{0})
    (x : ZFSet.{0}) : ZFSet.{0} :=
  if univFnRaw h x ∈ origU h α then univFnRaw h x else ∅
noncomputable def witnessSetIMin (h : ∃ κ : Ordinal.{0}, TI κ) (α : Ordinal.{0})
    (P : OrigFormula) (_i : ℕ) : ZFSet.{0} :=
  ZFSet.sep (fun x => OrigEvalWith (origU h α) (origUFnAtIMin h α) (fun _ => ∅) P
    (fun _ => x)) (origU h α)
noncomputable def origHenkinWitnessValsIMin (h : ∃ κ : Ordinal.{0}, TI κ)
    (α : Ordinal.{0}) (c : ZFSet.{0}) : Set ZFSet.{0} :=
  { y : ZFSet.{0} | ∃ (P : OrigFormula) (i : ℕ),
      hasTheta P = false ∧ freeVars P = {i} ∧
      c = vnNat.{0} (origMetaCode P) ∧
      y = zfChoice (witnessSetIMin h α P i) }
noncomputable def origHenkinAtIMin (h : ∃ κ : Ordinal.{0}, TI κ) (α : Ordinal.{0})
    (c : ZFSet.{0}) : ZFSet.{0} :=
  if hne : (origHenkinWitnessValsIMin h α c).Nonempty then
    WellFounded.min (WellOrderingRel.isWellOrder (α := ZFSet.{0})).wf
      (origHenkinWitnessValsIMin h α c) hne
  else ∅
noncomputable def OrigEvalFullIMin (h : ∃ κ : Ordinal.{0}, TI κ) (α : Ordinal.{0})
    (P : OrigFormula) (env : ℕ → ZFSet.{0}) : Prop :=
  OrigEvalWith (origU h α) (origUFnAtIMin h α) (origHenkinAtIMin h α) P env
noncomputable def OrigDefInIMin (h : ∃ κ : Ordinal.{0}, TI κ) (i : ℕ) (P : OrigFormula)
    (m : ℕ) : Prop :=
  let α := (origCnf i).val.toOrdinal
  let U := origU h α
  (∀ env : ℕ → ZFSet.{0}, (∀ k, env k ∈ U) →
    ∃! a : ZFSet.{0}, a ∈ U ∧ OrigEvalFullIMin h α P (Function.update env 0 a)) ∧
  (∀ env : ℕ → ZFSet.{0}, (∀ k, env k ∈ U) →
    OrigEvalFullIMin h α P (Function.update env 0 (vnNat.{0} m)))
private theorem origUFnAt_mem_origU_sem (h : ∃ κ : Ordinal.{0}, TI κ)
    {α : Ordinal.{0}} (hα : α < leastTI h) (x : ZFSet.{0}) :
    origUFnAt h α x ∈ origU h α := by
  unfold origUFnAt
  by_cases hmem : univFnFull h x ∈ origU h α
  · rw [ite_eq_left hmem]
    exact hmem
  · rw [ite_eq_right hmem]
    exact empty_mem_origU_sem h hα
private theorem origUFnAtIMin_mem_origU_sem (h : ∃ κ : Ordinal.{0}, TI κ)
    {α : Ordinal.{0}} (hα : α < leastTI h) (x : ZFSet.{0}) :
    origUFnAtIMin h α x ∈ origU h α := by
  unfold origUFnAtIMin
  by_cases hmem : univFnRaw h x ∈ origU h α
  · rw [ite_eq_left hmem]
    exact hmem
  · rw [ite_eq_right hmem]
    exact empty_mem_origU_sem h hα
theorem origUFnAt_eq_IMin (h : ∃ κ : Ordinal.{0}, TI κ) {α : Ordinal.{0}}
    (hα : α < eps0) {x : ZFSet.{0}} (hx : x ∈ origU h α) :
    origUFnAt h α x = origUFnAtIMin h α x := by
  have hαlt : α < leastTI h :=
    lt_trans hα (lt_trans (eps0_lt_kappaEps0 h) (kappaEps0_lt_leastTI h))
  have h0 : (∅ : ZFSet.{0}) ∈ origU h α := empty_mem_origU_sem h hαlt
  by_cases hlt : x.rank < eps0
  · have heq : univFnFull h x = univFnRaw h x :=
      univFnFull_eq_univFnRaw_of_lt_eps0 h hlt
    simp [origUFnAt, origUFnAtIMin, heq]
  · have hge : eps0 ≤ x.rank := le_of_not_gt hlt
    have hranklt : x.rank < inaccOrd h α := by
      have hx' := hx
      rw [origU, ZFSet.mem_vonNeumann] at hx'
      exact hx'
    have hxranklT : x.rank < leastTI h :=
      lt_trans hranklt (inaccOrd_lt_leastTI_all h α hαlt)
    have hraw : univFnRaw h x = ∅ := by
      unfold univFnRaw
      rw [ite_eq_right]
      intro hc
      exact hlt hc.2
    have hIminZero : origUFnAtIMin h α x = ∅ := by
      unfold origUFnAtIMin
      rw [hraw, ite_eq_left h0]
    have hFullZero : origUFnAt h α x = ∅ := by
      unfold origUFnAt
      by_cases hfix : x = x.rank.toZFSet
      · have hnot : univFnFull h x ∉ origU h α := by
          intro hmem
          have huniv : univFnFull h x = ZFSet.vonNeumann (inaccOrd h x.rank) := by
            unfold univFnFull
            rw [ite_eq_left hfix]
          rw [origU, huniv, ZFSet.mem_vonNeumann, ZFSet.rank_vonNeumann] at hmem
          have hlt' : inaccOrd h α < inaccOrd h x.rank :=
            inaccOrd_strictMono_all h (lt_of_lt_of_le hα hge) hxranklT
          exact (lt_asymm hlt' hmem)
        rw [ite_eq_right hnot]
      · have huniv : univFnFull h x = ∅ := by
          unfold univFnFull
          rw [ite_eq_right hfix]
        rw [huniv, ite_eq_left h0]
    rw [hFullZero, hIminZero]
theorem witnessSet_eq_IMin (h : ∃ κ : Ordinal.{0}, TI κ) {α : Ordinal.{0}}
    (hα : α < eps0) (P : OrigFormula) (i : ℕ) :
    witnessSet h α P i = witnessSetIMin h α P i := by
  have hαlt : α < leastTI h :=
    lt_trans hα (lt_trans (eps0_lt_kappaEps0 h) (kappaEps0_lt_leastTI h))
  have h0 : (∅ : ZFSet.{0}) ∈ origU h α := empty_mem_origU_sem h hαlt
  have hu1 : ∀ x ∈ origU h α, origUFnAt h α x ∈ origU h α :=
    fun x _ => origUFnAt_mem_origU_sem h hαlt x
  have hu2 : ∀ x ∈ origU h α, origUFnAtIMin h α x ∈ origU h α :=
    fun x _ => origUFnAtIMin_mem_origU_sem h hαlt x
  have ht : ∀ x ∈ origU h α, ((fun _ : ZFSet.{0} => (∅ : ZFSet.{0})) x) ∈ origU h α :=
    fun _ _ => h0
  have hueq : ∀ x ∈ origU h α, origUFnAt h α x = origUFnAtIMin h α x :=
    fun x hx => origUFnAt_eq_IMin h hα hx
  unfold witnessSet witnessSetIMin
  apply ZFSet.ext
  intro x
  simp only [ZFSet.mem_sep]
  constructor
  · rintro ⟨hx, hE⟩
    exact ⟨hx, (origEvalWith_congr_uFn (origU h α) (origUFnAt h α) (origUFnAtIMin h α)
      (fun _ => ∅) h0 hu1 hu2 ht hueq P (fun _ => x) (fun _ => hx)).1 hE⟩
  · rintro ⟨hx, hE⟩
    exact ⟨hx, (origEvalWith_congr_uFn (origU h α) (origUFnAt h α) (origUFnAtIMin h α)
      (fun _ => ∅) h0 hu1 hu2 ht hueq P (fun _ => x) (fun _ => hx)).2 hE⟩
private theorem origHenkinWitnessVals_eq_IMin (h : ∃ κ : Ordinal.{0}, TI κ)
    {α : Ordinal.{0}} (hα : α < eps0) (c : ZFSet.{0}) :
    origHenkinWitnessVals h α c = origHenkinWitnessValsIMin h α c := by
  unfold origHenkinWitnessVals origHenkinWitnessValsIMin
  ext y
  simp only [Set.mem_ofPred_eq]
  simp only [witnessSet_eq_IMin h hα]
theorem origHenkinAt_eq_IMin (h : ∃ κ : Ordinal.{0}, TI κ) {α : Ordinal.{0}}
    (hα : α < eps0) (c : ZFSet.{0}) :
    origHenkinAt h α c = origHenkinAtIMin h α c := by
  unfold origHenkinAt origHenkinAtIMin
  rw [origHenkinWitnessVals_eq_IMin h hα c]
private theorem origHenkinAtIMin_mem_origU_sem (h : ∃ κ : Ordinal.{0}, TI κ)
    {α : Ordinal.{0}} (hα : α < eps0) (c : ZFSet.{0}) :
    origHenkinAtIMin h α c ∈ origU h α := by
  rw [← origHenkinAt_eq_IMin h hα c]
  exact origHenkinAt_mem_univ h
    (lt_trans hα (lt_trans (eps0_lt_kappaEps0 h) (kappaEps0_lt_leastTI h))) c
private theorem update0_mem_origU_sem (h : ∃ κ : Ordinal.{0}, TI κ)
    {α : Ordinal.{0}} {env : ℕ → ZFSet.{0}} (henv : ∀ k, env k ∈ origU h α)
    {a : ZFSet.{0}} (ha : a ∈ origU h α) :
    ∀ k, (Function.update env 0 a) k ∈ origU h α := by
  intro k
  by_cases hk : k = 0
  · subst hk
    simpa using ha
  · simpa [Function.update, hk] using henv k
theorem origEvalFull_iff_IMin (h : ∃ κ : Ordinal.{0}, TI κ) {α : Ordinal.{0}}
    (hα : α < eps0) {P : OrigFormula} {env : ℕ → ZFSet.{0}}
    (henv : ∀ i, env i ∈ origU h α) :
    OrigEvalFull h α P env ↔ OrigEvalFullIMin h α P env := by
  have hαlt : α < leastTI h :=
    lt_trans hα (lt_trans (eps0_lt_kappaEps0 h) (kappaEps0_lt_leastTI h))
  have h0 : (∅ : ZFSet.{0}) ∈ origU h α := empty_mem_origU_sem h hαlt
  have hu1 : ∀ x ∈ origU h α, origUFnAt h α x ∈ origU h α :=
    fun x _ => origUFnAt_mem_origU_sem h hαlt x
  have hu2 : ∀ x ∈ origU h α, origUFnAtIMin h α x ∈ origU h α :=
    fun x _ => origUFnAtIMin_mem_origU_sem h hαlt x
  have ht : ∀ x ∈ origU h α, origHenkinAtIMin h α x ∈ origU h α :=
    fun x _ => origHenkinAtIMin_mem_origU_sem h hα x
  have hueq : ∀ x ∈ origU h α, origUFnAt h α x = origUFnAtIMin h α x :=
    fun x hx => origUFnAt_eq_IMin h hα hx
  have hHeq : origHenkinAt h α = origHenkinAtIMin h α :=
    funext (fun c => origHenkinAt_eq_IMin h hα c)
  rw [OrigEvalFull, OrigEvalFullIMin, hHeq]
  exact origEvalWith_congr_uFn (origU h α) (origUFnAt h α) (origUFnAtIMin h α)
    (origHenkinAtIMin h α) h0 hu1 hu2 ht hueq P env henv
private theorem existsUnique_evalFull_iff_IMin (h : ∃ κ : Ordinal.{0}, TI κ)
    {α : Ordinal.{0}} (hα : α < eps0) (P : OrigFormula) (env : ℕ → ZFSet.{0})
    (henv : ∀ k, env k ∈ origU h α) :
    (∃! a : ZFSet.{0}, a ∈ origU h α ∧
        OrigEvalFull h α P (Function.update env 0 a)) ↔
      ∃! a : ZFSet.{0}, a ∈ origU h α ∧
        OrigEvalFullIMin h α P (Function.update env 0 a) := by
  constructor
  · rintro ⟨a, ha, huniq⟩
    refine ⟨a, ?_, ?_⟩
    · exact ⟨ha.1, (origEvalFull_iff_IMin h hα
        (henv := update0_mem_origU_sem h henv ha.1)).1 ha.2⟩
    · intro b hb
      apply huniq b
      exact ⟨hb.1, (origEvalFull_iff_IMin h hα
        (henv := update0_mem_origU_sem h henv hb.1)).2 hb.2⟩
  · rintro ⟨a, ha, huniq⟩
    refine ⟨a, ?_, ?_⟩
    · exact ⟨ha.1, (origEvalFull_iff_IMin h hα
        (henv := update0_mem_origU_sem h henv ha.1)).2 ha.2⟩
    · intro b hb
      apply huniq b
      exact ⟨hb.1, (origEvalFull_iff_IMin h hα
        (henv := update0_mem_origU_sem h henv hb.1)).1 hb.2⟩
theorem origDefIn_iff_IMin (h : ∃ κ : Ordinal.{0}, TI κ) (i : ℕ)
    (P : OrigFormula) (m : ℕ) : OrigDefIn h i P m ↔ OrigDefInIMin h i P m := by
  have hα : (origCnf i).val.toOrdinal < eps0 := cnf_toOrdinal_lt_eps0 (origCnf i)
  have hαlt : (origCnf i).val.toOrdinal < leastTI h := origCnf_level_lt_leastTI h i
  unfold OrigDefIn OrigDefInIMin
  constructor
  · intro hD
    refine ⟨?_, ?_⟩
    · intro env henv
      exact (existsUnique_evalFull_iff_IMin h hα P env henv).1 (hD.1 env henv)
    · intro env henv
      have hv : vnNat.{0} m ∈ origU h ((origCnf i).val.toOrdinal) :=
        vnNat_mem_origU_sem h hαlt m
      exact (origEvalFull_iff_IMin h hα
        (henv := update0_mem_origU_sem h henv hv)).1 (hD.2 env henv)
  · intro hD
    refine ⟨?_, ?_⟩
    · intro env henv
      exact (existsUnique_evalFull_iff_IMin h hα P env henv).2 (hD.1 env henv)
    · intro env henv
      have hv : vnNat.{0} m ∈ origU h ((origCnf i).val.toOrdinal) :=
        vnNat_mem_origU_sem h hαlt m
      exact (origEvalFull_iff_IMin h hα
        (henv := update0_mem_origU_sem h henv hv)).2 (hD.2 env henv)
