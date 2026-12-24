/-
Copyright (c) 2026 Project Chora. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Project Chora
-/
module
public import Chora.OrigHenkin
/-!
# Three Astra witness formulas for the layerwise Henkin function
The formulas `origOmegaFormula`, `origLevelSepFormula` and `origWOU0Formula`
have one free variable, no `θ` symbol, and select respectively the von Neumann
omega, the level-dependent value `1`/`2`, and a strict well-order of
`origU h 0` inside `origU h 1`.
-/
set_option linter.style.longLine false
set_option linter.unusedSimpArgs false
set_option linter.style.multiGoal false
set_option linter.style.numericProjections false
@[expose] public section
attribute [local instance] Classical.propDecidable
/-- `s` is the successor `y ∪ {y}` of `y`, tested inside `U`. -/
def origSuccAt (y s z e : ℕ) : OrigFormula :=
  origForall z (origIff (.mem (.var z) (.var s))
    (origOr (.mem (.var z) (.var y)) (origEqVar z y e)))
/-- The successor relation with the fixed variables `1` and `2`. -/
def origSuccVar : OrigFormula := origSuccAt 1 2 3 4
/-- `x` is an inductive set: it contains `∅` and is closed under successor. -/
def origInductiveAt (x y s z e : ℕ) : OrigFormula :=
  origAnd (.mem (.const 0) (.var x))
    (origForall y (.imp (.mem (.var y) (.var x))
      (.ex s (origAnd (.mem (.var s) (.var x)) (origSuccAt y s z e)))))
/-- The inductive-set predicate applied to the variable `0`. -/
def origInductiveVar : OrigFormula := origInductiveAt 0 1 2 3 4
/-- `x₀` is the smallest inductive set, hence `ω`. -/
def origOmegaFormula : OrigFormula :=
  origAnd origInductiveVar
    (origForall 1 (.imp (origInductiveAt 1 5 6 7 8) (origSubVar 0 1 2)))
private theorem origEvalWith_origSuccAt (U : ZFSet.{0})
    (uFn tFn : ZFSet.{0} → ZFSet.{0}) (env : ℕ → ZFSet.{0}) (y s z e : ℕ)
    (hU : U.IsTransitive) (hy : env y ∈ U) (hs : env s ∈ U)
    (hzy : z ≠ y) (hzs : z ≠ s) (hze : z ≠ e) (hye : y ≠ e) :
    OrigEvalWith U uFn tFn (origSuccAt y s z e) env ↔
      env s = insert (env y) (env y) := by
  unfold origSuccAt
  rw [origEvalWith_origForall]
  constructor
  · intro h
    apply ZFSet.ext
    intro w
    by_cases hw : w ∈ U
    · have hh := h w hw
      have heq : OrigEvalWith U uFn tFn (origEqVar z y e) (Function.update env z w) ↔
          w = env y := by
        have hzU : Function.update env z w z ∈ U := by simpa using hw
        have hyU : Function.update env z w y ∈ U := by simpa [Function.update, hzy.symm] using hy
        have := origEvalWith_origEqVar_eq U uFn tFn (Function.update env z w) z y e hU
          hzU hyU hze hye
        simpa [Function.update, hzy.symm] using this
      rw [origEvalWith_origIff, origEvalWith_origOr, heq] at hh
      have h1 : OrigEvalWith U uFn tFn (.mem (.var z) (.var s))
          (Function.update env z w) ↔ w ∈ env s := by
        simp [OrigEvalWith, OrigEvalTerm, Function.update, hzs, hzs.symm]
      have h2 : OrigEvalWith U uFn tFn (.mem (.var z) (.var y))
          (Function.update env z w) ↔ w ∈ env y := by
        simp [OrigEvalWith, OrigEvalTerm, Function.update, hzy, hzy.symm]
      rw [h1, h2] at hh
      rw [ZFSet.mem_insert_iff]
      exact hh.trans or_comm
    · have hnots : w ∉ env s := fun h => hw (hU.subset_of_mem hs h)
      have hnoth : w ∉ insert (env y) (env y) := by
        intro h
        rw [ZFSet.mem_insert_iff] at h
        rcases h with h | h
        · exact hw (h ▸ hy)
        · exact hw (hU.subset_of_mem hy h)
      simp [hnots, hnoth]
  · intro h w hw
    have heq : OrigEvalWith U uFn tFn (origEqVar z y e) (Function.update env z w) ↔
        w = env y := by
      have hzU : Function.update env z w z ∈ U := by simpa using hw
      have hyU : Function.update env z w y ∈ U := by simpa [Function.update, hzy.symm] using hy
      have := origEvalWith_origEqVar_eq U uFn tFn (Function.update env z w) z y e hU
        hzU hyU hze hye
      simpa [Function.update, hzy.symm] using this
    rw [origEvalWith_origIff, origEvalWith_origOr, heq]
    have h1 : OrigEvalWith U uFn tFn (.mem (.var z) (.var s))
        (Function.update env z w) ↔ w ∈ env s := by
      simp [OrigEvalWith, OrigEvalTerm, Function.update, hzs, hzs.symm]
    have h2 : OrigEvalWith U uFn tFn (.mem (.var z) (.var y))
        (Function.update env z w) ↔ w ∈ env y := by
      simp [OrigEvalWith, OrigEvalTerm, Function.update, hzy, hzy.symm]
    rw [h1, h2]
    have hwins : w ∈ insert (env y) (env y) ↔ w = env y ∨ w ∈ env y :=
      ZFSet.mem_insert_iff
    rw [h, hwins]
    exact or_comm
private theorem origEvalWith_origInductiveAt (U : ZFSet.{0})
    (uFn tFn : ZFSet.{0} → ZFSet.{0}) (env : ℕ → ZFSet.{0}) (x y s z e : ℕ)
    (hU : U.IsTransitive) (hx : env x ∈ U)
    (hstep : ∀ a ∈ U, insert a a ∈ U)
    (hxy : x ≠ y) (hxs : x ≠ s) (hys : y ≠ s)
    (hzy : z ≠ y) (hzs : z ≠ s) (hze : z ≠ e) (hye : y ≠ e) :
    OrigEvalWith U uFn tFn (origInductiveAt x y s z e) env ↔
      ((∅ : ZFSet.{0}) ∈ env x ∧ ∀ a ∈ env x, insert a a ∈ env x) := by
  unfold origInductiveAt
  rw [origEvalWith_origAnd]
  constructor
  · rintro ⟨hempty, hall⟩
    refine ⟨by simpa [OrigEvalWith, OrigEvalTerm] using hempty, ?_⟩
    rw [origEvalWith_origForall] at hall
    intro a ha
    have haU : a ∈ U := hU.subset_of_mem hx ha
    have h := hall a haU
    simp only [OrigEvalWith] at h
    have hant : OrigEvalWith U uFn tFn (.mem (.var y) (.var x))
        (Function.update env y a) := by
      simpa [OrigEvalWith, OrigEvalTerm, Function.update, hxy] using ha
    have hex := h hant
    rcases hex with ⟨b, hbU, hbody⟩
    rw [origEvalWith_origAnd] at hbody
    rcases hbody with ⟨hbs, hsucc⟩
    have hbs' : b ∈ env x := by
      simpa [OrigEvalWith, OrigEvalTerm, Function.update, hxs, hxy, hys] using hbs
    have hyU : Function.update (Function.update env y a) s b y ∈ U := by
      simpa [Function.update, hys] using haU
    have hsU : Function.update (Function.update env y a) s b s ∈ U := by
      simpa [Function.update] using hbU
    have hb_eq := (origEvalWith_origSuccAt U uFn tFn
      (Function.update (Function.update env y a) s b) y s z e hU hyU hsU
      hzy hzs hze hye).1 hsucc
    have hb_eq' : b = insert a a := by
      simpa [Function.update, hys] using hb_eq
    rw [← hb_eq']
    exact hbs'
  · rintro ⟨hempty, hstepx⟩
    refine ⟨by simpa [OrigEvalWith, OrigEvalTerm] using hempty, ?_⟩
    rw [origEvalWith_origForall]
    intro a haU
    simp only [OrigEvalWith]
    intro hay
    have hay' : a ∈ env x := by
      simpa [OrigEvalWith, OrigEvalTerm, Function.update, hxy] using hay
    have hbU : insert a a ∈ U := hstep a (hU.subset_of_mem hx hay')
    refine ⟨insert a a, hbU, ?_⟩
    rw [origEvalWith_origAnd]
    constructor
    · simp [OrigEvalWith, OrigEvalTerm, Function.update, hxs, hxy, hys, hstepx a hay']
    · have hyU' : Function.update (Function.update env y a) s (insert a a) y ∈ U := by
        simpa [Function.update, hys] using haU
      have hsU' : Function.update (Function.update env y a) s (insert a a) s ∈ U := by
        simpa using hbU
      have heq' : Function.update (Function.update env y a) s (insert a a) s =
          insert (Function.update (Function.update env y a) s (insert a a) y)
            (Function.update (Function.update env y a) s (insert a a) y) := by
        simp [Function.update, hys]
      exact (origEvalWith_origSuccAt U uFn tFn
        (Function.update (Function.update env y a) s (insert a a)) y s z e hU
        hyU' hsU' hzy hzs hze hye).2 heq'
theorem origU_insert_mem (h : ∃ κ : Ordinal.{0}, TI κ) {α : Ordinal.{0}}
    (hα : α < leastTI h) : ∀ a ∈ origU h α, insert a a ∈ origU h α := by
  have hcard := inaccOrd_card_isInaccessible_all h α hα
  have hord := inaccOrd_card_ord_eq_all h α hα
  have hlim : Order.IsSuccLimit (inaccOrd h α) := by
    rw [← hord]
    exact Cardinal.isSuccLimit_ord (le_of_lt (Cardinal.isInaccessible_def.mp hcard).1)
  intro a ha
  have ha' : a ∈ ZFSet.vonNeumann (inaccOrd h α) := by simpa [origU] using ha
  have hsingle : ({a} : ZFSet.{0}) ∈ ZFSet.vonNeumann (inaccOrd h α) :=
    Grothendieck.singleton_mem hlim ha'
  have hunion : ({a} : ZFSet.{0}) ∪ a ∈ ZFSet.vonNeumann (inaccOrd h α) :=
    Grothendieck.union_mem hsingle ha'
  rw [← ZFSet.insert_eq] at hunion
  simpa [origU] using hunion
theorem omegaSet_inductive :
    (∅ : ZFSet.{0}) ∈ (Ordinal.omega0 : Ordinal.{0}).toZFSet ∧
      ∀ a ∈ (Ordinal.omega0 : Ordinal.{0}).toZFSet, insert a a ∈ (Ordinal.omega0 : Ordinal.{0}).toZFSet := by
  constructor
  · rw [Ordinal.mem_toZFSet_iff]
    exact ⟨0, Ordinal.omega0_pos, Ordinal.toZFSet_zero⟩
  · intro a ha
    rw [Ordinal.mem_toZFSet_iff] at ha
    rcases ha with ⟨b, hb, rfl⟩
    rw [← Ordinal.toZFSet_add_one, Ordinal.mem_toZFSet_iff]
    obtain ⟨n, rfl⟩ := Ordinal.lt_omega0.mp hb
    refine ⟨(n : Ordinal.{0}) + (1 : Ordinal.{0}), ?_, rfl⟩
    simpa [Nat.cast_add, Nat.cast_one] using Ordinal.natCast_lt_omega0 (n + 1)
theorem omegaSet_subset_of_inductive {x : ZFSet.{0}}
    (hx0 : (∅ : ZFSet.{0}) ∈ x) (hxstep : ∀ a ∈ x, insert a a ∈ x) :
    (Ordinal.omega0 : Ordinal.{0}).toZFSet ⊆ x := by
  intro y hy
  rw [Ordinal.mem_toZFSet_iff] at hy
  rcases hy with ⟨b, hb, rfl⟩
  rcases Ordinal.lt_omega0.mp hb with ⟨n, rfl⟩
  clear hb
  induction n with
  | zero =>
      simpa [Ordinal.toZFSet_zero] using hx0
  | succ n ih =>
      have hcast : ((n + 1 : ℕ) : Ordinal.{0}) = (n : Ordinal.{0}) + 1 := by
        rw [Nat.cast_add, Nat.cast_one]
      rw [hcast, Ordinal.toZFSet_add_one]
      exact hxstep _ ih
theorem omegaSet_mem_origU (h : ∃ κ : Ordinal.{0}, TI κ) {α : Ordinal.{0}}
    (hα : α < leastTI h) : (Ordinal.omega0 : Ordinal.{0}).toZFSet ∈ origU h α := by
  rw [origU, ZFSet.mem_vonNeumann, Ordinal.rank_toZFSet]
  exact Grothendieck.omega0_lt_of_card_inaccessible (inaccOrd_card_isInaccessible_all h α hα)
theorem origOmegaFormula_hasTheta : hasTheta origOmegaFormula = false := by
  simp [origOmegaFormula, origInductiveVar, origInductiveAt, origSuccAt, origEqVar,
    origForall, origIff, origAnd, origOr, hasTheta, hasThetaTerm]
theorem origOmegaFormula_freeVars : freeVars origOmegaFormula = ({0} : Finset ℕ) := by
  simp [origOmegaFormula, origInductiveVar, origInductiveAt, origSuccAt,
    freeVars, freeVarsTerm]
  decide
theorem origOmegaFormula_eval_iff (h : ∃ κ : Ordinal.{0}, TI κ) {α : Ordinal.{0}}
    (hα : α < leastTI h) (x : ZFSet.{0}) (hx : x ∈ origU h α) :
    OrigEvalFull h α origOmegaFormula (fun _ => x) ↔ x = Ordinal.omega0.toZFSet := by
  have hU : (origU h α).IsTransitive := ZFSet.isTransitive_vonNeumann (inaccOrd h α)
  have hstep := origU_insert_mem h hα
  have hInd : OrigEvalFull h α origInductiveVar (fun _ => x) ↔
      ((∅ : ZFSet.{0}) ∈ x ∧ ∀ a ∈ x, insert a a ∈ x) := by
    have hle := origEvalWith_origInductiveAt (origU h α) (origUFnAt h α)
      (origHenkinAt h α) (fun _ => x) 0 1 2 3 4 hU (by simpa using hx) hstep
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    simpa [OrigEvalFull, origInductiveVar] using hle
  have hFor : OrigEvalFull h α
        (origForall 1 (.imp (origInductiveAt 1 5 6 7 8) (origSubVar 0 1 2)))
        (fun _ => x) ↔
      ∀ z ∈ origU h α, ((∅ : ZFSet.{0}) ∈ z ∧ ∀ a ∈ z, insert a a ∈ z) → x ⊆ z := by
    rw [OrigEvalFull, origEvalWith_origForall]
    constructor
    · intro hres z hz
      have hend := hres z hz
      simp only [OrigEvalWith] at hend
      intro hIndz
      have hIndzE : OrigEvalWith (origU h α) (origUFnAt h α) (origHenkinAt h α)
          (origInductiveAt 1 5 6 7 8) (Function.update (fun _ : ℕ => x) 1 z) := by
        have hle := origEvalWith_origInductiveAt (origU h α) (origUFnAt h α)
          (origHenkinAt h α) (Function.update (fun _ : ℕ => x) 1 z) 1 5 6 7 8 hU
          (by simpa using hz) hstep
          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        exact hle.2 hIndz
      have hsub := hend hIndzE
      have hle := origEvalWith_origSubVar_subset (origU h α) (origUFnAt h α)
        (origHenkinAt h α) (Function.update (fun _ : ℕ => x) 1 z) 0 1 2 hU
        (by simpa [Function.update] using hx) (by decide) (by decide)
      exact hle.1 hsub
    · intro hres z hz
      simp only [OrigEvalWith]
      intro hIndz
      have hInd' : (∅ : ZFSet.{0}) ∈ z ∧ ∀ a ∈ z, insert a a ∈ z := by
        have hle := origEvalWith_origInductiveAt (origU h α) (origUFnAt h α)
          (origHenkinAt h α) (Function.update (fun _ : ℕ => x) 1 z) 1 5 6 7 8 hU
          (by simpa using hz) hstep
          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        exact hle.1 hIndz
      have hle := origEvalWith_origSubVar_subset (origU h α) (origUFnAt h α)
        (origHenkinAt h α) (Function.update (fun _ : ℕ => x) 1 z) 0 1 2 hU
        (by simpa [Function.update] using hx) (by decide) (by decide)
      exact hle.2 (hres z hz hInd')
  have hIndW : OrigEvalWith (origU h α) (origUFnAt h α) (origHenkinAt h α)
      origInductiveVar (fun _ => x) ↔
      ((∅ : ZFSet.{0}) ∈ x ∧ ∀ a ∈ x, insert a a ∈ x) := by
    simpa [OrigEvalFull] using hInd
  have hForW : OrigEvalWith (origU h α) (origUFnAt h α) (origHenkinAt h α)
      (origForall 1 (.imp (origInductiveAt 1 5 6 7 8) (origSubVar 0 1 2))) (fun _ => x) ↔
      ∀ z ∈ origU h α, ((∅ : ZFSet.{0}) ∈ z ∧ ∀ a ∈ z, insert a a ∈ z) → x ⊆ z := by
    simpa [OrigEvalFull] using hFor
  have hfull : OrigEvalFull h α origOmegaFormula (fun _ => x) ↔
      ((∅ : ZFSet.{0}) ∈ x ∧ ∀ a ∈ x, insert a a ∈ x) ∧
        ∀ z ∈ origU h α, ((∅ : ZFSet.{0}) ∈ z ∧ ∀ a ∈ z, insert a a ∈ z) → x ⊆ z := by
    unfold OrigEvalFull origOmegaFormula
    rw [origEvalWith_origAnd, hIndW, hForW]
  constructor
  · intro hE
    have hh := hfull.mp hE
    have hxsub : x ⊆ Ordinal.omega0.toZFSet :=
      hh.2 _ (omegaSet_mem_origU h hα) omegaSet_inductive
    have hωsub : Ordinal.omega0.toZFSet ⊆ x :=
      omegaSet_subset_of_inductive hh.1.1 hh.1.2
    apply ZFSet.ext
    intro y
    exact ⟨fun hy => hxsub hy, fun hy => hωsub hy⟩
  · intro hxω
    subst hxω
    rw [hfull]
    exact ⟨omegaSet_inductive,
      fun z hz hzI => omegaSet_subset_of_inductive hzI.1 hzI.2⟩
theorem origHenkinAt_omega_example (h : ∃ κ : Ordinal.{0}, TI κ) {α : Ordinal.{0}}
    (hα : α < leastTI h) :
    origHenkinAt h α (vnNat.{0} (origMetaCode origOmegaFormula)) =
      Ordinal.omega0.toZFSet := by
  rw [origHenkinAt_spec h α origOmegaFormula_hasTheta origOmegaFormula_freeVars]
  have hωU := omegaSet_mem_origU h hα
  have hωFull : OrigEvalFull h α origOmegaFormula (fun _ => Ordinal.omega0.toZFSet) :=
    (origOmegaFormula_eval_iff h hα _ hωU).2 rfl
  have hωWit : Ordinal.omega0.toZFSet ∈ witnessSet h α origOmegaFormula 0 :=
    ZFSet.mem_sep.mpr ⟨hωU, (evalFull_iff_witness h origOmegaFormula_hasTheta _).1 hωFull⟩
  have hchoice_mem := zfChoice_mem ⟨Ordinal.omega0.toZFSet, hωWit⟩
  have hchoiceU := (ZFSet.mem_sep.mp hchoice_mem).1
  have hchoiceEval := (ZFSet.mem_sep.mp hchoice_mem).2
  have hchoiceFull : OrigEvalFull h α origOmegaFormula (fun _ => zfChoice (witnessSet h α origOmegaFormula 0)) :=
    (evalFull_iff_witness h origOmegaFormula_hasTheta _).2 hchoiceEval
  exact (origOmegaFormula_eval_iff h hα _ hchoiceU).1 hchoiceFull
private theorem mem_vnNat_one (z : ZFSet.{0}) : z ∈ vnNat.{0} 1 ↔ z = ∅ := by
  rw [show (1 : ℕ) = 0 + 1 from rfl, vnNat_succ, vnNat_zero, ZFSet.mem_insert_iff]
  simp
private theorem mem_vnNat_two (z : ZFSet.{0}) :
    z ∈ vnNat.{0} 2 ↔ z = ∅ ∨ z = vnNat.{0} 1 := by
  rw [show (2 : ℕ) = 1 + 1 from rfl, vnNat_succ, ZFSet.mem_insert_iff, mem_vnNat_one]
  exact or_comm
/-- `x` has exactly the empty set as its unique member, i.e. `x = 1`. -/
def origNat1Var (i : ℕ) : OrigFormula :=
  origForall 1 (origIff (.mem (.var 1) (.var i)) (origEmptyVar 1 2))
/-- `x` has exactly the members `0` and `1`, i.e. `x = 2`. -/
def origNat2Var (i : ℕ) : OrigFormula :=
  origForall 3 (origIff (.mem (.var 3) (.var i))
    (origOr (origEmptyVar 3 4) (origNat1Var 3)))
private theorem origEvalWith_origNat1Var (U : ZFSet.{0})
    (uFn tFn : ZFSet.{0} → ZFSet.{0}) (env : ℕ → ZFSet.{0}) (i : ℕ)
    (hU : U.IsTransitive) (hx : env i ∈ U) (h0 : (∅ : ZFSet.{0}) ∈ U) (hi1 : i ≠ 1) :
    OrigEvalWith U uFn tFn (origNat1Var i) env ↔ env i = vnNat.{0} 1 := by
  unfold origNat1Var
  rw [origEvalWith_origForall]
  have hbody : ∀ z ∈ U, (OrigEvalWith U uFn tFn
      (origIff (.mem (.var 1) (.var i)) (origEmptyVar 1 2))
      (Function.update env 1 z) ↔ (z ∈ env i ↔ z = ∅)) := by
    intro z hz
    rw [origEvalWith_origIff]
    have h1 : OrigEvalWith U uFn tFn (.mem (.var 1) (.var i))
        (Function.update env 1 z) ↔ z ∈ env i := by
      simp [OrigEvalWith, OrigEvalTerm, Function.update, hi1]
    have h2 : OrigEvalWith U uFn tFn (origEmptyVar 1 2)
        (Function.update env 1 z) ↔ z = ∅ := by
      have := origEvalWith_origEmptyVar_eq U uFn tFn (Function.update env 1 z) 1 2 hU
        (by simpa using hz) (by decide)
      simpa [Function.update] using this
    rw [h1, h2]
  constructor
  · intro h
    apply ZFSet.ext
    intro z
    by_cases hz : z ∈ U
    · rw [mem_vnNat_one]
      exact (hbody z hz).mp (h z hz)
    · have hnotx : z ∉ env i := fun hz' => hz (hU.subset_of_mem hx hz')
      have hnotv : z ∉ vnNat.{0} 1 := by
        rw [mem_vnNat_one]
        intro hv
        exact hz (hv ▸ h0)
      simp [hnotx, hnotv]
  · intro hxeq z hz
    rw [hbody z hz, hxeq, mem_vnNat_one]
private theorem origEvalWith_origNat2Var (U : ZFSet.{0})
    (uFn tFn : ZFSet.{0} → ZFSet.{0}) (env : ℕ → ZFSet.{0}) (i : ℕ)
    (hU : U.IsTransitive) (hx : env i ∈ U) (h0 : (∅ : ZFSet.{0}) ∈ U)
    (h1U : vnNat.{0} 1 ∈ U) (hi3 : i ≠ 3) :
    OrigEvalWith U uFn tFn (origNat2Var i) env ↔ env i = vnNat.{0} 2 := by
  unfold origNat2Var
  rw [origEvalWith_origForall]
  have hbody : ∀ z ∈ U, (OrigEvalWith U uFn tFn
      (origIff (.mem (.var 3) (.var i))
        (origOr (origEmptyVar 3 4) (origNat1Var 3)))
      (Function.update env 3 z) ↔ (z ∈ env i ↔ z = ∅ ∨ z = vnNat.{0} 1)) := by
    intro z hz
    rw [origEvalWith_origIff, origEvalWith_origOr]
    have h1 : OrigEvalWith U uFn tFn (.mem (.var 3) (.var i))
        (Function.update env 3 z) ↔ z ∈ env i := by
      simp [OrigEvalWith, OrigEvalTerm, Function.update, hi3]
    have h2a : OrigEvalWith U uFn tFn (origEmptyVar 3 4)
        (Function.update env 3 z) ↔ z = ∅ := by
      have := origEvalWith_origEmptyVar_eq U uFn tFn (Function.update env 3 z) 3 4 hU
        (by simpa using hz) (by decide)
      simpa [Function.update] using this
    have h2b : OrigEvalWith U uFn tFn (origNat1Var 3)
        (Function.update env 3 z) ↔ z = vnNat.{0} 1 := by
      have := origEvalWith_origNat1Var U uFn tFn (Function.update env 3 z) 3 hU
        (by simpa using hz) h0 (by decide)
      simpa [Function.update] using this
    rw [h1, h2a, h2b]
  constructor
  · intro h
    apply ZFSet.ext
    intro z
    by_cases hz : z ∈ U
    · rw [mem_vnNat_two]
      exact (hbody z hz).mp (h z hz)
    · have hnotx : z ∉ env i := fun hz' => hz (hU.subset_of_mem hx hz')
      have hnotv : z ∉ vnNat.{0} 2 := by
        rw [mem_vnNat_two]
        rintro (rfl | rfl)
        · exact hz h0
        · exact hz h1U
      simp [hnotx, hnotv]
  · intro hxeq z hz
    rw [hbody z hz, hxeq, mem_vnNat_two]
/-- The three-line level probe: a set of the shape `U(∅)` exists. -/
def origHasU0 : OrigFormula :=
  .ex 2 (origAnd (origEmptyVar 2 3) (.ex 1 (.mem (.var 1) (.univ (.var 2)))))
private theorem origHasU0_eval_iff (U : ZFSet.{0}) (uFn tFn : ZFSet.{0} → ZFSet.{0})
    (env : ℕ → ZFSet.{0}) (hU : U.IsTransitive) (h0 : (∅ : ZFSet.{0}) ∈ U) :
    OrigEvalWith U uFn tFn origHasU0 env ↔ ∃ y ∈ U, y ∈ uFn ∅ := by
  unfold origHasU0
  simp only [OrigEvalWith]
  constructor
  · rintro ⟨x, hxU, hbody⟩
    rw [origEvalWith_origAnd] at hbody
    rcases hbody with ⟨hempty, hex⟩
    have hxeq : x = ∅ := by
      have := (origEvalWith_origEmptyVar_eq U uFn tFn (Function.update env 2 x) 2 3 hU
        (by simpa using hxU) (by decide)).1 hempty
      simpa [Function.update] using this
    subst hxeq
    simp only [OrigEvalWith] at hex
    rcases hex with ⟨y, hyU, hy⟩
    exact ⟨y, hyU, by simpa [OrigEvalWith, OrigEvalTerm, Function.update] using hy⟩
  · rintro ⟨y, hyU, hy⟩
    refine ⟨∅, h0, ?_⟩
    rw [origEvalWith_origAnd]
    constructor
    · have := (origEvalWith_origEmptyVar_eq U uFn tFn (Function.update env 2 ∅) 2 3 hU
        (by simpa using h0) (by decide)).2 (by simp [Function.update])
      simpa [Function.update] using this
    · simp only [OrigEvalWith]
      exact ⟨y, hyU, by simpa [OrigEvalWith, OrigEvalTerm, Function.update] using hy⟩
private theorem empty_mem_origU (h : ∃ κ : Ordinal.{0}, TI κ) {α : Ordinal.{0}}
    (hα : α < leastTI h) : (∅ : ZFSet.{0}) ∈ origU h α :=
  Grothendieck.empty_mem (inaccOrd_card_isInaccessible_all h α hα)
private theorem one_lt_leastTI (h : ∃ κ : Ordinal.{0}, TI κ) :
    (1 : Ordinal.{0}) < leastTI h :=
  lt_trans Ordinal.one_lt_omega0 (TI.omega0_lt (leastTI_spec h))
private theorem univFnFull_empty (h : ∃ κ : Ordinal.{0}, TI κ) :
    univFnFull h ∅ = origU h 0 := by
  have hz : Ordinal.toZFSet (0 : Ordinal.{0}) = ∅ := Ordinal.toZFSet_zero
  rw [← hz, univFnFull_toZFSet_ord]
  rfl
@[simp] private theorem origUFnAt_zero_empty (h : ∃ κ : Ordinal.{0}, TI κ) :
    origUFnAt h 0 ∅ = ∅ := by
  unfold origUFnAt
  rw [univFnFull_empty]
  have hnot : origU h 0 ∉ origU h 0 := by
    rw [origU, ZFSet.mem_vonNeumann, ZFSet.rank_vonNeumann]
    exact lt_irrefl _
  rw [ite_eq_right hnot]
@[simp] private theorem origUFnAt_one_empty (h : ∃ κ : Ordinal.{0}, TI κ) :
    origUFnAt h 1 ∅ = origU h 0 := by
  unfold origUFnAt
  rw [univFnFull_empty]
  have hlt : inaccOrd h 0 < inaccOrd h 1 :=
    inaccOrd_strictMono_all h (by exact zero_lt_one) (one_lt_leastTI h)
  have hmem : origU h 0 ∈ origU h 1 := by
    rw [origU, origU, ZFSet.mem_vonNeumann, ZFSet.rank_vonNeumann]
    exact hlt
  rw [ite_eq_left hmem]
private theorem origHasU0_false_zero (h : ∃ κ : Ordinal.{0}, TI κ)
    (tFn : ZFSet.{0} → ZFSet.{0}) (env : ℕ → ZFSet.{0}) :
    ¬ OrigEvalWith (origU h 0) (origUFnAt h 0) tFn origHasU0 env := by
  have hU : (origU h 0).IsTransitive := ZFSet.isTransitive_vonNeumann (inaccOrd h 0)
  rw [origHasU0_eval_iff _ _ _ _ hU (empty_mem_origU h (leastTI_pos h))]
  rintro ⟨y, hyU, hy⟩
  rw [origUFnAt_zero_empty] at hy
  exact ZFSet.notMem_empty y hy
private theorem origHasU0_true_one (h : ∃ κ : Ordinal.{0}, TI κ)
    (tFn : ZFSet.{0} → ZFSet.{0}) (env : ℕ → ZFSet.{0}) :
    OrigEvalWith (origU h 1) (origUFnAt h 1) tFn origHasU0 env := by
  have hU : (origU h 1).IsTransitive := ZFSet.isTransitive_vonNeumann (inaccOrd h 1)
  rw [origHasU0_eval_iff _ _ _ _ hU (empty_mem_origU h (one_lt_leastTI h))]
  refine ⟨∅, empty_mem_origU h (one_lt_leastTI h), ?_⟩
  rw [origUFnAt_one_empty]
  exact empty_mem_origU h (leastTI_pos h)
/-- The level separator: `x₀ = 1` at level `0` and `x₀ = 2` at level `1`. -/
def origLevelSepFormula : OrigFormula :=
  origOr (origAnd (.neg origHasU0) (origNat1Var 0))
    (origAnd origHasU0 (origNat2Var 0))
theorem origLevelSepFormula_hasTheta : hasTheta origLevelSepFormula = false := by
  simp [origLevelSepFormula, origHasU0, origNat1Var, origNat2Var, origEmptyVar,
    origForall, origIff, origAnd, origOr, hasTheta, hasThetaTerm]
theorem origLevelSepFormula_freeVars : freeVars origLevelSepFormula = ({0} : Finset ℕ) := by
  simp [origLevelSepFormula, origHasU0, origNat1Var, origNat2Var, freeVars, freeVarsTerm]
private theorem origLevelSepFormula_eval_zero (h : ∃ κ : Ordinal.{0}, TI κ)
    (x : ZFSet.{0}) (hx : x ∈ origU h 0) :
    OrigEvalFull h 0 origLevelSepFormula (fun _ => x) ↔ x = vnNat.{0} 1 := by
  have hU : (origU h 0).IsTransitive := ZFSet.isTransitive_vonNeumann (inaccOrd h 0)
  have h0 := empty_mem_origU h (leastTI_pos h)
  have hfalse := origHasU0_false_zero h (origHenkinAt h 0) (fun _ => x)
  have hA : OrigEvalWith (origU h 0) (origUFnAt h 0) (origHenkinAt h 0)
      (origAnd (.neg origHasU0) (origNat1Var 0)) (fun _ => x) ↔
        OrigEvalWith (origU h 0) (origUFnAt h 0) (origHenkinAt h 0) (origNat1Var 0) (fun _ => x) := by
    rw [origEvalWith_origAnd]
    simp only [OrigEvalWith]
    simp [hfalse]
  have hB : ¬ OrigEvalWith (origU h 0) (origUFnAt h 0) (origHenkinAt h 0)
      (origAnd origHasU0 (origNat2Var 0)) (fun _ => x) := by
    intro h'
    rw [origEvalWith_origAnd] at h'
    exact hfalse h'.1
  have hBf : OrigEvalWith (origU h 0) (origUFnAt h 0) (origHenkinAt h 0)
      (origAnd origHasU0 (origNat2Var 0)) (fun _ => x) ↔ False := ⟨hB, False.elim⟩
  rw [OrigEvalFull, origLevelSepFormula, origEvalWith_origOr, hA, hBf]
  simp only [or_false]
  exact origEvalWith_origNat1Var (origU h 0) (origUFnAt h 0) (origHenkinAt h 0)
    (fun _ => x) 0 hU (by simpa using hx) h0 (by decide)
private theorem vnNat_one_mem_origU_zero (h : ∃ κ : Ordinal.{0}, TI κ) :
    vnNat.{0} 1 ∈ origU h 0 := by
  have h0 := empty_mem_origU h (leastTI_pos h)
  have h := origU_insert_mem h (leastTI_pos h) ∅ h0
  have h1 : vnNat.{0} 1 = insert (∅ : ZFSet.{0}) ∅ := by
    simpa [vnNat_zero] using vnNat_succ 0
  rw [h1]
  exact h
private theorem vnNat_one_mem_origU_one (h : ∃ κ : Ordinal.{0}, TI κ) :
    vnNat.{0} 1 ∈ origU h 1 := by
  have h0 := empty_mem_origU h (one_lt_leastTI h)
  have h := origU_insert_mem h (one_lt_leastTI h) ∅ h0
  have h1 : vnNat.{0} 1 = insert (∅ : ZFSet.{0}) ∅ := by
    simpa [vnNat_zero] using vnNat_succ 0
  rw [h1]
  exact h
private theorem vnNat_two_mem_origU_one (h : ∃ κ : Ordinal.{0}, TI κ) :
    vnNat.{0} 2 ∈ origU h 1 := by
  have h1 := vnNat_one_mem_origU_one h
  have h := origU_insert_mem h (one_lt_leastTI h) (vnNat.{0} 1) h1
  have h2 : vnNat.{0} 2 = insert (vnNat.{0} 1) (vnNat.{0} 1) := by
    simpa using vnNat_succ 1
  rw [h2]
  exact h
private theorem origLevelSepFormula_eval_one (h : ∃ κ : Ordinal.{0}, TI κ)
    (x : ZFSet.{0}) (hx : x ∈ origU h 1) :
    OrigEvalFull h 1 origLevelSepFormula (fun _ => x) ↔ x = vnNat.{0} 2 := by
  have hU : (origU h 1).IsTransitive := ZFSet.isTransitive_vonNeumann (inaccOrd h 1)
  have h0 := empty_mem_origU h (one_lt_leastTI h)
  have h1U := vnNat_one_mem_origU_one h
  have htrue := origHasU0_true_one h (origHenkinAt h 1) (fun _ => x)
  have hA : ¬ OrigEvalWith (origU h 1) (origUFnAt h 1) (origHenkinAt h 1)
      (origAnd (.neg origHasU0) (origNat1Var 0)) (fun _ => x) := by
    intro h'
    rw [origEvalWith_origAnd] at h'
    simp only [OrigEvalWith] at h'
    exact h'.1 htrue
  have hB : OrigEvalWith (origU h 1) (origUFnAt h 1) (origHenkinAt h 1)
      (origAnd origHasU0 (origNat2Var 0)) (fun _ => x) ↔
        OrigEvalWith (origU h 1) (origUFnAt h 1) (origHenkinAt h 1) (origNat2Var 0) (fun _ => x) := by
    rw [origEvalWith_origAnd]
    simp [htrue]
  have hAf : OrigEvalWith (origU h 1) (origUFnAt h 1) (origHenkinAt h 1)
      (origAnd (.neg origHasU0) (origNat1Var 0)) (fun _ => x) ↔ False := ⟨hA, False.elim⟩
  rw [OrigEvalFull, origLevelSepFormula, origEvalWith_origOr, hB, hAf]
  simp only [false_or]
  exact origEvalWith_origNat2Var (origU h 1) (origUFnAt h 1) (origHenkinAt h 1)
    (fun _ => x) 0 hU (by simpa using hx) h0 h1U (by decide)
theorem origHenkinAt_level_dependent_example (h : ∃ κ : Ordinal.{0}, TI κ) :
    origHenkinAt h 0 (vnNat.{0} (origMetaCode origLevelSepFormula)) = vnNat.{0} 1 ∧
      origHenkinAt h 1 (vnNat.{0} (origMetaCode origLevelSepFormula)) = vnNat.{0} 2 := by
  constructor
  · rw [origHenkinAt_spec h 0 origLevelSepFormula_hasTheta origLevelSepFormula_freeVars]
    have h1U := vnNat_one_mem_origU_zero h
    have hEval : OrigEvalFull h 0 origLevelSepFormula (fun _ => vnNat.{0} 1) :=
      (origLevelSepFormula_eval_zero h _ h1U).2 rfl
    have hWit : vnNat.{0} 1 ∈ witnessSet h 0 origLevelSepFormula 0 :=
      ZFSet.mem_sep.mpr ⟨h1U, (evalFull_iff_witness h origLevelSepFormula_hasTheta _).1 hEval⟩
    have hmem := zfChoice_mem ⟨vnNat.{0} 1, hWit⟩
    have hchoiceU := (ZFSet.mem_sep.mp hmem).1
    have hchoiceEval := (ZFSet.mem_sep.mp hmem).2
    have hchoiceFull : OrigEvalFull h 0 origLevelSepFormula
        (fun _ => zfChoice (witnessSet h 0 origLevelSepFormula 0)) :=
      (evalFull_iff_witness h origLevelSepFormula_hasTheta _).2 hchoiceEval
    exact (origLevelSepFormula_eval_zero h _ hchoiceU).1 hchoiceFull
  · rw [origHenkinAt_spec h 1 origLevelSepFormula_hasTheta origLevelSepFormula_freeVars]
    have h2U := vnNat_two_mem_origU_one h
    have hEval : OrigEvalFull h 1 origLevelSepFormula (fun _ => vnNat.{0} 2) :=
      (origLevelSepFormula_eval_one h _ h2U).2 rfl
    have hWit : vnNat.{0} 2 ∈ witnessSet h 1 origLevelSepFormula 0 :=
      ZFSet.mem_sep.mpr ⟨h2U, (evalFull_iff_witness h origLevelSepFormula_hasTheta _).1 hEval⟩
    have hmem := zfChoice_mem ⟨vnNat.{0} 2, hWit⟩
    have hchoiceU := (ZFSet.mem_sep.mp hmem).1
    have hchoiceEval := (ZFSet.mem_sep.mp hmem).2
    have hchoiceFull : OrigEvalFull h 1 origLevelSepFormula
        (fun _ => zfChoice (witnessSet h 1 origLevelSepFormula 0)) :=
      (evalFull_iff_witness h origLevelSepFormula_hasTheta _).2 hchoiceEval
    exact (origLevelSepFormula_eval_one h _ hchoiceU).1 hchoiceFull
/-- Membership in a singleton, stated inside `U`. -/
def origSingletonAt (z a : ℕ) : OrigFormula :=
  origForall 21 (origIff (.mem (.var 21) (.var z)) (origEqVar 21 a 22))
/-- Membership in an unordered pair, stated inside `U`. -/
def origDoubletonAt (z a b : ℕ) : OrigFormula :=
  origForall 21 (origIff (.mem (.var 21) (.var z))
    (origOr (origEqVar 21 a 22) (origEqVar 21 b 22)))
/-- `p` is the Kuratowski pair of `a` and `b`, stated inside `U`. -/
def origPairAt (p a b : ℕ) : OrigFormula :=
  origForall 20 (origIff (.mem (.var 20) (.var p))
    (origOr (origSingletonAt 20 a) (origDoubletonAt 20 a b)))
/-- The relation membership `(a,b) ∈ R`, with the pair witnessed inside `U`. -/
def origRelMemb (R a b : ℕ) : OrigFormula :=
  .ex 19 (origAnd (.mem (.var 19) (.var R)) (origPairAt 19 a b))
private theorem origEvalWith_origSingletonAt (U : ZFSet.{0})
    (uFn tFn : ZFSet.{0} → ZFSet.{0}) (env : ℕ → ZFSet.{0}) (z a : ℕ)
    (hU : U.IsTransitive) (hz : env z ∈ U) (ha : env a ∈ U)
    (hz21 : z ≠ 21) (ha21 : a ≠ 21) (ha22 : a ≠ 22) :
    OrigEvalWith U uFn tFn (origSingletonAt z a) env ↔ env z = ({env a} : ZFSet.{0}) := by
  unfold origSingletonAt
  rw [origEvalWith_origForall]
  have hbody : ∀ y ∈ U, (OrigEvalWith U uFn tFn
      (origIff (.mem (.var 21) (.var z)) (origEqVar 21 a 22))
      (Function.update env 21 y) ↔ (y ∈ env z ↔ y = env a)) := by
    intro y hy
    rw [origEvalWith_origIff]
    have h1 : OrigEvalWith U uFn tFn (.mem (.var 21) (.var z))
        (Function.update env 21 y) ↔ y ∈ env z := by
      simp [OrigEvalWith, OrigEvalTerm, Function.update, hz21]
    have h2 : OrigEvalWith U uFn tFn (origEqVar 21 a 22)
        (Function.update env 21 y) ↔ y = env a := by
      have hzU : Function.update env 21 y 21 ∈ U := by simpa using hy
      have haU : Function.update env 21 y a ∈ U := by
        simpa [Function.update, ha21] using ha
      have := origEvalWith_origEqVar_eq U uFn tFn (Function.update env 21 y) 21 a 22 hU
        hzU haU (by decide) ha22
      simpa [Function.update, ha21] using this
    rw [h1, h2]
  constructor
  · intro h
    apply ZFSet.ext
    intro y
    by_cases hy : y ∈ U
    · rw [ZFSet.mem_singleton]
      exact (hbody y hy).mp (h y hy)
    · have hnotz : y ∉ env z := fun h' => hy (hU.subset_of_mem hz h')
      have hnoth : y ∉ ({env a} : ZFSet.{0}) := by
        rw [ZFSet.mem_singleton]
        intro heq
        exact hy (heq ▸ ha)
      simp [hnotz, hnoth]
  · intro heq y hy
    rw [hbody y hy, heq, ZFSet.mem_singleton]
private theorem origEvalWith_origDoubletonAt (U : ZFSet.{0})
    (uFn tFn : ZFSet.{0} → ZFSet.{0}) (env : ℕ → ZFSet.{0}) (z a b : ℕ)
    (hU : U.IsTransitive) (hz : env z ∈ U) (ha : env a ∈ U) (hb : env b ∈ U)
    (hz21 : z ≠ 21) (ha21 : a ≠ 21) (hb21 : b ≠ 21)
    (ha22 : a ≠ 22) (hb22 : b ≠ 22) :
    OrigEvalWith U uFn tFn (origDoubletonAt z a b) env ↔
      env z = ({env a, env b} : ZFSet.{0}) := by
  unfold origDoubletonAt
  rw [origEvalWith_origForall]
  have hbody : ∀ y ∈ U, (OrigEvalWith U uFn tFn
      (origIff (.mem (.var 21) (.var z))
        (origOr (origEqVar 21 a 22) (origEqVar 21 b 22)))
      (Function.update env 21 y) ↔ (y ∈ env z ↔ y = env a ∨ y = env b)) := by
    intro y hy
    rw [origEvalWith_origIff, origEvalWith_origOr]
    have h1 : OrigEvalWith U uFn tFn (.mem (.var 21) (.var z))
        (Function.update env 21 y) ↔ y ∈ env z := by
      simp [OrigEvalWith, OrigEvalTerm, Function.update, hz21]
    have h2a : OrigEvalWith U uFn tFn (origEqVar 21 a 22)
        (Function.update env 21 y) ↔ y = env a := by
      have hzU : Function.update env 21 y 21 ∈ U := by simpa using hy
      have haU : Function.update env 21 y a ∈ U := by simpa [Function.update, ha21] using ha
      have := origEvalWith_origEqVar_eq U uFn tFn (Function.update env 21 y) 21 a 22 hU
        hzU haU (by decide) ha22
      simpa [Function.update, ha21] using this
    have h2b : OrigEvalWith U uFn tFn (origEqVar 21 b 22)
        (Function.update env 21 y) ↔ y = env b := by
      have hzU : Function.update env 21 y 21 ∈ U := by simpa using hy
      have hbU : Function.update env 21 y b ∈ U := by simpa [Function.update, hb21] using hb
      have := origEvalWith_origEqVar_eq U uFn tFn (Function.update env 21 y) 21 b 22 hU
        hzU hbU (by decide) hb22
      simpa [Function.update, hb21] using this
    rw [h1, h2a, h2b]
  constructor
  · intro h
    apply ZFSet.ext
    intro y
    by_cases hy : y ∈ U
    · rw [ZFSet.mem_pair]
      exact (hbody y hy).mp (h y hy)
    · have hnotz : y ∉ env z := fun h' => hy (hU.subset_of_mem hz h')
      have hnoth : y ∉ ({env a, env b} : ZFSet.{0}) := by
        rw [ZFSet.mem_pair]
        rintro (rfl | rfl)
        · exact hy ha
        · exact hy hb
      simp [hnotz, hnoth]
  · intro heq y hy
    rw [hbody y hy, heq, ZFSet.mem_pair]
private theorem origEvalWith_origPairAt (U : ZFSet.{0})
    (uFn tFn : ZFSet.{0} → ZFSet.{0}) (env : ℕ → ZFSet.{0}) (p a b : ℕ)
    (hU : U.IsTransitive) (hp : env p ∈ U) (ha : env a ∈ U) (hb : env b ∈ U)
    (hp20 : p ≠ 20) (ha20 : a ≠ 20) (hb20 : b ≠ 20)
    (ha21 : a ≠ 21) (hb21 : b ≠ 21) (ha22 : a ≠ 22) (hb22 : b ≠ 22)
    (hsing : ({env a} : ZFSet.{0}) ∈ U) (hdouble : ({env a, env b} : ZFSet.{0}) ∈ U) :
    OrigEvalWith U uFn tFn (origPairAt p a b) env ↔
      env p = ZFSet.pair (env a) (env b) := by
  unfold origPairAt
  rw [origEvalWith_origForall]
  have hbody : ∀ z ∈ U, (OrigEvalWith U uFn tFn
      (origIff (.mem (.var 20) (.var p))
        (origOr (origSingletonAt 20 a) (origDoubletonAt 20 a b)))
      (Function.update env 20 z) ↔ (z ∈ env p ↔ z = {env a} ∨ z = {env a, env b})) := by
    intro z hz
    rw [origEvalWith_origIff, origEvalWith_origOr]
    have h1 : OrigEvalWith U uFn tFn (.mem (.var 20) (.var p))
        (Function.update env 20 z) ↔ z ∈ env p := by
      simp [OrigEvalWith, OrigEvalTerm, Function.update, hp20]
    have h2a : OrigEvalWith U uFn tFn (origSingletonAt 20 a)
        (Function.update env 20 z) ↔ z = {env a} := by
      have hzU : Function.update env 20 z 20 ∈ U := by simpa using hz
      have haU : Function.update env 20 z a ∈ U := by simpa [Function.update, ha20] using ha
      have := origEvalWith_origSingletonAt U uFn tFn (Function.update env 20 z) 20 a hU
        hzU haU (by decide) ha21 ha22
      simpa [Function.update, ha20] using this
    have h2b : OrigEvalWith U uFn tFn (origDoubletonAt 20 a b)
        (Function.update env 20 z) ↔ z = {env a, env b} := by
      have hzU : Function.update env 20 z 20 ∈ U := by simpa using hz
      have haU : Function.update env 20 z a ∈ U := by simpa [Function.update, ha20] using ha
      have hbU : Function.update env 20 z b ∈ U := by simpa [Function.update, hb20] using hb
      have := origEvalWith_origDoubletonAt U uFn tFn (Function.update env 20 z) 20 a b hU
        hzU haU hbU (by decide) ha21 hb21 ha22 hb22
      simpa [Function.update, ha20, hb20] using this
    rw [h1, h2a, h2b]
  have hpairmem : ∀ z, z ∈ ZFSet.pair (env a) (env b) ↔
      z = {env a} ∨ z = {env a, env b} := by
    intro z
    simp [ZFSet.pair, ZFSet.mem_pair]
  constructor
  · intro h
    apply ZFSet.ext
    intro z
    by_cases hz : z ∈ U
    · rw [hpairmem]
      exact (hbody z hz).mp (h z hz)
    · have hnotp : z ∉ env p := fun h' => hz (hU.subset_of_mem hp h')
      have hnoth : z ∉ ZFSet.pair (env a) (env b) := by
        rw [hpairmem]
        rintro (rfl | rfl)
        · exact hz hsing
        · exact hz hdouble
      simp [hnotp, hnoth]
  · intro heq z hz
    rw [hbody z hz, heq, hpairmem]
private theorem origEvalWith_origRelMemb (U : ZFSet.{0})
    (uFn tFn : ZFSet.{0} → ZFSet.{0}) (env : ℕ → ZFSet.{0}) (R a b : ℕ)
    (hU : U.IsTransitive) (_hR : env R ∈ U) (ha : env a ∈ U) (hb : env b ∈ U)
    (hR19 : R ≠ 19) (ha19 : a ≠ 19) (hb19 : b ≠ 19)
    (ha20 : a ≠ 20) (hb20 : b ≠ 20) (ha21 : a ≠ 21) (hb21 : b ≠ 21)
    (ha22 : a ≠ 22) (hb22 : b ≠ 22)
    (hsing : ({env a} : ZFSet.{0}) ∈ U) (hdouble : ({env a, env b} : ZFSet.{0}) ∈ U)
    (hpairU : ZFSet.pair (env a) (env b) ∈ U) :
    OrigEvalWith U uFn tFn (origRelMemb R a b) env ↔
      ZFSet.pair (env a) (env b) ∈ env R := by
  unfold origRelMemb
  simp only [OrigEvalWith, origEvalWith_origAnd]
  constructor
  · rintro ⟨p, hpU, hpR, hpairEval⟩
    have hpeq : p = ZFSet.pair (env a) (env b) := by
      have ha' : Function.update env 19 p a ∈ U := by simpa [Function.update, ha19] using ha
      have hb' : Function.update env 19 p b ∈ U := by simpa [Function.update, hb19] using hb
      have hsing' : ({Function.update env 19 p a} : ZFSet.{0}) ∈ U := by
        simpa [Function.update, ha19] using hsing
      have hdouble' : ({Function.update env 19 p a, Function.update env 19 p b} : ZFSet.{0}) ∈ U := by
        simpa [Function.update, ha19, hb19] using hdouble
      have := (origEvalWith_origPairAt U uFn tFn (Function.update env 19 p) 19 a b hU
        (by simpa using hpU) ha' hb' (by decide) ha20 hb20 ha21 hb21 ha22 hb22 hsing' hdouble').1 hpairEval
      simpa [Function.update, ha19, hb19] using this
    have hpR' : p ∈ env R := by simpa [OrigEvalTerm, Function.update, hR19] using hpR
    exact hpeq ▸ hpR'
  · intro hpR
    refine ⟨ZFSet.pair (env a) (env b), hpairU, ?_, ?_⟩
    · simpa [OrigEvalTerm, Function.update, hR19] using hpR
    · have ha' : Function.update env 19 (ZFSet.pair (env a) (env b)) a ∈ U := by
        simpa [Function.update, ha19] using ha
      have hb' : Function.update env 19 (ZFSet.pair (env a) (env b)) b ∈ U := by
        simpa [Function.update, hb19] using hb
      have hsing' : ({Function.update env 19 (ZFSet.pair (env a) (env b)) a} : ZFSet.{0}) ∈ U := by
        simpa [Function.update, ha19] using hsing
      have hdouble' : ({Function.update env 19 (ZFSet.pair (env a) (env b)) a,
          Function.update env 19 (ZFSet.pair (env a) (env b)) b} : ZFSet.{0}) ∈ U := by
        simpa [Function.update, ha19, hb19] using hdouble
      exact (origEvalWith_origPairAt U uFn tFn
        (Function.update env 19 (ZFSet.pair (env a) (env b))) 19 a b hU
        (by simpa using hpairU) ha' hb' (by decide) ha20 hb20 ha21 hb21 ha22 hb22
        hsing' hdouble').2 (by simp [Function.update, ha19, hb19])
private theorem origU_one_isSuccLimit (h : ∃ κ : Ordinal.{0}, TI κ) :
    Order.IsSuccLimit (inaccOrd h 1) := by
  have hcard := inaccOrd_card_isInaccessible_all h 1 (one_lt_leastTI h)
  have hord := inaccOrd_card_ord_eq_all h 1 (one_lt_leastTI h)
  rw [← hord]
  exact Cardinal.isSuccLimit_ord (le_of_lt (Cardinal.isInaccessible_def.mp hcard).1)
private theorem origU_one_singleton_mem (h : ∃ κ : Ordinal.{0}, TI κ) {x : ZFSet.{0}}
    (hx : x ∈ origU h 1) : ({x} : ZFSet.{0}) ∈ origU h 1 :=
  Grothendieck.singleton_mem (origU_one_isSuccLimit h) hx
private theorem origU_one_pair_mem (h : ∃ κ : Ordinal.{0}, TI κ) {x y : ZFSet.{0}}
    (hx : x ∈ origU h 1) (hy : y ∈ origU h 1) :
    ({x, y} : ZFSet.{0}) ∈ origU h 1 :=
  Grothendieck.pair_mem (origU_one_isSuccLimit h) hx hy
private theorem origU_zero_mem_origU_one (h : ∃ κ : Ordinal.{0}, TI κ) :
    origU h 0 ∈ origU h 1 := by
  rw [origU, origU, ZFSet.mem_vonNeumann, ZFSet.rank_vonNeumann]
  exact inaccOrd_strictMono_all h (by exact zero_lt_one) (one_lt_leastTI h)
private theorem origU_one_kpair_mem (h : ∃ κ : Ordinal.{0}, TI κ) {a b : ZFSet.{0}}
    (ha : a ∈ origU h 1) (hb : b ∈ origU h 1) : ZFSet.pair a b ∈ origU h 1 := by
  rw [ZFSet.pair]
  exact origU_one_pair_mem h (origU_one_singleton_mem h ha) (origU_one_pair_mem h ha hb)
def origWOUPairF : OrigFormula :=
  origForall 1 (.imp (.mem (.var 1) (.var 0))
    (.ex 2 (origAnd (.mem (.var 2) (.univ (.const 0)))
      (.ex 3 (origAnd (.mem (.var 3) (.univ (.const 0))) (origPairAt 1 2 3))))))
def origWOUIrreflF : OrigFormula :=
  origForall 1 (.imp (.mem (.var 1) (.univ (.const 0)))
    (.neg (origRelMemb 0 1 1)))
def origWOUTransF : OrigFormula :=
  origForall 1 (.imp (.mem (.var 1) (.univ (.const 0)))
    (origForall 2 (.imp (.mem (.var 2) (.univ (.const 0)))
      (origForall 3 (.imp (.mem (.var 3) (.univ (.const 0)))
        (.imp (origAnd (origRelMemb 0 1 2) (origRelMemb 0 2 3))
          (origRelMemb 0 1 3)))))))
def origWOULinearF : OrigFormula :=
  origForall 1 (.imp (.mem (.var 1) (.univ (.const 0)))
    (origForall 2 (.imp (.mem (.var 2) (.univ (.const 0)))
      (.imp (.neg (origEqVar 1 2 3))
        (origOr (origRelMemb 0 1 2) (origRelMemb 0 2 1))))))
def origWOUWellF : OrigFormula :=
  origForall 1 (.imp
    (origAnd
      (origForall 2 (.imp (.mem (.var 2) (.var 1)) (.mem (.var 2) (.univ (.const 0)))))
      (.ex 3 (.mem (.var 3) (.var 1))))
    (.ex 4 (origAnd (.mem (.var 4) (.var 1))
      (origForall 5 (.imp (.mem (.var 5) (.var 1)) (.neg (origRelMemb 0 5 4)))))))
/-- The formula saying that `x₀` is a strict well-ordering of `origU h 0`. -/
def origWOU0Formula : OrigFormula :=
  origAnd origWOUPairF (origAnd origWOUIrreflF
    (origAnd origWOUTransF (origAnd origWOULinearF origWOUWellF)))
@[simp] private theorem origEvalTerm_univ_const_zero (h : ∃ κ : Ordinal.{0}, TI κ)
    (tFn : ZFSet.{0} → ZFSet.{0}) (env : ℕ → ZFSet.{0}) :
    OrigEvalTerm (origU h 1) (origUFnAt h 1) tFn env (.univ (.const 0)) = origU h 0 := by
  simp [OrigEvalTerm, origUFnAt_one_empty]
/-- A set-theoretic strict well-order relation on a carrier set `U`. -/
def IsStrictWellOrderOn (R U : ZFSet.{0}) : Prop :=
  (∀ p ∈ R, ∃ a ∈ U, ∃ b ∈ U, p = ZFSet.pair a b) ∧
  (∀ a ∈ U, ZFSet.pair a a ∉ R) ∧
  (∀ a ∈ U, ∀ b ∈ U, ∀ c ∈ U,
      ZFSet.pair a b ∈ R → ZFSet.pair b c ∈ R → ZFSet.pair a c ∈ R) ∧
  (∀ a ∈ U, ∀ b ∈ U, a ≠ b → ZFSet.pair a b ∈ R ∨ ZFSet.pair b a ∈ R) ∧
  (∀ A : ZFSet.{0}, A ⊆ U → (∃ a, a ∈ A) → ∃ a ∈ A, ∀ b ∈ A, ZFSet.pair b a ∉ R)
private theorem origEvalWith_wouPair (h : ∃ κ : Ordinal.{0}, TI κ)
    (tFn : ZFSet.{0} → ZFSet.{0}) (env : ℕ → ZFSet.{0}) (hR : env 0 ∈ origU h 1) :
    OrigEvalWith (origU h 1) (origUFnAt h 1) tFn origWOUPairF env ↔
      ∀ p ∈ env 0, ∃ a ∈ origU h 0, ∃ b ∈ origU h 0, p = ZFSet.pair a b := by
  unfold origWOUPairF
  rw [origEvalWith_origForall]
  constructor
  · intro hall p hp
    have hU : (origU h 1).IsTransitive := ZFSet.isTransitive_vonNeumann (inaccOrd h 1)
    have hpU : p ∈ origU h 1 := hU.subset_of_mem hR hp
    have hb := hall p hpU
    simp only [OrigEvalWith, origEvalWith_origAnd, origEvalTerm_univ_const_zero] at hb
    have hmem : OrigEvalWith (origU h 1) (origUFnAt h 1) tFn (.mem (.var 1) (.var 0))
        (Function.update env 1 p) := by
      simpa [OrigEvalWith, OrigEvalTerm, Function.update] using hp
    have hx := hb hmem
    rcases hx with ⟨a, haU, ha0, b, hbU, hb0, hpair⟩
    refine ⟨a, ha0, b, hb0, ?_⟩
    have hU1trans := hU
    have hmem0 : a ∈ origU h 1 := hU.subset_of_mem (origU_zero_mem_origU_one h) ha0
    have hmem1 : b ∈ origU h 1 := hU.subset_of_mem (origU_zero_mem_origU_one h) hb0
    have hsing : ({a} : ZFSet.{0}) ∈ origU h 1 := origU_one_singleton_mem h hmem0
    have hdouble : ({a, b} : ZFSet.{0}) ∈ origU h 1 := origU_one_pair_mem h hmem0 hmem1
    have hpairEval : OrigEvalWith (origU h 1) (origUFnAt h 1) tFn (origPairAt 1 2 3)
        (Function.update (Function.update (Function.update env 1 p) 2 a) 3 b) := hpair
    have := (origEvalWith_origPairAt (origU h 1) (origUFnAt h 1) tFn
      (Function.update (Function.update (Function.update env 1 p) 2 a) 3 b) 1 2 3
      hU (by simpa [Function.update] using hpU) (by simpa [Function.update] using hmem0)
      (by simpa [Function.update] using hmem1)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      hsing hdouble).1 hpairEval
    simpa [Function.update] using this
  · intro hall p hpU
    have hU : (origU h 1).IsTransitive := ZFSet.isTransitive_vonNeumann (inaccOrd h 1)
    simp only [OrigEvalWith, origEvalWith_origAnd, origEvalTerm_univ_const_zero]
    intro hp
    have hp0 : p ∈ env 0 := by simpa [OrigEvalTerm, Function.update] using hp
    obtain ⟨a, ha0, b, hb0, hpEq⟩ := hall p hp0
    have hmem0 : a ∈ origU h 1 := hU.subset_of_mem (origU_zero_mem_origU_one h) ha0
    have hmem1 : b ∈ origU h 1 := hU.subset_of_mem (origU_zero_mem_origU_one h) hb0
    have hsing : ({a} : ZFSet.{0}) ∈ origU h 1 := origU_one_singleton_mem h hmem0
    have hdouble : ({a, b} : ZFSet.{0}) ∈ origU h 1 := origU_one_pair_mem h hmem0 hmem1
    have hpairEval : OrigEvalWith (origU h 1) (origUFnAt h 1) tFn (origPairAt 1 2 3)
        (Function.update (Function.update (Function.update env 1 p) 2 a) 3 b) := by
      have hEq : Function.update (Function.update (Function.update env 1 p) 2 a) 3 b 1 =
          ZFSet.pair (Function.update (Function.update (Function.update env 1 p) 2 a) 3 b 2)
            (Function.update (Function.update (Function.update env 1 p) 2 a) 3 b 3) := by
        simpa [Function.update] using hpEq
      exact (origEvalWith_origPairAt (origU h 1) (origUFnAt h 1) tFn
        (Function.update (Function.update (Function.update env 1 p) 2 a) 3 b) 1 2 3
        hU (by simpa [Function.update] using hpU) (by simpa [Function.update] using hmem0)
        (by simpa [Function.update] using hmem1)
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        hsing hdouble).2 hEq
    exact ⟨a, hmem0, ha0, b, hmem1, hb0, hpairEval⟩
private theorem origEvalWith_wouIrrefl (h : ∃ κ : Ordinal.{0}, TI κ)
    (tFn : ZFSet.{0} → ZFSet.{0}) (env : ℕ → ZFSet.{0}) (hR : env 0 ∈ origU h 1) :
    OrigEvalWith (origU h 1) (origUFnAt h 1) tFn origWOUIrreflF env ↔
      ∀ a ∈ origU h 0, ZFSet.pair a a ∉ env 0 := by
  unfold origWOUIrreflF
  rw [origEvalWith_origForall]
  constructor
  · intro hall a ha0
    have hU : (origU h 1).IsTransitive := ZFSet.isTransitive_vonNeumann (inaccOrd h 1)
    have haU : a ∈ origU h 1 := hU.subset_of_mem (origU_zero_mem_origU_one h) ha0
    have hb := hall a haU
    simp only [OrigEvalWith, origEvalTerm_univ_const_zero] at hb
    have hmem : OrigEvalTerm (origU h 1) (origUFnAt h 1) tFn (Function.update env 1 a)
          (.var 1) ∈ origU h 0 := by
      simpa [OrigEvalTerm, Function.update] using ha0
    have hnot := hb hmem
    have hsing : ({Function.update env 1 a 1} : ZFSet.{0}) ∈ origU h 1 := by
      simpa [Function.update] using origU_one_singleton_mem h haU
    have hdouble : ({Function.update env 1 a 1, Function.update env 1 a 1} : ZFSet.{0}) ∈
        origU h 1 := by
      simpa [Function.update] using origU_one_pair_mem h haU haU
    have hpairU : ZFSet.pair (Function.update env 1 a 1) (Function.update env 1 a 1) ∈
        origU h 1 := by
      simpa [Function.update] using origU_one_kpair_mem h haU haU
    have hrel : OrigEvalWith (origU h 1) (origUFnAt h 1) tFn (origRelMemb 0 1 1)
        (Function.update env 1 a) ↔ ZFSet.pair a a ∈ env 0 := by
      have := origEvalWith_origRelMemb (origU h 1) (origUFnAt h 1) tFn
        (Function.update env 1 a) 0 1 1 hU (by simpa [Function.update] using hR) haU haU
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) hsing hdouble hpairU
      simpa [Function.update] using this
    intro hpairmem
    exact hnot (hrel.2 hpairmem)
  · intro hzero a haU
    have hU : (origU h 1).IsTransitive := ZFSet.isTransitive_vonNeumann (inaccOrd h 1)
    simp only [OrigEvalWith, origEvalTerm_univ_const_zero]
    intro hmem
    have ha0 : a ∈ origU h 0 := by simpa [OrigEvalTerm, Function.update] using hmem
    have hsing : ({Function.update env 1 a 1} : ZFSet.{0}) ∈ origU h 1 := by
      simpa [Function.update] using origU_one_singleton_mem h haU
    have hdouble : ({Function.update env 1 a 1, Function.update env 1 a 1} : ZFSet.{0}) ∈
        origU h 1 := by
      simpa [Function.update] using origU_one_pair_mem h haU haU
    have hpairU : ZFSet.pair (Function.update env 1 a 1) (Function.update env 1 a 1) ∈
        origU h 1 := by
      simpa [Function.update] using origU_one_kpair_mem h haU haU
    have hrel : OrigEvalWith (origU h 1) (origUFnAt h 1) tFn (origRelMemb 0 1 1)
        (Function.update env 1 a) ↔ ZFSet.pair a a ∈ env 0 := by
      have := origEvalWith_origRelMemb (origU h 1) (origUFnAt h 1) tFn
        (Function.update env 1 a) 0 1 1 hU (by simpa [Function.update] using hR) haU haU
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) hsing hdouble hpairU
      simpa [Function.update] using this
    exact fun hrelEval => hzero a ha0 (hrel.1 hrelEval)
private theorem origEvalWith_wouTrans (h : ∃ κ : Ordinal.{0}, TI κ)
    (tFn : ZFSet.{0} → ZFSet.{0}) (env : ℕ → ZFSet.{0}) (hR : env 0 ∈ origU h 1) :
    OrigEvalWith (origU h 1) (origUFnAt h 1) tFn origWOUTransF env ↔
      ∀ a ∈ origU h 0, ∀ b ∈ origU h 0, ∀ c ∈ origU h 0,
        ZFSet.pair a b ∈ env 0 → ZFSet.pair b c ∈ env 0 →
        ZFSet.pair a c ∈ env 0 := by
  unfold origWOUTransF
  rw [origEvalWith_origForall]
  constructor
  · intro hall a ha0 b hb0 c hc0 hab hbc
    have hU : (origU h 1).IsTransitive := ZFSet.isTransitive_vonNeumann (inaccOrd h 1)
    have haU : a ∈ origU h 1 := hU.subset_of_mem (origU_zero_mem_origU_one h) ha0
    have hbU : b ∈ origU h 1 := hU.subset_of_mem (origU_zero_mem_origU_one h) hb0
    have hcU : c ∈ origU h 1 := hU.subset_of_mem (origU_zero_mem_origU_one h) hc0
    have h1 := hall a haU
    simp only [OrigEvalWith, origEvalWith_origAnd, origEvalWith_origForall,
      origEvalTerm_univ_const_zero] at h1
    have haRaw : OrigEvalTerm (origU h 1) (origUFnAt h 1) tFn (Function.update env 1 a)
          (.var 1) ∈ origU h 0 := by
      simpa [OrigEvalTerm, Function.update] using ha0
    have h2 := h1 haRaw
    have h3 := h2 b hbU
    have hbRaw : OrigEvalTerm (origU h 1) (origUFnAt h 1) tFn
          (Function.update (Function.update env 1 a) 2 b) (.var 2) ∈ origU h 0 := by
      simpa [OrigEvalTerm, Function.update] using hb0
    have h4 := h3 hbRaw
    have h5 := h4 c hcU
    have hcRaw : OrigEvalTerm (origU h 1) (origUFnAt h 1) tFn
          (Function.update (Function.update (Function.update env 1 a) 2 b) 3 c) (.var 3) ∈
        origU h 0 := by
      simpa [OrigEvalTerm, Function.update] using hc0
    have h6 := h5 hcRaw
    -- h6 : Eval (origAnd (rel 0 1 2) (rel 0 2 3)) env''' → Eval (rel 0 1 3) env'''
    let env' := Function.update (Function.update (Function.update env 1 a) 2 b) 3 c
    have hrelAB : OrigEvalWith (origU h 1) (origUFnAt h 1) tFn (origRelMemb 0 1 2) env' ↔
        ZFSet.pair a b ∈ env 0 := by
      have := origEvalWith_origRelMemb (origU h 1) (origUFnAt h 1) tFn env' 0 1 2 hU
        (by simpa [env', Function.update] using hR)
        (by simpa [env', Function.update] using haU)
        (by simpa [env', Function.update] using hbU)
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by simpa [env', Function.update] using origU_one_singleton_mem h haU)
        (by simpa [env', Function.update] using origU_one_pair_mem h haU hbU)
        (by simpa [env', Function.update] using origU_one_kpair_mem h haU hbU)
      simpa [env', Function.update] using this
    have hrelBC : OrigEvalWith (origU h 1) (origUFnAt h 1) tFn (origRelMemb 0 2 3) env' ↔
        ZFSet.pair b c ∈ env 0 := by
      have := origEvalWith_origRelMemb (origU h 1) (origUFnAt h 1) tFn env' 0 2 3 hU
        (by simpa [env', Function.update] using hR)
        (by simpa [env', Function.update] using hbU)
        (by simpa [env', Function.update] using hcU)
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by simpa [env', Function.update] using origU_one_singleton_mem h hbU)
        (by simpa [env', Function.update] using origU_one_pair_mem h hbU hcU)
        (by simpa [env', Function.update] using origU_one_kpair_mem h hbU hcU)
      simpa [env', Function.update] using this
    have hrelAC : OrigEvalWith (origU h 1) (origUFnAt h 1) tFn (origRelMemb 0 1 3) env' ↔
        ZFSet.pair a c ∈ env 0 := by
      have := origEvalWith_origRelMemb (origU h 1) (origUFnAt h 1) tFn env' 0 1 3 hU
        (by simpa [env', Function.update] using hR)
        (by simpa [env', Function.update] using haU)
        (by simpa [env', Function.update] using hcU)
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by simpa [env', Function.update] using origU_one_singleton_mem h haU)
        (by simpa [env', Function.update] using origU_one_pair_mem h haU hcU)
        (by simpa [env', Function.update] using origU_one_kpair_mem h haU hcU)
      simpa [env', Function.update] using this
    have hboth : OrigEvalWith (origU h 1) (origUFnAt h 1) tFn (origRelMemb 0 1 2) env' ∧
        OrigEvalWith (origU h 1) (origUFnAt h 1) tFn (origRelMemb 0 2 3) env' :=
      ⟨hrelAB.2 hab, hrelBC.2 hbc⟩
    exact hrelAC.1 (h6 hboth)
  · intro hall a haU
    have hU : (origU h 1).IsTransitive := ZFSet.isTransitive_vonNeumann (inaccOrd h 1)
    simp only [OrigEvalWith, origEvalWith_origAnd, origEvalWith_origForall,
      origEvalTerm_univ_const_zero]
    intro haRaw
    have ha0 : a ∈ origU h 0 := by simpa [OrigEvalTerm, Function.update] using haRaw
    intro b hbU hbRaw
    have hb0 : b ∈ origU h 0 := by simpa [OrigEvalTerm, Function.update] using hbRaw
    intro c hcU hcRaw
    have hc0 : c ∈ origU h 0 := by simpa [OrigEvalTerm, Function.update] using hcRaw
    intro hboth
    let env' := Function.update (Function.update (Function.update env 1 a) 2 b) 3 c
    have hrelAB : OrigEvalWith (origU h 1) (origUFnAt h 1) tFn (origRelMemb 0 1 2) env' ↔
        ZFSet.pair a b ∈ env 0 := by
      have := origEvalWith_origRelMemb (origU h 1) (origUFnAt h 1) tFn env' 0 1 2 hU
        (by simpa [env', Function.update] using hR)
        (by simpa [env', Function.update] using haU)
        (by simpa [env', Function.update] using hbU)
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by simpa [env', Function.update] using origU_one_singleton_mem h haU)
        (by simpa [env', Function.update] using origU_one_pair_mem h haU hbU)
        (by simpa [env', Function.update] using origU_one_kpair_mem h haU hbU)
      simpa [env', Function.update] using this
    have hrelBC : OrigEvalWith (origU h 1) (origUFnAt h 1) tFn (origRelMemb 0 2 3) env' ↔
        ZFSet.pair b c ∈ env 0 := by
      have := origEvalWith_origRelMemb (origU h 1) (origUFnAt h 1) tFn env' 0 2 3 hU
        (by simpa [env', Function.update] using hR)
        (by simpa [env', Function.update] using hbU)
        (by simpa [env', Function.update] using hcU)
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by simpa [env', Function.update] using origU_one_singleton_mem h hbU)
        (by simpa [env', Function.update] using origU_one_pair_mem h hbU hcU)
        (by simpa [env', Function.update] using origU_one_kpair_mem h hbU hcU)
      simpa [env', Function.update] using this
    have hrelAC : OrigEvalWith (origU h 1) (origUFnAt h 1) tFn (origRelMemb 0 1 3) env' ↔
        ZFSet.pair a c ∈ env 0 := by
      have := origEvalWith_origRelMemb (origU h 1) (origUFnAt h 1) tFn env' 0 1 3 hU
        (by simpa [env', Function.update] using hR)
        (by simpa [env', Function.update] using haU)
        (by simpa [env', Function.update] using hcU)
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by simpa [env', Function.update] using origU_one_singleton_mem h haU)
        (by simpa [env', Function.update] using origU_one_pair_mem h haU hcU)
        (by simpa [env', Function.update] using origU_one_kpair_mem h haU hcU)
      simpa [env', Function.update] using this
    have hrel' : OrigEvalWith (origU h 1) (origUFnAt h 1) tFn (origRelMemb 0 1 3) env' :=
      hrelAC.2 (hall a ha0 b hb0 c hc0 (hrelAB.1 hboth.1) (hrelBC.1 hboth.2))
    exact hrel'
private theorem origEvalWith_wouLinear (h : ∃ κ : Ordinal.{0}, TI κ)
    (tFn : ZFSet.{0} → ZFSet.{0}) (env : ℕ → ZFSet.{0}) (hR : env 0 ∈ origU h 1) :
    OrigEvalWith (origU h 1) (origUFnAt h 1) tFn origWOULinearF env ↔
      ∀ a ∈ origU h 0, ∀ b ∈ origU h 0, a ≠ b →
        ZFSet.pair a b ∈ env 0 ∨ ZFSet.pair b a ∈ env 0 := by
  unfold origWOULinearF
  rw [origEvalWith_origForall]
  constructor
  · intro hall a ha0 b hb0 hab
    have hU : (origU h 1).IsTransitive := ZFSet.isTransitive_vonNeumann (inaccOrd h 1)
    have haU : a ∈ origU h 1 := hU.subset_of_mem (origU_zero_mem_origU_one h) ha0
    have hbU : b ∈ origU h 1 := hU.subset_of_mem (origU_zero_mem_origU_one h) hb0
    have h1 := hall a haU
    simp only [OrigEvalWith, origEvalWith_origAnd, origEvalWith_origForall,
      origEvalWith_origOr, origEvalTerm_univ_const_zero] at h1
    have haRaw : OrigEvalTerm (origU h 1) (origUFnAt h 1) tFn (Function.update env 1 a)
          (.var 1) ∈ origU h 0 := by simpa [OrigEvalTerm, Function.update] using ha0
    have h2 := h1 haRaw b hbU
    have hbRaw : OrigEvalTerm (origU h 1) (origUFnAt h 1) tFn
          (Function.update (Function.update env 1 a) 2 b) (.var 2) ∈ origU h 0 := by
      simpa [OrigEvalTerm, Function.update] using hb0
    have h3 := h2 hbRaw
    let env2 := Function.update (Function.update env 1 a) 2 b
    have hEqVar : OrigEvalWith (origU h 1) (origUFnAt h 1) tFn (origEqVar 1 2 3) env2 ↔
        a = b := by
      have := origEvalWith_origEqVar_eq (origU h 1) (origUFnAt h 1) tFn env2 1 2 3 hU
        (by simpa [env2, Function.update] using haU)
        (by simpa [env2, Function.update] using hbU) (by decide) (by decide)
      simpa [env2, Function.update] using this
    have hnotEq : ¬ OrigEvalWith (origU h 1) (origUFnAt h 1) tFn (origEqVar 1 2 3) env2 := by
      intro hh; exact hab (hEqVar.mp hh)
    have hdisj := h3 hnotEq
    have hrelAB : OrigEvalWith (origU h 1) (origUFnAt h 1) tFn (origRelMemb 0 1 2) env2 ↔
        ZFSet.pair a b ∈ env 0 := by
      have := origEvalWith_origRelMemb (origU h 1) (origUFnAt h 1) tFn env2 0 1 2 hU
        (by simpa [env2, Function.update] using hR)
        (by simpa [env2, Function.update] using haU)
        (by simpa [env2, Function.update] using hbU)
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by simpa [env2, Function.update] using origU_one_singleton_mem h haU)
        (by simpa [env2, Function.update] using origU_one_pair_mem h haU hbU)
        (by simpa [env2, Function.update] using origU_one_kpair_mem h haU hbU)
      simpa [env2, Function.update] using this
    have hrelBA : OrigEvalWith (origU h 1) (origUFnAt h 1) tFn (origRelMemb 0 2 1) env2 ↔
        ZFSet.pair b a ∈ env 0 := by
      have := origEvalWith_origRelMemb (origU h 1) (origUFnAt h 1) tFn env2 0 2 1 hU
        (by simpa [env2, Function.update] using hR)
        (by simpa [env2, Function.update] using hbU)
        (by simpa [env2, Function.update] using haU)
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by simpa [env2, Function.update] using origU_one_singleton_mem h hbU)
        (by simpa [env2, Function.update] using origU_one_pair_mem h hbU haU)
        (by simpa [env2, Function.update] using origU_one_kpair_mem h hbU haU)
      simpa [env2, Function.update] using this
    rcases hdisj with h | h
    · exact Or.inl (hrelAB.mp h)
    · exact Or.inr (hrelBA.mp h)
  · intro hall a haU
    have hU : (origU h 1).IsTransitive := ZFSet.isTransitive_vonNeumann (inaccOrd h 1)
    simp only [OrigEvalWith, origEvalWith_origAnd, origEvalWith_origForall,
      origEvalWith_origOr, origEvalTerm_univ_const_zero]
    intro haRaw
    have ha0 : a ∈ origU h 0 := by simpa [OrigEvalTerm, Function.update] using haRaw
    intro b hbU hbRaw
    have hb0 : b ∈ origU h 0 := by simpa [OrigEvalTerm, Function.update] using hbRaw
    intro hnotEq
    let env2 := Function.update (Function.update env 1 a) 2 b
    have hEqVar : OrigEvalWith (origU h 1) (origUFnAt h 1) tFn (origEqVar 1 2 3) env2 ↔
        a = b := by
      have := origEvalWith_origEqVar_eq (origU h 1) (origUFnAt h 1) tFn env2 1 2 3 hU
        (by simpa [env2, Function.update] using haU)
        (by simpa [env2, Function.update] using hbU) (by decide) (by decide)
      simpa [env2, Function.update] using this
    have hab : a ≠ b := by
      intro heq
      exact hnotEq (hEqVar.mpr heq)
    have hdisj := hall a ha0 b hb0 hab
    have hrelAB : OrigEvalWith (origU h 1) (origUFnAt h 1) tFn (origRelMemb 0 1 2) env2 ↔
        ZFSet.pair a b ∈ env 0 := by
      have := origEvalWith_origRelMemb (origU h 1) (origUFnAt h 1) tFn env2 0 1 2 hU
        (by simpa [env2, Function.update] using hR)
        (by simpa [env2, Function.update] using haU)
        (by simpa [env2, Function.update] using hbU)
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by simpa [env2, Function.update] using origU_one_singleton_mem h haU)
        (by simpa [env2, Function.update] using origU_one_pair_mem h haU hbU)
        (by simpa [env2, Function.update] using origU_one_kpair_mem h haU hbU)
      simpa [env2, Function.update] using this
    have hrelBA : OrigEvalWith (origU h 1) (origUFnAt h 1) tFn (origRelMemb 0 2 1) env2 ↔
        ZFSet.pair b a ∈ env 0 := by
      have := origEvalWith_origRelMemb (origU h 1) (origUFnAt h 1) tFn env2 0 2 1 hU
        (by simpa [env2, Function.update] using hR)
        (by simpa [env2, Function.update] using hbU)
        (by simpa [env2, Function.update] using haU)
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by simpa [env2, Function.update] using origU_one_singleton_mem h hbU)
        (by simpa [env2, Function.update] using origU_one_pair_mem h hbU haU)
        (by simpa [env2, Function.update] using origU_one_kpair_mem h hbU haU)
      simpa [env2, Function.update] using this
    rcases hdisj with h | h
    · exact Or.inl (hrelAB.mpr h)
    · exact Or.inr (hrelBA.mpr h)
private theorem origEvalWith_wouWell (h : ∃ κ : Ordinal.{0}, TI κ)
    (tFn : ZFSet.{0} → ZFSet.{0}) (env : ℕ → ZFSet.{0}) (hR : env 0 ∈ origU h 1) :
    OrigEvalWith (origU h 1) (origUFnAt h 1) tFn origWOUWellF env ↔
      ∀ A : ZFSet.{0}, A ⊆ origU h 0 → (∃ a, a ∈ A) →
        ∃ a ∈ A, ∀ b ∈ A, ZFSet.pair b a ∉ env 0 := by
  unfold origWOUWellF
  rw [origEvalWith_origForall]
  constructor
  · intro hall A hsub hne
    have hU : (origU h 1).IsTransitive := ZFSet.isTransitive_vonNeumann (inaccOrd h 1)
    have hpow : ZFSet.powerset (origU h 0) ∈ origU h 1 :=
      Grothendieck.powerset_mem (origU_one_isSuccLimit h) (origU_zero_mem_origU_one h)
    have hAU : A ∈ origU h 1 := hU.subset_of_mem hpow (ZFSet.mem_powerset.mpr hsub)
    have hbody := hall A hAU
    simp only [OrigEvalWith, origEvalWith_origAnd, origEvalWith_origForall,
      origEvalTerm_univ_const_zero] at hbody
    have hante : (∀ x ∈ origU h 1, x ∈ A → x ∈ origU h 0) ∧
        (∃ x ∈ origU h 1, x ∈ A) := by
      constructor
      · intro x _ hxA; exact hsub hxA
      · rcases hne with ⟨a, ha⟩
        exact ⟨a, hU.subset_of_mem hAU ha, ha⟩
    have hres := hbody hante
    rcases hres with ⟨a, haU, haA, hmin⟩
    refine ⟨a, haA, ?_⟩
    intro b hbA hpair
    have hbU : b ∈ origU h 1 := hU.subset_of_mem hAU hbA
    let envA := Function.update (Function.update (Function.update env 1 A) 4 a) 5 b
    have hrel : OrigEvalWith (origU h 1) (origUFnAt h 1) tFn (origRelMemb 0 5 4) envA ↔
        ZFSet.pair b a ∈ env 0 := by
      have := origEvalWith_origRelMemb (origU h 1) (origUFnAt h 1) tFn envA 0 5 4 hU
        (by simpa [envA, Function.update] using hR)
        (by simpa [envA, Function.update] using hbU)
        (by simpa [envA, Function.update] using haU)
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by simpa [envA, Function.update] using origU_one_singleton_mem h hbU)
        (by simpa [envA, Function.update] using origU_one_pair_mem h hbU haU)
        (by simpa [envA, Function.update] using origU_one_kpair_mem h hbU haU)
      simpa [envA, Function.update] using this
    exact hmin b hbU hbA (hrel.2 hpair)
  · intro hall A hAU
    have hU : (origU h 1).IsTransitive := ZFSet.isTransitive_vonNeumann (inaccOrd h 1)
    simp only [OrigEvalWith, origEvalWith_origAnd, origEvalWith_origForall,
      origEvalTerm_univ_const_zero]
    intro hante
    have hsub : A ⊆ origU h 0 := by
      intro x hx
      exact hante.1 x (hU.subset_of_mem hAU hx) hx
    have hne : ∃ a, a ∈ A := by
      rcases hante.2 with ⟨a, _, ha⟩
      exact ⟨a, ha⟩
    rcases hall A hsub hne with ⟨a, haA, hmin⟩
    refine ⟨a, hU.subset_of_mem hAU haA, haA, ?_⟩
    intro b hbU hbA hEval
    let envA := Function.update (Function.update (Function.update env 1 A) 4 a) 5 b
    have hrel : OrigEvalWith (origU h 1) (origUFnAt h 1) tFn (origRelMemb 0 5 4) envA ↔
        ZFSet.pair b a ∈ env 0 := by
      have := origEvalWith_origRelMemb (origU h 1) (origUFnAt h 1) tFn envA 0 5 4 hU
        (by simpa [envA, Function.update] using hR)
        (by simpa [envA, Function.update] using hbU)
        (by simpa [envA, Function.update] using hU.subset_of_mem hAU haA)
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by simpa [envA, Function.update] using origU_one_singleton_mem h hbU)
        (by simpa [envA, Function.update] using origU_one_pair_mem h hbU (hU.subset_of_mem hAU haA))
        (by simpa [envA, Function.update] using origU_one_kpair_mem h hbU (hU.subset_of_mem hAU haA))
      simpa [envA, Function.update] using this
    exact hmin b hbA (hrel.1 hEval)
theorem origWOU0Formula_eval_iff (h : ∃ κ : Ordinal.{0}, TI κ)
    (tFn : ZFSet.{0} → ZFSet.{0}) (env : ℕ → ZFSet.{0}) (hR : env 0 ∈ origU h 1) :
    OrigEvalWith (origU h 1) (origUFnAt h 1) tFn origWOU0Formula env ↔
      IsStrictWellOrderOn (env 0) (origU h 0) := by
  have hP := origEvalWith_wouPair h tFn env hR
  have hI := origEvalWith_wouIrrefl h tFn env hR
  have hT := origEvalWith_wouTrans h tFn env hR
  have hL := origEvalWith_wouLinear h tFn env hR
  have hW := origEvalWith_wouWell h tFn env hR
  unfold origWOU0Formula IsStrictWellOrderOn
  simp only [origEvalWith_origAnd]
  rw [hP, hI, hT, hL, hW]
theorem origWOU0Formula_hasTheta : hasTheta origWOU0Formula = false := by
  simp [origWOU0Formula, origWOUPairF, origWOUIrreflF, origWOUTransF, origWOULinearF,
    origWOUWellF, origPairAt, origSingletonAt, origDoubletonAt, origRelMemb, origEqVar,
    origForall, origIff, origAnd, origOr, origEmptyVar, hasTheta, hasThetaTerm]
theorem origWOU0Formula_freeVars : freeVars origWOU0Formula = ({0} : Finset ℕ) := by
  decide
/-- `WellOrderingRel` restricted to ordered pairs of `origU h 0`. -/
noncomputable def origWOSet (h : ∃ κ : Ordinal.{0}, TI κ) : ZFSet.{0} :=
  ZFSet.sep (fun p => ∃ a ∈ origU h 0, ∃ b ∈ origU h 0,
      p = ZFSet.pair a b ∧ WellOrderingRel a b)
    (ZFSet.powerset (ZFSet.powerset (origU h 0)))
private theorem mem_origWOSet (h : ∃ κ : Ordinal.{0}, TI κ) {p : ZFSet.{0}} :
    p ∈ origWOSet h ↔ ∃ a ∈ origU h 0, ∃ b ∈ origU h 0,
      p = ZFSet.pair a b ∧ WellOrderingRel a b := by
  unfold origWOSet
  rw [ZFSet.mem_sep]
  constructor
  · rintro ⟨_, h'⟩; exact h'
  · intro h'
    refine ⟨?_, h'⟩
    rcases h' with ⟨a, ha, b, hb, rfl, hrel⟩
    rw [ZFSet.mem_powerset]
    intro z hz
    rw [ZFSet.mem_powerset]
    intro w hw
    rw [ZFSet.pair] at hz
    rw [ZFSet.mem_pair] at hz
    rcases hz with rfl | rfl
    · rw [ZFSet.mem_singleton] at hw
      exact hw ▸ ha
    · rw [ZFSet.mem_pair] at hw
      rcases hw with rfl | rfl
      · exact ha
      · exact hb
private theorem origWOSet_mem_origU_one (h : ∃ κ : Ordinal.{0}, TI κ) :
    origWOSet h ∈ origU h 1 := by
  have hpow1 : ZFSet.powerset (origU h 0) ∈ origU h 1 :=
    Grothendieck.powerset_mem (origU_one_isSuccLimit h) (origU_zero_mem_origU_one h)
  have hpow2 : ZFSet.powerset (ZFSet.powerset (origU h 0)) ∈ origU h 1 :=
    Grothendieck.powerset_mem (origU_one_isSuccLimit h) hpow1
  unfold origWOSet
  exact Grothendieck.sep_mem hpow2 _
private theorem isStrictWellOrderOn_origWOSet (h : ∃ κ : Ordinal.{0}, TI κ) :
    IsStrictWellOrderOn (origWOSet h) (origU h 0) := by
  have htri : ∀ a b : ZFSet.{0},
      WellOrderingRel a b ∨ a = b ∨ WellOrderingRel b a :=
    fun a b => trichotomous_of WellOrderingRel a b
  have hwf : WellFounded (WellOrderingRel : ZFSet.{0} → ZFSet.{0} → Prop) :=
    (WellOrderingRel.isWellOrder (α := ZFSet.{0})).wf
  have htransrel : ∀ {a b c : ZFSet.{0}}, WellOrderingRel a b → WellOrderingRel b c →
      WellOrderingRel a c := fun h1 h2 => IsTrans.trans _ _ _ h1 h2
  have hnotrel : ∀ {a : ZFSet.{0}}, ¬ WellOrderingRel a a :=
    fun hrel => hwf.irrefl.irrefl _ hrel
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro p hp
    rcases (mem_origWOSet h).1 hp with ⟨a, ha, b, hb, hpeq, _⟩
    exact ⟨a, ha, b, hb, hpeq⟩
  · intro a ha hp
    rcases (mem_origWOSet h).1 hp with ⟨a', ha', b', hb', hpeq, hrel⟩
    have hinj := ZFSet.pair_injective hpeq
    have hae : a = a' := hinj.1
    have hbe : a = b' := hinj.2
    subst hae
    subst hbe
    exact hnotrel hrel
  · intro a ha b hb c hc hab hbc
    rcases (mem_origWOSet h).1 hab with ⟨a1, ha1, b1, hb1, eqab, relab⟩
    rcases (mem_origWOSet h).1 hbc with ⟨b2, hb2, c2, hc2, eqbc, relbc⟩
    have h1 := ZFSet.pair_injective eqab
    have h2 := ZFSet.pair_injective eqbc
    have hab' : WellOrderingRel a b := by simpa [h1.1, h1.2] using relab
    have hbc' : WellOrderingRel b c := by simpa [h2.1, h2.2] using relbc
    exact (mem_origWOSet h).2 ⟨a, ha, c, hc, rfl, htransrel hab' hbc'⟩
  · intro a ha b hb hab
    rcases htri a b with hrel | heq | hrel
    · exact Or.inl ((mem_origWOSet h).2 ⟨a, ha, b, hb, rfl, hrel⟩)
    · exact absurd heq hab
    · exact Or.inr ((mem_origWOSet h).2 ⟨b, hb, a, ha, rfl, hrel⟩)
  · intro A hsub hne
    have hne' : (A : Set ZFSet.{0}).Nonempty := by
      rcases hne with ⟨a, ha⟩
      exact ⟨a, ha⟩
    obtain ⟨a, haA, hmin⟩ := hwf.has_min (A : Set ZFSet.{0}) hne'
    refine ⟨a, haA, ?_⟩
    intro b hbA hpair
    rcases (mem_origWOSet h).1 hpair with ⟨b', hb', a', ha', hpeq, hrel⟩
    have hinj := ZFSet.pair_injective hpeq
    rw [← hinj.1, ← hinj.2] at hrel
    exact hmin b hbA hrel
theorem origHenkinAt_wo_u0_example (h : ∃ κ : Ordinal.{0}, TI κ) :
    origHenkinAt h 1 (vnNat.{0} (origMetaCode origWOU0Formula)) ∈ origU h 1 ∧
      IsStrictWellOrderOn
        (origHenkinAt h 1 (vnNat.{0} (origMetaCode origWOU0Formula))) (origU h 0) := by
  have hW : origWOSet h ∈ witnessSet h 1 origWOU0Formula 0 := by
    refine ZFSet.mem_sep.mpr ⟨origWOSet_mem_origU_one h, ?_⟩
    exact (origWOU0Formula_eval_iff h (fun _ => ∅) (fun _ => origWOSet h)
      (by simpa using origWOSet_mem_origU_one h)).2 (isStrictWellOrderOn_origWOSet h)
  have hchoice_mem := zfChoice_mem ⟨origWOSet h, hW⟩
  have hchoiceU := (ZFSet.mem_sep.mp hchoice_mem).1
  have hchoiceEval := (ZFSet.mem_sep.mp hchoice_mem).2
  have hchoiceWO : IsStrictWellOrderOn
      (zfChoice (witnessSet h 1 origWOU0Formula 0)) (origU h 0) :=
    (origWOU0Formula_eval_iff h (fun _ => ∅)
      (fun _ => zfChoice (witnessSet h 1 origWOU0Formula 0))
      (by simpa using hchoiceU)).1 hchoiceEval
  rw [origHenkinAt_spec h 1 origWOU0Formula_hasTheta origWOU0Formula_freeVars]
  exact ⟨hchoiceU, hchoiceWO⟩
