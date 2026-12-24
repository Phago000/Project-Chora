/-
Copyright (c) 2026 Project Chora. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Project Chora
-/
module
public import Chora.OrigSatBase
/-!
# Pure metalevel satisfaction and the canonical satisfaction class

The original syntax is evaluated in the domain `origU h (origLevel k)` of the
model `M` through `val`.  `OrigEvalTermM` is the carrier-level evaluator; it
agrees with `OrigEvalTerm` along `val`.  `OrigTermSatSem` / `OrigFormSatSem`
are the record semantics parameterized by an arbitrary metaclass `S`, and
`origSatMetaClass` is the canonical class built with `mkSatMetaClass`.
-/
set_option linter.style.longLine false
set_option linter.unusedSimpArgs false
set_option linter.style.multiGoal false
set_option linter.style.numericProjections false
set_option linter.longDeclaration false
@[expose] public section
attribute [local instance] Classical.propDecidable

/-- The ordinal level attached to a CNF index. -/
noncomputable def origLevel (k : ℕ) : Ordinal.{0} := (origCnf k).val.toOrdinal

/-- The metalevel code of an original term. -/
noncomputable def origTermCode (t : OrigTerm) : ℕ :=
  origEncode ((toTokensTerm t).map symCode)

theorem origTermCode_injective : Function.Injective origTermCode := by
  intro t t' h
  unfold origTermCode at h
  have h₁ : (toTokensTerm t).map symCode = (toTokensTerm t').map symCode :=
    origEncode_injective h
  have h₂ : toTokensTerm t = toTokensTerm t' :=
    (List.map_injective_iff.2 symCode_injective) h₁
  exact (toTokensTerm_append_inj t t' [] [] (by simpa using h₂)).1

/-- The function symbol used for `θ`, aligned with `origHenkinAt` when allowed. -/
noncomputable def origThetaFn (h : ∃ κ : Ordinal.{0}, TI κ) (useTheta : Bool) (k : ℕ) :
    ZFSet.{0} → ZFSet.{0} :=
  if useTheta then origHenkinAt h (origLevel k) else fun _ => ∅

section Domain

variable {h : ∃ κ : Ordinal.{0}, TI κ} {M : LNGNAdmissibleModel.{1}}

/-- Preimage in the domain model along `val`, selected by the global well-order. -/
noncomputable def origValPre (hDom : OrigDomModel h M) (x : ZFSet.{0}) : M.Carrier :=
  if hx : ∃ a : M.Carrier, hDom.val a = x then
    WellFounded.min (WellOrderingRel.isWellOrder (α := M.Carrier)).wf
      { a : M.Carrier | hDom.val a = x } hx
  else M.natEmbed 0

theorem origValPre_val (hDom : OrigDomModel h M) {x : ZFSet.{0}}
    (hx : x ∈ ZFSet.vonNeumann (hDom.gamma)) : hDom.val (origValPre hDom x) = x := by
  have hne : ∃ a : M.Carrier, hDom.val a = x := (hDom.val_mem_range x).2 hx
  unfold origValPre
  rw [dite_eq_left hne]
  exact WellFounded.min_mem (WellOrderingRel.isWellOrder (α := M.Carrier)).wf
    { a : M.Carrier | hDom.val a = x } hne

theorem origValPre_eq (hDom : OrigDomModel h M) {x : ZFSet.{0}}
    (hx : x ∈ ZFSet.vonNeumann (hDom.gamma)) {b : M.Carrier} (hb : hDom.val b = x) :
    origValPre hDom x = b :=
  hDom.val_injective ((origValPre_val hDom hx).trans hb.symm)

theorem origUFnAt_mem_gamma (hDom : OrigDomModel h M) {α : Ordinal.{0}} (hα : α < eps0)
    (x : ZFSet.{0}) : origUFnAt h α x ∈ ZFSet.vonNeumann (hDom.gamma) := by
  have hpos : 0 < hDom.gamma := lt_of_lt_of_le (kappaEps0_pos h) hDom.gamma_ge
  have hmem : origU h α ∈ ZFSet.vonNeumann (hDom.gamma) := by
    unfold origU
    rw [ZFSet.mem_vonNeumann, ZFSet.rank_vonNeumann]
    exact lt_of_lt_of_le (inaccOrd_lt_kappaEps0 h hα) hDom.gamma_ge
  unfold origUFnAt
  by_cases hc : univFnFull h x ∈ origU h α
  · rw [ite_eq_left hc]
    have htrans : ∀ y ∈ origU h α, y ∈ ZFSet.vonNeumann (hDom.gamma) := by
      intro y hy
      unfold origU at hy
      rw [ZFSet.mem_vonNeumann] at hy ⊢
      exact lt_of_lt_of_le (lt_trans hy (inaccOrd_lt_kappaEps0 h hα)) hDom.gamma_ge
    exact htrans _ hc
  · rw [ite_eq_right hc]
    rw [ZFSet.mem_vonNeumann, ZFSet.rank_empty]
    exact hpos

theorem origHenkinAt_mem_gamma (hDom : OrigDomModel h M) (k : ℕ) (c : ZFSet.{0}) :
    origHenkinAt h (origLevel k) c ∈ ZFSet.vonNeumann (hDom.gamma) := by
  have hα : origLevel k < leastTI h :=
    lt_trans (lt_trans (cnf_toOrdinal_lt_eps0 (origCnf k)) (eps0_lt_kappaEps0 h))
      (kappaEps0_lt_leastTI h)
  have hmem := origHenkinAt_mem_univ h hα c
  unfold origU at hmem
  rw [ZFSet.mem_vonNeumann] at hmem ⊢
  exact lt_of_lt_of_le
    (lt_trans hmem (inaccOrd_lt_kappaEps0 h (cnf_toOrdinal_lt_eps0 (origCnf k)))) hDom.gamma_ge

/-- Carrier-level `U(origLevel k)` evaluation of the unary universe symbol. -/
noncomputable def origUnivM (hDom : OrigDomModel h M) (k : ℕ) (c : M.Carrier) : M.Carrier :=
  origValPre hDom (origUFnAt h (origLevel k) (hDom.val c))

/-- Carrier-level `origHenkinAt` evaluation of the `θ` symbol. -/
noncomputable def origThetaM (hDom : OrigDomModel h M) (k : ℕ) (c : M.Carrier) : M.Carrier :=
  origValPre hDom (origHenkinAt h (origLevel k) (hDom.val c))

theorem val_origUnivM (hDom : OrigDomModel h M) (k : ℕ) (c : M.Carrier) :
    hDom.val (origUnivM hDom k c) = origUFnAt h (origLevel k) (hDom.val c) :=
  origValPre_val hDom (origUFnAt_mem_gamma hDom (cnf_toOrdinal_lt_eps0 (origCnf k)) _)

theorem val_origThetaM (hDom : OrigDomModel h M) (k : ℕ) (c : M.Carrier) :
    hDom.val (origThetaM hDom k c) = origHenkinAt h (origLevel k) (hDom.val c) :=
  origValPre_val hDom (origHenkinAt_mem_gamma hDom k _)

theorem origUnivM_congr (hDom : OrigDomModel h M) {k : ℕ} {c c' : M.Carrier}
    (hc : hDom.val c = hDom.val c') : origUnivM hDom k c = origUnivM hDom k c' := by
  apply hDom.val_injective
  rw [val_origUnivM, val_origUnivM, hc]

theorem origThetaM_congr (hDom : OrigDomModel h M) {k : ℕ} {c c' : M.Carrier}
    (hc : hDom.val c = hDom.val c') : origThetaM hDom k c = origThetaM hDom k c' := by
  apply hDom.val_injective
  rw [val_origThetaM, val_origThetaM, hc]

/-- Carrier-level evaluation of original terms. -/
noncomputable def OrigEvalTermM (hDom : OrigDomModel h M) (useTheta : Bool) (k : ℕ)
    (env : ℕ → M.Carrier) : OrigTerm → M.Carrier
  | .var i => env i
  | .const _ => M.natEmbed 0
  | .univ t => origUnivM hDom k (OrigEvalTermM hDom useTheta k env t)
  | .theta t =>
      if useTheta then origThetaM hDom k (OrigEvalTermM hDom useTheta k env t) else M.natEmbed 0
  | .func _ _ => M.natEmbed 0

theorem val_OrigEvalTermM (hDom : OrigDomModel h M) (useTheta : Bool) (k : ℕ)
    (env : ℕ → M.Carrier) (t : OrigTerm) :
    hDom.val (OrigEvalTermM hDom useTheta k env t) =
      OrigEvalTerm (origU h (origLevel k)) (origUFnAt h (origLevel k))
        (origThetaFn h useTheta k) (fun i => hDom.val (env i)) t := by
  induction t using OrigTerm.rec (motive_2 := fun _ => True) with
  | var i => rfl
  | const i => simpa [OrigEvalTermM, OrigEvalTerm, vnNat_zero] using hDom.val_natEmbed 0
  | univ t ih =>
      simp only [OrigEvalTermM, OrigEvalTerm, origThetaFn, val_origUnivM, ih]
  | theta t ih =>
      simp only [OrigEvalTermM, OrigEvalTerm]
      unfold origThetaFn
      by_cases hb : useTheta = true
      · subst hb
        simp only [origThetaFn, ite_true, val_origThetaM, ih]
      · have hb' : useTheta = false := by cases useTheta <;> simp_all
        subst hb'
        simp [ih, hDom.val_natEmbed 0, vnNat_zero]
  | func i args _ => simpa [OrigEvalTermM, OrigEvalTerm, vnNat_zero] using hDom.val_natEmbed 0
  | nil => trivial
  | cons t ts _ _ => trivial

/-- Canonical metalevel truth of an original term. -/
def OrigTermTruth (hDom : OrigDomModel h M) (useTheta : Bool) (k : ℕ) (t : OrigTerm)
    (val : M.Carrier) (E : HigherObj M.Carrier) : Prop :=
  ∃ env : ℕ → M.Carrier,
    TotalEnvMatches M.toUniverseModel E env ∧
      (useTheta = false → hasThetaTerm t = false) ∧ val = OrigEvalTermM hDom useTheta k env t

/-- Canonical metalevel truth of an original formula. -/
def OrigFormTruth (hDom : OrigDomModel h M) (useTheta : Bool) (k : ℕ) (P : OrigFormula)
    (E : HigherObj M.Carrier) : Prop :=
  ∃ env : ℕ → M.Carrier,
    TotalEnvMatches M.toUniverseModel E env ∧
      (useTheta = false → hasTheta P = false) ∧
      OrigEvalWith (origU h (origLevel k)) (origUFnAt h (origLevel k))
        (origThetaFn h useTheta k) P (fun i => hDom.val (env i))

theorem origTermTruth_iff (hDom : OrigDomModel h M) {useTheta : Bool} {k : ℕ}
    {t : OrigTerm} {val : M.Carrier} {E : HigherObj M.Carrier} {env : ℕ → M.Carrier}
    (hE : TotalEnvMatches M.toUniverseModel E env) :
    OrigTermTruth hDom useTheta k t val E ↔
      (useTheta = false → hasThetaTerm t = false) ∧
        val = OrigEvalTermM hDom useTheta k env t := by
  unfold OrigTermTruth
  constructor
  · rintro ⟨env', hE', hth, hval⟩
    have hEq : env' = env := totalEnvMatches_unique hE' hE
    subst hEq
    exact ⟨hth, hval⟩
  · rintro ⟨hth, hval⟩
    exact ⟨env, hE, hth, hval⟩

theorem origFormTruth_iff (hDom : OrigDomModel h M) {useTheta : Bool} {k : ℕ}
    {P : OrigFormula} {E : HigherObj M.Carrier} {env : ℕ → M.Carrier}
    (hE : TotalEnvMatches M.toUniverseModel E env) :
    OrigFormTruth hDom useTheta k P E ↔
      (useTheta = false → hasTheta P = false) ∧
        OrigEvalWith (origU h (origLevel k)) (origUFnAt h (origLevel k))
          (origThetaFn h useTheta k) P (fun i => hDom.val (env i)) := by
  unfold OrigFormTruth
  constructor
  · rintro ⟨env', hE', hth, hev⟩
    have hEq : env' = env := totalEnvMatches_unique hE' hE
    subst hEq
    exact ⟨hth, hev⟩
  · rintro ⟨hth, hev⟩
    exact ⟨env, hE, hth, hev⟩

/-- The semantic field predicate for satisfaction records. -/
def OrigFieldTruth (hDom : OrigDomModel h M) (useTheta : Bool)
    (f0 f1 f2 f3 f4 : M.Carrier) (E : HigherObj M.Carrier) : Prop :=
  (∃ (k : ℕ) (t : OrigTerm),
      f0 = M.natEmbed 0 ∧ f1 = M.natEmbed k ∧ f2 = M.natEmbed (origTermCode t) ∧
        f4 = M.natEmbed 0 ∧ OrigTermTruth hDom useTheta k t f3 E) ∨
    (∃ (k : ℕ) (P : OrigFormula),
      f0 = M.natEmbed 1 ∧ f1 = M.natEmbed k ∧ f2 = M.natEmbed (origMetaCode P) ∧
        f3 = M.natEmbed 0 ∧ f4 = M.natEmbed 0 ∧ OrigFormTruth hDom useTheta k P E)

/-- The canonical satisfaction metaclass. -/
def origSatMetaClass (hDom : OrigDomModel h M) (useTheta : Bool) : MetaClass M.Carrier :=
  mkSatMetaClass M.toUniverseModel (OrigFieldTruth hDom useTheta)

end Domain

/-- Record semantics of term satisfaction for an arbitrary metaclass. -/
def OrigTermSatSem (M : UniverseModel.{u}) (S : MetaClass M.Carrier) (k : ℕ) (t : OrigTerm)
    (val : M.Carrier) (E : HigherObj M.Carrier) : Prop :=
  ∃ r : HigherObj M.Carrier,
    Rec5Sem M r (M.natEmbed 0) (M.natEmbed k) (M.natEmbed (origTermCode t))
      val (M.natEmbed 0) E ∧ S r

/-- Record semantics of formula satisfaction for an arbitrary metaclass. -/
def OrigFormSatSem (M : UniverseModel.{u}) (S : MetaClass M.Carrier) (k : ℕ) (P : OrigFormula)
    (E : HigherObj M.Carrier) : Prop :=
  ∃ r : HigherObj M.Carrier,
    Rec5Sem M r (M.natEmbed 1) (M.natEmbed k) (M.natEmbed (origMetaCode P))
      (M.natEmbed 0) (M.natEmbed 0) E ∧ S r

section MetaClass

variable {h : ∃ κ : Ordinal.{0}, TI κ} {M : LNGNAdmissibleModel.{1}}

theorem origTermSatSem_metaClass_iff (hDom : OrigDomModel h M) (useTheta : Bool) (k : ℕ)
    (t : OrigTerm) (val : M.Carrier) (E : HigherObj M.Carrier)
    (hE : E.1 = 1) (hL : IsLayer12Like M.toUniverseModel E) :
    OrigTermSatSem M.toUniverseModel (origSatMetaClass hDom useTheta) k t val E ↔
      OrigTermTruth hDom useTheta k t val E := by
  unfold OrigTermSatSem origSatMetaClass
  rw [exists_rec5_mkSatMetaClass_iff M.toUniverseModel (OrigFieldTruth hDom useTheta)
    (M.natEmbed 0) (M.natEmbed k) (M.natEmbed (origTermCode t)) val (M.natEmbed 0) E hE hL]
  unfold OrigFieldTruth
  constructor
  · rintro (⟨k', t', _h0, h1, h2, _h4, ht⟩ | ⟨_k, _P, h01, _⟩)
    · have hk : k = k' := M.natEmbed_inj h1
      have hcode : origTermCode t = origTermCode t' := M.natEmbed_inj h2
      have htt : t = t' := origTermCode_injective hcode
      subst hk
      subst htt
      exact ht
    · have h01' : (0 : ℕ) = 1 := M.natEmbed_inj h01
      omega
  · intro ht
    left
    exact ⟨k, t, rfl, rfl, rfl, rfl, ht⟩

theorem origFormSatSem_metaClass_iff (hDom : OrigDomModel h M) (useTheta : Bool) (k : ℕ)
    (P : OrigFormula) (E : HigherObj M.Carrier)
    (hE : E.1 = 1) (hL : IsLayer12Like M.toUniverseModel E) :
    OrigFormSatSem M.toUniverseModel (origSatMetaClass hDom useTheta) k P E ↔
      OrigFormTruth hDom useTheta k P E := by
  unfold OrigFormSatSem origSatMetaClass
  rw [exists_rec5_mkSatMetaClass_iff M.toUniverseModel (OrigFieldTruth hDom useTheta)
    (M.natEmbed 1) (M.natEmbed k) (M.natEmbed (origMetaCode P)) (M.natEmbed 0)
    (M.natEmbed 0) E hE hL]
  unfold OrigFieldTruth
  constructor
  · rintro (⟨_k, _t, h10, _⟩ | ⟨k', P', _h0, h1, h2, _h3, _h4, ht⟩)
    · have h10' : (1 : ℕ) = 0 := M.natEmbed_inj h10
      omega
    · have hk : k = k' := M.natEmbed_inj h1
      have hcode : origMetaCode P = origMetaCode P' := M.natEmbed_inj h2
      have hPP : P = P' := origMetaCode_injective hcode
      subst hk
      subst hPP
      exact ht
  · intro ht
    right
    exact ⟨k, P, rfl, rfl, rfl, rfl, rfl, ht⟩

end MetaClass

section Closure

variable {h : ∃ κ : Ordinal.{0}, TI κ} {M : LNGNAdmissibleModel.{1}}

theorem origU_subset_gamma (hDom : OrigDomModel h M) (k : ℕ) :
    ∀ y ∈ origU h (origLevel k), y ∈ ZFSet.vonNeumann (hDom.gamma) := by
  intro y hy
  unfold origU at hy
  rw [ZFSet.mem_vonNeumann] at hy ⊢
  exact lt_of_lt_of_le
    (lt_trans hy (inaccOrd_lt_kappaEps0 h (cnf_toOrdinal_lt_eps0 (origCnf k)))) hDom.gamma_ge

theorem origTermSatSem_metaClass_eq (hDom : OrigDomModel h M) (useTheta : Bool) (k : ℕ)
    (t : OrigTerm) (val : M.Carrier) (E : HigherObj M.Carrier) (env : ℕ → M.Carrier)
    (hE : TotalEnvMatches M.toUniverseModel E env) :
    OrigTermSatSem M.toUniverseModel (origSatMetaClass hDom useTheta) k t val E ↔
      (useTheta = false → hasThetaTerm t = false) ∧
        val = OrigEvalTermM hDom useTheta k env t := by
  rw [origTermSatSem_metaClass_iff hDom useTheta k t val E hE.1 hE.2.1,
    origTermTruth_iff hDom hE]

theorem origFormSatSem_metaClass_eq (hDom : OrigDomModel h M) (useTheta : Bool) (k : ℕ)
    (P : OrigFormula) (E : HigherObj M.Carrier) (env : ℕ → M.Carrier)
    (hE : TotalEnvMatches M.toUniverseModel E env) :
    OrigFormSatSem M.toUniverseModel (origSatMetaClass hDom useTheta) k P E ↔
      (useTheta = false → hasTheta P = false) ∧
        OrigEvalWith (origU h (origLevel k)) (origUFnAt h (origLevel k))
          (origThetaFn h useTheta k) P (fun i => hDom.val (env i)) := by
  rw [origFormSatSem_metaClass_iff hDom useTheta k P E hE.1 hE.2.1,
    origFormTruth_iff hDom hE]

/-- The Tarski closure conditions for the term fragment of a satisfaction class. -/
def OrigSatTermClosed (hDom : OrigDomModel h M) (useTheta : Bool)
    (S : MetaClass M.Carrier) : Prop :=
  (∀ (k : ℕ) (E : HigherObj M.Carrier) (env : ℕ → M.Carrier),
    TotalEnvMatches M.toUniverseModel E env → ∀ (i : ℕ) (val : M.Carrier),
      OrigTermSatSem M.toUniverseModel S k (.var i) val E ↔ val = env i) ∧
  (∀ k E env, TotalEnvMatches M.toUniverseModel E env → ∀ (i : ℕ) (val : M.Carrier),
      OrigTermSatSem M.toUniverseModel S k (.const i) val E ↔ val = M.natEmbed 0) ∧
  (∀ k E env, TotalEnvMatches M.toUniverseModel E env → ∀ (s : OrigTerm) (val : M.Carrier),
      (useTheta = false → hasThetaTerm s = false) →
      (OrigTermSatSem M.toUniverseModel S k (.univ s) val E ↔
        ∃ v : M.Carrier, OrigTermSatSem M.toUniverseModel S k s v E ∧
          val = origUnivM hDom k v)) ∧
  (∀ k E env, TotalEnvMatches M.toUniverseModel E env → ∀ (s : OrigTerm) (val : M.Carrier),
      (useTheta = false → hasThetaTerm (.theta s) = false) →
      (OrigTermSatSem M.toUniverseModel S k (.theta s) val E ↔
        ∃ v : M.Carrier, OrigTermSatSem M.toUniverseModel S k s v E ∧
          val = origThetaM hDom k v)) ∧
  (∀ k E env, TotalEnvMatches M.toUniverseModel E env →
      ∀ (i : ℕ) (args : OrigTermList) (val : M.Carrier),
        (useTheta = false → hasThetaTerm (.func i args) = false) →
        (OrigTermSatSem M.toUniverseModel S k (.func i args) val E ↔ val = M.natEmbed 0))

/-- The Tarski closure conditions for the formula fragment of a satisfaction class. -/
def OrigSatFormClosed (_hDom : OrigDomModel h M) (useTheta : Bool)
    (S : MetaClass M.Carrier) : Prop :=
  (∀ k E env, TotalEnvMatches M.toUniverseModel E env →
      (OrigFormSatSem M.toUniverseModel S k .bot E ↔ False)) ∧
  (∀ k E env, TotalEnvMatches M.toUniverseModel E env →
      ∀ (t₁ t₂ : OrigTerm),
        (useTheta = false → hasTheta (.mem t₁ t₂) = false) →
        (OrigFormSatSem M.toUniverseModel S k (.mem t₁ t₂) E ↔
          ∃ v₁ v₂ : M.Carrier, OrigTermSatSem M.toUniverseModel S k t₁ v₁ E ∧
            OrigTermSatSem M.toUniverseModel S k t₂ v₂ E ∧ M.mem v₁ v₂)) ∧
  (∀ k E env, TotalEnvMatches M.toUniverseModel E env →
      ∀ (i : ℕ) (args : OrigTermList),
        (OrigFormSatSem M.toUniverseModel S k (.rel i args) E ↔ False)) ∧
  (∀ k E env, TotalEnvMatches M.toUniverseModel E env → ∀ (P : OrigFormula),
      (useTheta = false → hasTheta (.neg P) = false) →
      (OrigFormSatSem M.toUniverseModel S k (.neg P) E ↔
        ¬ OrigFormSatSem M.toUniverseModel S k P E)) ∧
  (∀ k E env, TotalEnvMatches M.toUniverseModel E env → ∀ (P Q : OrigFormula),
      (useTheta = false → hasTheta (.imp P Q) = false) →
      (OrigFormSatSem M.toUniverseModel S k (.imp P Q) E ↔
        (OrigFormSatSem M.toUniverseModel S k P E →
          OrigFormSatSem M.toUniverseModel S k Q E))) ∧
  (∀ k E env, TotalEnvMatches M.toUniverseModel E env → ∀ (i : ℕ) (P : OrigFormula),
      (useTheta = false → hasTheta (.ex i P) = false) →
      (OrigFormSatSem M.toUniverseModel S k (.ex i P) E ↔
        ∃ y : M.Carrier, M.mem y (univCarrier M (origCnf k)) ∧
          ∃ E' : HigherObj M.Carrier,
            TotalEnvMatches M.toUniverseModel E' (Function.update env i y) ∧
              OrigFormSatSem M.toUniverseModel S k P E'))

/-- The pure metalevel closure predicate: `S` is closed, and when `θ` is
permitted an auxiliary `θ`-free closed class `S_minus` is required. -/
def OrigSatClosed (hDom : OrigDomModel h M) (useTheta : Bool)
    (S_minus S : MetaClass M.Carrier) : Prop :=
  OrigSatTermClosed hDom useTheta S ∧ OrigSatFormClosed hDom useTheta S ∧
    (useTheta = true → OrigSatTermClosed hDom false S_minus ∧ OrigSatFormClosed hDom false S_minus)

end Closure
