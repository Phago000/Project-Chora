/-
Copyright (c) 2026 Project Chora. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Project Chora
-/
module
public import Chora.OrigSatSoundness
/-!
# The carrier-restricted original satisfaction closure

`OrigSatClosedInU` has the same fields as `OrigSatClosed`, but every
environment hypothesis `TotalEnvMatches M E env` additionally carries the
containment `∀ k, env k ∈ univCarrier M (origCnf k)`.  The `f1` slot of a
record is the natural level index `k`, so the carrier is indexed by
`origCnf k` (not by `cnfOfNat k`).  No other change is made: in particular
the unary witness clauses are not further restricted.  Consequently the full
`OrigSatClosed` weakens to `OrigSatClosedInU`, and the canonical metaclass is
`OrigSatClosedInU` at both values of `useTheta`.
-/
set_option linter.style.longLine false
set_option linter.unusedSimpArgs false
set_option linter.style.multiGoal false
set_option linter.style.numericProjections false
set_option linter.longDeclaration false
set_option linter.unusedVariables false
@[expose] public section

variable {h : ∃ κ : Ordinal.{0}, TI κ} {M : LNGNAdmissibleModel.{1}}

/-- Term closure for environments contained in the carrier at level `k`. -/
def OrigSatTermClosedInU (hDom : OrigDomModel h M) (useTheta : Bool)
    (S : MetaClass M.Carrier) : Prop :=
  (∀ (k : ℕ) (E : HigherObj M.Carrier) (env : ℕ → M.Carrier),
    TotalEnvMatches M.toUniverseModel E env →
    (∀ j : ℕ, M.mem (env j) (univCarrier M (origCnf k))) →
      ∀ (i : ℕ) (val : M.Carrier),
        OrigTermSatSem M.toUniverseModel S k (.var i) val E ↔ val = env i) ∧
  (∀ k E env, TotalEnvMatches M.toUniverseModel E env →
    (∀ j : ℕ, M.mem (env j) (univCarrier M (origCnf k))) →
      ∀ (i : ℕ) (val : M.Carrier),
        OrigTermSatSem M.toUniverseModel S k (.const i) val E ↔ val = M.natEmbed 0) ∧
  (∀ k E env, TotalEnvMatches M.toUniverseModel E env →
    (∀ j : ℕ, M.mem (env j) (univCarrier M (origCnf k))) →
      ∀ (s : OrigTerm) (val : M.Carrier),
        (useTheta = false → hasThetaTerm s = false) →
        (OrigTermSatSem M.toUniverseModel S k (.univ s) val E ↔
          ∃ v : M.Carrier, OrigTermSatSem M.toUniverseModel S k s v E ∧
            val = origUnivM hDom k v)) ∧
  (∀ k E env, TotalEnvMatches M.toUniverseModel E env →
    (∀ j : ℕ, M.mem (env j) (univCarrier M (origCnf k))) →
      ∀ (s : OrigTerm) (val : M.Carrier),
        (useTheta = false → hasThetaTerm (.theta s) = false) →
        (OrigTermSatSem M.toUniverseModel S k (.theta s) val E ↔
          ∃ v : M.Carrier, OrigTermSatSem M.toUniverseModel S k s v E ∧
            val = origThetaM hDom k v)) ∧
  (∀ k E env, TotalEnvMatches M.toUniverseModel E env →
    (∀ j : ℕ, M.mem (env j) (univCarrier M (origCnf k))) →
      ∀ (i : ℕ) (args : OrigTermList) (val : M.Carrier),
        (useTheta = false → hasThetaTerm (.func i args) = false) →
        (OrigTermSatSem M.toUniverseModel S k (.func i args) val E ↔ val = M.natEmbed 0))

/-- Formula closure for environments contained in the carrier at level `k`. -/
def OrigSatFormClosedInU (hDom : OrigDomModel h M) (useTheta : Bool)
    (S : MetaClass M.Carrier) : Prop :=
  (∀ k E env, TotalEnvMatches M.toUniverseModel E env →
      (∀ j : ℕ, M.mem (env j) (univCarrier M (origCnf k))) →
      (OrigFormSatSem M.toUniverseModel S k .bot E ↔ False)) ∧
  (∀ k E env, TotalEnvMatches M.toUniverseModel E env →
      (∀ j : ℕ, M.mem (env j) (univCarrier M (origCnf k))) →
      ∀ (t₁ t₂ : OrigTerm),
        (useTheta = false → hasTheta (.mem t₁ t₂) = false) →
        (OrigFormSatSem M.toUniverseModel S k (.mem t₁ t₂) E ↔
          ∃ v₁ v₂ : M.Carrier, OrigTermSatSem M.toUniverseModel S k t₁ v₁ E ∧
            OrigTermSatSem M.toUniverseModel S k t₂ v₂ E ∧ M.mem v₁ v₂)) ∧
  (∀ k E env, TotalEnvMatches M.toUniverseModel E env →
      (∀ j : ℕ, M.mem (env j) (univCarrier M (origCnf k))) →
      ∀ (i : ℕ) (args : OrigTermList),
        (useTheta = false → hasTheta (.rel i args) = false) →
        (OrigFormSatSem M.toUniverseModel S k (.rel i args) E ↔ False)) ∧
  (∀ k E env, TotalEnvMatches M.toUniverseModel E env →
      (∀ j : ℕ, M.mem (env j) (univCarrier M (origCnf k))) →
      ∀ (P : OrigFormula),
        (useTheta = false → hasTheta (.neg P) = false) →
        (OrigFormSatSem M.toUniverseModel S k (.neg P) E ↔
          ¬ OrigFormSatSem M.toUniverseModel S k P E)) ∧
  (∀ k E env, TotalEnvMatches M.toUniverseModel E env →
      (∀ j : ℕ, M.mem (env j) (univCarrier M (origCnf k))) →
      ∀ (P Q : OrigFormula),
        (useTheta = false → hasTheta (.imp P Q) = false) →
        (OrigFormSatSem M.toUniverseModel S k (.imp P Q) E ↔
          (OrigFormSatSem M.toUniverseModel S k P E →
            OrigFormSatSem M.toUniverseModel S k Q E))) ∧
  (∀ k E env, TotalEnvMatches M.toUniverseModel E env →
      (∀ j : ℕ, M.mem (env j) (univCarrier M (origCnf k))) →
      ∀ (i : ℕ) (P : OrigFormula),
        (useTheta = false → hasTheta (.ex i P) = false) →
        (OrigFormSatSem M.toUniverseModel S k (.ex i P) E ↔
          ∃ y : M.Carrier, M.mem y (univCarrier M (origCnf k)) ∧
            ∃ E' : HigherObj M.Carrier,
              TotalEnvMatches M.toUniverseModel E' (Function.update env i y) ∧
                OrigFormSatSem M.toUniverseModel S k P E'))

/-- Restricted closure predicate matching the formulas whose guards enforce
`env ⊆ univCarrier M (origCnf k)`. -/
def OrigSatClosedInU (hDom : OrigDomModel h M) (useTheta : Bool)
    (S_minus S : MetaClass M.Carrier) : Prop :=
  OrigSatTermClosedInU hDom useTheta S ∧ OrigSatFormClosedInU hDom useTheta S ∧
    (useTheta = true → OrigSatTermClosedInU hDom false S_minus ∧
      OrigSatFormClosedInU hDom false S_minus)

theorem origSatTermClosed_to_inU (hDom : OrigDomModel h M) (useTheta : Bool)
    {S : MetaClass M.Carrier} (hS : OrigSatTermClosed hDom useTheta S) :
    OrigSatTermClosedInU hDom useTheta S := by
  rcases hS with ⟨hv, hc, hu, ht, hf⟩
  exact ⟨fun k E env hTE _ => hv k E env hTE,
    fun k E env hTE _ => hc k E env hTE,
    fun k E env hTE _ => hu k E env hTE,
    fun k E env hTE _ => ht k E env hTE,
    fun k E env hTE _ => hf k E env hTE⟩

theorem origSatFormClosed_to_inU (hDom : OrigDomModel h M) (useTheta : Bool)
    {S : MetaClass M.Carrier} (hS : OrigSatFormClosed hDom useTheta S) :
    OrigSatFormClosedInU hDom useTheta S := by
  rcases hS with ⟨hb, hm, hr, hn, hi, he⟩
  exact ⟨fun k E env hTE _ => hb k E env hTE,
    fun k E env hTE _ => hm k E env hTE,
    fun k E env hTE _ i args _ => hr k E env hTE i args,
    fun k E env hTE _ => hn k E env hTE,
    fun k E env hTE _ => hi k E env hTE,
    fun k E env hTE _ => he k E env hTE⟩

theorem origSatClosed_to_inU (hDom : OrigDomModel h M) (useTheta : Bool)
    {S_minus S : MetaClass M.Carrier} (hS : OrigSatClosed hDom useTheta S_minus S) :
    OrigSatClosedInU hDom useTheta S_minus S :=
  ⟨origSatTermClosed_to_inU hDom useTheta hS.1,
    origSatFormClosed_to_inU hDom useTheta hS.2.1,
    fun hb => ⟨origSatTermClosed_to_inU hDom false (hS.2.2 hb).1,
      origSatFormClosed_to_inU hDom false (hS.2.2 hb).2⟩⟩

/-! ## Uniqueness for the restricted predicate -/

theorem origSatTerm_unique_of_closed_inU (hDom : OrigDomModel h M) (useTheta : Bool)
    {S₁ S₂ : MetaClass M.Carrier}
    (h₁ : OrigSatTermClosedInU hDom useTheta S₁)
    (h₂ : OrigSatTermClosedInU hDom useTheta S₂) :
    ∀ (t : OrigTerm) (k : ℕ) (val : M.Carrier) (E : HigherObj M.Carrier)
      (env : ℕ → M.Carrier), TotalEnvMatches M.toUniverseModel E env →
      (∀ j : ℕ, M.mem (env j) (univCarrier M (origCnf k))) →
      (useTheta = false → hasThetaTerm t = false) →
      (OrigTermSatSem M.toUniverseModel S₁ k t val E ↔
        OrigTermSatSem M.toUniverseModel S₂ k t val E) := by
  rcases h₁ with ⟨h1v, h1c, h1u, h1t, h1f⟩
  rcases h₂ with ⟨h2v, h2c, h2u, h2t, h2f⟩
  intro t
  induction t using OrigTerm.rec (motive_2 := fun _ => True) with
  | var i =>
      intro k val E env hE hInU _
      rw [h1v k E env hE hInU i val, h2v k E env hE hInU i val]
  | const i =>
      intro k val E env hE hInU _
      rw [h1c k E env hE hInU i val, h2c k E env hE hInU i val]
  | univ s ih =>
      intro k val E env hE hInU hpre
      rw [h1u k E env hE hInU s val hpre, h2u k E env hE hInU s val hpre]
      exact ⟨fun ⟨v, hsv, hval⟩ => ⟨v, (ih k v E env hE hInU hpre).1 hsv, hval⟩,
        fun ⟨v, hsv, hval⟩ => ⟨v, (ih k v E env hE hInU hpre).2 hsv, hval⟩⟩
  | theta s ih =>
      intro k val E env hE hInU hpre
      have huse : useTheta = true := by
        cases useTheta with
        | false => have hc := hpre rfl; simp [hasThetaTerm] at hc
        | true => rfl
      subst huse
      have hpreS : true = false → hasThetaTerm s = false := fun hf => by simp at hf
      rw [h1t k E env hE hInU s val hpre, h2t k E env hE hInU s val hpre]
      exact ⟨fun ⟨v, hsv, hval⟩ => ⟨v, (ih k v E env hE hInU hpreS).1 hsv, hval⟩,
        fun ⟨v, hsv, hval⟩ => ⟨v, (ih k v E env hE hInU hpreS).2 hsv, hval⟩⟩
  | func i args _ =>
      intro k val E env hE hInU hpre
      rw [h1f k E env hE hInU i args val hpre, h2f k E env hE hInU i args val hpre]
  | nil => trivial
  | cons t ts _ _ => trivial

theorem origSatForm_unique_of_closed_inU (hDom : OrigDomModel h M) (useTheta : Bool)
    {S₁ S₂ : MetaClass M.Carrier}
    (ht₁ : OrigSatTermClosedInU hDom useTheta S₁)
    (ht₂ : OrigSatTermClosedInU hDom useTheta S₂)
    (h₁ : OrigSatFormClosedInU hDom useTheta S₁)
    (h₂ : OrigSatFormClosedInU hDom useTheta S₂) :
    ∀ (P : OrigFormula) (k : ℕ) (E : HigherObj M.Carrier) (env : ℕ → M.Carrier),
      TotalEnvMatches M.toUniverseModel E env →
      (∀ j : ℕ, M.mem (env j) (univCarrier M (origCnf k))) →
      (useTheta = false → hasTheta P = false) →
      (OrigFormSatSem M.toUniverseModel S₁ k P E ↔
        OrigFormSatSem M.toUniverseModel S₂ k P E) := by
  rcases h₁ with ⟨h1b, h1m, h1r, h1n, h1i, h1e⟩
  rcases h₂ with ⟨h2b, h2m, h2r, h2n, h2i, h2e⟩
  intro P
  induction P with
  | bot =>
      intro k E env hE hInU _
      rw [h1b k E env hE hInU, h2b k E env hE hInU]
  | mem t₁ t₂ =>
      intro k E env hE hInU hpre
      rw [h1m k E env hE hInU t₁ t₂ hpre, h2m k E env hE hInU t₁ t₂ hpre]
      have hp1 : useTheta = false → hasThetaTerm t₁ = false := fun hf =>
        (Bool.or_eq_false_iff.mp (hpre hf)).1
      have hp2 : useTheta = false → hasThetaTerm t₂ = false := fun hf =>
        (Bool.or_eq_false_iff.mp (hpre hf)).2
      exact ⟨fun ⟨v₁, v₂, hA, hB, hmem⟩ =>
          ⟨v₁, v₂,
            (origSatTerm_unique_of_closed_inU hDom useTheta ht₁ ht₂ t₁ k v₁ E env
              hE hInU hp1).1 hA,
            (origSatTerm_unique_of_closed_inU hDom useTheta ht₁ ht₂ t₂ k v₂ E env
              hE hInU hp2).1 hB, hmem⟩,
        fun ⟨v₁, v₂, hA, hB, hmem⟩ =>
          ⟨v₁, v₂,
            (origSatTerm_unique_of_closed_inU hDom useTheta ht₁ ht₂ t₁ k v₁ E env
              hE hInU hp1).2 hA,
            (origSatTerm_unique_of_closed_inU hDom useTheta ht₁ ht₂ t₂ k v₂ E env
              hE hInU hp2).2 hB, hmem⟩⟩
  | rel i args =>
      intro k E env hE hInU hpre
      rw [h1r k E env hE hInU i args hpre, h2r k E env hE hInU i args hpre]
  | neg P ih =>
      intro k E env hE hInU hpre
      rw [h1n k E env hE hInU P hpre, h2n k E env hE hInU P hpre, ih k E env hE hInU hpre]
  | imp P Q ihP ihQ =>
      intro k E env hE hInU hpre
      rw [h1i k E env hE hInU P Q hpre, h2i k E env hE hInU P Q hpre]
      have hpP : useTheta = false → hasTheta P = false := fun hf =>
        (Bool.or_eq_false_iff.mp (hpre hf)).1
      have hpQ : useTheta = false → hasTheta Q = false := fun hf =>
        (Bool.or_eq_false_iff.mp (hpre hf)).2
      rw [ihP k E env hE hInU hpP, ihQ k E env hE hInU hpQ]
  | ex i P ih =>
      intro k E env hE hInU hpre
      rw [h1e k E env hE hInU i P hpre, h2e k E env hE hInU i P hpre]
      have hpP : useTheta = false → hasTheta P = false := fun hf => hpre hf
      refine ⟨fun ⟨y, hmemY, E', hmat, hsat⟩ => ?_,
        fun ⟨y, hmemY, E', hmat, hsat⟩ => ?_⟩
      · have hInU'' : ∀ j : ℕ, M.mem (Function.update env i y j)
            (univCarrier M (origCnf k)) := by
          intro j
          by_cases hji : j = i
          · subst hji; simpa [Function.update] using hmemY
          · simpa [Function.update, hji] using hInU j
        refine ⟨y, hmemY, E', hmat, (ih k E' (Function.update env i y) hmat hInU'' hpP).1 hsat⟩
      · have hInU'' : ∀ j : ℕ, M.mem (Function.update env i y j)
            (univCarrier M (origCnf k)) := by
          intro j
          by_cases hji : j = i
          · subst hji; simpa [Function.update] using hmemY
          · simpa [Function.update, hji] using hInU j
        refine ⟨y, hmemY, E', hmat, (ih k E' (Function.update env i y) hmat hInU'' hpP).2 hsat⟩

theorem origSat_unique_of_closed_inU (hDom : OrigDomModel h M) (useTheta : Bool)
    {S_minus S₁ S₂ : MetaClass M.Carrier}
    (h₁ : OrigSatClosedInU hDom useTheta S_minus S₁)
    (h₂ : OrigSatClosedInU hDom useTheta S_minus S₂) :
    (∀ (t : OrigTerm) (k : ℕ) (val : M.Carrier) (E : HigherObj M.Carrier)
      (env : ℕ → M.Carrier), TotalEnvMatches M.toUniverseModel E env →
      (∀ j : ℕ, M.mem (env j) (univCarrier M (origCnf k))) →
      (useTheta = false → hasThetaTerm t = false) →
      (OrigTermSatSem M.toUniverseModel S₁ k t val E ↔
        OrigTermSatSem M.toUniverseModel S₂ k t val E)) ∧
    (∀ (P : OrigFormula) (k : ℕ) (E : HigherObj M.Carrier) (env : ℕ → M.Carrier),
      TotalEnvMatches M.toUniverseModel E env →
      (∀ j : ℕ, M.mem (env j) (univCarrier M (origCnf k))) →
      (useTheta = false → hasTheta P = false) →
      (OrigFormSatSem M.toUniverseModel S₁ k P E ↔
        OrigFormSatSem M.toUniverseModel S₂ k P E)) := by
  rcases h₁ with ⟨ht₁, hf₁, _⟩
  rcases h₂ with ⟨ht₂, hf₂, _⟩
  exact ⟨origSatTerm_unique_of_closed_inU hDom useTheta ht₁ ht₂,
    origSatForm_unique_of_closed_inU hDom useTheta ht₁ ht₂ hf₁ hf₂⟩

/-! ## The canonical metaclass is restricted-closed -/

theorem origSatClosedInU_metaClass_false (hDom : OrigDomModel h M)
    (S_minus : MetaClass M.Carrier) :
    OrigSatClosedInU hDom false S_minus (origSatMetaClass hDom false) :=
  origSatClosed_to_inU hDom false (origSatClosed_metaClass_false hDom S_minus)

theorem origSatClosedInU_metaClass_true (hDom : OrigDomModel h M)
    (S_minus : MetaClass M.Carrier)
    (hSm : OrigSatClosedInU hDom false S_minus S_minus) :
    OrigSatClosedInU hDom true S_minus (origSatMetaClass hDom true) :=
  ⟨origSatTermClosed_to_inU hDom true (origSatTermClosed_metaClass hDom true),
    origSatFormClosed_to_inU hDom true (origSatFormClosed_metaClass hDom true),
    fun _ => ⟨hSm.1, hSm.2.1⟩⟩

/-- The canonical metaclass is restricted-closed for both values of `useTheta`. -/
theorem origSatClosedInU_metaClass (hDom : OrigDomModel h M) :
    (∀ S_minus : MetaClass M.Carrier,
      OrigSatClosedInU hDom false S_minus (origSatMetaClass hDom false)) ∧
    (∀ S_minus : MetaClass M.Carrier, OrigSatClosedInU hDom false S_minus S_minus →
      OrigSatClosedInU hDom true S_minus (origSatMetaClass hDom true)) :=
  ⟨origSatClosedInU_metaClass_false hDom,
    fun _ hSm => origSatClosedInU_metaClass_true hDom _ hSm⟩

/-- Restricted uniqueness of an `OrigSatClosedInU` class against the canonical
class. -/
theorem origSat_unique_of_closed_inU_metaClass (hDom : OrigDomModel h M)
    (useTheta : Bool) {S_minus S : MetaClass M.Carrier}
    (hS : OrigSatClosedInU hDom useTheta S_minus S) :
    (∀ (t : OrigTerm) (k : ℕ) (val : M.Carrier) (E : HigherObj M.Carrier)
      (env : ℕ → M.Carrier), TotalEnvMatches M.toUniverseModel E env →
      (∀ j : ℕ, M.mem (env j) (univCarrier M (origCnf k))) →
      (useTheta = false → hasThetaTerm t = false) →
      (OrigTermSatSem M.toUniverseModel S k t val E ↔
        OrigTermSatSem M.toUniverseModel (origSatMetaClass hDom useTheta) k t val E)) ∧
    (∀ (P : OrigFormula) (k : ℕ) (E : HigherObj M.Carrier) (env : ℕ → M.Carrier),
      TotalEnvMatches M.toUniverseModel E env →
      (∀ j : ℕ, M.mem (env j) (univCarrier M (origCnf k))) →
      (useTheta = false → hasTheta P = false) →
      (OrigFormSatSem M.toUniverseModel S k P E ↔
        OrigFormSatSem M.toUniverseModel (origSatMetaClass hDom useTheta) k P E)) := by
  cases useTheta with
  | false =>
      exact origSat_unique_of_closed_inU hDom false hS
        (origSatClosedInU_metaClass_false hDom S_minus)
  | true =>
      exact origSat_unique_of_closed_inU hDom true hS
        (origSatClosedInU_metaClass_true hDom S_minus (by
          rcases hS.2.2 rfl with ⟨ht, hf⟩
          exact ⟨ht, hf, fun hb => by simp at hb⟩))
