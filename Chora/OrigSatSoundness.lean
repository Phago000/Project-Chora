/-
Copyright (c) 2026 Project Chora. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Project Chora
-/
module
public import Chora.OrigSatBase2
/-!
# Soundness and uniqueness of the canonical satisfaction class

The canonical class `origSatMetaClass` satisfies the Tarski closure conditions
for both values of `useTheta`, and any two closed classes agree on all
well-coded terms and formulas, uniformly over environments matching
`TotalEnvMatches`.
-/
set_option linter.style.longLine false
set_option linter.unusedSimpArgs false
set_option linter.style.multiGoal false
set_option linter.style.numericProjections false
set_option linter.longDeclaration false
@[expose] public section

section Soundness

variable {h : ∃ κ : Ordinal.{0}, TI κ} {M : LNGNAdmissibleModel.{1}}

theorem origSatTermClosed_metaClass (hDom : OrigDomModel h M) (useTheta : Bool) :
    OrigSatTermClosed hDom useTheta (origSatMetaClass hDom useTheta) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro k E env hE i val
    rw [origTermSatSem_metaClass_eq hDom useTheta k (.var i) val E env hE]
    simp [OrigEvalTermM, hasThetaTerm]
  · intro k E env hE i val
    rw [origTermSatSem_metaClass_eq hDom useTheta k (.const i) val E env hE]
    simp [OrigEvalTermM, hasThetaTerm]
  · intro k E env hE s val hpre
    rw [origTermSatSem_metaClass_eq hDom useTheta k (.univ s) val E env hE]
    constructor
    · rintro ⟨hth, hval⟩
      have hts : OrigTermSatSem M.toUniverseModel (origSatMetaClass hDom useTheta) k s
          (OrigEvalTermM hDom useTheta k env s) E :=
        (origTermSatSem_metaClass_eq hDom useTheta k s _ E env hE).2 ⟨fun hf => hth hf, rfl⟩
      exact ⟨OrigEvalTermM hDom useTheta k env s, hts, by simpa [OrigEvalTermM] using hval⟩
    · rintro ⟨v, hv, hval⟩
      rcases (origTermSatSem_metaClass_eq hDom useTheta k s v E env hE).1 hv with ⟨hthS, hvs⟩
      refine ⟨fun hf => hthS hf, ?_⟩
      rw [hval, hvs]
      simp [OrigEvalTermM]
  · intro k E env hE s val hpre
    have huse : useTheta = true := by
      cases useTheta with
      | false =>
          have hc := hpre rfl
          simp [hasThetaTerm] at hc
      | true => rfl
    subst huse
    rw [origTermSatSem_metaClass_eq hDom true k (.theta s) val E env hE]
    constructor
    · rintro ⟨_, hval⟩
      have hts : OrigTermSatSem M.toUniverseModel (origSatMetaClass hDom true) k s
          (OrigEvalTermM hDom true k env s) E :=
        (origTermSatSem_metaClass_eq hDom true k s _ E env hE).2 ⟨fun hf => by simp at hf, rfl⟩
      exact ⟨OrigEvalTermM hDom true k env s, hts, by simpa [OrigEvalTermM] using hval⟩
    · rintro ⟨v, hv, hval⟩
      rcases (origTermSatSem_metaClass_eq hDom true k s v E env hE).1 hv with ⟨_, hvs⟩
      exact ⟨fun hf => by simp at hf, by rw [hval, hvs]; simp [OrigEvalTermM]⟩
  · refine fun k E env hE i args val hpre => ?_
    rw [origTermSatSem_metaClass_eq hDom useTheta k (.func i args) val E env hE]
    constructor
    · rintro ⟨_, h⟩; exact h
    · intro h; exact ⟨hpre, h⟩

theorem origSatFormClosed_metaClass (hDom : OrigDomModel h M) (useTheta : Bool) :
    OrigSatFormClosed hDom useTheta (origSatMetaClass hDom useTheta) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro k E env hE
    rw [origFormSatSem_metaClass_eq hDom useTheta k .bot E env hE]
    simp [OrigEvalWith, hasTheta]
  · intro k E env hE t₁ t₂ hpre
    rw [origFormSatSem_metaClass_eq hDom useTheta k (.mem t₁ t₂) E env hE]
    have hmemE : OrigEvalWith (origU h (origLevel k)) (origUFnAt h (origLevel k))
        (origThetaFn h useTheta k) (.mem t₁ t₂) (fun i => hDom.val (env i)) ↔
        M.mem (OrigEvalTermM hDom useTheta k env t₁) (OrigEvalTermM hDom useTheta k env t₂) := by
      simp only [OrigEvalWith]
      rw [← val_OrigEvalTermM hDom useTheta k env t₁,
        ← val_OrigEvalTermM hDom useTheta k env t₂]
      exact (hDom.val_mem_iff _ _).symm
    constructor
    · rintro ⟨hth, hev⟩
      have hmem := hmemE.1 hev
      have hth1 : useTheta = false → hasThetaTerm t₁ = false := fun hf =>
        (Bool.or_eq_false_iff.mp (hth hf)).1
      have hth2 : useTheta = false → hasThetaTerm t₂ = false := fun hf =>
        (Bool.or_eq_false_iff.mp (hth hf)).2
      refine ⟨OrigEvalTermM hDom useTheta k env t₁, OrigEvalTermM hDom useTheta k env t₂,
        ?_, ?_, hmem⟩
      · exact (origTermSatSem_metaClass_eq hDom useTheta k t₁ _ E env hE).2 ⟨hth1, rfl⟩
      · exact (origTermSatSem_metaClass_eq hDom useTheta k t₂ _ E env hE).2 ⟨hth2, rfl⟩
    · rintro ⟨v₁, v₂, hv₁, hv₂, hmem⟩
      rcases (origTermSatSem_metaClass_eq hDom useTheta k t₁ v₁ E env hE).1 hv₁ with ⟨hth1, hv1⟩
      rcases (origTermSatSem_metaClass_eq hDom useTheta k t₂ v₂ E env hE).1 hv₂ with ⟨hth2, hv2⟩
      exact ⟨fun hf => by simp [hasTheta, hth1 hf, hth2 hf],
        hmemE.2 (by rw [← hv1, ← hv2]; exact hmem)⟩
  · intro k E env hE i args
    rw [origFormSatSem_metaClass_eq hDom useTheta k (.rel i args) E env hE]
    simp [OrigEvalWith]
  · intro k E env hE P hpre
    rw [origFormSatSem_metaClass_eq hDom useTheta k (.neg P) E env hE,
      origFormSatSem_metaClass_eq hDom useTheta k P E env hE]
    simp only [OrigEvalWith]
    constructor
    · rintro ⟨_, hn⟩ ⟨_, he⟩
      exact hn he
    · intro h
      exact ⟨hpre, fun he => h ⟨hpre, he⟩⟩
  · refine fun k E env hE P Q hpre => ?_
    rw [origFormSatSem_metaClass_eq hDom useTheta k (.imp P Q) E env hE,
      origFormSatSem_metaClass_eq hDom useTheta k P E env hE,
      origFormSatSem_metaClass_eq hDom useTheta k Q E env hE]
    simp only [OrigEvalWith]
    have hpP : useTheta = false → hasTheta P = false := fun hf =>
      (Bool.or_eq_false_iff.mp (hpre hf)).1
    have hpQ : useTheta = false → hasTheta Q = false := fun hf =>
      (Bool.or_eq_false_iff.mp (hpre hf)).2
    constructor
    · rintro ⟨_, h⟩ ⟨_, heP⟩
      exact ⟨hpQ, h heP⟩
    · intro h
      refine ⟨hpre, fun heP => ?_⟩
      exact (h ⟨hpP, heP⟩).2
  · intro k E env hE i P hpre
    rw [origFormSatSem_metaClass_eq hDom useTheta k (.ex i P) E env hE]
    constructor
    · rintro ⟨hth, hex⟩
      rcases hex with ⟨yZ, hyU, hyE⟩
      have hpreP : useTheta = false → hasTheta P = false := fun hf => hth hf
      have hval : hDom.val (origValPre hDom yZ) = yZ :=
        origValPre_val hDom (origU_subset_gamma hDom k yZ hyU)
      let y : M.Carrier := origValPre hDom yZ
      let env' : ℕ → M.Carrier := Function.update env i y
      let E' : HigherObj M.Carrier := totalEnvObj M.toUniverseModel env'
      have hmat : TotalEnvMatches M.toUniverseModel E' env' :=
        totalEnvMatches_totalEnvObj M.toUniverseModel env'
      have hdval : (fun j => hDom.val (env' j)) =
          Function.update (fun j => hDom.val (env j)) i yZ := by
        funext j
        by_cases hji : j = i
        · subst hji
          simpa [env', y, Function.update] using hval
        · simp [env', Function.update, hji]
      have hmemY : M.mem y (univCarrier M (origCnf k)) := by
        rw [hDom.val_mem_iff]
        have hU : hDom.val (univCarrier M (origCnf k)) = origU h (origLevel k) :=
          hDom.univCarrier_val (origCnf k)
        rw [hU]
        change hDom.val (origValPre hDom yZ) ∈ origU h (origLevel k)
        rw [hval]
        exact hyU
      have htruthP : OrigFormTruth hDom useTheta k P E' :=
        (origFormTruth_iff hDom hmat).2 ⟨hpreP, by rw [hdval]; exact hyE⟩
      have hsatP : OrigFormSatSem M.toUniverseModel (origSatMetaClass hDom useTheta) k P E' :=
        (origFormSatSem_metaClass_iff hDom useTheta k P E' rfl
          (totalEnvObj_layer12Like M.toUniverseModel env')).2 htruthP
      exact ⟨y, hmemY, E', hmat, hsatP⟩
    · rintro ⟨y, hmemY, E', hmat, hsatP⟩
      have htruth : OrigFormTruth hDom useTheta k P E' :=
        (origFormSatSem_metaClass_iff hDom useTheta k P E' hmat.1 hmat.2.1).1 hsatP
      rcases (origFormTruth_iff hDom hmat).1 htruth with ⟨hthP, hev⟩
      have hyU : hDom.val y ∈ origU h (origLevel k) := by
        rw [← show hDom.val (univCarrier M (origCnf k)) = origU h (origLevel k) from
          hDom.univCarrier_val (origCnf k)]
        rw [← hDom.val_mem_iff]
        exact hmemY
      have hdval : (fun j => hDom.val (Function.update env i y j)) =
          Function.update (fun j => hDom.val (env j)) i (hDom.val y) := by
        funext j
        by_cases hji : j = i
        · subst hji; simp [Function.update]
        · simp [Function.update, hji]
      refine ⟨hpre, ?_⟩
      refine ⟨hDom.val y, hyU, ?_⟩
      rw [hdval] at hev
      exact hev

theorem origSatClosedCore_metaClass (hDom : OrigDomModel h M) (useTheta : Bool) :
    OrigSatTermClosed hDom useTheta (origSatMetaClass hDom useTheta) ∧
      OrigSatFormClosed hDom useTheta (origSatMetaClass hDom useTheta) :=
  ⟨origSatTermClosed_metaClass hDom useTheta, origSatFormClosed_metaClass hDom useTheta⟩

theorem origSatClosed_metaClass_false (hDom : OrigDomModel h M) (S_minus : MetaClass M.Carrier) :
    OrigSatClosed hDom false S_minus (origSatMetaClass hDom false) :=
  ⟨(origSatClosedCore_metaClass hDom false).1,
    (origSatClosedCore_metaClass hDom false).2, fun hb => by simp at hb⟩

theorem origSatClosed_metaClass_true (hDom : OrigDomModel h M) {S_minus : MetaClass M.Carrier}
    (hS : OrigSatClosed hDom false S_minus S_minus) :
    OrigSatClosed hDom true S_minus (origSatMetaClass hDom true) :=
  ⟨(origSatClosedCore_metaClass hDom true).1,
    (origSatClosedCore_metaClass hDom true).2, fun _ => ⟨hS.1, hS.2.1⟩⟩

theorem origSatClosed_metaClass (hDom : OrigDomModel h M) :
    (∀ S_minus : MetaClass M.Carrier,
      OrigSatClosed hDom false S_minus (origSatMetaClass hDom false)) ∧
    (∀ S_minus : MetaClass M.Carrier, OrigSatClosed hDom false S_minus S_minus →
      OrigSatClosed hDom true S_minus (origSatMetaClass hDom true)) :=
  ⟨origSatClosed_metaClass_false hDom, fun _ hS => origSatClosed_metaClass_true hDom hS⟩

end Soundness

theorem origSatTerm_unique_of_closed (hDom : OrigDomModel h M) (useTheta : Bool)
    {S₁ S₂ : MetaClass M.Carrier}
    (h₁ : OrigSatTermClosed hDom useTheta S₁) (h₂ : OrigSatTermClosed hDom useTheta S₂) :
    ∀ (t : OrigTerm) (k : ℕ) (val : M.Carrier) (E : HigherObj M.Carrier)
      (env : ℕ → M.Carrier), TotalEnvMatches M.toUniverseModel E env →
      (useTheta = false → hasThetaTerm t = false) →
      (OrigTermSatSem M.toUniverseModel S₁ k t val E ↔
        OrigTermSatSem M.toUniverseModel S₂ k t val E) := by
  rcases h₁ with ⟨h1v, h1c, h1u, h1t, h1f⟩
  rcases h₂ with ⟨h2v, h2c, h2u, h2t, h2f⟩
  intro t
  induction t using OrigTerm.rec (motive_2 := fun _ => True) with
  | var i =>
      intro k val E env hE _
      rw [h1v k E env hE i val, h2v k E env hE i val]
  | const i =>
      intro k val E env hE _
      rw [h1c k E env hE i val, h2c k E env hE i val]
  | univ s ih =>
      intro k val E env hE hpre
      rw [h1u k E env hE s val hpre, h2u k E env hE s val hpre]
      exact ⟨fun ⟨v, hv, hval⟩ => ⟨v, (ih k v E env hE hpre).1 hv, hval⟩,
        fun ⟨v, hv, hval⟩ => ⟨v, (ih k v E env hE hpre).2 hv, hval⟩⟩
  | theta s ih =>
      intro k val E env hE hpre
      have huse : useTheta = true := by
        cases useTheta with
        | false => have hc := hpre rfl; simp [hasThetaTerm] at hc
        | true => rfl
      subst huse
      have hpreS : true = false → hasThetaTerm s = false := fun hf => by simp at hf
      rw [h1t k E env hE s val hpre, h2t k E env hE s val hpre]
      exact ⟨fun ⟨v, hv, hval⟩ => ⟨v, (ih k v E env hE hpreS).1 hv, hval⟩,
        fun ⟨v, hv, hval⟩ => ⟨v, (ih k v E env hE hpreS).2 hv, hval⟩⟩
  | func i args _ =>
      intro k val E env hE hpre
      rw [h1f k E env hE i args val hpre, h2f k E env hE i args val hpre]
  | nil => trivial
  | cons t ts _ _ => trivial

theorem origSatForm_unique_of_closed (hDom : OrigDomModel h M) (useTheta : Bool)
    {S₁ S₂ : MetaClass M.Carrier}
    (ht₁ : OrigSatTermClosed hDom useTheta S₁) (ht₂ : OrigSatTermClosed hDom useTheta S₂)
    (h₁ : OrigSatFormClosed hDom useTheta S₁) (h₂ : OrigSatFormClosed hDom useTheta S₂) :
    ∀ (P : OrigFormula) (k : ℕ) (E : HigherObj M.Carrier) (env : ℕ → M.Carrier),
      TotalEnvMatches M.toUniverseModel E env →
      (useTheta = false → hasTheta P = false) →
      (OrigFormSatSem M.toUniverseModel S₁ k P E ↔
        OrigFormSatSem M.toUniverseModel S₂ k P E) := by
  rcases h₁ with ⟨h1b, h1m, h1r, h1n, h1i, h1e⟩
  rcases h₂ with ⟨h2b, h2m, h2r, h2n, h2i, h2e⟩
  intro P
  induction P with
  | bot =>
      intro k E env hE _
      rw [h1b k E env hE, h2b k E env hE]
  | mem t₁ t₂ =>
      intro k E env hE hpre
      rw [h1m k E env hE t₁ t₂ hpre, h2m k E env hE t₁ t₂ hpre]
      have hp1 : useTheta = false → hasThetaTerm t₁ = false := fun hf =>
        (Bool.or_eq_false_iff.mp (hpre hf)).1
      have hp2 : useTheta = false → hasThetaTerm t₂ = false := fun hf =>
        (Bool.or_eq_false_iff.mp (hpre hf)).2
      exact ⟨fun ⟨v₁, v₂, hA, hB, hmem⟩ =>
          ⟨v₁, v₂,
            (origSatTerm_unique_of_closed hDom useTheta ht₁ ht₂ t₁ k v₁ E env hE hp1).1 hA,
            (origSatTerm_unique_of_closed hDom useTheta ht₁ ht₂ t₂ k v₂ E env hE hp2).1 hB,
            hmem⟩,
        fun ⟨v₁, v₂, hA, hB, hmem⟩ =>
          ⟨v₁, v₂,
            (origSatTerm_unique_of_closed hDom useTheta ht₁ ht₂ t₁ k v₁ E env hE hp1).2 hA,
            (origSatTerm_unique_of_closed hDom useTheta ht₁ ht₂ t₂ k v₂ E env hE hp2).2 hB,
            hmem⟩⟩
  | rel i args =>
      intro k E env hE _
      rw [h1r k E env hE i args, h2r k E env hE i args]
  | neg P ih =>
      intro k E env hE hpre
      rw [h1n k E env hE P hpre, h2n k E env hE P hpre, ih k E env hE hpre]
  | imp P Q ihP ihQ =>
      intro k E env hE hpre
      rw [h1i k E env hE P Q hpre, h2i k E env hE P Q hpre]
      have hpP : useTheta = false → hasTheta P = false := fun hf =>
        (Bool.or_eq_false_iff.mp (hpre hf)).1
      have hpQ : useTheta = false → hasTheta Q = false := fun hf =>
        (Bool.or_eq_false_iff.mp (hpre hf)).2
      rw [ihP k E env hE hpP, ihQ k E env hE hpQ]
  | ex i P ih =>
      intro k E env hE hpre
      rw [h1e k E env hE i P hpre, h2e k E env hE i P hpre]
      have hpP : useTheta = false → hasTheta P = false := fun hf => hpre hf
      exact ⟨fun ⟨y, hmemY, E', hmat, hsat⟩ =>
          ⟨y, hmemY, E', hmat, (ih k E' (Function.update env i y) hmat hpP).1 hsat⟩,
        fun ⟨y, hmemY, E', hmat, hsat⟩ =>
          ⟨y, hmemY, E', hmat, (ih k E' (Function.update env i y) hmat hpP).2 hsat⟩⟩

theorem origSat_unique_of_closed (hDom : OrigDomModel h M) (useTheta : Bool)
    {S_minus S₁ S₂ : MetaClass M.Carrier}
    (h₁ : OrigSatClosed hDom useTheta S_minus S₁)
    (h₂ : OrigSatClosed hDom useTheta S_minus S₂) :
    (∀ (t : OrigTerm) (k : ℕ) (val : M.Carrier) (E : HigherObj M.Carrier)
      (env : ℕ → M.Carrier), TotalEnvMatches M.toUniverseModel E env →
      (useTheta = false → hasThetaTerm t = false) →
      (OrigTermSatSem M.toUniverseModel S₁ k t val E ↔
        OrigTermSatSem M.toUniverseModel S₂ k t val E)) ∧
    (∀ (P : OrigFormula) (k : ℕ) (E : HigherObj M.Carrier) (env : ℕ → M.Carrier),
      TotalEnvMatches M.toUniverseModel E env →
      (useTheta = false → hasTheta P = false) →
      (OrigFormSatSem M.toUniverseModel S₁ k P E ↔
        OrigFormSatSem M.toUniverseModel S₂ k P E)) := by
  rcases h₁ with ⟨ht₁, hf₁, _⟩
  rcases h₂ with ⟨ht₂, hf₂, _⟩
  exact ⟨origSatTerm_unique_of_closed hDom useTheta ht₁ ht₂,
    origSatForm_unique_of_closed hDom useTheta ht₁ ht₂ hf₁ hf₂⟩

theorem origSat_unique_of_closed_metaClass (hDom : OrigDomModel h M) (useTheta : Bool)
    {S_minus S : MetaClass M.Carrier} (hS : OrigSatClosed hDom useTheta S_minus S) :
    (∀ (t : OrigTerm) (k : ℕ) (val : M.Carrier) (E : HigherObj M.Carrier)
      (env : ℕ → M.Carrier), TotalEnvMatches M.toUniverseModel E env →
      (useTheta = false → hasThetaTerm t = false) →
      (OrigTermSatSem M.toUniverseModel S k t val E ↔
        OrigTermSatSem M.toUniverseModel (origSatMetaClass hDom useTheta) k t val E)) ∧
    (∀ (P : OrigFormula) (k : ℕ) (E : HigherObj M.Carrier) (env : ℕ → M.Carrier),
      TotalEnvMatches M.toUniverseModel E env →
      (useTheta = false → hasTheta P = false) →
      (OrigFormSatSem M.toUniverseModel S k P E ↔
        OrigFormSatSem M.toUniverseModel (origSatMetaClass hDom useTheta) k P E)) := by
  cases useTheta with
  | false =>
      exact origSat_unique_of_closed hDom false hS
        (origSatClosed_metaClass_false hDom S_minus)
  | true =>
      have hmin : OrigSatClosed hDom false S_minus S_minus :=
        ⟨(hS.2.2 rfl).1, (hS.2.2 rfl).2, fun hb => by simp at hb⟩
      exact origSat_unique_of_closed hDom true hS
        (origSatClosed_metaClass_true hDom hmin)
