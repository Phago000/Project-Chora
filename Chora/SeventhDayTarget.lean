/-
Copyright (c) 2026 Project Chora. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Project Chora
-/
module

public import Chora.ZFSetModel
public import Mathlib.Order.Lattice.Nat
public import Mathlib.Data.Set.Finite.Lattice
public import Mathlib.Data.Set.Finite.List

/-!
# Faithful mirror of the Project-SeventhDay target definitions

This module is a verbatim, independent mirror of the definitions needed for
the Project-SeventhDay v0.1.1 number `seventhDayNumber`: the twelve-character
two-sorted MK syntax, its canonical prefix encoding, scope and truth-atom
predicates, finite sublevel sets, its Kuratowski syntax tree, the proof-guarded
MK semantics, the finite-budget MK hierarchy, and the diagonal function.
-/

set_option linter.style.longLine false
set_option linter.unusedSimpArgs false
set_option linter.style.multiGoal false
set_option linter.longDeclaration false
set_option linter.constructorNameAsVariable false
@[expose] public section

universe u

/-! ## Index, variable and formula syntax -/

/-- Unary de Bruijn indices. -/
inductive SDIdx : Type
  | z
  | s (i : SDIdx)
  deriving DecidableEq, Repr

namespace SDIdx

/-- Interpret an index as a natural number. -/
def toNat : SDIdx → ℕ
  | .z => 0
  | .s i => toNat i + 1

/-- Build a unary index from a natural number. -/
def ofNat : ℕ → SDIdx
  | 0 => .z
  | k + 1 => .s (ofNat k)

theorem toNat_ofNat (k : ℕ) : (ofNat k).toNat = k := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [ofNat, toNat, ih]

theorem ofNat_toNat (i : SDIdx) : ofNat i.toNat = i := by
  induction i with
  | z => rfl
  | s i ih => simp only [toNat, ofNat, ih]

theorem toNat_injective : Function.Injective (toNat : SDIdx → ℕ) := by
  intro i j h
  rw [← ofNat_toNat i, ← ofNat_toNat j, h]

end SDIdx

/-- Variables: the distinguished free variable `x`, or a bound variable `b i`. -/
inductive SDVar : Type
  | x
  | b (i : SDIdx)
  deriving DecidableEq, Repr

/-- Prefix code of an index. -/
def sdEncodeIdx : SDIdx → List Char
  | .z => ['z']
  | .s i => 's' :: sdEncodeIdx i

/-- Prefix code of a variable. -/
def sdEncodeVar : SDVar → List Char
  | .x => ['x']
  | .b i => 'b' :: sdEncodeIdx i

/-- Scope validity of a variable at binding depth `d`. -/
def sdWellScopedVar (d : ℕ) : SDVar → Bool
  | .x => true
  | .b i => decide (i.toNat < d)

theorem sdEncodeIdx_length (i : SDIdx) : (sdEncodeIdx i).length = i.toNat + 1 := by
  induction i with
  | z => rfl
  | s i ih => simp only [sdEncodeIdx, List.length_cons, SDIdx.toNat, ih]

theorem sdEncodeIdx_length_pos (i : SDIdx) : 0 < (sdEncodeIdx i).length := by
  have h := sdEncodeIdx_length i
  omega

theorem sdEncodeVar_length_pos (v : SDVar) : 0 < (sdEncodeVar v).length := by
  cases v with
  | x => simp [sdEncodeVar]
  | b i => simp [sdEncodeVar, sdEncodeIdx_length_pos i]

/-- Formulas of the twelve-character two-sorted MK language. -/
inductive SDMKFormula : Type
  | e (u v : SDVar)
  | m (u v : SDVar)
  | mc (u : SDVar) (c : SDIdx)
  | n (φ : SDMKFormula)
  | c (φ ψ : SDMKFormula)
  | q (φ : SDMKFormula)
  | qc (φ : SDMKFormula)
  | tr (u v : SDVar)
  deriving DecidableEq, Repr

namespace SDMKFormula

/-- Canonical prefix encoding over the twelve-character MK alphabet. -/
def encode : SDMKFormula → List Char
  | .e u v => 'e' :: sdEncodeVar u ++ sdEncodeVar v
  | .m u v => 'm' :: sdEncodeVar u ++ sdEncodeVar v
  | .mc u idx => 'C' :: sdEncodeVar u ++ sdEncodeIdx idx
  | .n φ => 'n' :: encode φ
  | .c φ ψ => 'c' :: encode φ ++ encode ψ
  | .q φ => 'q' :: encode φ
  | .qc φ => 'Q' :: encode φ
  | .tr u v => 'T' :: sdEncodeVar u ++ sdEncodeVar v

/-- Symbol cost of an MK formula. -/
def len (φ : SDMKFormula) : ℕ := (encode φ).length

/-- Scope validity at set-variable depth `ds` and class-variable depth `dc`. -/
def WellScoped (ds dc : ℕ) : SDMKFormula → Bool
  | .e u v => sdWellScopedVar ds u && sdWellScopedVar ds v
  | .m u v => sdWellScopedVar ds u && sdWellScopedVar ds v
  | .mc u idx => sdWellScopedVar ds u && decide (idx.toNat < dc)
  | .n φ => WellScoped ds dc φ
  | .c φ ψ => WellScoped ds dc φ && WellScoped ds dc ψ
  | .q φ => WellScoped (ds + 1) dc φ
  | .qc φ => WellScoped ds (dc + 1) φ
  | .tr u v => sdWellScopedVar ds u && sdWellScopedVar ds v

/-- Whether the truth-jump atom is absent. -/
def noTr : SDMKFormula → Bool
  | .e _ _ => true
  | .m _ _ => true
  | .mc _ _ => true
  | .n φ => φ.noTr
  | .c φ ψ => φ.noTr && ψ.noTr
  | .q φ => φ.noTr
  | .qc φ => φ.noTr
  | .tr _ _ => false

end SDMKFormula

/-- Tree-recursive character length of an MK formula. -/
def sdMkLenTree : SDMKFormula → ℕ
  | .e u v => 1 + (sdEncodeVar u).length + (sdEncodeVar v).length
  | .m u v => 1 + (sdEncodeVar u).length + (sdEncodeVar v).length
  | .mc u idx => 1 + (sdEncodeVar u).length + (idx.toNat + 1)
  | .n φ => 1 + sdMkLenTree φ
  | .c φ ψ => 1 + sdMkLenTree φ + sdMkLenTree ψ
  | .q φ => 1 + sdMkLenTree φ
  | .qc φ => 1 + sdMkLenTree φ
  | .tr u v => 1 + (sdEncodeVar u).length + (sdEncodeVar v).length

theorem sdMkLenTree_eq_len (φ : SDMKFormula) : sdMkLenTree φ = φ.len := by
  induction φ with
  | e u v =>
      simp only [sdMkLenTree, SDMKFormula.len, SDMKFormula.encode,
        List.length_cons, List.length_append]
      omega
  | m u v =>
      simp only [sdMkLenTree, SDMKFormula.len, SDMKFormula.encode,
        List.length_cons, List.length_append]
      omega
  | mc u idx =>
      simp only [sdMkLenTree, SDMKFormula.len, SDMKFormula.encode,
        List.length_cons, List.length_append, sdEncodeIdx_length]
      omega
  | n φ ih =>
      simp only [sdMkLenTree, SDMKFormula.len, SDMKFormula.encode, List.length_cons]
      rw [show sdMkLenTree φ = φ.len from ih]
      simp only [SDMKFormula.len]
      omega
  | c φ ψ ihφ ihψ =>
      simp only [sdMkLenTree, SDMKFormula.len, SDMKFormula.encode,
        List.length_cons, List.length_append]
      rw [show sdMkLenTree φ = φ.len from ihφ, show sdMkLenTree ψ = ψ.len from ihψ]
      simp only [SDMKFormula.len]
      omega
  | q φ ih =>
      simp only [sdMkLenTree, SDMKFormula.len, SDMKFormula.encode, List.length_cons]
      rw [show sdMkLenTree φ = φ.len from ih]
      simp only [SDMKFormula.len]
      omega
  | qc φ ih =>
      simp only [sdMkLenTree, SDMKFormula.len, SDMKFormula.encode, List.length_cons]
      rw [show sdMkLenTree φ = φ.len from ih]
      simp only [SDMKFormula.len]
      omega
  | tr u v =>
      simp only [sdMkLenTree, SDMKFormula.len, SDMKFormula.encode,
        List.length_cons, List.length_append]
      omega

private theorem sdEncodeIdx_append_inj :
    ∀ (i j : SDIdx) (s t : List Char),
      sdEncodeIdx i ++ s = sdEncodeIdx j ++ t → i = j ∧ s = t := by
  intro i
  induction i with
  | z =>
      intro j s t h
      cases j with
      | z =>
          simp only [sdEncodeIdx, List.singleton_append, List.cons.injEq,
            true_and] at h
          exact ⟨rfl, h⟩
      | s j => simp [sdEncodeIdx] at h
  | s i ih =>
      intro j s t h
      cases j with
      | z => simp [sdEncodeIdx] at h
      | s j =>
          simp only [sdEncodeIdx, List.cons_append, List.cons.injEq,
            true_and] at h
          obtain ⟨rfl, rfl⟩ := ih j s t h
          exact ⟨rfl, rfl⟩

private theorem sdEncodeVar_append_inj :
    ∀ (u v : SDVar) (s t : List Char),
      sdEncodeVar u ++ s = sdEncodeVar v ++ t → u = v ∧ s = t := by
  intro u v s t h
  cases u with
  | x =>
      cases v with
      | x =>
          simp only [sdEncodeVar, List.singleton_append, List.cons.injEq,
            true_and] at h
          exact ⟨rfl, h⟩
      | b j => simp [sdEncodeVar] at h
  | b i =>
      cases v with
      | x => simp [sdEncodeVar] at h
      | b j =>
          simp only [sdEncodeVar, List.cons_append, List.cons.injEq,
            true_and] at h
          obtain ⟨rfl, rfl⟩ := sdEncodeIdx_append_inj i j s t h
          exact ⟨rfl, rfl⟩

theorem sdEncodeIdx_append_injective (i j : SDIdx) (s t : List Char)
    (h : sdEncodeIdx i ++ s = sdEncodeIdx j ++ t) : i = j ∧ s = t :=
  sdEncodeIdx_append_inj i j s t h

theorem sdEncodeVar_append_injective (u v : SDVar) (s t : List Char)
    (h : sdEncodeVar u ++ s = sdEncodeVar v ++ t) : u = v ∧ s = t :=
  sdEncodeVar_append_inj u v s t h

private theorem sdMkEncode_append_injective :
    ∀ (φ ψ : SDMKFormula) (s t : List Char),
      SDMKFormula.encode φ ++ s = SDMKFormula.encode ψ ++ t →
        φ = ψ ∧ s = t := by
  intro φ
  induction φ with
  | e u v =>
      intro ψ s t h
      cases ψ with
      | e u' v' =>
          simp only [SDMKFormula.encode, List.cons_append, List.cons.injEq,
            true_and] at h
          have h' : sdEncodeVar u ++ (sdEncodeVar v ++ s) =
              sdEncodeVar u' ++ (sdEncodeVar v' ++ t) := by
            simpa only [List.append_assoc] using h
          obtain ⟨rfl, hrest⟩ := sdEncodeVar_append_inj u u'
            (sdEncodeVar v ++ s) (sdEncodeVar v' ++ t) h'
          obtain ⟨rfl, hst⟩ := sdEncodeVar_append_inj v v' s t hrest
          exact ⟨rfl, hst⟩
      | _ => simp [SDMKFormula.encode] at h
  | m u v =>
      intro ψ s t h
      cases ψ with
      | m u' v' =>
          simp only [SDMKFormula.encode, List.cons_append, List.cons.injEq,
            true_and] at h
          have h' : sdEncodeVar u ++ (sdEncodeVar v ++ s) =
              sdEncodeVar u' ++ (sdEncodeVar v' ++ t) := by
            simpa only [List.append_assoc] using h
          obtain ⟨rfl, hrest⟩ := sdEncodeVar_append_inj u u'
            (sdEncodeVar v ++ s) (sdEncodeVar v' ++ t) h'
          obtain ⟨rfl, hst⟩ := sdEncodeVar_append_inj v v' s t hrest
          exact ⟨rfl, hst⟩
      | _ => simp [SDMKFormula.encode] at h
  | mc u idx =>
      intro ψ s t h
      cases ψ with
      | mc u' idx' =>
          simp only [SDMKFormula.encode, List.cons_append, List.cons.injEq,
            true_and] at h
          have h' : sdEncodeVar u ++ (sdEncodeIdx idx ++ s) =
              sdEncodeVar u' ++ (sdEncodeIdx idx' ++ t) := by
            simpa only [List.append_assoc] using h
          obtain ⟨rfl, hrest⟩ := sdEncodeVar_append_inj u u'
            (sdEncodeIdx idx ++ s) (sdEncodeIdx idx' ++ t) h'
          obtain ⟨rfl, hst⟩ := sdEncodeIdx_append_inj idx idx' s t hrest
          exact ⟨rfl, hst⟩
      | _ => simp [SDMKFormula.encode] at h
  | n φ ih =>
      intro ψ s t h
      cases ψ with
      | n φ' =>
          simp only [SDMKFormula.encode, List.cons_append, List.cons.injEq,
            true_and] at h
          obtain ⟨rfl, hst⟩ := ih φ' s t h
          exact ⟨rfl, hst⟩
      | _ => simp [SDMKFormula.encode] at h
  | c φ ψ ihφ ihψ =>
      intro χ s t h
      cases χ with
      | c φ' ψ' =>
          simp only [SDMKFormula.encode, List.cons_append, List.cons.injEq,
            true_and] at h
          have ha : SDMKFormula.encode φ ++ (SDMKFormula.encode ψ ++ s) =
              SDMKFormula.encode φ' ++ (SDMKFormula.encode ψ' ++ t) := by
            simpa only [List.append_assoc] using h
          obtain ⟨rfl, hrest⟩ := ihφ φ' (SDMKFormula.encode ψ ++ s)
            (SDMKFormula.encode ψ' ++ t) ha
          obtain ⟨rfl, hst⟩ := ihψ ψ' s t hrest
          exact ⟨rfl, hst⟩
      | _ => simp [SDMKFormula.encode] at h
  | q φ ih =>
      intro ψ s t h
      cases ψ with
      | q φ' =>
          simp only [SDMKFormula.encode, List.cons_append, List.cons.injEq,
            true_and] at h
          obtain ⟨rfl, hst⟩ := ih φ' s t h
          exact ⟨rfl, hst⟩
      | _ => simp [SDMKFormula.encode] at h
  | qc φ ih =>
      intro ψ s t h
      cases ψ with
      | qc φ' =>
          simp only [SDMKFormula.encode, List.cons_append, List.cons.injEq,
            true_and] at h
          obtain ⟨rfl, hst⟩ := ih φ' s t h
          exact ⟨rfl, hst⟩
      | _ => simp [SDMKFormula.encode] at h
  | tr u v =>
      intro ψ s t h
      cases ψ with
      | tr u' v' =>
          simp only [SDMKFormula.encode, List.cons_append, List.cons.injEq,
            true_and] at h
          have h' : sdEncodeVar u ++ (sdEncodeVar v ++ s) =
              sdEncodeVar u' ++ (sdEncodeVar v' ++ t) := by
            simpa only [List.append_assoc] using h
          obtain ⟨rfl, hrest⟩ := sdEncodeVar_append_inj u u'
            (sdEncodeVar v ++ s) (sdEncodeVar v' ++ t) h'
          obtain ⟨rfl, hst⟩ := sdEncodeVar_append_inj v v' s t hrest
          exact ⟨rfl, hst⟩
      | _ => simp [SDMKFormula.encode] at h

theorem sdMkEncode_injective : Function.Injective SDMKFormula.encode := by
  intro φ ψ h
  exact (sdMkEncode_append_injective φ ψ [] [] (by simpa using h)).1

theorem sdMkEncode_prefix_injective :
    ∀ φ ψ : SDMKFormula, SDMKFormula.encode φ <+: SDMKFormula.encode ψ → φ = ψ := by
  intro φ ψ h
  rcases h with ⟨t, ht⟩
  exact (sdMkEncode_append_injective φ ψ t [] (by simpa using ht)).1

theorem SDMKFormula.three_le_len (φ : SDMKFormula) : 3 ≤ φ.len := by
  induction φ with
  | e u v =>
      have hu := sdEncodeVar_length_pos u
      have hv := sdEncodeVar_length_pos v
      simp only [SDMKFormula.len, SDMKFormula.encode, List.length_cons,
        List.length_append] at *
      omega
  | m u v =>
      have hu := sdEncodeVar_length_pos u
      have hv := sdEncodeVar_length_pos v
      simp only [SDMKFormula.len, SDMKFormula.encode, List.length_cons,
        List.length_append] at *
      omega
  | mc u idx =>
      have hu := sdEncodeVar_length_pos u
      simp only [SDMKFormula.len, SDMKFormula.encode, List.length_cons,
        List.length_append, sdEncodeIdx_length] at *
      omega
  | n φ ih =>
      simp only [SDMKFormula.len, SDMKFormula.encode, List.length_cons] at *
      omega
  | c φ ψ ihφ ihψ =>
      simp only [SDMKFormula.len, SDMKFormula.encode, List.length_cons,
        List.length_append] at *
      omega
  | q φ ih =>
      simp only [SDMKFormula.len, SDMKFormula.encode, List.length_cons] at *
      omega
  | qc φ ih =>
      simp only [SDMKFormula.len, SDMKFormula.encode, List.length_cons] at *
      omega
  | tr u v =>
      have hu := sdEncodeVar_length_pos u
      have hv := sdEncodeVar_length_pos v
      simp only [SDMKFormula.len, SDMKFormula.encode, List.length_cons,
        List.length_append] at *
      omega

/-- The twelve-character MK alphabet. -/
def sdMkAlphabetSet : Finset Char :=
  {'x', 'b', 's', 'z', 'e', 'm', 'C', 'n', 'c', 'q', 'Q', 'T'}

theorem sdMkAlphabetSet_card : sdMkAlphabetSet.card = 12 := by decide

/-- MK formulas of cost at most `n`. -/
def sdMkFormulasLe (n : ℕ) : Set SDMKFormula := {φ | φ.len ≤ n}

private theorem sdEncodeIdx_mem_alphabet (i : SDIdx) {c : Char}
    (hc : c ∈ sdEncodeIdx i) : c ∈ sdMkAlphabetSet := by
  induction i with
  | z =>
      simp only [sdEncodeIdx, List.mem_cons, List.not_mem_nil, or_false] at hc
      subst hc
      simp [sdMkAlphabetSet]
  | s i ih =>
      simp only [sdEncodeIdx, List.mem_cons] at hc
      rcases hc with rfl | hc
      · simp [sdMkAlphabetSet]
      · exact ih hc

private theorem sdEncodeVar_mem_alphabet (v : SDVar) {c : Char}
    (hc : c ∈ sdEncodeVar v) : c ∈ sdMkAlphabetSet := by
  cases v with
  | x =>
      simp only [sdEncodeVar, List.mem_cons, List.not_mem_nil, or_false] at hc
      subst hc
      simp [sdMkAlphabetSet]
  | b i =>
      simp only [sdEncodeVar, List.mem_cons] at hc
      rcases hc with rfl | hc
      · simp [sdMkAlphabetSet]
      · exact sdEncodeIdx_mem_alphabet i hc

private theorem sdEncode_mem_alphabet (φ : SDMKFormula) {c : Char}
    (hc : c ∈ SDMKFormula.encode φ) : c ∈ sdMkAlphabetSet := by
  induction φ with
  | e u v =>
      simp only [SDMKFormula.encode, List.cons_append, List.mem_cons,
        List.mem_append] at hc
      rcases hc with rfl | hc | hc
      · simp [sdMkAlphabetSet]
      · exact sdEncodeVar_mem_alphabet u hc
      · exact sdEncodeVar_mem_alphabet v hc
  | m u v =>
      simp only [SDMKFormula.encode, List.cons_append, List.mem_cons,
        List.mem_append] at hc
      rcases hc with rfl | hc | hc
      · simp [sdMkAlphabetSet]
      · exact sdEncodeVar_mem_alphabet u hc
      · exact sdEncodeVar_mem_alphabet v hc
  | mc u idx =>
      simp only [SDMKFormula.encode, List.cons_append, List.mem_cons,
        List.mem_append] at hc
      rcases hc with rfl | hc | hc
      · simp [sdMkAlphabetSet]
      · exact sdEncodeVar_mem_alphabet u hc
      · exact sdEncodeIdx_mem_alphabet idx hc
  | n φ ih =>
      simp only [SDMKFormula.encode, List.mem_cons] at hc
      rcases hc with rfl | hc
      · simp [sdMkAlphabetSet]
      · exact ih hc
  | c φ ψ ihφ ihψ =>
      simp only [SDMKFormula.encode, List.cons_append, List.mem_cons,
        List.mem_append] at hc
      rcases hc with rfl | hc | hc
      · simp [sdMkAlphabetSet]
      · exact ihφ hc
      · exact ihψ hc
  | q φ ih =>
      simp only [SDMKFormula.encode, List.mem_cons] at hc
      rcases hc with rfl | hc
      · simp [sdMkAlphabetSet]
      · exact ih hc
  | qc φ ih =>
      simp only [SDMKFormula.encode, List.mem_cons] at hc
      rcases hc with rfl | hc
      · simp [sdMkAlphabetSet]
      · exact ih hc
  | tr u v =>
      simp only [SDMKFormula.encode, List.cons_append, List.mem_cons,
        List.mem_append] at hc
      rcases hc with rfl | hc | hc
      · simp [sdMkAlphabetSet]
      · exact sdEncodeVar_mem_alphabet u hc
      · exact sdEncodeVar_mem_alphabet v hc

private def sdLiftEncoded (φ : SDMKFormula) : List {c : Char // c ∈ sdMkAlphabetSet} :=
  (SDMKFormula.encode φ).pmap (fun c hc => ⟨c, hc⟩)
    (fun _ hc => sdEncode_mem_alphabet φ hc)

private lemma sdMap_val_liftEncoded (φ : SDMKFormula) :
    (sdLiftEncoded φ).map Subtype.val = SDMKFormula.encode φ := by
  dsimp [sdLiftEncoded]
  rw [List.map_pmap, List.pmap_eq_self]
  intro a h
  rfl

private lemma sdLength_liftEncoded (φ : SDMKFormula) :
    (sdLiftEncoded φ).length = φ.len := by
  simp [sdLiftEncoded, SDMKFormula.len]

private lemma sdLiftEncoded_injective : Function.Injective sdLiftEncoded := by
  intro φ ψ h
  apply sdMkEncode_injective
  calc
    SDMKFormula.encode φ = (sdLiftEncoded φ).map Subtype.val :=
      (sdMap_val_liftEncoded φ).symm
    _ = (sdLiftEncoded ψ).map Subtype.val := by rw [h]
    _ = SDMKFormula.encode ψ := sdMap_val_liftEncoded ψ

theorem finite_sdMkFormulasLe (n : ℕ) : (sdMkFormulasLe n).Finite := by
  let α := {c : Char // c ∈ sdMkAlphabetSet}
  let F : Finset (List α) := (List.finite_length_le α n).toFinset
  have hmaps : ∀ φ ∈ sdMkFormulasLe n, sdLiftEncoded φ ∈ (F : Set (List α)) := by
    intro φ hφ
    change φ.len ≤ n at hφ
    have hlen : (sdLiftEncoded φ).length ≤ n := by
      simpa [sdLength_liftEncoded] using hφ
    change sdLiftEncoded φ ∈ F
    rw [Set.Finite.mem_toFinset]
    exact hlen
  have hfin : (F : Set (List α)).Finite := Finset.finite_toSet F
  have hpre : (sdLiftEncoded ⁻¹' (F : Set (List α))).Finite :=
    hfin.preimage (fun _ _ _ _ h => sdLiftEncoded_injective h)
  exact hpre.subset hmaps

/-! ## The Kuratowski syntax tree of MK formulas -/

/-- ZF-set representation of a variable in the Kuratowski syntax tree. -/
noncomputable def sdVarZF : SDVar → ZFSet.{u}
  | .x => ZFSet.pair (vnNat.{u} 0) (vnNat.{u} 0)
  | .b i => ZFSet.pair (vnNat.{u} 1) (vnNat.{u} i.toNat)

theorem sdVarZF_injective : Function.Injective (sdVarZF.{u}) := by
  intro u v h
  cases u with
  | x =>
      cases v with
      | x => rfl
      | b j =>
          simp only [sdVarZF, ZFSet.pair_inj] at h
          have htag := vnNat_injective.{u} h.1
          omega
  | b i =>
      cases v with
      | x =>
          simp only [sdVarZF, ZFSet.pair_inj] at h
          have htag := vnNat_injective.{u} h.1
          omega
      | b j =>
          simp only [sdVarZF, ZFSet.pair_inj] at h
          have hval : i.toNat = j.toNat := vnNat_injective.{u} h.2
          exact congrArg SDVar.b (SDIdx.toNat_injective hval)

/-- Kuratowski syntax tree of an MK formula.

The eight mutually exclusive tags are
`0 = e`, `1 = m`, `2 = mc`, `3 = n`, `4 = c`, `5 = q`, `6 = qc`, `7 = tr`.
The index in an `mc` node is stored as its von Neumann natural value. -/
noncomputable def sdMkAstZF : SDMKFormula → ZFSet.{u}
  | .e u v =>
      ZFSet.pair (vnNat.{u} 0) (ZFSet.pair (sdVarZF.{u} u) (sdVarZF.{u} v))
  | .m u v =>
      ZFSet.pair (vnNat.{u} 1) (ZFSet.pair (sdVarZF.{u} u) (sdVarZF.{u} v))
  | .mc u c =>
      ZFSet.pair (vnNat.{u} 2) (ZFSet.pair (sdVarZF.{u} u) (vnNat.{u} c.toNat))
  | .n φ => ZFSet.pair (vnNat.{u} 3) (sdMkAstZF φ)
  | .c φ ψ =>
      ZFSet.pair (vnNat.{u} 4) (ZFSet.pair (sdMkAstZF φ) (sdMkAstZF ψ))
  | .q φ => ZFSet.pair (vnNat.{u} 5) (sdMkAstZF φ)
  | .qc φ => ZFSet.pair (vnNat.{u} 6) (sdMkAstZF φ)
  | .tr u v =>
      ZFSet.pair (vnNat.{u} 7) (ZFSet.pair (sdVarZF.{u} u) (sdVarZF.{u} v))

theorem sdMkAstZF_injective : Function.Injective (sdMkAstZF.{u}) := by
  intro φ
  induction φ with
  | e u v =>
      intro ψ h
      cases ψ <;> simp only [sdMkAstZF, ZFSet.pair_inj] at h
      · obtain ⟨_, hp⟩ := h
        obtain ⟨h1, h2⟩ := hp
        rw [sdVarZF_injective h1, sdVarZF_injective h2]
      all_goals
        exfalso
        have htag := vnNat_injective h.1
        omega
  | m u v =>
      intro ψ h
      cases ψ <;> simp only [sdMkAstZF, ZFSet.pair_inj] at h
      · exfalso
        have htag := vnNat_injective h.1
        omega
      · obtain ⟨_, hp⟩ := h
        obtain ⟨h1, h2⟩ := hp
        rw [sdVarZF_injective h1, sdVarZF_injective h2]
      all_goals
        exfalso
        have htag := vnNat_injective h.1
        omega
  | mc u c =>
      intro ψ h
      cases ψ <;> simp only [sdMkAstZF, ZFSet.pair_inj] at h
      · exfalso
        have htag := vnNat_injective h.1
        omega
      · exfalso
        have htag := vnNat_injective h.1
        omega
      · obtain ⟨_, hp⟩ := h
        obtain ⟨hu, hc⟩ := hp
        have hcu := vnNat_injective hc
        have hc' : c = _ := SDIdx.toNat_injective hcu
        rw [sdVarZF_injective hu, hc']
      all_goals
        exfalso
        have htag := vnNat_injective h.1
        omega
  | n φ ih =>
      intro ψ h
      cases ψ <;> simp only [sdMkAstZF, ZFSet.pair_inj] at h
      · exfalso
        have htag := vnNat_injective h.1
        omega
      · exfalso
        have htag := vnNat_injective h.1
        omega
      · exfalso
        have htag := vnNat_injective h.1
        omega
      · obtain ⟨_, hp⟩ := h
        rw [ih hp]
      all_goals
        exfalso
        have htag := vnNat_injective h.1
        omega
  | c φ ψ ihφ ihψ =>
      intro χ h
      cases χ <;> simp only [sdMkAstZF, ZFSet.pair_inj] at h
      · exfalso
        have htag := vnNat_injective h.1
        omega
      · exfalso
        have htag := vnNat_injective h.1
        omega
      · exfalso
        have htag := vnNat_injective h.1
        omega
      · exfalso
        have htag := vnNat_injective h.1
        omega
      · obtain ⟨_, hp⟩ := h
        obtain ⟨h1, h2⟩ := hp
        rw [ihφ h1, ihψ h2]
      all_goals
        exfalso
        have htag := vnNat_injective h.1
        omega
  | q φ ih =>
      intro ψ h
      cases ψ <;> simp only [sdMkAstZF, ZFSet.pair_inj] at h
      · exfalso
        have htag := vnNat_injective h.1
        omega
      · exfalso
        have htag := vnNat_injective h.1
        omega
      · exfalso
        have htag := vnNat_injective h.1
        omega
      · exfalso
        have htag := vnNat_injective h.1
        omega
      · exfalso
        have htag := vnNat_injective h.1
        omega
      · obtain ⟨_, hp⟩ := h
        rw [ih hp]
      all_goals
        exfalso
        have htag := vnNat_injective h.1
        omega
  | qc φ ih =>
      intro ψ h
      cases ψ <;> simp only [sdMkAstZF, ZFSet.pair_inj] at h
      · exfalso
        have htag := vnNat_injective h.1
        omega
      · exfalso
        have htag := vnNat_injective h.1
        omega
      · exfalso
        have htag := vnNat_injective h.1
        omega
      · exfalso
        have htag := vnNat_injective h.1
        omega
      · exfalso
        have htag := vnNat_injective h.1
        omega
      · exfalso
        have htag := vnNat_injective h.1
        omega
      · obtain ⟨_, hp⟩ := h
        rw [ih hp]
      · exfalso
        have htag := vnNat_injective h.1
        omega
  | tr u v =>
      intro ψ h
      cases ψ <;> simp only [sdMkAstZF, ZFSet.pair_inj] at h
      · exfalso
        have htag := vnNat_injective h.1
        omega
      · exfalso
        have htag := vnNat_injective h.1
        omega
      · exfalso
        have htag := vnNat_injective h.1
        omega
      · exfalso
        have htag := vnNat_injective h.1
        omega
      · exfalso
        have htag := vnNat_injective h.1
        omega
      · exfalso
        have htag := vnNat_injective h.1
        omega
      · exfalso
        have htag := vnNat_injective h.1
        omega
      · obtain ⟨_, hp⟩ := h
        obtain ⟨h1, h2⟩ := hp
        rw [sdVarZF_injective h1, sdVarZF_injective h2]

/-! ## Externally levelled MK semantics -/

/-- Validity of an MK formula for naming at level `m`. -/
def sdMkValidAtLevel (m : ℕ) (φ : SDMKFormula) : Bool :=
  SDMKFormula.WellScoped 0 0 φ && (decide (m > 0) || φ.noTr)

theorem sdMkValidAtLevel_wellScoped {m : ℕ} {φ : SDMKFormula}
    (h : sdMkValidAtLevel m φ = true) :
    SDMKFormula.WellScoped 0 0 φ = true := by
  have hh := h
  simp only [sdMkValidAtLevel, Bool.and_eq_true] at hh
  exact hh.1

theorem sdMkValidAtLevel_zero_iff {φ : SDMKFormula} :
    sdMkValidAtLevel 0 φ = true ↔
      SDMKFormula.WellScoped 0 0 φ = true ∧ φ.noTr = true := by
  simp only [sdMkValidAtLevel, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨hws, hno | hno⟩
    · omega
    · exact ⟨hws, hno⟩
  · rintro ⟨hws, hno⟩
    exact ⟨hws, Or.inr hno⟩

theorem sdMkValidAtLevel_succ_iff (m : ℕ) (φ : SDMKFormula) :
    sdMkValidAtLevel (m + 1) φ = true ↔
      SDMKFormula.WellScoped 0 0 φ = true := by
  simp [sdMkValidAtLevel]

/-- Push a value at the newest end (`0`) of a finite set environment. -/
def sdPushEnv {M : Type u} {d : ℕ} (y : M) (env : Fin d → M) : Fin (d + 1) → M :=
  Fin.cases y env

/-- Push a class predicate at index zero of a finite class environment. -/
def sdPushClassEnv {dc : ℕ} (X : ZFSet.{u} → Prop)
    (cenv : Fin dc → (ZFSet.{u} → Prop)) : Fin (dc + 1) → (ZFSet.{u} → Prop) :=
  Fin.cases X cenv

/-- Evaluate a variable using only the bound supplied by its scope proof. -/
def sdEvalVar {M : Type u} {d : ℕ} (v : SDVar) (hv : sdWellScopedVar d v = true)
    (a : M) (env : Fin d → M) : M :=
  match v with
  | .x => a
  | .b i => env ⟨i.toNat, by simpa [sdWellScopedVar] using of_decide_eq_true hv⟩

/-- Proof-guarded two-sorted MK semantics at fixed set and class depths. -/
def SDMKEvalWith (trPred : ZFSet.{u} → ZFSet.{u} → Prop) {ds dc : ℕ} :
    (φ : SDMKFormula) → SDMKFormula.WellScoped ds dc φ = true →
    ZFSet.{u} → (Fin ds → ZFSet.{u}) →
    (Fin dc → (ZFSet.{u} → Prop)) → Prop
  | .e u v, h, a, senv, _cenv =>
      let h' : sdWellScopedVar ds u = true ∧ sdWellScopedVar ds v = true := by
        simpa only [SDMKFormula.WellScoped, Bool.and_eq_true] using h
      sdEvalVar u h'.1 a senv = sdEvalVar v h'.2 a senv
  | .m u v, h, a, senv, _cenv =>
      let h' : sdWellScopedVar ds u = true ∧ sdWellScopedVar ds v = true := by
        simpa only [SDMKFormula.WellScoped, Bool.and_eq_true] using h
      sdEvalVar u h'.1 a senv ∈ sdEvalVar v h'.2 a senv
  | .mc u idx, h, a, senv, cenv =>
      let h' : sdWellScopedVar ds u = true ∧ idx.toNat < dc := by
        simpa only [SDMKFormula.WellScoped, Bool.and_eq_true, decide_eq_true_eq] using h
      (cenv ⟨idx.toNat, h'.2⟩) (sdEvalVar u h'.1 a senv)
  | .n φ, h, a, senv, cenv =>
      ¬ SDMKEvalWith trPred φ (by simpa only [SDMKFormula.WellScoped] using h)
        a senv cenv
  | .c φ ψ, h, a, senv, cenv =>
      let h' : SDMKFormula.WellScoped ds dc φ = true ∧
          SDMKFormula.WellScoped ds dc ψ = true := by
        simpa only [SDMKFormula.WellScoped, Bool.and_eq_true] using h
      SDMKEvalWith trPred φ h'.1 a senv cenv ∧
        SDMKEvalWith trPred ψ h'.2 a senv cenv
  | .q φ, h, a, senv, cenv =>
      ∃ y : ZFSet.{u}, SDMKEvalWith trPred φ
        (by simpa only [SDMKFormula.WellScoped] using h) a (sdPushEnv y senv) cenv
  | .qc φ, h, a, senv, cenv =>
      ∃ X : ZFSet.{u} → Prop, SDMKEvalWith trPred φ
        (by simpa only [SDMKFormula.WellScoped] using h) a senv (sdPushClassEnv X cenv)
  | .tr u v, h, a, senv, _cenv =>
      let h' : sdWellScopedVar ds u = true ∧ sdWellScopedVar ds v = true := by
        simpa only [SDMKFormula.WellScoped, Bool.and_eq_true] using h
      trPred (sdEvalVar u h'.1 a senv) (sdEvalVar v h'.2 a senv)

theorem sdMkEvalWith_proof_irrel (trPred : ZFSet.{u} → ZFSet.{u} → Prop)
    {ds dc : ℕ} (φ : SDMKFormula) (h₁ h₂ : SDMKFormula.WellScoped ds dc φ = true)
    (a : ZFSet.{u}) (senv : Fin ds → ZFSet.{u})
    (cenv : Fin dc → (ZFSet.{u} → Prop)) :
    SDMKEvalWith trPred φ h₁ a senv cenv ↔
      SDMKEvalWith trPred φ h₂ a senv cenv := by
  rw [Subsingleton.elim h₁ h₂]

/-- Externally levelled proof-guarded MK semantics.  At level zero the truth
atom is false; at level `m + 1` it recognises valid level-`m` closed codes. -/
noncomputable def SDMKEval : (m : ℕ) → {ds dc : ℕ} →
    (φ : SDMKFormula) → SDMKFormula.WellScoped ds dc φ = true →
    ZFSet.{u} → (Fin ds → ZFSet.{u}) → (Fin dc → (ZFSet.{u} → Prop)) → Prop
  | 0 => SDMKEvalWith (fun _ _ => False)
  | m + 1 => SDMKEvalWith (fun a v =>
      ∃ ψ : SDMKFormula, ∃ hvalid : sdMkValidAtLevel m ψ = true,
        a = sdMkAstZF.{u} ψ ∧
        SDMKEval m ψ (sdMkValidAtLevel_wellScoped hvalid)
          v Fin.elim0 Fin.elim0)

theorem sdMkEval_proof_irrel (m : ℕ) {ds dc : ℕ} (φ : SDMKFormula)
    (h₁ h₂ : SDMKFormula.WellScoped ds dc φ = true)
    (a : ZFSet.{u}) (senv : Fin ds → ZFSet.{u})
    (cenv : Fin dc → (ZFSet.{u} → Prop)) :
    SDMKEval m φ h₁ a senv cenv ↔ SDMKEval m φ h₂ a senv cenv := by
  cases m with
  | zero => exact sdMkEvalWith_proof_irrel _ φ h₁ h₂ a senv cenv
  | succ m => exact sdMkEvalWith_proof_irrel _ φ h₁ h₂ a senv cenv

theorem sdMkEval_zero_iff {ds dc : ℕ} (φ : SDMKFormula)
    (h : SDMKFormula.WellScoped ds dc φ = true)
    (a : ZFSet.{u}) (senv : Fin ds → ZFSet.{u})
    (cenv : Fin dc → (ZFSet.{u} → Prop)) :
    SDMKEval 0 φ h a senv cenv ↔
      SDMKEvalWith (fun _ _ : ZFSet.{u} => False) φ h a senv cenv :=
  Iff.rfl

theorem sdMkEval_succ_iff (m : ℕ) {ds dc : ℕ} (φ : SDMKFormula)
    (h : SDMKFormula.WellScoped ds dc φ = true)
    (a : ZFSet.{u}) (senv : Fin ds → ZFSet.{u})
    (cenv : Fin dc → (ZFSet.{u} → Prop)) :
    SDMKEval (m + 1) φ h a senv cenv ↔
      SDMKEvalWith (fun a v : ZFSet.{u} =>
        ∃ ψ : SDMKFormula, ∃ hvalid : sdMkValidAtLevel m ψ = true,
          a = sdMkAstZF.{u} ψ ∧
          SDMKEval m ψ (sdMkValidAtLevel_wellScoped hvalid)
            v Fin.elim0 Fin.elim0) φ h a senv cenv :=
  Iff.rfl

/-- A level-`m` closed MK formula uniquely names the von Neumann natural `k`. -/
noncomputable def SDMKName (m : ℕ) (φ : SDMKFormula) (k : ℕ) : Prop :=
  ∃ hvalid : sdMkValidAtLevel m φ = true,
    ∀ z : ZFSet.{u}, SDMKEval m φ (sdMkValidAtLevel_wellScoped hvalid) z
      Fin.elim0 Fin.elim0 ↔ z = vnNat.{u} k

theorem sdMkName_unique (m : ℕ) (φ : SDMKFormula) :
    Set.Subsingleton {k : ℕ | SDMKName.{u} m φ k} := by
  intro k hk l hl
  rcases hk with ⟨hφ, hkname⟩
  rcases hl with ⟨hφ', hlname⟩
  have hkeval : SDMKEval m φ (sdMkValidAtLevel_wellScoped hφ)
      (vnNat.{u} k) Fin.elim0 Fin.elim0 :=
    (hkname (vnNat.{u} k)).mpr rfl
  have hws : SDMKFormula.WellScoped 0 0 φ = true :=
    sdMkValidAtLevel_wellScoped hφ
  have hproof := sdMkEval_proof_irrel m φ (sdMkValidAtLevel_wellScoped hφ) hws
    (vnNat.{u} k) Fin.elim0 Fin.elim0
  rw [hproof] at hkeval
  have hkl : vnNat.{u} k = vnNat.{u} l :=
    (hlname (vnNat.{u} k)).mp (by
      rw [hproof]
      exact hkeval)
  exact vnNat_injective hkl

/-- Finite-budget candidates at MK level `m`. -/
noncomputable def SDMKCandidates (m n : ℕ) : Set ℕ :=
  {k : ℕ | ∃ φ : SDMKFormula, φ.len ≤ n ∧ SDMKName.{u} m φ k}

theorem finite_sdMkCandidates (m n : ℕ) :
    (SDMKCandidates.{u} m n).Finite := by
  have heq : SDMKCandidates.{u} m n =
      ⋃ φ ∈ sdMkFormulasLe n, {k : ℕ | SDMKName.{u} m φ k} := by
    ext k
    simp only [SDMKCandidates, sdMkFormulasLe, Set.mem_ofPred_eq,
      Set.mem_iUnion, exists_prop]
  rw [heq]
  exact (finite_sdMkFormulasLe n).biUnion
    (fun φ _ => (sdMkName_unique m φ).finite)

/-- Level-`m`, budget-`n` MK hierarchy number. -/
noncomputable def SDMKHier (m n : ℕ) : ℕ :=
  1 + sSup (insert 0 (SDMKCandidates.{u} m n))

theorem sdMkHierSet_nonempty (m n : ℕ) :
    (insert 0 (SDMKCandidates.{u} m n)).Nonempty :=
  ⟨0, Set.mem_insert 0 _⟩

theorem sdMkHierSet_bddAbove (m n : ℕ) :
    BddAbove (insert 0 (SDMKCandidates.{u} m n)) :=
  (finite_sdMkCandidates m n).insert 0 |>.bddAbove

/-- Compactness: any named value of a formula of cost at most `n` lies below the hierarchy value. -/
theorem lt_sdMkHier_of_name {m n k : ℕ} {φ : SDMKFormula}
    (hlen : φ.len ≤ n) (hname : SDMKName.{u} m φ k) :
    k < SDMKHier.{u} m n := by
  have hk : k ∈ SDMKCandidates.{u} m n := ⟨φ, hlen, hname⟩
  have hmem : k ∈ insert 0 (SDMKCandidates.{u} m n) :=
    Set.mem_insert_of_mem 0 hk
  have hle : k ≤ sSup (insert 0 (SDMKCandidates.{u} m n)) :=
    le_csSup (sdMkHierSet_bddAbove m n) hmem
  unfold SDMKHier
  omega

/-- Compactness: a bound is at least the hierarchy value iff it dominates every candidate. -/
theorem sdMkHier_le_iff {m n b : ℕ} :
    SDMKHier.{u} m n ≤ b ↔ 1 ≤ b ∧
      ∀ k ∈ SDMKCandidates.{u} m n, k + 1 ≤ b := by
  let s := insert 0 (SDMKCandidates.{u} m n)
  have hsne : s.Nonempty := sdMkHierSet_nonempty m n
  have hsbd : BddAbove s := sdMkHierSet_bddAbove m n
  constructor
  · intro h
    have h1 : 1 ≤ b := by unfold SDMKHier at h; omega
    refine ⟨h1, ?_⟩
    intro k hk
    have hmem : k ∈ s := Set.mem_insert_of_mem 0 hk
    have hk_le : k ≤ sSup s := le_csSup hsbd hmem
    unfold SDMKHier at h
    dsimp only [s] at h hk_le
    omega
  · rintro ⟨h1, hk⟩
    have hsup : sSup s ≤ b - 1 := by
      apply csSup_le hsne
      intro a ha
      rcases ha with rfl | haC
      · omega
      · have := hk a haC
        omega
    unfold SDMKHier
    dsimp only [s] at hsup
    omega

/-- Compactness: the predecessor of the hierarchy value is zero or a candidate. -/
theorem pred_sdMkHier_eq_zero_or_mem (m n : ℕ) :
    SDMKHier.{u} m n = 1 ∨
      ∃ k ∈ SDMKCandidates.{u} m n, SDMKHier.{u} m n = k + 1 := by
  let s := insert 0 (SDMKCandidates.{u} m n)
  have hmem : sSup s ∈ s :=
    Nat.sSup_mem (sdMkHierSet_nonempty m n) (sdMkHierSet_bddAbove m n)
  rcases hmem with hzero | hmemC
  · left
    unfold SDMKHier
    rw [show sSup s = 0 from hzero]
  · right
    refine ⟨sSup s, hmemC, ?_⟩
    unfold SDMKHier
    dsimp only [s]
    omega

theorem sdMkHier_mono_budget {m : ℕ} {n₁ n₂ : ℕ} (h : n₁ ≤ n₂) :
    SDMKHier.{u} m n₁ ≤ SDMKHier.{u} m n₂ := by
  let s₁ := insert 0 (SDMKCandidates.{u} m n₁)
  let s₂ := insert 0 (SDMKCandidates.{u} m n₂)
  have hsub : s₁ ⊆ s₂ := by
    intro k hk
    rcases hk with rfl | hkC
    · exact Set.mem_insert 0 _
    · rcases hkC with ⟨φ, hlen, hname⟩
      exact Set.mem_insert_of_mem 0 ⟨φ, hlen.trans h, hname⟩
  have hsup : sSup s₁ ≤ sSup s₂ := by
    apply csSup_le (sdMkHierSet_nonempty m n₁)
    intro a ha
    exact le_csSup (sdMkHierSet_bddAbove m n₂) (hsub ha)
  unfold SDMKHier
  dsimp only [s₁, s₂] at hsup
  omega

/-- The diagonal MK hierarchy: level `n` at character budget `n`. -/
noncomputable def SDSeventhDayFn (n : ℕ) : ℕ :=
  SDMKHier.{u} n n

/-- The flagship number: seven iterations of `SDSeventhDayFn` from `10 ^ 100`. -/
noncomputable def sdSeventhDayNumber : ℕ :=
  (SDSeventhDayFn.{0})^[7] (10 ^ 100)
