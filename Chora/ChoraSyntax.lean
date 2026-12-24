/-
Copyright (c) 2026 Project Chora. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Project Chora
-/
module
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Union
public import Mathlib.Data.Set.Finite.Basic
public import Mathlib.Data.List.Basic
/-!
# The fourteen-character Chora prefix language
This module defines the Chora indices, terms and formulas, their unambiguous
prefix codes, scope predicates, and the finite sublevel sets used by the
reflection engine.  It is independent of the earlier LNGN syntax.
-/
set_option linter.style.longLine false
@[expose] public section
inductive ChoraIndex : Type
  | z : ChoraIndex
  | s : ChoraIndex → ChoraIndex
  deriving DecidableEq, Repr
namespace ChoraIndex
def toNat : ChoraIndex → ℕ
  | .z => 0
  | .s i => i.toNat + 1
end ChoraIndex
inductive ChoraTerm : Type
  | x : ChoraTerm
  | b : ChoraIndex → ChoraTerm
  deriving DecidableEq, Repr
inductive ChoraFormula : Type
  | e : ChoraTerm → ChoraTerm → ChoraFormula
  | m : ChoraTerm → ChoraTerm → ChoraFormula
  | u : ChoraTerm → ChoraTerm → ChoraFormula
  | h : ChoraTerm → ChoraTerm → ChoraFormula
  | cMem : ChoraIndex → ChoraTerm → ChoraFormula
  | tr : ChoraTerm → ChoraTerm → ChoraFormula
  | n : ChoraFormula → ChoraFormula
  | c : ChoraFormula → ChoraFormula → ChoraFormula
  | q : ChoraFormula → ChoraFormula
  | qClass : ChoraFormula → ChoraFormula
  deriving DecidableEq, Repr
def choraAlphabetSet : Finset Char :=
  {'x', 'b', 's', 'z', 'e', 'm', 'u', 'h', 'n', 'c', 'q', 'C', 'Q', 'T'}
theorem choraAlphabetSet_card : choraAlphabetSet.card = 14 := by decide
def encodeChoraIdx : ChoraIndex → List Char
  | .z => ['z']
  | .s i => 's' :: encodeChoraIdx i
def encodeChoraTerm : ChoraTerm → List Char
  | .x => ['x']
  | .b i => 'b' :: encodeChoraIdx i
namespace ChoraFormula
def encode : ChoraFormula → List Char
  | .e t₁ t₂ => 'e' :: encodeChoraTerm t₁ ++ encodeChoraTerm t₂
  | .m t₁ t₂ => 'm' :: encodeChoraTerm t₁ ++ encodeChoraTerm t₂
  | .u t₁ t₂ => 'u' :: encodeChoraTerm t₁ ++ encodeChoraTerm t₂
  | .h t₁ t₂ => 'h' :: encodeChoraTerm t₁ ++ encodeChoraTerm t₂
  | .cMem i t => 'C' :: encodeChoraIdx i ++ encodeChoraTerm t
  | .tr t₁ t₂ => 'T' :: encodeChoraTerm t₁ ++ encodeChoraTerm t₂
  | .n φ => 'n' :: encode φ
  | .c φ ψ => 'c' :: encode φ ++ encode ψ
  | .q φ => 'q' :: encode φ
  | .qClass φ => 'Q' :: encode φ
def len (φ : ChoraFormula) : ℕ := φ.encode.length
end ChoraFormula
def WellScopedChoraTerm (d : ℕ) : ChoraTerm → Bool
  | .x => true
  | .b i => decide (i.toNat < d)
def WellScopedChora (d cd : ℕ) : ChoraFormula → Bool
  | .e t₁ t₂ | .m t₁ t₂ | .u t₁ t₂ | .h t₁ t₂ | .tr t₁ t₂ =>
      WellScopedChoraTerm d t₁ && WellScopedChoraTerm d t₂
  | .cMem i t => decide (i.toNat < cd) && WellScopedChoraTerm d t
  | .n φ => WellScopedChora d cd φ
  | .c φ ψ => WellScopedChora d cd φ && WellScopedChora d cd ψ
  | .q φ => WellScopedChora (d + 1) cd φ
  | .qClass φ => WellScopedChora d (cd + 1) φ
def UnaryClosed (φ : ChoraFormula) : Bool := WellScopedChora 0 0 φ
def noTr : ChoraFormula → Bool
  | .tr _ _ => false
  | .e _ _ | .m _ _ | .u _ _ | .h _ _ | .cMem _ _ => true
  | .n φ | .q φ | .qClass φ => noTr φ
  | .c φ ψ => noTr φ && noTr ψ
theorem choraIdx_toNat_injective : Function.Injective ChoraIndex.toNat := by
  intro i j h
  induction i generalizing j with
  | z => cases j <;> simp [ChoraIndex.toNat] at h ⊢
  | s i ih =>
      cases j with
      | z => simp [ChoraIndex.toNat] at h
      | s j => exact congrArg ChoraIndex.s (ih (by simp [ChoraIndex.toNat] at h; omega))
theorem encodeChoraIdx_len (i : ChoraIndex) : (encodeChoraIdx i).length = i.toNat + 1 := by
  induction i with
  | z => rfl
  | s i ih => simp [encodeChoraIdx, ChoraIndex.toNat, ih]
theorem encodeChoraTerm_len_x : (encodeChoraTerm ChoraTerm.x).length = 1 := rfl
theorem encodeChoraTerm_len_b (i : ChoraIndex) : (encodeChoraTerm (ChoraTerm.b i)).length = i.toNat + 2 := by
  simp [encodeChoraTerm, encodeChoraIdx_len]
theorem one_le_encodeChoraTerm_len (t : ChoraTerm) : 1 ≤ (encodeChoraTerm t).length := by
  cases t with
  | x => rw [encodeChoraTerm_len_x]
  | b i => rw [encodeChoraTerm_len_b]; omega
theorem three_le_choraLen (φ : ChoraFormula) : 3 ≤ φ.len := by
  induction φ with
  | e t₁ t₂ | m t₁ t₂ | u t₁ t₂ | h t₁ t₂ | tr t₁ t₂ =>
      have h₁ := one_le_encodeChoraTerm_len t₁; have h₂ := one_le_encodeChoraTerm_len t₂
      simp only [ChoraFormula.len, ChoraFormula.encode, List.length_cons, List.length_append]; omega
  | cMem i t =>
      have hi := encodeChoraIdx_len i; have ht := one_le_encodeChoraTerm_len t
      simp only [ChoraFormula.len, ChoraFormula.encode, List.length_cons, List.length_append]; omega
  | n φ ih | q φ ih | qClass φ ih =>
      simp only [ChoraFormula.len, ChoraFormula.encode, List.length_cons] at ih ⊢; omega
  | c φ ψ ihφ ihψ =>
      simp only [ChoraFormula.len, ChoraFormula.encode, List.length_cons, List.length_append] at ihφ ihψ ⊢; omega
private theorem isPrefix_cons_iff {α : Type} {a : α} {as bs : List α} :
    (a :: as) <+: (a :: bs) ↔ as <+: bs := by
  constructor
  · rintro ⟨t, ht⟩
    simp only [List.cons_append, List.cons.injEq] at ht
    exact ⟨t, ht.2⟩
  · rintro ⟨t, ht⟩
    exact ⟨t, by simp [ht]⟩
private theorem not_prefix_append_false {α : Type} {a b c d : List α}
    (h : (a ++ c) <+: (b ++ d)) (hab : ¬ a <+: b) (hba : ¬ b <+: a) : False := by
  rcases h with ⟨t, ht⟩
  induction a generalizing b t with
  | nil => exact hab ⟨b, by simp⟩
  | cons x xs ih =>
      cases b with
      | nil => exact hba ⟨x :: xs, by simp⟩
      | cons y ys =>
          simp only [List.cons_append, List.cons.injEq] at ht
          rcases ht with ⟨rfl, ht⟩
          refine ih (b := ys) ?_ ?_ t ht
          · intro hp; exact hab (isPrefix_cons_iff.2 hp)
          · intro hp; exact hba (isPrefix_cons_iff.2 hp)
theorem encodeChoraIdx_prefix_inj : ∀ i j : ChoraIndex, encodeChoraIdx i <+: encodeChoraIdx j → i = j
  | .z, .z, _ => rfl
  | .z, .s _, h => by simp [encodeChoraIdx] at h
  | .s _, .z, h => by simp [encodeChoraIdx] at h
  | .s i, .s j, h => by
      apply congrArg ChoraIndex.s
      exact encodeChoraIdx_prefix_inj i j (by simpa [encodeChoraIdx] using h)
theorem encodeChoraTerm_prefix_inj : ∀ t₁ t₂ : ChoraTerm, encodeChoraTerm t₁ <+: encodeChoraTerm t₂ → t₁ = t₂
  | .x, .x, _ => rfl
  | .x, .b _, h => by simp [encodeChoraTerm] at h
  | .b _, .x, h => by simp [encodeChoraTerm] at h
  | .b i, .b j, h => by
      apply congrArg ChoraTerm.b
      exact encodeChoraIdx_prefix_inj i j (by simpa [encodeChoraTerm] using h)
private theorem idx_append_prefix_eq {i j : ChoraIndex} {u v : List Char}
    (h : encodeChoraIdx i ++ u <+: encodeChoraIdx j ++ v) : i = j := by
  by_cases hpre : encodeChoraIdx i <+: encodeChoraIdx j
  · exact encodeChoraIdx_prefix_inj i j hpre
  · have hrev : ¬ encodeChoraIdx j <+: encodeChoraIdx i := by
      intro hp
      apply hpre
      have heq := encodeChoraIdx_prefix_inj j i hp
      exact ⟨[], by simp [heq]⟩
    exact False.elim (not_prefix_append_false h hpre hrev)
private theorem term_append_prefix_eq {t₁ t₂ : ChoraTerm} {u v : List Char}
    (h : encodeChoraTerm t₁ ++ u <+: encodeChoraTerm t₂ ++ v) : t₁ = t₂ := by
  by_cases hpre : encodeChoraTerm t₁ <+: encodeChoraTerm t₂
  · exact encodeChoraTerm_prefix_inj t₁ t₂ hpre
  · have hrev : ¬ encodeChoraTerm t₂ <+: encodeChoraTerm t₁ := by
      intro hp
      apply hpre
      have heq := encodeChoraTerm_prefix_inj t₂ t₁ hp
      exact ⟨[], by simp [heq]⟩
    exact False.elim (not_prefix_append_false h hpre hrev)
private theorem term_pair_append_eq {t₁ t₂ s₁ s₂ : ChoraTerm} {u v : List Char}
    (h : encodeChoraTerm t₁ ++ encodeChoraTerm t₂ ++ u = encodeChoraTerm s₁ ++ encodeChoraTerm s₂ ++ v) :
    t₁ = s₁ ∧ t₂ = s₂ := by
  have h₁ : t₁ = s₁ := term_append_prefix_eq (u := encodeChoraTerm t₂ ++ u) (v := encodeChoraTerm s₂ ++ v)
    ⟨[], by simpa [List.append_assoc] using h⟩
  subst h₁
  constructor
  · rfl
  · refine term_append_prefix_eq (u := u) (v := v) ⟨[], ?_⟩
    simpa [List.append_assoc] using h
private theorem idx_term_append_eq {i j : ChoraIndex} {t s : ChoraTerm} {u v : List Char}
    (h : encodeChoraIdx i ++ encodeChoraTerm t ++ u = encodeChoraIdx j ++ encodeChoraTerm s ++ v) :
    i = j ∧ t = s := by
  have hi : i = j := idx_append_prefix_eq (u := encodeChoraTerm t ++ u) (v := encodeChoraTerm s ++ v)
    ⟨[], by simpa [List.append_assoc] using h⟩
  subst hi
  constructor
  · rfl
  · refine term_append_prefix_eq (u := u) (v := v) ⟨[], ?_⟩
    simpa [List.append_assoc] using h
private theorem choraEncode_append_eq_aux : ∀ (n : ℕ) (φ ψ : ChoraFormula) (u v : List Char),
    φ.len + ψ.len ≤ n → φ.encode ++ u = ψ.encode ++ v → φ = ψ := by
  intro n
  induction n with
  | zero =>
      intro φ ψ u v hle _
      have h₁ := three_le_choraLen φ; have h₂ := three_le_choraLen ψ; omega
  | succ n ih =>
      intro φ ψ u v hle hv
      cases φ with
      | e t₁ t₂ =>
          cases ψ with
          | e s₁ s₂ =>
              simp only [ChoraFormula.encode, List.cons_append, List.cons.injEq, List.append_assoc] at hv
              rcases hv with ⟨_, hv⟩
              rcases term_pair_append_eq (by simpa only [List.append_assoc] using hv) with ⟨rfl, rfl⟩; rfl
          | _ => simp [ChoraFormula.encode] at hv
      | m t₁ t₂ =>
          cases ψ with
          | m s₁ s₂ =>
              simp only [ChoraFormula.encode, List.cons_append, List.cons.injEq, List.append_assoc] at hv
              rcases hv with ⟨_, hv⟩
              rcases term_pair_append_eq (by simpa only [List.append_assoc] using hv) with ⟨rfl, rfl⟩; rfl
          | _ => simp [ChoraFormula.encode] at hv
      | u t₁ t₂ =>
          cases ψ with
          | u s₁ s₂ =>
              simp only [ChoraFormula.encode, List.cons_append, List.cons.injEq, List.append_assoc] at hv
              rcases hv with ⟨_, hv⟩
              rcases term_pair_append_eq (by simpa only [List.append_assoc] using hv) with ⟨rfl, rfl⟩; rfl
          | _ => simp [ChoraFormula.encode] at hv
      | h t₁ t₂ =>
          cases ψ with
          | h s₁ s₂ =>
              simp only [ChoraFormula.encode, List.cons_append, List.cons.injEq, List.append_assoc] at hv
              rcases hv with ⟨_, hv⟩
              rcases term_pair_append_eq (by simpa only [List.append_assoc] using hv) with ⟨rfl, rfl⟩; rfl
          | _ => simp [ChoraFormula.encode] at hv
      | cMem i t =>
          cases ψ with
          | cMem j s =>
              simp only [ChoraFormula.encode, List.cons_append, List.cons.injEq, List.append_assoc] at hv
              rcases hv with ⟨_, hv⟩
              rcases idx_term_append_eq (by simpa only [List.append_assoc] using hv) with ⟨rfl, rfl⟩; rfl
          | _ => simp [ChoraFormula.encode] at hv
      | tr t₁ t₂ =>
          cases ψ with
          | tr s₁ s₂ =>
              simp only [ChoraFormula.encode, List.cons_append, List.cons.injEq, List.append_assoc] at hv
              rcases hv with ⟨_, hv⟩
              rcases term_pair_append_eq (by simpa only [List.append_assoc] using hv) with ⟨rfl, rfl⟩; rfl
          | _ => simp [ChoraFormula.encode] at hv
      | n a =>
          cases ψ with
          | n b =>
              simp only [ChoraFormula.encode, List.cons_append, List.cons.injEq] at hv
              rcases hv with ⟨_, hv⟩
              have hle' : a.len + b.len ≤ n := by
                simp only [ChoraFormula.len, ChoraFormula.encode, List.length_cons] at hle ⊢; omega
              exact congrArg ChoraFormula.n (ih a b u v hle' hv)
          | _ => simp [ChoraFormula.encode] at hv
      | c a b =>
          cases ψ with
          | c c d =>
              simp only [ChoraFormula.encode, List.cons_append, List.cons.injEq, List.append_assoc] at hv
              rcases hv with ⟨_, hv⟩
              have hle₁ : a.len + c.len ≤ n := by
                simp only [ChoraFormula.len, ChoraFormula.encode, List.length_cons, List.length_append] at hle ⊢; omega
              have hac : a = c := ih a c (b.encode ++ u) (d.encode ++ v) hle₁ hv
              subst hac
              have htail : b.encode ++ u = d.encode ++ v := by simpa using hv
              have hle₂ : b.len + d.len ≤ n := by
                simp only [ChoraFormula.len, ChoraFormula.encode, List.length_cons, List.length_append] at hle ⊢; omega
              exact congrArg (ChoraFormula.c a) (ih b d u v hle₂ htail)
          | _ => simp [ChoraFormula.encode] at hv
      | q a =>
          cases ψ with
          | q b =>
              simp only [ChoraFormula.encode, List.cons_append, List.cons.injEq] at hv
              rcases hv with ⟨_, hv⟩
              have hle' : a.len + b.len ≤ n := by
                simp only [ChoraFormula.len, ChoraFormula.encode, List.length_cons] at hle ⊢; omega
              exact congrArg ChoraFormula.q (ih a b u v hle' hv)
          | _ => simp [ChoraFormula.encode] at hv
      | qClass a =>
          cases ψ with
          | qClass b =>
              simp only [ChoraFormula.encode, List.cons_append, List.cons.injEq] at hv
              rcases hv with ⟨_, hv⟩
              have hle' : a.len + b.len ≤ n := by
                simp only [ChoraFormula.len, ChoraFormula.encode, List.length_cons] at hle ⊢; omega
              exact congrArg ChoraFormula.qClass (ih a b u v hle' hv)
          | _ => simp [ChoraFormula.encode] at hv
theorem choraEncode_prefix_inj : ∀ φ ψ : ChoraFormula, φ.encode <+: ψ.encode → φ = ψ := by
  intro φ ψ h
  rcases h with ⟨t, ht⟩
  exact choraEncode_append_eq_aux (φ.len + ψ.len) φ ψ t [] le_rfl (by simpa using ht)
theorem choraEncode_injective : Function.Injective ChoraFormula.encode := by
  intro φ ψ h
  exact choraEncode_prefix_inj φ ψ ⟨[], by simp [h]⟩
private theorem encodeChoraIdx_mem_alphabet {i : ChoraIndex} {c : Char}
    (hc : c ∈ encodeChoraIdx i) : c ∈ choraAlphabetSet := by
  induction i with
  | z => simp [encodeChoraIdx] at hc; subst hc; decide
  | s i ih =>
      simp only [encodeChoraIdx, List.mem_cons] at hc
      rcases hc with rfl | hc
      · decide
      · exact ih hc
private theorem encodeChoraTerm_mem_alphabet {t : ChoraTerm} {c : Char}
    (hc : c ∈ encodeChoraTerm t) : c ∈ choraAlphabetSet := by
  cases t with
  | x => simp [encodeChoraTerm] at hc; subst hc; decide
  | b i =>
      simp only [encodeChoraTerm, List.mem_cons] at hc
      rcases hc with rfl | hc
      · decide
      · exact encodeChoraIdx_mem_alphabet hc
theorem choraEncode_mem_alphabet (φ : ChoraFormula) {c : Char} (hc : c ∈ φ.encode) : c ∈ choraAlphabetSet := by
  induction φ with
  | e t₁ t₂ =>
      simp only [ChoraFormula.encode, List.mem_cons, List.mem_append] at hc
      rcases hc with (rfl | hc) | hc
      · decide
      · exact encodeChoraTerm_mem_alphabet hc
      · exact encodeChoraTerm_mem_alphabet hc
  | m t₁ t₂ =>
      simp only [ChoraFormula.encode, List.mem_cons, List.mem_append] at hc
      rcases hc with (rfl | hc) | hc
      · decide
      · exact encodeChoraTerm_mem_alphabet hc
      · exact encodeChoraTerm_mem_alphabet hc
  | u t₁ t₂ =>
      simp only [ChoraFormula.encode, List.mem_cons, List.mem_append] at hc
      rcases hc with (rfl | hc) | hc
      · decide
      · exact encodeChoraTerm_mem_alphabet hc
      · exact encodeChoraTerm_mem_alphabet hc
  | h t₁ t₂ =>
      simp only [ChoraFormula.encode, List.mem_cons, List.mem_append] at hc
      rcases hc with (rfl | hc) | hc
      · decide
      · exact encodeChoraTerm_mem_alphabet hc
      · exact encodeChoraTerm_mem_alphabet hc
  | cMem i t =>
      simp only [ChoraFormula.encode, List.mem_cons, List.mem_append] at hc
      rcases hc with (rfl | hc) | hc
      · decide
      · exact encodeChoraIdx_mem_alphabet hc
      · exact encodeChoraTerm_mem_alphabet hc
  | tr t₁ t₂ =>
      simp only [ChoraFormula.encode, List.mem_cons, List.mem_append] at hc
      rcases hc with (rfl | hc) | hc
      · decide
      · exact encodeChoraTerm_mem_alphabet hc
      · exact encodeChoraTerm_mem_alphabet hc
  | n φ ih =>
      simp only [ChoraFormula.encode, List.mem_cons] at hc
      rcases hc with rfl | hc
      · decide
      · exact ih hc
  | c φ ψ ihφ ihψ =>
      simp only [ChoraFormula.encode, List.mem_cons, List.mem_append] at hc
      rcases hc with (rfl | hc) | hc
      · decide
      · exact ihφ hc
      · exact ihψ hc
  | q φ ih =>
      simp only [ChoraFormula.encode, List.mem_cons] at hc
      rcases hc with rfl | hc
      · decide
      · exact ih hc
  | qClass φ ih =>
      simp only [ChoraFormula.encode, List.mem_cons] at hc
      rcases hc with rfl | hc
      · decide
      · exact ih hc
def choraFormulasLe (n : ℕ) : Set ChoraFormula := {φ | φ.len ≤ n}
private def choraStringsLe : ℕ → Finset (List Char)
  | 0 => {[]}
  | n + 1 =>
      choraStringsLe n ∪ (choraStringsLe n).biUnion (fun s => choraAlphabetSet.image (fun c => c :: s))
private theorem mem_choraStringsLe {n : ℕ} {s : List Char} :
    s ∈ choraStringsLe n ↔ (∀ c ∈ s, c ∈ choraAlphabetSet) ∧ s.length ≤ n := by
  induction n generalizing s with
  | zero =>
      simp only [choraStringsLe, Finset.mem_singleton]
      constructor
      · intro hs; subst hs; simp
      · rintro ⟨_, hlen⟩
        have hs : s = [] := List.length_eq_zero_iff.mp (by omega)
        exact hs
  | succ n ih =>
      simp only [choraStringsLe, Finset.mem_union, Finset.mem_biUnion, Finset.mem_image]
      constructor
      · intro h
        rcases h with h | ⟨t, ht, c, hc, rfl⟩
        · exact ⟨(ih.mp h).1, by have := (ih.mp h).2; omega⟩
        · refine ⟨?_, ?_⟩
          · intro d hd; simp only [List.mem_cons] at hd
            rcases hd with rfl | hd
            · exact hc
            · exact (ih.mp ht).1 d hd
          · simp only [List.length_cons]; have := (ih.mp ht).2; omega
      · rintro ⟨halpha, hlen⟩
        cases s with
        | nil => left; exact ih.mpr ⟨by simp, by simp⟩
        | cons c t =>
            right
            refine ⟨t, ?_, c, halpha c (by simp), rfl⟩
            apply ih.mpr
            constructor
            · intro d hd; exact halpha d (by simp [hd])
            · simp only [List.length_cons] at hlen; omega
theorem finite_choraFormulasLe (n : ℕ) : (choraFormulasLe n).Finite := by
  have hlist : ((choraStringsLe n : Finset (List Char)) : Set (List Char)).Finite := Finset.finite_toSet _
  have hpre : (ChoraFormula.encode ⁻¹' ((choraStringsLe n : Finset (List Char)) : Set _)).Finite :=
    hlist.preimage (by intro φ _ ψ _ h; exact choraEncode_injective h)
  refine hpre.subset ?_
  intro φ hφ
  exact (mem_choraStringsLe).2 ⟨fun c hc => choraEncode_mem_alphabet φ hc, hφ⟩
