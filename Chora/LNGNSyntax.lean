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
# Prefix syntax for the extended first-order language
The language has the eleven-character alphabet `x b s z u h e m n c q` and an
unambiguous prefix coding of indices, terms, and formulas.  The two unary
function symbols are a single character followed by their argument.
-/
set_option linter.style.longLine false
@[expose] public section
/-- A unary numeral index for bound-variable constants. -/
inductive LNGNIndex : Type
  | z : LNGNIndex
  | s : LNGNIndex → LNGNIndex
  deriving DecidableEq, Repr
namespace LNGNIndex
/-- The finite value of an index. -/
def toNat : LNGNIndex → ℕ
  | .z => 0
  | .s i => i.toNat + 1
end LNGNIndex
/-- Terms of the language: a variable, a numeral constant, and two unary functions. -/
inductive LNGNTerm : Type
  | x : LNGNTerm
  | b : LNGNIndex → LNGNTerm
  | u : LNGNTerm → LNGNTerm
  | theta : LNGNTerm → LNGNTerm
  deriving DecidableEq, Repr
/-- Formulas: equality, membership, negation, conjunction, and existential quantification. -/
inductive LNGNFormula : Type
  | e : LNGNTerm → LNGNTerm → LNGNFormula
  | m : LNGNTerm → LNGNTerm → LNGNFormula
  | n : LNGNFormula → LNGNFormula
  | c : LNGNFormula → LNGNFormula → LNGNFormula
  | q : LNGNFormula → LNGNFormula
  deriving DecidableEq, Repr
/-- The eleven-character alphabet of the prefix language. -/
def lngnAlphabetSet : Finset Char :=
  {'x', 'b', 's', 'z', 'u', 'h', 'e', 'm', 'n', 'c', 'q'}
/-- The alphabet has exactly eleven letters. -/
theorem lngnAlphabetSet_card : lngnAlphabetSet.card = 11 := by decide
/-- Prefix code of a unary index. -/
def encodeIdx : LNGNIndex → List Char
  | .z => ['z']
  | .s i => 's' :: encodeIdx i
/-- Prefix code of a term. -/
def encodeTerm : LNGNTerm → List Char
  | .x => ['x']
  | .b i => 'b' :: encodeIdx i
  | .u t => 'u' :: encodeTerm t
  | .theta t => 'h' :: encodeTerm t
namespace LNGNFormula
/-- Prefix code of a formula. -/
def encode : LNGNFormula → List Char
  | .e t₁ t₂ => 'e' :: encodeTerm t₁ ++ encodeTerm t₂
  | .m t₁ t₂ => 'm' :: encodeTerm t₁ ++ encodeTerm t₂
  | .n φ => 'n' :: encode φ
  | .c φ ψ => 'c' :: encode φ ++ encode ψ
  | .q φ => 'q' :: encode φ
/-- The length of a formula's prefix code. -/
def len (φ : LNGNFormula) : ℕ := φ.encode.length
end LNGNFormula
/-- The scope of a term: `d` is the number of active quantifiers. -/
def WellScopedTerm (d : ℕ) : LNGNTerm → Bool
  | .x => true
  | .b i => decide (i.toNat < d)
  | .u t => WellScopedTerm d t
  | .theta t => WellScopedTerm d t
/-- The scope of a formula: quantifiers add one bound variable. -/
def WellScoped (d : ℕ) : LNGNFormula → Bool
  | .e t₁ t₂ => WellScopedTerm d t₁ && WellScopedTerm d t₂
  | .m t₁ t₂ => WellScopedTerm d t₁ && WellScopedTerm d t₂
  | .n φ => WellScoped d φ
  | .c φ ψ => WellScoped d φ && WellScoped d ψ
  | .q φ => WellScoped (d + 1) φ
/-- The set of formulas whose code has length at most `n`. -/
def lngnFormulasLe (n : ℕ) : Set LNGNFormula := {φ | φ.len ≤ n}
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
          · intro hp
            exact hab (isPrefix_cons_iff.2 hp)
          · intro hp
            exact hba (isPrefix_cons_iff.2 hp)
theorem encodeIdx_prefix_inj : ∀ i j : LNGNIndex,
    encodeIdx i <+: encodeIdx j → i = j
  | .z, .z, _ => rfl
  | .z, .s _, h => by simp [encodeIdx] at h
  | .s _, .z, h => by simp [encodeIdx] at h
  | .s i, .s j, h => by
      apply congrArg LNGNIndex.s
      exact encodeIdx_prefix_inj i j (by simpa [encodeIdx] using h)
theorem encodeTerm_prefix_inj : ∀ t₁ t₂ : LNGNTerm,
    encodeTerm t₁ <+: encodeTerm t₂ → t₁ = t₂
  | .x, .x, _ => rfl
  | .x, .b _, h => by simp [encodeTerm] at h
  | .x, .u _, h => by simp [encodeTerm] at h
  | .x, .theta _, h => by simp [encodeTerm] at h
  | .b _, .x, h => by simp [encodeTerm] at h
  | .b i, .b j, h => by
      apply congrArg LNGNTerm.b
      exact encodeIdx_prefix_inj i j (by simpa [encodeTerm] using h)
  | .b _, .u _, h => by simp [encodeTerm] at h
  | .b _, .theta _, h => by simp [encodeTerm] at h
  | .u _, .x, h => by simp [encodeTerm] at h
  | .u _, .b _, h => by simp [encodeTerm] at h
  | .u t, .u s, h => by
      apply congrArg LNGNTerm.u
      exact encodeTerm_prefix_inj t s (by simpa [encodeTerm] using h)
  | .u _, .theta _, h => by simp [encodeTerm] at h
  | .theta _, .x, h => by simp [encodeTerm] at h
  | .theta _, .b _, h => by simp [encodeTerm] at h
  | .theta _, .u _, h => by simp [encodeTerm] at h
  | .theta t, .theta s, h => by
      apply congrArg LNGNTerm.theta
      exact encodeTerm_prefix_inj t s (by simpa [encodeTerm] using h)
private theorem term_append_prefix_eq {t₁ t₂ : LNGNTerm} {u v : List Char}
    (h : (encodeTerm t₁ ++ u) <+: (encodeTerm t₂ ++ v)) : t₁ = t₂ := by
  by_cases hpre : encodeTerm t₁ <+: encodeTerm t₂
  · exact encodeTerm_prefix_inj t₁ t₂ hpre
  · have hrev : ¬ encodeTerm t₂ <+: encodeTerm t₁ := by
      intro hp
      apply hpre
      have heq := encodeTerm_prefix_inj t₂ t₁ hp
      exact ⟨[], by simp [heq]⟩
    exact False.elim (not_prefix_append_false h hpre hrev)
private theorem lngnEncode_append_eq_aux : ∀ (n : ℕ) (φ ψ : LNGNFormula) (u v : List Char),
    φ.len + ψ.len ≤ n → φ.encode ++ u = ψ.encode ++ v → φ = ψ := by
  intro n
  induction n with
  | zero =>
      intro φ ψ u v hle _
      cases φ <;> cases ψ <;> simp [LNGNFormula.len, LNGNFormula.encode] at hle
  | succ n ih =>
      intro φ ψ u v hle hv
      cases φ with
      | e t₁ t₂ =>
          cases ψ with
          | e s₁ s₂ =>
              simp only [LNGNFormula.encode, List.cons_append, List.cons.injEq,
                List.append_assoc] at hv
              rcases hv with ⟨_, hv⟩
              have ht₁ : t₁ = s₁ := term_append_prefix_eq
                (u := encodeTerm t₂ ++ u) (v := encodeTerm s₂ ++ v) ⟨[], by simpa using hv⟩
              subst ht₁
              have htail : encodeTerm t₂ ++ u = encodeTerm s₂ ++ v := by
                simpa using hv
              have ht₂ : t₂ = s₂ := term_append_prefix_eq
                (u := u) (v := v) ⟨[], by simpa using htail⟩
              subst ht₂
              rfl
          | m _ _ => simp [LNGNFormula.encode] at hv
          | n _ => simp [LNGNFormula.encode] at hv
          | c _ _ => simp [LNGNFormula.encode] at hv
          | q _ => simp [LNGNFormula.encode] at hv
      | m t₁ t₂ =>
          cases ψ with
          | e _ _ => simp [LNGNFormula.encode] at hv
          | m s₁ s₂ =>
              simp only [LNGNFormula.encode, List.cons_append, List.cons.injEq,
                List.append_assoc] at hv
              rcases hv with ⟨_, hv⟩
              have ht₁ : t₁ = s₁ := term_append_prefix_eq
                (u := encodeTerm t₂ ++ u) (v := encodeTerm s₂ ++ v) ⟨[], by simpa using hv⟩
              subst ht₁
              have htail : encodeTerm t₂ ++ u = encodeTerm s₂ ++ v := by
                simpa using hv
              have ht₂ : t₂ = s₂ := term_append_prefix_eq
                (u := u) (v := v) ⟨[], by simpa using htail⟩
              subst ht₂
              rfl
          | n _ => simp [LNGNFormula.encode] at hv
          | c _ _ => simp [LNGNFormula.encode] at hv
          | q _ => simp [LNGNFormula.encode] at hv
      | n a =>
          cases ψ with
          | e _ _ => simp [LNGNFormula.encode] at hv
          | m _ _ => simp [LNGNFormula.encode] at hv
          | n b =>
              simp only [LNGNFormula.encode, List.cons_append, List.cons.injEq] at hv
              rcases hv with ⟨_, hv⟩
              have hle'' : a.len + b.len ≤ n := by
                simp only [LNGNFormula.len, LNGNFormula.encode, List.length_cons] at hle ⊢
                omega
              exact congrArg LNGNFormula.n (ih a b u v hle'' hv)
          | c _ _ => simp [LNGNFormula.encode] at hv
          | q _ => simp [LNGNFormula.encode] at hv
      | c a b =>
          cases ψ with
          | e _ _ => simp [LNGNFormula.encode] at hv
          | m _ _ => simp [LNGNFormula.encode] at hv
          | n _ => simp [LNGNFormula.encode] at hv
          | c c d =>
              simp only [LNGNFormula.encode, List.cons_append, List.cons.injEq,
                List.append_assoc] at hv
              rcases hv with ⟨_, hv⟩
              have hle1 : a.len + c.len ≤ n := by
                simp only [LNGNFormula.len, LNGNFormula.encode, List.length_cons,
                  List.length_append] at hle ⊢
                omega
              have hac : a = c :=
                ih a c (LNGNFormula.encode b ++ u) (LNGNFormula.encode d ++ v) hle1 hv
              subst hac
              have htail : LNGNFormula.encode b ++ u = LNGNFormula.encode d ++ v := by
                simpa using hv
              have hle2 : b.len + d.len ≤ n := by
                simp only [LNGNFormula.len, LNGNFormula.encode, List.length_cons,
                  List.length_append] at hle ⊢
                omega
              exact congrArg (LNGNFormula.c a) (ih b d u v hle2 htail)
          | q _ => simp [LNGNFormula.encode] at hv
      | q a =>
          cases ψ with
          | e _ _ => simp [LNGNFormula.encode] at hv
          | m _ _ => simp [LNGNFormula.encode] at hv
          | n _ => simp [LNGNFormula.encode] at hv
          | c _ _ => simp [LNGNFormula.encode] at hv
          | q b =>
              simp only [LNGNFormula.encode, List.cons_append, List.cons.injEq] at hv
              rcases hv with ⟨_, hv⟩
              have hle'' : a.len + b.len ≤ n := by
                simp only [LNGNFormula.len, LNGNFormula.encode, List.length_cons] at hle ⊢
                omega
              exact congrArg LNGNFormula.q (ih a b u v hle'' hv)
/-- Formula codes are prefix-free: if one code is a prefix of another, the formulas agree. -/
theorem lngnEncode_prefix_inj : ∀ φ ψ : LNGNFormula,
    φ.encode <+: ψ.encode → φ = ψ := by
  intro φ ψ h
  rcases h with ⟨t, ht⟩
  exact lngnEncode_append_eq_aux (φ.len + ψ.len) φ ψ t [] le_rfl (by simpa using ht)
/-- Formula encoding is injective. -/
theorem lngnEncode_injective : Function.Injective LNGNFormula.encode := by
  intro φ ψ h
  exact lngnEncode_prefix_inj φ ψ ⟨[], by simp [h]⟩
private theorem encodeIdx_mem_alphabet {i : LNGNIndex} {c : Char}
    (hc : c ∈ encodeIdx i) : c ∈ lngnAlphabetSet := by
  induction i with
  | z =>
      have hc : c = 'z' := by simpa [encodeIdx] using hc
      rw [hc]
      simp [lngnAlphabetSet]
  | s i ih =>
      simp only [encodeIdx, List.mem_cons] at hc
      rcases hc with rfl | hc
      · simp [lngnAlphabetSet]
      · exact ih hc
private theorem encodeTerm_mem_alphabet {t : LNGNTerm} {c : Char}
    (hc : c ∈ encodeTerm t) : c ∈ lngnAlphabetSet := by
  induction t with
  | x =>
      have hc : c = 'x' := by simpa [encodeTerm] using hc
      rw [hc]
      simp [lngnAlphabetSet]
  | b i =>
      simp only [encodeTerm, List.mem_cons] at hc
      rcases hc with rfl | hc
      · simp [lngnAlphabetSet]
      · exact encodeIdx_mem_alphabet hc
  | u t ih =>
      simp only [encodeTerm, List.mem_cons] at hc
      rcases hc with rfl | hc
      · simp [lngnAlphabetSet]
      · exact ih hc
  | theta t ih =>
      simp only [encodeTerm, List.mem_cons] at hc
      rcases hc with rfl | hc
      · simp [lngnAlphabetSet]
      · exact ih hc
/-- Every character of a formula code belongs to the eleven-letter alphabet. -/
theorem lngnEncode_mem_alphabet (φ : LNGNFormula) {c : Char}
    (hc : c ∈ φ.encode) : c ∈ lngnAlphabetSet := by
  induction φ with
  | e t₁ t₂ =>
      simp only [LNGNFormula.encode, List.mem_cons, List.mem_append] at hc
      rcases hc with hc | hc
      · rcases hc with hc | hc
        · rw [hc]; simp [lngnAlphabetSet]
        · exact encodeTerm_mem_alphabet hc
      · exact encodeTerm_mem_alphabet hc
  | m t₁ t₂ =>
      simp only [LNGNFormula.encode, List.mem_cons, List.mem_append] at hc
      rcases hc with hc | hc
      · rcases hc with hc | hc
        · rw [hc]; simp [lngnAlphabetSet]
        · exact encodeTerm_mem_alphabet hc
      · exact encodeTerm_mem_alphabet hc
  | n φ ih =>
      simp only [LNGNFormula.encode, List.mem_cons] at hc
      rcases hc with rfl | hc
      · simp [lngnAlphabetSet]
      · exact ih hc
  | c φ ψ ihφ ihψ =>
      simp only [LNGNFormula.encode, List.mem_cons, List.mem_append] at hc
      rcases hc with hc | hc
      · rcases hc with hc | hc
        · rw [hc]; simp [lngnAlphabetSet]
        · exact ihφ hc
      · exact ihψ hc
  | q φ ih =>
      simp only [LNGNFormula.encode, List.mem_cons] at hc
      rcases hc with rfl | hc
      · simp [lngnAlphabetSet]
      · exact ih hc
/-- Every term code is nonempty. -/
theorem one_le_encodeTerm_len (t : LNGNTerm) : 1 ≤ (encodeTerm t).length := by
  induction t <;> simp [encodeTerm]
/-- Every formula code has length at least three. -/
theorem three_le_lngnLen (φ : LNGNFormula) : 3 ≤ φ.len := by
  induction φ with
  | e t₁ t₂ =>
      have h1 := one_le_encodeTerm_len t₁
      have h2 := one_le_encodeTerm_len t₂
      simp only [LNGNFormula.len, LNGNFormula.encode, List.length_cons, List.length_append]
      omega
  | m t₁ t₂ =>
      have h1 := one_le_encodeTerm_len t₁
      have h2 := one_le_encodeTerm_len t₂
      simp only [LNGNFormula.len, LNGNFormula.encode, List.length_cons, List.length_append]
      omega
  | n φ ih =>
      simp only [LNGNFormula.len] at ih ⊢
      simp only [LNGNFormula.encode, List.length_cons]
      omega
  | c φ ψ ihφ ihψ =>
      simp only [LNGNFormula.len] at ihφ ihψ ⊢
      simp only [LNGNFormula.encode, List.length_cons, List.length_append]
      omega
  | q φ ih =>
      simp only [LNGNFormula.len] at ih ⊢
      simp only [LNGNFormula.encode, List.length_cons]
      omega
private def lngnStringsLe : ℕ → Finset (List Char)
  | 0 => {[]}
  | n + 1 =>
      lngnStringsLe n ∪
        (lngnStringsLe n).biUnion (fun s => lngnAlphabetSet.image (fun c => c :: s))
private theorem mem_lngnStringsLe {n : ℕ} {s : List Char} :
    s ∈ lngnStringsLe n ↔ (∀ c ∈ s, c ∈ lngnAlphabetSet) ∧ s.length ≤ n := by
  induction n generalizing s with
  | zero =>
      simp only [lngnStringsLe, Finset.mem_singleton]
      constructor
      · intro hs
        subst hs
        simp
      · rintro ⟨_, hlen⟩
        have hs : s = [] := List.length_eq_zero_iff.mp (by omega)
        exact hs
  | succ n ih =>
      simp only [lngnStringsLe, Finset.mem_union, Finset.mem_biUnion, Finset.mem_image]
      constructor
      · intro h
        rcases h with h | ⟨t, ht, c, hc, rfl⟩
        · exact ⟨(ih.mp h).1, by have := (ih.mp h).2; omega⟩
        · refine ⟨?_, ?_⟩
          · intro d hd
            simp only [List.mem_cons] at hd
            rcases hd with rfl | hd
            · exact hc
            · exact (ih.mp ht).1 d hd
          · simp only [List.length_cons]
            have := (ih.mp ht).2
            omega
      · rintro ⟨halpha, hlen⟩
        cases s with
        | nil =>
            left
            exact ih.mpr ⟨by simp, by simp⟩
        | cons c t =>
            right
            refine ⟨t, ?_, c, halpha c (by simp), rfl⟩
            apply ih.mpr
            constructor
            · intro d hd
              exact halpha d (by simp [hd])
            · simp only [List.length_cons] at hlen
              omega
/-- There are only finitely many formulas with code length at most `n`. -/
theorem finite_lngnFormulasLe (n : ℕ) : (lngnFormulasLe n).Finite := by
  have hlist : ((lngnStringsLe n : Finset (List Char)) : Set (List Char)).Finite :=
    Finset.finite_toSet _
  have hpre : (LNGNFormula.encode ⁻¹' ((lngnStringsLe n : Finset (List Char)) : Set _)).Finite :=
    hlist.preimage (by
      intro φ _ ψ _ h
      exact lngnEncode_injective h)
  refine hpre.subset ?_
  intro φ hφ
  exact (mem_lngnStringsLe).2 ⟨fun c hc => lngnEncode_mem_alphabet φ hc, hφ⟩
/-- Any code dominating the syntax length has its `< n` sublevel covered by length `< n` syntax. -/
theorem code_lt_subset_lngnFormulasLe (code : LNGNFormula → ℕ)
    (hle : ∀ φ, φ.len ≤ code φ) (n : ℕ) :
    {φ : LNGNFormula | code φ < n} ⊆ lngnFormulasLe n := by
  intro φ hφ
  exact le_trans (hle φ) (Nat.le_of_lt hφ)
