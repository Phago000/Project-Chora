/-
Copyright (c) 2026 Project Chora. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Project Chora
-/
module

public import Chora.ChoraSyntax
public import Mathlib.Data.Nat.Pairing

/-!
# Strictly decreasing natural-number AST code

The code of a formula is one plus a tagged `Nat.pair`; every immediate
subformula therefore has a strictly smaller code.  The code is injective and
the term fragment is both injective and surjective onto `ℕ`.
-/

set_option linter.style.longLine false
@[expose] public section

/-- Natural-number code of a Chora term. -/
def astNatTerm : ChoraTerm → ℕ
  | .x => 0
  | .b i => i.toNat + 1

/-- Natural-number code of a Chora formula. -/
def astNat : ChoraFormula → ℕ
  | .e t₁ t₂ => 1 + Nat.pair 0 (Nat.pair (astNatTerm t₁) (astNatTerm t₂))
  | .m t₁ t₂ => 1 + Nat.pair 1 (Nat.pair (astNatTerm t₁) (astNatTerm t₂))
  | .u t₁ t₂ => 1 + Nat.pair 2 (Nat.pair (astNatTerm t₁) (astNatTerm t₂))
  | .h t₁ t₂ => 1 + Nat.pair 3 (Nat.pair (astNatTerm t₁) (astNatTerm t₂))
  | .cMem i t => 1 + Nat.pair 4 (Nat.pair i.toNat (astNatTerm t))
  | .tr t₁ t₂ => 1 + Nat.pair 5 (Nat.pair (astNatTerm t₁) (astNatTerm t₂))
  | .n φ => 1 + Nat.pair 6 (astNat φ)
  | .c φ ψ => 1 + Nat.pair 7 (Nat.pair (astNat φ) (astNat ψ))
  | .q φ => 1 + Nat.pair 8 (astNat φ)
  | .qClass φ => 1 + Nat.pair 9 (astNat φ)

private def choraIndexOfNat : ℕ → ChoraIndex
  | 0 => .z
  | n + 1 => .s (choraIndexOfNat n)

private theorem choraIndexOfNat_toNat (n : ℕ) : (choraIndexOfNat n).toNat = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [choraIndexOfNat, ChoraIndex.toNat, ih]

/-- The term code is injective. -/
theorem astNatTerm_injective : Function.Injective astNatTerm := by
  intro t s h
  cases t with
  | x =>
      cases s with
      | x => rfl
      | b j => simp [astNatTerm] at h
  | b i =>
      cases s with
      | x => simp [astNatTerm] at h
      | b j =>
          apply congrArg ChoraTerm.b
          apply choraIdx_toNat_injective
          simp [astNatTerm] at h
          omega

/-- Every natural number is the code of a Chora term. -/
theorem astNatTerm_surjective : Function.Surjective astNatTerm := by
  intro n
  cases n with
  | zero => exact ⟨.x, rfl⟩
  | succ n => exact ⟨.b (choraIndexOfNat n), by simp [astNatTerm, choraIndexOfNat_toNat]⟩

/-- The term code length matches the natural-number term code. -/
theorem encodeChoraTerm_len_eq_astNatTerm (t : ChoraTerm) :
    (encodeChoraTerm t).length = if astNatTerm t = 0 then 1 else astNatTerm t + 1 := by
  cases t with
  | x => rfl
  | b i =>
      have hi : i.toNat + 1 ≠ 0 := by omega
      simp [encodeChoraTerm, encodeChoraIdx_len, astNatTerm]

/-- Every formula code is positive. -/
theorem one_le_astNat (φ : ChoraFormula) : 1 ≤ astNat φ := by
  cases φ <;> simp [astNat]

private theorem astNat_succ_pair {a b c d : ℕ}
    (h : 1 + Nat.pair a b = 1 + Nat.pair c d) : a = c ∧ b = d := by
  have hp : Nat.pair a b = Nat.pair c d := by omega
  exact Nat.pair_eq_pair.mp hp

/-- The formula AST code is injective. -/
theorem astNat_injective : Function.Injective astNat := by
  intro φ
  induction φ with
  | e t₁ t₂ =>
      intro ψ h; cases ψ <;> simp [astNat, Nat.pair_eq_pair] at h
      rcases h with ⟨h₁, h₂⟩
      rw [astNatTerm_injective h₁, astNatTerm_injective h₂]
  | m t₁ t₂ =>
      intro ψ h; cases ψ <;> simp [astNat, Nat.pair_eq_pair] at h
      rcases h with ⟨h₁, h₂⟩
      rw [astNatTerm_injective h₁, astNatTerm_injective h₂]
  | u t₁ t₂ =>
      intro ψ h; cases ψ <;> simp [astNat, Nat.pair_eq_pair] at h
      rcases h with ⟨h₁, h₂⟩
      rw [astNatTerm_injective h₁, astNatTerm_injective h₂]
  | h t₁ t₂ =>
      intro ψ h; cases ψ <;> simp [astNat, Nat.pair_eq_pair] at h
      rcases h with ⟨h₁, h₂⟩
      rw [astNatTerm_injective h₁, astNatTerm_injective h₂]
  | cMem i t =>
      intro ψ h; cases ψ <;> simp [astNat, Nat.pair_eq_pair] at h
      rcases h with ⟨hi, ht⟩
      rw [choraIdx_toNat_injective hi, astNatTerm_injective ht]
  | tr t₁ t₂ =>
      intro ψ h; cases ψ <;> simp [astNat, Nat.pair_eq_pair] at h
      rcases h with ⟨h₁, h₂⟩
      rw [astNatTerm_injective h₁, astNatTerm_injective h₂]
  | n a iha =>
      intro ψ h; cases ψ <;> simp [astNat, Nat.pair_eq_pair] at h
      rw [iha h]
  | q a iha =>
      intro ψ h; cases ψ <;> simp [astNat, Nat.pair_eq_pair] at h
      rw [iha h]
  | qClass a iha =>
      intro ψ h; cases ψ <;> simp [astNat, Nat.pair_eq_pair] at h
      rw [iha h]
  | c a b iha ihb =>
      intro ψ h; cases ψ <;> simp [astNat, Nat.pair_eq_pair] at h
      rcases h with ⟨ha, hb⟩
      rw [iha ha, ihb hb]

/-- Negation strictly decreases the AST code. -/
theorem astNat_lt_n (φ : ChoraFormula) : astNat φ < astNat (.n φ) := by
  have h := Nat.add_le_pair 6 (astNat φ)
  simp only [astNat]; omega

/-- The left conjunct strictly decreases the AST code. -/
theorem astNat_lt_c_left (φ ψ : ChoraFormula) : astNat φ < astNat (.c φ ψ) := by
  have hp := Nat.add_le_pair (astNat φ) (astNat ψ)
  have ht := Nat.add_le_pair 7 (Nat.pair (astNat φ) (astNat ψ))
  simp only [astNat]; omega

/-- The right conjunct strictly decreases the AST code. -/
theorem astNat_lt_c_right (φ ψ : ChoraFormula) : astNat ψ < astNat (.c φ ψ) := by
  have hp := Nat.add_le_pair (astNat φ) (astNat ψ)
  have ht := Nat.add_le_pair 7 (Nat.pair (astNat φ) (astNat ψ))
  simp only [astNat]; omega

/-- Existential quantification strictly decreases the AST code. -/
theorem astNat_lt_q (φ : ChoraFormula) : astNat φ < astNat (.q φ) := by
  have h := Nat.add_le_pair 8 (astNat φ)
  simp only [astNat]; omega

/-- Class existential quantification strictly decreases the AST code. -/
theorem astNat_lt_qClass (φ : ChoraFormula) : astNat φ < astNat (.qClass φ) := by
  have h := Nat.add_le_pair 9 (astNat φ)
  simp only [astNat]; omega
