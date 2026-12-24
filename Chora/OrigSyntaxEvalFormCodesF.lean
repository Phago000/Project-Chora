/-
Copyright (c) 2026 Project Chora. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Project Chora
-/
module

public import Chora.OrigSyntaxEvalTermRulesF

/-!
# Token codes, validity predicate and the canonical syntax class

This module defines the token codes of original terms and term lists, proves
the symbol predicates determine the corresponding symbol codes, and packages
all valid syntax triples as a higher object.
-/
set_option linter.style.longLine false
set_option linter.unusedSimpArgs false
set_option linter.style.multiGoal false
set_option linter.style.numericProjections false
set_option linter.longDeclaration false
@[expose] public section

noncomputable def origSyntaxTermCode (t : OrigTerm) : ℕ :=
  origEncode ((toTokensTerm t).map symCode)

noncomputable def origSyntaxListCode (ts : OrigTermList) : ℕ :=
  origEncode ((toTokensTermList ts).map symCode)

/-- A 4-tuple list is determined by its prime factorization. -/
private theorem origEncode_eq_four {a : List ℕ} (ha : a.length = 4)
    {x0 x1 x2 x3 : ℕ}
    (h0 : (origEncode a + 1).factorization (nthPrime (0 + 1)) = x0)
    (h1 : (origEncode a + 1).factorization (nthPrime (1 + 1)) = x1)
    (h2 : (origEncode a + 1).factorization (nthPrime (2 + 1)) = x2)
    (h3 : (origEncode a + 1).factorization (nthPrime (3 + 1)) = x3) :
    origEncode a = origEncode [x0, x1, x2, x3] := by
  apply congrArg origEncode
  apply List.ext_getElem
  · simp [ha]
  · intro i hi hlen
    have hi4 : i < 4 := by simpa [ha] using hi
    have hdisj : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
    rcases hdisj with rfl | rfl | rfl | rfl
    · simpa [origEncode_factorization_nthPrime, ha] using h0
    · simpa [origEncode_factorization_nthPrime, ha] using h1
    · simpa [origEncode_factorization_nthPrime, ha] using h2
    · simpa [origEncode_factorization_nthPrime, ha] using h3

theorem origSymBotPred_iff_symCode (s : ℕ) :
    OrigSymBotPred s ↔ s = symCode .bot := by
  constructor
  · rintro ⟨⟨a, ha, rfl⟩, h0, h1, h2, h3⟩
    unfold symCode symTuple
    exact origEncode_eq_four ha h0 h1 h2 h3
  · rintro rfl
    unfold OrigSymBotPred symCode symTuple
    refine ⟨⟨[0, 0, 0, 0], rfl, rfl⟩, ?_, ?_, ?_, ?_⟩ <;>
      simp [origEncode_factorization_nthPrime]

theorem origSymImpPred_iff_symCode (s : ℕ) :
    OrigSymImpPred s ↔ s = symCode .imp := by
  constructor
  · rintro ⟨⟨a, ha, rfl⟩, h0, h1, h2, h3⟩
    unfold symCode symTuple
    exact origEncode_eq_four ha h0 h1 h2 h3
  · rintro rfl
    unfold OrigSymImpPred symCode symTuple
    refine ⟨⟨[1, 0, 0, 0], rfl, rfl⟩, ?_, ?_, ?_, ?_⟩ <;>
      simp [origEncode_factorization_nthPrime]

theorem origSymNegPred_iff_symCode (s : ℕ) :
    OrigSymNegPred s ↔ s = symCode .neg := by
  constructor
  · rintro ⟨⟨a, ha, rfl⟩, h0, h1, h2, h3⟩
    unfold symCode symTuple
    exact origEncode_eq_four ha h0 h1 h2 h3
  · rintro rfl
    unfold OrigSymNegPred symCode symTuple
    refine ⟨⟨[2, 0, 0, 0], rfl, rfl⟩, ?_, ?_, ?_, ?_⟩ <;>
      simp [origEncode_factorization_nthPrime]

theorem origSymExPred_iff_symCode (s : ℕ) :
    OrigSymExPred s ↔ s = symCode .ex := by
  constructor
  · rintro ⟨⟨a, ha, rfl⟩, h0, h1, h2, h3⟩
    unfold symCode symTuple
    exact origEncode_eq_four ha h0 h1 h2 h3
  · rintro rfl
    unfold OrigSymExPred symCode symTuple
    refine ⟨⟨[3, 0, 0, 0], rfl, rfl⟩, ?_, ?_, ?_, ?_⟩ <;>
      simp [origEncode_factorization_nthPrime]

theorem origSymLpPred_iff_symCode (s : ℕ) :
    OrigSymLpPred s ↔ s = symCode .lp := by
  constructor
  · rintro ⟨⟨a, ha, rfl⟩, h0, h1, h2, h3⟩
    unfold symCode symTuple
    exact origEncode_eq_four ha h0 h1 h2 h3
  · rintro rfl
    unfold OrigSymLpPred symCode symTuple
    refine ⟨⟨[4, 0, 0, 0], rfl, rfl⟩, ?_, ?_, ?_, ?_⟩ <;>
      simp [origEncode_factorization_nthPrime]

theorem origSymRpPred_iff_symCode (s : ℕ) :
    OrigSymRpPred s ↔ s = symCode .rp := by
  constructor
  · rintro ⟨⟨a, ha, rfl⟩, h0, h1, h2, h3⟩
    unfold symCode symTuple
    exact origEncode_eq_four ha h0 h1 h2 h3
  · rintro rfl
    unfold OrigSymRpPred symCode symTuple
    refine ⟨⟨[5, 0, 0, 0], rfl, rfl⟩, ?_, ?_, ?_, ?_⟩ <;>
      simp [origEncode_factorization_nthPrime]

theorem origSymConstPred_iff_symCode (i s : ℕ) :
    OrigSymConstPred i s ↔ s = symCode (.const i) := by
  constructor
  · rintro ⟨⟨a, ha, rfl⟩, h0, h1, hi, h3⟩
    unfold symCode symTuple
    exact origEncode_eq_four ha h0 h1 hi.symm h3
  · rintro rfl
    unfold OrigSymConstPred symCode symTuple
    refine ⟨⟨[6, 0, i, 0], rfl, rfl⟩, ?_, ?_, ?_, ?_⟩ <;>
      simp [origEncode_factorization_nthPrime]

theorem origSymVarPred_iff_symCode (i s : ℕ) :
    OrigSymVarPred i s ↔ s = symCode (.var i) := by
  constructor
  · rintro ⟨⟨a, ha, rfl⟩, h0, h1, hi, h3⟩
    unfold symCode symTuple
    exact origEncode_eq_four ha h0 h1 hi.symm h3
  · rintro rfl
    unfold OrigSymVarPred symCode symTuple
    refine ⟨⟨[7, 1, i, 0], rfl, rfl⟩, ?_, ?_, ?_, ?_⟩ <;>
      simp [origEncode_factorization_nthPrime]

theorem origSymUnivPred_iff_symCode (s : ℕ) :
    OrigSymUnivPred s ↔ s = symCode .univ := by
  constructor
  · rintro ⟨⟨a, ha, rfl⟩, h0, h1, h2, h3⟩
    unfold symCode symTuple
    exact origEncode_eq_four ha h0 h1 h2 h3
  · rintro rfl
    unfold OrigSymUnivPred symCode symTuple
    refine ⟨⟨[8, 2, 0, 1], rfl, rfl⟩, ?_, ?_, ?_, ?_⟩ <;>
      simp [origEncode_factorization_nthPrime]

theorem origSymThetaPred_iff_symCode (s : ℕ) :
    OrigSymThetaPred s ↔ s = symCode .theta := by
  constructor
  · rintro ⟨⟨a, ha, rfl⟩, h0, h1, h2, h3⟩
    unfold symCode symTuple
    exact origEncode_eq_four ha h0 h1 h2 h3
  · rintro rfl
    unfold OrigSymThetaPred symCode symTuple
    refine ⟨⟨[8, 3, 0, 1], rfl, rfl⟩, ?_, ?_, ?_, ?_⟩ <;>
      simp [origEncode_factorization_nthPrime]

theorem origSymMemPred_iff_symCode (s : ℕ) :
    OrigSymMemPred s ↔ s = symCode .mem := by
  constructor
  · rintro ⟨⟨a, ha, rfl⟩, h0, h1, h2, h3⟩
    unfold symCode symTuple
    exact origEncode_eq_four ha h0 h1 h2 h3
  · rintro rfl
    unfold OrigSymMemPred symCode symTuple
    refine ⟨⟨[9, 5, 0, 2], rfl, rfl⟩, ?_, ?_, ?_, ?_⟩ <;>
      simp [origEncode_factorization_nthPrime]

theorem origSymFuncPred_iff_symCode (i a s : ℕ) :
    OrigSymFuncPred i a s ↔ s = symCode (.func a i) := by
  constructor
  · rintro ⟨⟨l, hl, rfl⟩, h0, h1, hi, ha⟩
    unfold symCode symTuple
    exact origEncode_eq_four hl h0 h1 hi.symm ha.symm
  · rintro rfl
    unfold OrigSymFuncPred symCode symTuple
    refine ⟨⟨[8, 4, i, a], rfl, rfl⟩, ?_, ?_, ?_, ?_⟩ <;>
      simp [origEncode_factorization_nthPrime]

theorem origSymRelPred_iff_symCode (i a s : ℕ) :
    OrigSymRelPred i a s ↔ s = symCode (.rel a i) := by
  constructor
  · rintro ⟨⟨l, hl, rfl⟩, h0, h1, hi, ha⟩
    unfold symCode symTuple
    exact origEncode_eq_four hl h0 h1 hi.symm ha.symm
  · rintro rfl
    unfold OrigSymRelPred symCode symTuple
    refine ⟨⟨[9, 6, i, a], rfl, rfl⟩, ?_, ?_, ?_, ?_⟩ <;>
      simp [origEncode_factorization_nthPrime]

/-- Semantic validity of a syntax triple. -/
def OrigSyntaxValid (allowTheta : Bool) (kv cv av : ℕ) : Prop :=
  (kv = 0 ∧ av = 0 ∧ ∃ t : OrigTerm,
    (allowTheta = false → hasThetaTerm t = false) ∧ cv = origSyntaxTermCode t) ∨
  (kv = 1 ∧ ∃ ts : OrigTermList,
    (allowTheta = false → hasThetaTermList ts = false) ∧
      cv = origSyntaxListCode ts ∧ av = ts.len) ∨
  (kv = 2 ∧ av = 0 ∧ ∃ P : OrigFormula,
    (allowTheta = false → hasTheta P = false) ∧ cv = origMetaCode P)

/-- The canonical class containing all valid syntax triples. -/
noncomputable def origSyntaxGoodG (M : UniverseModel.{u}) (allowTheta : Bool) :
    HigherObj M.Carrier :=
  ⟨1, ⟨0, fun c : M.Carrier => ∃ kv cv av : ℕ,
    c = M.natEmbed (code3 kv cv av) ∧ OrigSyntaxValid allowTheta kv cv av⟩⟩

theorem origSyntaxGoodG_mem_iff (M : UniverseModel.{u}) (allowTheta : Bool)
    (kv cv av : ℕ) :
    higherMem M (baseObj M (M.natEmbed (code3 kv cv av)))
      (origSyntaxGoodG M allowTheta) ↔ OrigSyntaxValid allowTheta kv cv av := by
  unfold origSyntaxGoodG
  simp only [baseObj]
  rw [higherMem_lift]
  constructor
  · rintro ⟨k, c, a, hc, hV⟩
    have hkc : code3 kv cv av = code3 k c a := M.natEmbed_inj hc
    rcases code3_injective hkc with ⟨rfl, rfl, rfl⟩
    exact hV
  · intro hV
    exact ⟨kv, cv, av, rfl, hV⟩

theorem origSyntaxGoodG_mem_term (M : UniverseModel.{u}) (allowTheta : Bool) (tv : ℕ)
    (h : higherMem M (baseObj M (M.natEmbed (code3 0 tv 0)))
      (origSyntaxGoodG M allowTheta)) :
    ∃ t : OrigTerm, (allowTheta = false → hasThetaTerm t = false) ∧
      tv = origSyntaxTermCode t := by
  rcases (origSyntaxGoodG_mem_iff M allowTheta 0 tv 0).1 h with h0 | h1 | h2
  · exact h0.2.2
  · exact absurd h1.1 (by decide)
  · exact absurd h2.1 (by decide)

theorem origSyntaxGoodG_mem_list (M : UniverseModel.{u}) (allowTheta : Bool)
    (tv lv : ℕ)
    (h : higherMem M (baseObj M (M.natEmbed (code3 1 tv lv)))
      (origSyntaxGoodG M allowTheta)) :
    ∃ ts : OrigTermList, (allowTheta = false → hasThetaTermList ts = false) ∧
      tv = origSyntaxListCode ts ∧ lv = ts.len := by
  rcases (origSyntaxGoodG_mem_iff M allowTheta 1 tv lv).1 h with h0 | h1 | h2
  · exact absurd h0.1 (by decide)
  · exact h1.2
  · exact absurd h2.1 (by decide)

theorem origSyntaxGoodG_mem_form (M : UniverseModel.{u}) (allowTheta : Bool)
    (tv av : ℕ)
    (h : higherMem M (baseObj M (M.natEmbed (code3 2 tv av)))
      (origSyntaxGoodG M allowTheta)) :
    ∃ P : OrigFormula, (allowTheta = false → hasTheta P = false) ∧
      tv = origMetaCode P := by
  rcases (origSyntaxGoodG_mem_iff M allowTheta 2 tv av).1 h with h0 | h1 | h2
  · exact absurd h0.1 (by decide)
  · exact absurd h1.1 (by decide)
  · exact h2.2.2
