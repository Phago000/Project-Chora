/-
Copyright (c) 2026 Project Chora. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Project Chora
-/
module

public import Chora.OrigFreeInEvalFormRulesF

/-!
# Token and code injectivity for original terms and term lists
-/
set_option linter.style.longLine false
set_option linter.unusedSimpArgs false
set_option linter.style.multiGoal false
set_option linter.style.numericProjections false
set_option linter.longDeclaration false
@[expose] public section

theorem origFreeInEvalMainTermTokens_injective : Function.Injective toTokensTerm := by
  intro t t' h
  exact (toTokensTerm_append_inj t t' [] [] (by simpa using h)).1

theorem origFreeInEvalMainListTokens_len_eq :
    ∀ ts ts' : OrigTermList,
      toTokensTermList ts = toTokensTermList ts' → ts.len = ts'.len := by
  intro ts
  refine OrigTermList.rec (motive_1 := fun _ => True)
    (motive_2 := fun ts => ∀ ts' : OrigTermList,
      toTokensTermList ts = toTokensTermList ts' → ts.len = ts'.len)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ts
  · intro a
    trivial
  · intro a
    trivial
  · intro a ih
    trivial
  · intro a ih
    trivial
  · intro a args ih
    trivial
  · intro ts' h
    cases ts' with
    | nil => rfl
    | cons t' rest' => simp [toTokensTermList] at h
  · intro t rest iht ihl ts' h
    cases ts' with
    | nil => simp [toTokensTermList] at h
    | cons t' rest' =>
        simp only [toTokensTermList, List.cons_append, List.append_assoc] at h
        injection h with _ hrest
        obtain ⟨ht, htail⟩ := toTokensTerm_append_inj t t'
          (OrigSymbol.rp :: toTokensTermList rest)
          (OrigSymbol.rp :: toTokensTermList rest') hrest
        injection htail with _ htail
        subst ht
        have hlen := ihl rest' htail
        simp [OrigTermList.len, hlen]

theorem origFreeInEvalMainListTokens_injective : Function.Injective toTokensTermList := by
  intro ts ts' h
  have hlen := origFreeInEvalMainListTokens_len_eq ts ts' h
  exact (toTokensTermList_append_inj ts ts' [] [] hlen (by simpa using h)).1

theorem origFreeInEvalMainTermCode_injective : Function.Injective origSyntaxTermCode := by
  intro t t' h
  unfold origSyntaxTermCode at h
  have hmap : (toTokensTerm t).map symCode = (toTokensTerm t').map symCode :=
    origEncode_injective h
  have htok : toTokensTerm t = toTokensTerm t' :=
    (List.map_injective_iff.2 symCode_injective) hmap
  exact origFreeInEvalMainTermTokens_injective htok

theorem origFreeInEvalMainListCode_injective : Function.Injective origSyntaxListCode := by
  intro ts ts' h
  unfold origSyntaxListCode at h
  have hmap : (toTokensTermList ts).map symCode = (toTokensTermList ts').map symCode :=
    origEncode_injective h
  have htok : toTokensTermList ts = toTokensTermList ts' :=
    (List.map_injective_iff.2 symCode_injective) hmap
  exact origFreeInEvalMainListTokens_injective htok
