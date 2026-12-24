/-
Copyright (c) 2026 Project Chora. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Project Chora
-/
module

public import Chora.OrigSyntaxEvalFormFormulaF

/-!
# Validity preservation for the term and term-list rules
-/
set_option linter.style.longLine false
set_option linter.unusedSimpArgs false
set_option linter.style.multiGoal false
set_option linter.style.numericProjections false
set_option linter.longDeclaration false
@[expose] public section

theorem origSyntaxValid_var (M : UniverseModel.{u})
    (_trPred : HigherObj M.Carrier → HigherObj M.Carrier → Prop)
    (allowTheta : Bool) {kv cv av : ℕ}
    (hP : kv = 0 ∧ av = 0 ∧
      ∃ iv sv : ℕ, OrigSymVarPred iv sv ∧ cv = origEncode [sv]) :
    OrigSyntaxValid allowTheta kv cv av := by
  rcases hP with ⟨rfl, rfl, iv, sv, hsv, hcv⟩
  rw [(origSymVarPred_iff_symCode iv sv).1 hsv] at hcv
  refine Or.inl ⟨rfl, rfl, .var iv, ?_, ?_⟩
  · intro _; rfl
  · simpa [origSyntaxTermCode, toTokensTerm] using hcv

theorem origSyntaxValid_const (M : UniverseModel.{u})
    (_trPred : HigherObj M.Carrier → HigherObj M.Carrier → Prop)
    (allowTheta : Bool) {kv cv av : ℕ}
    (hP : kv = 0 ∧ av = 0 ∧
      ∃ iv sv : ℕ, OrigSymConstPred iv sv ∧ cv = origEncode [sv]) :
    OrigSyntaxValid allowTheta kv cv av := by
  rcases hP with ⟨rfl, rfl, iv, sv, hsv, hcv⟩
  rw [(origSymConstPred_iff_symCode iv sv).1 hsv] at hcv
  refine Or.inl ⟨rfl, rfl, .const iv, ?_, ?_⟩
  · intro _; rfl
  · simpa [origSyntaxTermCode, toTokensTerm] using hcv

theorem origSyntaxValid_univ (M : UniverseModel.{u})
    (_trPred : HigherObj M.Carrier → HigherObj M.Carrier → Prop)
    (allowTheta : Bool) {kv cv av : ℕ}
    (hP : kv = 0 ∧ av = 0 ∧
      ∃ su sl sr : ℕ, ∃ C : List ℕ,
        OrigSymUnivPred su ∧ OrigSymLpPred sl ∧ OrigSymRpPred sr ∧
        higherMem M (baseObj M (M.natEmbed (code3 0 (origEncode C) 0)))
          (origSyntaxGoodG M allowTheta) ∧
        cv = origEncode ([su] ++ [sl] ++ C ++ [sr])) :
    OrigSyntaxValid allowTheta kv cv av := by
  rcases hP with ⟨rfl, rfl, su, sl, sr, C, hsu, hsl, hsr, hchild, hcv⟩
  rcases origSyntaxGoodG_mem_term M allowTheta (origEncode C) hchild with ⟨t, hθt, hC⟩
  have hC' : C = (toTokensTerm t).map symCode :=
    origEncode_injective (by simpa [origSyntaxTermCode] using hC)
  rw [(origSymUnivPred_iff_symCode su).1 hsu,
    (origSymLpPred_iff_symCode sl).1 hsl, (origSymRpPred_iff_symCode sr).1 hsr,
    hC'] at hcv
  refine Or.inl ⟨rfl, rfl, .univ t, hθt, ?_⟩
  simpa [origSyntaxTermCode, toTokensTerm, List.append_assoc] using hcv

theorem origSyntaxValid_theta (M : UniverseModel.{u})
    (_trPred : HigherObj M.Carrier → HigherObj M.Carrier → Prop)
    {allowTheta : Bool} (htrue : allowTheta = true) {kv cv av : ℕ}
    (hP : kv = 0 ∧ av = 0 ∧
      ∃ su sl sr : ℕ, ∃ C : List ℕ,
        OrigSymThetaPred su ∧ OrigSymLpPred sl ∧ OrigSymRpPred sr ∧
        higherMem M (baseObj M (M.natEmbed (code3 0 (origEncode C) 0)))
          (origSyntaxGoodG M allowTheta) ∧
        cv = origEncode ([su] ++ [sl] ++ C ++ [sr])) :
    OrigSyntaxValid allowTheta kv cv av := by
  rcases hP with ⟨rfl, rfl, su, sl, sr, C, hsu, hsl, hsr, hchild, hcv⟩
  rcases origSyntaxGoodG_mem_term M allowTheta (origEncode C) hchild with ⟨t, hθt, hC⟩
  have hC' : C = (toTokensTerm t).map symCode :=
    origEncode_injective (by simpa [origSyntaxTermCode] using hC)
  rw [(origSymThetaPred_iff_symCode su).1 hsu,
    (origSymLpPred_iff_symCode sl).1 hsl, (origSymRpPred_iff_symCode sr).1 hsr,
    hC'] at hcv
  refine Or.inl ⟨rfl, rfl, .theta t, ?_, ?_⟩
  · intro h; simp [htrue] at h
  · simpa [origSyntaxTermCode, toTokensTerm, List.append_assoc] using hcv

theorem origSyntaxValid_func (M : UniverseModel.{u})
    (_trPred : HigherObj M.Carrier → HigherObj M.Carrier → Prop)
    (allowTheta : Bool) {kv cv av : ℕ}
    (hP : kv = 0 ∧ av = 0 ∧
      ∃ iv lv sv : ℕ, ∃ argsC : List ℕ,
        OrigSymFuncPred iv lv sv ∧
        higherMem M (baseObj M (M.natEmbed (code3 1 (origEncode argsC) lv)))
          (origSyntaxGoodG M allowTheta) ∧
        cv = origEncode ([sv] ++ argsC)) :
    OrigSyntaxValid allowTheta kv cv av := by
  rcases hP with ⟨rfl, rfl, iv, lv, sv, argsC, hpred, hchild, hcv⟩
  rcases origSyntaxGoodG_mem_list M allowTheta (origEncode argsC) lv hchild with
    ⟨ts, hθts, hargs, hlen⟩
  have hargs' : argsC = (toTokensTermList ts).map symCode :=
    origEncode_injective (by simpa [origSyntaxListCode] using hargs)
  rw [(origSymFuncPred_iff_symCode iv lv sv).1 hpred, hlen, hargs'] at hcv
  refine Or.inl ⟨rfl, rfl, .func iv ts, ?_, ?_⟩
  · exact hθts
  · simpa [origSyntaxTermCode, toTokensTerm, List.append_assoc] using hcv

theorem origSyntaxValid_nil (M : UniverseModel.{u})
    (_trPred : HigherObj M.Carrier → HigherObj M.Carrier → Prop)
    (allowTheta : Bool)
    (hchild : higherMem M (baseObj M (M.natEmbed (code3 1 0 0)))
      (origSyntaxGoodG M allowTheta)) :
    OrigSyntaxValid allowTheta 1 0 0 := by
  rcases origSyntaxGoodG_mem_list M allowTheta 0 0 hchild with ⟨ts, hθts, hcode, hlen⟩
  have hnil : ts = .nil := by
    cases ts with
    | nil => rfl
    | cons _ _ => simp [OrigTermList.len] at hlen
  subst hnil
  exact Or.inr (Or.inl ⟨rfl, .nil, hθts, hcode, rfl⟩)

theorem origSyntaxValid_cons (M : UniverseModel.{u})
    (_trPred : HigherObj M.Carrier → HigherObj M.Carrier → Prop)
    (allowTheta : Bool) {kv cv av : ℕ}
    (hP : kv = 1 ∧
      ∃ sl sr tv tsv ℓ : ℕ, ∃ T tsC : List ℕ,
        OrigSymLpPred sl ∧ OrigSymRpPred sr ∧
        higherMem M (baseObj M (M.natEmbed (code3 0 tv 0)))
          (origSyntaxGoodG M allowTheta) ∧
        higherMem M (baseObj M (M.natEmbed (code3 1 tsv ℓ)))
          (origSyntaxGoodG M allowTheta) ∧
        av = ℓ + 1 ∧ cv = origEncode ([sl] ++ T ++ [sr] ++ tsC) ∧
        tv = origEncode T ∧ tsv = origEncode tsC) :
    OrigSyntaxValid allowTheta kv cv av := by
  rcases hP with ⟨rfl, sl, sr, tv, tsv, ℓ, T, tsC, hsl, hsr, hmt, hml,
    hav, hcv, htv, htsv⟩
  rcases origSyntaxGoodG_mem_term M allowTheta tv hmt with ⟨t, hθt, hte⟩
  have hT : T = (toTokensTerm t).map symCode :=
    origEncode_injective (by
      rw [← htv]
      simpa [origSyntaxTermCode] using hte)
  rcases origSyntaxGoodG_mem_list M allowTheta tsv ℓ hml with
    ⟨ts, hθts, hlcode, hlen⟩
  have htsC : tsC = (toTokensTermList ts).map symCode :=
    origEncode_injective (by
      rw [← htsv]
      simpa [origSyntaxListCode] using hlcode)
  rw [(origSymLpPred_iff_symCode sl).1 hsl,
    (origSymRpPred_iff_symCode sr).1 hsr, hT, htsC] at hcv
  have hθ : allowTheta = false → hasThetaTermList (.cons t ts) = false := by
    intro h
    have h1 := hθt h
    have h2 := hθts h
    simp [hasThetaTermList, h1, h2]
  refine Or.inr (Or.inl ⟨rfl, .cons t ts, hθ, ?_, ?_⟩)
  · simpa [origSyntaxListCode, toTokensTermList, List.append_assoc] using hcv
  · change av = ts.len + 1
    rw [← hlen]; exact hav
