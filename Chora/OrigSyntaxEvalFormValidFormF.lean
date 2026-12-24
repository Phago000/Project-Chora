/-
Copyright (c) 2026 Project Chora. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Project Chora
-/
module

public import Chora.OrigSyntaxEvalFormValidTermF

/-!
# Validity preservation for the formula rules
-/
set_option linter.style.longLine false
set_option linter.unusedSimpArgs false
set_option linter.style.multiGoal false
set_option linter.style.numericProjections false
set_option linter.longDeclaration false
@[expose] public section

theorem origSyntaxValid_bot (M : UniverseModel.{u})
    (_trPred : HigherObj M.Carrier → HigherObj M.Carrier → Prop)
    (allowTheta : Bool) {kv cv av : ℕ}
    (hP : kv = 2 ∧ av = 0 ∧
      ∃ sv : ℕ, OrigSymBotPred sv ∧ cv = origEncode [sv]) :
    OrigSyntaxValid allowTheta kv cv av := by
  rcases hP with ⟨rfl, rfl, sv, hsv, hcv⟩
  rw [(origSymBotPred_iff_symCode sv).1 hsv] at hcv
  refine Or.inr (Or.inr ⟨rfl, rfl, .bot, ?_, ?_⟩)
  · intro _; rfl
  · simpa [origMetaCode, toTokens] using hcv

theorem origSyntaxValid_mem (M : UniverseModel.{u})
    (_trPred : HigherObj M.Carrier → HigherObj M.Carrier → Prop)
    (allowTheta : Bool) {kv cv av : ℕ}
    (hP : kv = 2 ∧ av = 0 ∧
      ∃ sl sm sr t1v t2v : ℕ, ∃ T1 T2 : List ℕ,
        OrigSymLpPred sl ∧ OrigSymMemPred sm ∧ OrigSymRpPred sr ∧
        higherMem M (baseObj M (M.natEmbed (code3 0 t1v 0)))
          (origSyntaxGoodG M allowTheta) ∧
        higherMem M (baseObj M (M.natEmbed (code3 0 t2v 0)))
          (origSyntaxGoodG M allowTheta) ∧
        t1v = origEncode T1 ∧ t2v = origEncode T2 ∧
        cv = origEncode ([sl] ++ T1 ++ [sm] ++ T2 ++ [sr])) :
    OrigSyntaxValid allowTheta kv cv av := by
  rcases hP with ⟨rfl, rfl, sl, sm, sr, t1v, t2v, T1, T2,
    hsl, hsm, hsr, hm1, hm2, ht1, ht2, hcv⟩
  rcases origSyntaxGoodG_mem_term M allowTheta t1v hm1 with ⟨t1, hθ1, hte1⟩
  rcases origSyntaxGoodG_mem_term M allowTheta t2v hm2 with ⟨t2, hθ2, hte2⟩
  have hT1 : T1 = (toTokensTerm t1).map symCode :=
    origEncode_injective (by rw [← ht1]; simpa [origSyntaxTermCode] using hte1)
  have hT2 : T2 = (toTokensTerm t2).map symCode :=
    origEncode_injective (by rw [← ht2]; simpa [origSyntaxTermCode] using hte2)
  rw [(origSymLpPred_iff_symCode sl).1 hsl,
    (origSymMemPred_iff_symCode sm).1 hsm,
    (origSymRpPred_iff_symCode sr).1 hsr, hT1, hT2] at hcv
  refine Or.inr (Or.inr ⟨rfl, rfl, .mem t1 t2, ?_, ?_⟩)
  · intro h
    have h1 := hθ1 h
    have h2 := hθ2 h
    simp [hasTheta, h1, h2]
  · simpa [origMetaCode, toTokens, List.append_assoc] using hcv

theorem origSyntaxValid_rel (M : UniverseModel.{u})
    (_trPred : HigherObj M.Carrier → HigherObj M.Carrier → Prop)
    (allowTheta : Bool) {kv cv av : ℕ}
    (hP : kv = 2 ∧ av = 0 ∧
      ∃ iv lv sv : ℕ, ∃ argsC : List ℕ,
        OrigSymRelPred iv lv sv ∧
        higherMem M (baseObj M (M.natEmbed (code3 1 (origEncode argsC) lv)))
          (origSyntaxGoodG M allowTheta) ∧
        cv = origEncode ([sv] ++ argsC)) :
    OrigSyntaxValid allowTheta kv cv av := by
  rcases hP with ⟨rfl, rfl, iv, lv, sv, argsC, hpred, hchild, hcv⟩
  rcases origSyntaxGoodG_mem_list M allowTheta (origEncode argsC) lv hchild with
    ⟨ts, hθts, hargs, hlen⟩
  have hargs' : argsC = (toTokensTermList ts).map symCode :=
    origEncode_injective (by simpa [origSyntaxListCode] using hargs)
  rw [(origSymRelPred_iff_symCode iv lv sv).1 hpred, hlen, hargs'] at hcv
  refine Or.inr (Or.inr ⟨rfl, rfl, .rel iv ts, ?_, ?_⟩)
  · exact hθts
  · simpa [origMetaCode, toTokens, List.append_assoc] using hcv

theorem origSyntaxValid_neg (M : UniverseModel.{u})
    (_trPred : HigherObj M.Carrier → HigherObj M.Carrier → Prop)
    (allowTheta : Bool) {kv cv av : ℕ}
    (hP : kv = 2 ∧ av = 0 ∧
      ∃ su sl sr : ℕ, ∃ C : List ℕ,
        OrigSymNegPred su ∧ OrigSymLpPred sl ∧ OrigSymRpPred sr ∧
        higherMem M (baseObj M (M.natEmbed (code3 2 (origEncode C) 0)))
          (origSyntaxGoodG M allowTheta) ∧
        cv = origEncode ([su] ++ [sl] ++ C ++ [sr])) :
    OrigSyntaxValid allowTheta kv cv av := by
  rcases hP with ⟨rfl, rfl, su, sl, sr, C, hsu, hsl, hsr, hchild, hcv⟩
  rcases origSyntaxGoodG_mem_form M allowTheta (origEncode C) 0 hchild with
    ⟨P, hθP, hC⟩
  have hC' : C = (toTokens P).map symCode :=
    origEncode_injective (by simpa [origMetaCode] using hC)
  rw [(origSymNegPred_iff_symCode su).1 hsu,
    (origSymLpPred_iff_symCode sl).1 hsl, (origSymRpPred_iff_symCode sr).1 hsr,
    hC'] at hcv
  refine Or.inr (Or.inr ⟨rfl, rfl, .neg P, ?_, ?_⟩)
  · exact hθP
  · simpa [origMetaCode, toTokens, List.append_assoc] using hcv

theorem origSyntaxValid_imp (M : UniverseModel.{u})
    (_trPred : HigherObj M.Carrier → HigherObj M.Carrier → Prop)
    (allowTheta : Bool) {kv cv av : ℕ}
    (hP : kv = 2 ∧ av = 0 ∧
      ∃ sl sm sr t1v t2v : ℕ, ∃ T1 T2 : List ℕ,
        OrigSymLpPred sl ∧ OrigSymImpPred sm ∧ OrigSymRpPred sr ∧
        higherMem M (baseObj M (M.natEmbed (code3 2 t1v 0)))
          (origSyntaxGoodG M allowTheta) ∧
        higherMem M (baseObj M (M.natEmbed (code3 2 t2v 0)))
          (origSyntaxGoodG M allowTheta) ∧
        t1v = origEncode T1 ∧ t2v = origEncode T2 ∧
        cv = origEncode ([sl] ++ T1 ++ [sm] ++ T2 ++ [sr])) :
    OrigSyntaxValid allowTheta kv cv av := by
  rcases hP with ⟨rfl, rfl, sl, sm, sr, t1v, t2v, T1, T2,
    hsl, hsm, hsr, hm1, hm2, ht1, ht2, hcv⟩
  rcases origSyntaxGoodG_mem_form M allowTheta t1v 0 hm1 with ⟨P, hθP, hP1⟩
  rcases origSyntaxGoodG_mem_form M allowTheta t2v 0 hm2 with ⟨Q, hθQ, hP2⟩
  have hT1 : T1 = (toTokens P).map symCode :=
    origEncode_injective (by rw [← ht1]; simpa [origMetaCode] using hP1)
  have hT2 : T2 = (toTokens Q).map symCode :=
    origEncode_injective (by rw [← ht2]; simpa [origMetaCode] using hP2)
  rw [(origSymLpPred_iff_symCode sl).1 hsl,
    (origSymImpPred_iff_symCode sm).1 hsm,
    (origSymRpPred_iff_symCode sr).1 hsr, hT1, hT2] at hcv
  refine Or.inr (Or.inr ⟨rfl, rfl, .imp P Q, ?_, ?_⟩)
  · intro h
    have h1 := hθP h
    have h2 := hθQ h
    simp [hasTheta, h1, h2]
  · simpa [origMetaCode, toTokens, List.append_assoc] using hcv

theorem origSyntaxValid_ex (M : UniverseModel.{u})
    (_trPred : HigherObj M.Carrier → HigherObj M.Carrier → Prop)
    (allowTheta : Bool) {kv cv av : ℕ}
    (hP : kv = 2 ∧ av = 0 ∧
      ∃ se sv sl sr Pv : ℕ, ∃ C : List ℕ,
        OrigSymExPred se ∧ (∃ iv : ℕ, OrigSymVarPred iv sv) ∧
        OrigSymLpPred sl ∧ OrigSymRpPred sr ∧
        higherMem M (baseObj M (M.natEmbed (code3 2 Pv 0)))
          (origSyntaxGoodG M allowTheta) ∧
        Pv = origEncode C ∧ cv = origEncode ([se] ++ [sv] ++ [sl] ++ C ++ [sr])) :
    OrigSyntaxValid allowTheta kv cv av := by
  rcases hP with ⟨rfl, rfl, se, sv, sl, sr, Pv, C, hse, hvar, hsl, hsr, hchild,
    hPvC, hcv⟩
  rcases origSyntaxGoodG_mem_form M allowTheta Pv 0 hchild with ⟨P, hθP, hPv⟩
  have hC : C = (toTokens P).map symCode :=
    origEncode_injective (by
      rw [← hPvC]
      simpa [origMetaCode] using hPv)
  rcases hvar with ⟨iv, hiv⟩
  rw [(origSymExPred_iff_symCode se).1 hse,
    (origSymVarPred_iff_symCode iv sv).1 hiv,
    (origSymLpPred_iff_symCode sl).1 hsl,
    (origSymRpPred_iff_symCode sr).1 hsr, hC] at hcv
  refine Or.inr (Or.inr ⟨rfl, rfl, .ex iv P, ?_, ?_⟩)
  · exact hθP
  · simpa [origMetaCode, toTokens, List.append_assoc] using hcv
