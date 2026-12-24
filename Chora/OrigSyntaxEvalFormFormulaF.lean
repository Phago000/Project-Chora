/-
Copyright (c) 2026 Project Chora. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Project Chora
-/
module

public import Chora.OrigSyntaxEvalFormTermListF

/-!
# Structural membership of original formulas and semantic validity
-/
set_option linter.style.longLine false
set_option linter.unusedSimpArgs false
set_option linter.style.multiGoal false
set_option linter.style.numericProjections false
set_option linter.longDeclaration false
@[expose] public section

theorem origSyntaxClosed_rule_form_mem (M : UniverseModel.{u})
    (trPred : HigherObj M.Carrier → HigherObj M.Carrier → Prop)
    (allowTheta : Bool) {d : ℕ} (G : ChoraTerm)
    (hG : WellScopedChoraTerm d G = true)
    (x : HigherObj M.Carrier) (env : Fin d → HigherObj M.Carrier)
    (cEnv : Fin 0 → MetaClass M.Carrier)
    (rules : OrigSyntaxRuleEvals M trPred allowTheta G hG x env cEnv) :
    ∀ (P : OrigFormula), (allowTheta = false → hasTheta P = false) →
      higherMem M (baseObj M (M.natEmbed (code3 2 (origMetaCode P) 0)))
        (ChoraEvalTerm M G hG x env) := by
  intro P
  induction P with
  | bot =>
      intro _
      have hmem := (origSyntaxBotRuleF_eval_nat M trPred G hG
        (origSyntaxBotRuleF_wellScoped hG) x env cEnv).1 rules.bot
        2 (origMetaCode .bot) 0
      apply hmem
      refine ⟨rfl, rfl, symCode .bot, ?_, ?_⟩
      · exact (origSymBotPred_iff_symCode _).2 rfl
      · simp [origMetaCode, toTokens]
  | mem t1 t2 =>
      intro hθ
      have hθ1 : allowTheta = false → hasThetaTerm t1 = false := by
        intro h
        have hh := hθ h
        simp only [hasTheta, Bool.or_eq_false_iff] at hh
        exact hh.1
      have hθ2 : allowTheta = false → hasThetaTerm t2 = false := by
        intro h
        have hh := hθ h
        simp only [hasTheta, Bool.or_eq_false_iff] at hh
        exact hh.2
      have hmem := (origSyntaxMemRuleF_eval_nat M trPred G hG
        (origSyntaxMemRuleF_wellScoped hG) x env cEnv).1 rules.mem
        2 (origMetaCode (.mem t1 t2)) 0
      apply hmem
      refine ⟨rfl, rfl, symCode .lp, symCode .mem, symCode .rp,
        origSyntaxTermCode t1, origSyntaxTermCode t2,
        (toTokensTerm t1).map symCode, (toTokensTerm t2).map symCode,
        ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · exact (origSymLpPred_iff_symCode _).2 rfl
      · exact (origSymMemPred_iff_symCode _).2 rfl
      · exact (origSymRpPred_iff_symCode _).2 rfl
      · simpa [origSyntaxTermCode] using
          origSyntaxClosed_rule_term_mem M trPred allowTheta G hG x env cEnv rules t1 hθ1
      · simpa [origSyntaxTermCode] using
          origSyntaxClosed_rule_term_mem M trPred allowTheta G hG x env cEnv rules t2 hθ2
      · simp [origSyntaxTermCode]
      · simp [origSyntaxTermCode]
      · simp [origMetaCode, toTokens, List.append_assoc]
  | rel i args =>
      intro hθ
      have hmem := (origSyntaxRelRuleF_eval_nat M trPred G hG
        (origSyntaxRelRuleF_wellScoped hG) x env cEnv).1 rules.rel
        2 (origMetaCode (.rel i args)) 0
      apply hmem
      refine ⟨rfl, rfl, i, args.len, symCode (.rel args.len i),
        (toTokensTermList args).map symCode, ?_, ?_, ?_⟩
      · exact (origSymRelPred_iff_symCode i _ _).2 rfl
      · simpa [origSyntaxListCode] using
          origSyntaxClosed_rule_list_mem M trPred allowTheta G hG x env cEnv rules args hθ
      · simp [origMetaCode, toTokens, List.append_assoc]
  | neg P ih =>
      intro hθ
      have hmem := (origSyntaxNegRuleF_eval_nat M trPred G hG
        (origSyntaxNegRuleF_wellScoped hG) x env cEnv).1 rules.neg
        2 (origMetaCode (.neg P)) 0
      apply hmem
      refine ⟨rfl, rfl, symCode .neg, symCode .lp, symCode .rp,
        (toTokens P).map symCode, ?_, ?_, ?_, ?_, ?_⟩
      · exact (origSymNegPred_iff_symCode _).2 rfl
      · exact (origSymLpPred_iff_symCode _).2 rfl
      · exact (origSymRpPred_iff_symCode _).2 rfl
      · simpa [origMetaCode] using ih hθ
      · simp [origMetaCode, toTokens, List.append_assoc]
  | imp P Q ihP ihQ =>
      intro hθ
      have hθP : allowTheta = false → hasTheta P = false := by
        intro h
        have hh := hθ h
        simp only [hasTheta, Bool.or_eq_false_iff] at hh
        exact hh.1
      have hθQ : allowTheta = false → hasTheta Q = false := by
        intro h
        have hh := hθ h
        simp only [hasTheta, Bool.or_eq_false_iff] at hh
        exact hh.2
      have hmem := (origSyntaxImpRuleF_eval_nat M trPred G hG
        (origSyntaxImpRuleF_wellScoped hG) x env cEnv).1 rules.imp
        2 (origMetaCode (.imp P Q)) 0
      apply hmem
      refine ⟨rfl, rfl, symCode .lp, symCode .imp, symCode .rp,
        origMetaCode P, origMetaCode Q,
        (toTokens P).map symCode, (toTokens Q).map symCode,
        ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · exact (origSymLpPred_iff_symCode _).2 rfl
      · exact (origSymImpPred_iff_symCode _).2 rfl
      · exact (origSymRpPred_iff_symCode _).2 rfl
      · simpa using ihP hθP
      · simpa using ihQ hθQ
      · simp [origMetaCode]
      · simp [origMetaCode]
      · simp [origMetaCode, toTokens, List.append_assoc]
  | ex i P ih =>
      intro hθ
      have hmem := (origSyntaxExRuleF_eval_nat M trPred G hG
        (origSyntaxExRuleF_wellScoped hG) x env cEnv).1 rules.ex
        2 (origMetaCode (.ex i P)) 0
      apply hmem
      refine ⟨rfl, rfl, symCode .ex, symCode (.var i), symCode .lp, symCode .rp,
        origMetaCode P, (toTokens P).map symCode, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · exact (origSymExPred_iff_symCode _).2 rfl
      · exact ⟨i, (origSymVarPred_iff_symCode i _).2 rfl⟩
      · exact (origSymLpPred_iff_symCode _).2 rfl
      · exact (origSymRpPred_iff_symCode _).2 rfl
      · simpa using ih hθ
      · simp [origMetaCode]
      · simp [origMetaCode, toTokens, List.append_assoc]

theorem origSyntaxValid_closed_mem (M : UniverseModel.{u})
    (trPred : HigherObj M.Carrier → HigherObj M.Carrier → Prop)
    (allowTheta : Bool) {d : ℕ} (G : ChoraTerm)
    (hG : WellScopedChoraTerm d G = true)
    (x : HigherObj M.Carrier) (env : Fin d → HigherObj M.Carrier)
    (cEnv : Fin 0 → MetaClass M.Carrier)
    (rules : OrigSyntaxRuleEvals M trPred allowTheta G hG x env cEnv)
    {kv cv av : ℕ} (hV : OrigSyntaxValid allowTheta kv cv av) :
    higherMem M (baseObj M (M.natEmbed (code3 kv cv av)))
      (ChoraEvalTerm M G hG x env) := by
  rcases hV with ⟨hkv, hav, ht⟩ | ⟨hkv, hts⟩ | ⟨hkv, hav, hP⟩
  · subst hkv
    subst hav
    rcases ht with ⟨t, hθ, hcv⟩
    subst hcv
    exact origSyntaxClosed_rule_term_mem M trPred allowTheta G hG x env cEnv rules t hθ
  · subst hkv
    rcases hts with ⟨ts, hθ, hcv, hav⟩
    subst hcv
    subst hav
    exact origSyntaxClosed_rule_list_mem M trPred allowTheta G hG x env cEnv rules ts hθ
  · subst hkv
    subst hav
    rcases hP with ⟨P, hθ, hcv⟩
    subst hcv
    exact origSyntaxClosed_rule_form_mem M trPred allowTheta G hG x env cEnv rules P hθ
