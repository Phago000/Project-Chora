/-
Copyright (c) 2026 Project Chora. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Project Chora
-/
module

public import Chora.OrigSyntaxEvalFormClosedBaseF

/-!
# Structural membership of original terms and term lists
-/
set_option linter.style.longLine false
set_option linter.unusedSimpArgs false
set_option linter.style.multiGoal false
set_option linter.style.numericProjections false
set_option linter.longDeclaration false
@[expose] public section

mutual
theorem origSyntaxClosed_rule_term_mem (M : UniverseModel.{u})
    (trPred : HigherObj M.Carrier → HigherObj M.Carrier → Prop)
    (allowTheta : Bool) {d : ℕ} (G : ChoraTerm)
    (hG : WellScopedChoraTerm d G = true)
    (x : HigherObj M.Carrier) (env : Fin d → HigherObj M.Carrier)
    (cEnv : Fin 0 → MetaClass M.Carrier)
    (rules : OrigSyntaxRuleEvals M trPred allowTheta G hG x env cEnv) :
    ∀ (t : OrigTerm), (allowTheta = false → hasThetaTerm t = false) →
      higherMem M (baseObj M (M.natEmbed (code3 0 (origSyntaxTermCode t) 0)))
        (ChoraEvalTerm M G hG x env) := by
  intro t
  match t with
  | .var i =>
      intro _
      have hmem := (origSyntaxVarRuleF_eval_nat M trPred G hG
        (origSyntaxVarRuleF_wellScoped hG) x env cEnv).1 rules.var
        0 (origSyntaxTermCode (.var i)) 0
      apply hmem
      refine ⟨rfl, rfl, i, symCode (.var i), ?_, ?_⟩
      · exact (origSymVarPred_iff_symCode i _).2 rfl
      · simp [origSyntaxTermCode, toTokensTerm]
  | .const i =>
      intro _
      have hmem := (origSyntaxConstRuleF_eval_nat M trPred G hG
        (origSyntaxConstRuleF_wellScoped hG) x env cEnv).1 rules.const
        0 (origSyntaxTermCode (.const i)) 0
      apply hmem
      refine ⟨rfl, rfl, i, symCode (.const i), ?_, ?_⟩
      · exact (origSymConstPred_iff_symCode i _).2 rfl
      · simp [origSyntaxTermCode, toTokensTerm]
  | .univ t =>
      intro hθ
      have hmem := (origSyntaxUnivRuleF_eval_nat M trPred G hG
        (origSyntaxUnivRuleF_wellScoped hG) x env cEnv).1 rules.univ
        0 (origSyntaxTermCode (.univ t)) 0
      apply hmem
      refine ⟨rfl, rfl, symCode .univ, symCode .lp, symCode .rp,
        (toTokensTerm t).map symCode, ?_, ?_, ?_, ?_, ?_⟩
      · exact (origSymUnivPred_iff_symCode _).2 rfl
      · exact (origSymLpPred_iff_symCode _).2 rfl
      · exact (origSymRpPred_iff_symCode _).2 rfl
      · simpa [origSyntaxTermCode] using origSyntaxClosed_rule_term_mem M trPred allowTheta G hG x env cEnv rules t hθ
      · simp [origSyntaxTermCode, toTokensTerm, List.append_assoc]
  | .theta t =>
      intro hθ
      have htrue : allowTheta = true := by
        cases allowTheta with
        | false =>
            have hh := hθ rfl
            simp [hasThetaTerm] at hh
        | true => rfl
      have hmem := (origSyntaxThetaRuleF_eval_nat M trPred G hG
        (origSyntaxThetaRuleF_wellScoped hG) x env cEnv).1
        (rules.theta htrue) 0 (origSyntaxTermCode (.theta t)) 0
      apply hmem
      refine ⟨rfl, rfl, symCode .theta, symCode .lp, symCode .rp,
        (toTokensTerm t).map symCode, ?_, ?_, ?_, ?_, ?_⟩
      · exact (origSymThetaPred_iff_symCode _).2 rfl
      · exact (origSymLpPred_iff_symCode _).2 rfl
      · exact (origSymRpPred_iff_symCode _).2 rfl
      · have ht : allowTheta = false → hasThetaTerm t = false := by
          intro h
          have hh := hθ h
          simp [hasThetaTerm] at hh
        simpa [origSyntaxTermCode] using origSyntaxClosed_rule_term_mem M trPred allowTheta G hG x env cEnv rules t ht
      · simp [origSyntaxTermCode, toTokensTerm, List.append_assoc]
  | .func i args =>
      intro hθ
      have hmem := (origSyntaxFuncRuleF_eval_nat M trPred G hG
        (origSyntaxFuncRuleF_wellScoped hG) x env cEnv).1 rules.func
        0 (origSyntaxTermCode (.func i args)) 0
      apply hmem
      refine ⟨rfl, rfl, i, args.len, symCode (.func args.len i),
        (toTokensTermList args).map symCode, ?_, ?_, ?_⟩
      · exact (origSymFuncPred_iff_symCode i _ _).2 rfl
      · simpa [origSyntaxListCode] using origSyntaxClosed_rule_list_mem M trPred allowTheta G hG x env cEnv rules args hθ
      · simp [origSyntaxTermCode, toTokensTerm, List.append_assoc]

theorem origSyntaxClosed_rule_list_mem (M : UniverseModel.{u})
    (trPred : HigherObj M.Carrier → HigherObj M.Carrier → Prop)
    (allowTheta : Bool) {d : ℕ} (G : ChoraTerm)
    (hG : WellScopedChoraTerm d G = true)
    (x : HigherObj M.Carrier) (env : Fin d → HigherObj M.Carrier)
    (cEnv : Fin 0 → MetaClass M.Carrier)
    (rules : OrigSyntaxRuleEvals M trPred allowTheta G hG x env cEnv) :
    ∀ (ts : OrigTermList), (allowTheta = false → hasThetaTermList ts = false) →
      higherMem M (baseObj M (M.natEmbed (code3 1 (origSyntaxListCode ts) ts.len)))
        (ChoraEvalTerm M G hG x env) := by
  intro ts
  match ts with
  | .nil =>
      intro _
      have hmem := (origSyntaxNilRuleF_eval_nat M trPred G hG
        (origSyntaxNilRuleF_wellScoped hG) x env cEnv).1 rules.nil
      have hc : origSyntaxListCode .nil = 0 := by
        simp [origSyntaxListCode, toTokensTermList, origEncode, origEncodeProd]
      rw [hc]
      exact hmem
  | .cons t ts =>
      intro hθ
      have hθt : allowTheta = false → hasThetaTerm t = false := by
        intro h
        have hh := hθ h
        simp only [hasThetaTermList, Bool.or_eq_false_iff] at hh
        exact hh.1
      have hθts : allowTheta = false → hasThetaTermList ts = false := by
        intro h
        have hh := hθ h
        simp only [hasThetaTermList, Bool.or_eq_false_iff] at hh
        exact hh.2
      have hmem := (origSyntaxConsRuleF_eval_nat M trPred G hG
        (origSyntaxConsRuleF_wellScoped hG) x env cEnv).1 rules.cons
        1 (origSyntaxListCode (.cons t ts)) (OrigTermList.cons t ts).len
      apply hmem
      refine ⟨rfl, symCode .lp, symCode .rp, origSyntaxTermCode t,
        origSyntaxListCode ts, ts.len,
        (toTokensTerm t).map symCode, (toTokensTermList ts).map symCode,
        ?_, ?_, ?_, ?_, rfl, ?_, ?_, ?_⟩
      · exact (origSymLpPred_iff_symCode _).2 rfl
      · exact (origSymRpPred_iff_symCode _).2 rfl
      · simpa [origSyntaxTermCode] using origSyntaxClosed_rule_term_mem M trPred allowTheta G hG x env cEnv rules t hθt
      · simpa [origSyntaxListCode] using origSyntaxClosed_rule_list_mem M trPred allowTheta G hG x env cEnv rules ts hθts
      · simp [origSyntaxListCode, toTokensTermList, List.append_assoc]
      · simp [origSyntaxTermCode]
      · simp [origSyntaxListCode]
end
