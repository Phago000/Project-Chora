/-
Copyright (c) 2026 Project Chora. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Project Chora
-/
module

public import Chora.OrigFreeInEvalMainGoodF

/-!
# Closure evaluation and structural membership for free-in
-/
set_option linter.style.longLine false
set_option linter.unusedSimpArgs false
set_option linter.style.multiGoal false
set_option linter.style.numericProjections false
set_option linter.longDeclaration false
@[expose] public section

theorem origFreeInClosedF_eval_nat (M : UniverseModel.{u})
    (trPred : HigherObj M.Carrier → HigherObj M.Carrier → Prop) {d : ℕ}
    (G : ChoraTerm) (hG : WellScopedChoraTerm d G = true)
    (h : WellScopedChora d 0 (origFreeInClosedF.{u} G) = true)
    (x : HigherObj M.Carrier) (env : Fin d → HigherObj M.Carrier)
    (cEnv : Fin 0 → MetaClass M.Carrier) :
    ChoraEvalWith M trPred (origFreeInClosedF.{u} G) h x env cEnv ↔
      OrigFreeInRuleSem M (ChoraEvalTerm M G hG x env) := by
  unfold origFreeInClosedF at h ⊢
  have hTerm := wf_andF_left h
  have hRest := wf_andF_right h
  have hList := wf_andF_left hRest
  have hForm := wf_andF_right hRest
  constructor
  · intro hE
    rw [andF_eval_canon M trPred _ _ h hTerm hRest x env cEnv] at hE
    rw [andF_eval_canon M trPred _ _ hRest hList hForm x env cEnv] at hE
    rcases hE with ⟨hTermE, hListE, hFormE⟩
    have hT := (origFreeInTermRulesF_eval_nat M trPred G hG hTerm x env cEnv).1 hTermE
    have hL := (origFreeInListRulesF_eval_nat M trPred G hG hList x env cEnv).1 hListE
    have hF := (origFreeInFormRulesF_eval_nat M trPred G hG hForm x env cEnv).1 hFormE
    exact ⟨hT.1, hT.2.1, hT.2.2.1, hT.2.2.2, hL, hF.1, hF.2.1,
      hF.2.2.1, hF.2.2.2.1, hF.2.2.2.2⟩
  · intro S
    exact origFreeInClosedF_of_ruleSem M trPred G hG h x env cEnv S

theorem origFreeInClosedF_ruleEvals (M : UniverseModel.{u})
    (trPred : HigherObj M.Carrier → HigherObj M.Carrier → Prop) {d : ℕ}
    (G : ChoraTerm) (hG : WellScopedChoraTerm d G = true)
    (h : WellScopedChora d 0 (origFreeInClosedF.{u} G) = true)
    (x : HigherObj M.Carrier) (env : Fin d → HigherObj M.Carrier)
    (cEnv : Fin 0 → MetaClass M.Carrier)
    (hE : ChoraEvalWith M trPred (origFreeInClosedF.{u} G) h x env cEnv) :
    OrigFreeInRuleSem M (ChoraEvalTerm M G hG x env) :=
  (origFreeInClosedF_eval_nat M trPred G hG h x env cEnv).1 hE

mutual
theorem origFreeInClosed_term_mem (M : UniverseModel.{u})
    (trPred : HigherObj M.Carrier → HigherObj M.Carrier → Prop) {d : ℕ}
    (G : ChoraTerm) (hG : WellScopedChoraTerm d G = true)
    (x : HigherObj M.Carrier) (env : Fin d → HigherObj M.Carrier)
    (cEnv : Fin 0 → MetaClass M.Carrier)
    (rules : OrigFreeInRuleSem M (ChoraEvalTerm M G hG x env)) :
    ∀ (t : OrigTerm) (kk : ℕ), kk ∈ freeVarsTerm t →
      higherMem M (baseObj M (M.natEmbed (code3 0 (origSyntaxTermCode t) kk)))
        (ChoraEvalTerm M G hG x env) := by
  intro t
  match t with
  | .var i =>
      intro kk hk
      have hki : kk = i := by simpa [freeVarsTerm] using hk
      subst hki
      exact rules.var 0 (origSyntaxTermCode (.var kk)) kk (by
        refine ⟨rfl, ?_⟩
        simp [origSyntaxTermCode, toTokensTerm])
  | .const i =>
      intro kk hk
      simp [freeVarsTerm] at hk
  | .univ t =>
      intro kk hk
      have hk' : kk ∈ freeVarsTerm t := by simpa [freeVarsTerm] using hk
      have hmem := origFreeInClosed_term_mem M trPred G hG x env cEnv rules t kk hk'
      exact rules.univ 0 (origSyntaxTermCode (.univ t)) kk (by
        refine ⟨rfl, symCode .univ, symCode .lp, symCode .rp,
          (toTokensTerm t).map symCode, ?_, ?_, ?_, ?_, ?_⟩
        · exact (origSymUnivPred_iff_symCode _).2 rfl
        · exact (origSymLpPred_iff_symCode _).2 rfl
        · exact (origSymRpPred_iff_symCode _).2 rfl
        · simpa [origSyntaxTermCode] using hmem
        · simp [origSyntaxTermCode, toTokensTerm, List.append_assoc])
  | .theta t =>
      intro kk hk
      have hk' : kk ∈ freeVarsTerm t := by simpa [freeVarsTerm] using hk
      have hmem := origFreeInClosed_term_mem M trPred G hG x env cEnv rules t kk hk'
      exact rules.theta 0 (origSyntaxTermCode (.theta t)) kk (by
        refine ⟨rfl, symCode .theta, symCode .lp, symCode .rp,
          (toTokensTerm t).map symCode, ?_, ?_, ?_, ?_, ?_⟩
        · exact (origSymThetaPred_iff_symCode _).2 rfl
        · exact (origSymLpPred_iff_symCode _).2 rfl
        · exact (origSymRpPred_iff_symCode _).2 rfl
        · simpa [origSyntaxTermCode] using hmem
        · simp [origSyntaxTermCode, toTokensTerm, List.append_assoc])
  | .func i args =>
      intro kk hk
      have hk' : kk ∈ freeVarsTermList args := by simpa [freeVarsTerm] using hk
      have hmem := origFreeInClosed_list_mem M trPred G hG x env cEnv rules args kk hk'
      exact rules.func 0 (origSyntaxTermCode (.func i args)) kk (by
        refine ⟨rfl, i, args.len, symCode (.func args.len i),
          origSyntaxListCode args, args, ?_, rfl, rfl, ?_, ?_⟩
        · exact (origSymFuncPred_iff_symCode i args.len _).2 rfl
        · simpa [origSyntaxListCode] using hmem
        · simp [origSyntaxTermCode, toTokensTerm])

theorem origFreeInClosed_list_mem (M : UniverseModel.{u})
    (trPred : HigherObj M.Carrier → HigherObj M.Carrier → Prop) {d : ℕ}
    (G : ChoraTerm) (hG : WellScopedChoraTerm d G = true)
    (x : HigherObj M.Carrier) (env : Fin d → HigherObj M.Carrier)
    (cEnv : Fin 0 → MetaClass M.Carrier)
    (rules : OrigFreeInRuleSem M (ChoraEvalTerm M G hG x env)) :
    ∀ (ts : OrigTermList) (kk : ℕ), kk ∈ freeVarsTermList ts →
      higherMem M (baseObj M (M.natEmbed (code3 1 (origSyntaxListCode ts) kk)))
        (ChoraEvalTerm M G hG x env) := by
  intro ts
  match ts with
  | .nil =>
      intro kk hk
      simp [freeVarsTermList] at hk
  | .cons t ts =>
      intro kk hk
      have hk' : kk ∈ freeVarsTerm t ∪ freeVarsTermList ts := by
        simpa [freeVarsTermList] using hk
      rcases Finset.mem_union.mp hk' with hfreeT | hfreeTS
      · have hmem := origFreeInClosed_term_mem M trPred G hG x env cEnv rules t kk hfreeT
        refine rules.cons 1 (origSyntaxListCode (.cons t ts)) kk ⟨rfl, Or.inl ?_⟩
        refine ⟨symCode .lp, symCode .rp, origSyntaxTermCode t,
          origSyntaxListCode ts, (toTokensTerm t).map symCode, ts,
          (origSymLpPred_iff_symCode _).2 rfl, (origSymRpPred_iff_symCode _).2 rfl,
          ?_, ?_, rfl, ?_⟩
        · simpa using hmem
        · simp [origSyntaxTermCode]
        · simp [origSyntaxListCode, toTokensTermList, List.append_assoc]
      · have hmem := origFreeInClosed_list_mem M trPred G hG x env cEnv rules ts kk hfreeTS
        refine rules.cons 1 (origSyntaxListCode (.cons t ts)) kk ⟨rfl, Or.inr ?_⟩
        refine ⟨symCode .lp, symCode .rp, origSyntaxTermCode t,
          origSyntaxListCode ts, t, (toTokensTermList ts).map symCode,
          (origSymLpPred_iff_symCode _).2 rfl, (origSymRpPred_iff_symCode _).2 rfl,
          ?_, rfl, ?_, ?_⟩
        · simpa using hmem
        · simp [origSyntaxListCode]
        · simp [origSyntaxListCode, toTokensTermList, List.append_assoc]

theorem origFreeInClosed_form_mem (M : UniverseModel.{u})
    (trPred : HigherObj M.Carrier → HigherObj M.Carrier → Prop) {d : ℕ}
    (G : ChoraTerm) (hG : WellScopedChoraTerm d G = true)
    (x : HigherObj M.Carrier) (env : Fin d → HigherObj M.Carrier)
    (cEnv : Fin 0 → MetaClass M.Carrier)
    (rules : OrigFreeInRuleSem M (ChoraEvalTerm M G hG x env)) :
    ∀ (P : OrigFormula) (kk : ℕ), kk ∈ freeVars P →
      higherMem M (baseObj M (M.natEmbed (code3 2 (origMetaCode P) kk)))
        (ChoraEvalTerm M G hG x env) := by
  intro P
  induction P with
  | bot =>
      intro kk hk
      simp [freeVars] at hk
  | mem t1 t2 =>
      intro kk hk
      have hk' : kk ∈ freeVarsTerm t1 ∪ freeVarsTerm t2 := by
        simpa [freeVars] using hk
      rcases Finset.mem_union.mp hk' with hfree1 | hfree2
      · have hmem1 := origFreeInClosed_term_mem M trPred G hG x env cEnv rules t1 kk hfree1
        refine rules.mem 2 (origMetaCode (.mem t1 t2)) kk ?_
        refine ⟨rfl, symCode .lp, symCode .mem, symCode .rp,
          origSyntaxTermCode t1, origSyntaxTermCode t2,
          (toTokensTerm t1).map symCode, (toTokensTerm t2).map symCode,
          ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · exact (origSymLpPred_iff_symCode _).2 rfl
        · exact (origSymMemPred_iff_symCode _).2 rfl
        · exact (origSymRpPred_iff_symCode _).2 rfl
        · simp [origSyntaxTermCode]
        · simp [origSyntaxTermCode]
        · exact Or.inl ⟨by simpa using hmem1, ⟨t2, rfl⟩⟩
        · simp [origMetaCode, toTokens, List.append_assoc]
      · have hmem2 := origFreeInClosed_term_mem M trPred G hG x env cEnv rules t2 kk hfree2
        refine rules.mem 2 (origMetaCode (.mem t1 t2)) kk ?_
        refine ⟨rfl, symCode .lp, symCode .mem, symCode .rp,
          origSyntaxTermCode t1, origSyntaxTermCode t2,
          (toTokensTerm t1).map symCode, (toTokensTerm t2).map symCode,
          ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · exact (origSymLpPred_iff_symCode _).2 rfl
        · exact (origSymMemPred_iff_symCode _).2 rfl
        · exact (origSymRpPred_iff_symCode _).2 rfl
        · simp [origSyntaxTermCode]
        · simp [origSyntaxTermCode]
        · exact Or.inr ⟨by simpa using hmem2, ⟨t1, rfl⟩⟩
        · simp [origMetaCode, toTokens, List.append_assoc]
  | rel i args =>
      intro kk hk
      have hk' : kk ∈ freeVarsTermList args := by simpa [freeVars] using hk
      have hmem := origFreeInClosed_list_mem M trPred G hG x env cEnv rules args kk hk'
      exact rules.rel 2 (origMetaCode (.rel i args)) kk (by
        refine ⟨rfl, i, args.len, symCode (.rel args.len i),
          origSyntaxListCode args, args, ?_, rfl, rfl, ?_, ?_⟩
        · exact (origSymRelPred_iff_symCode i args.len _).2 rfl
        · simpa [origSyntaxListCode] using hmem
        · simp [origMetaCode, toTokens, List.append_assoc])
  | neg P ih =>
      intro kk hk
      have hfree : kk ∈ freeVars P := by simpa [freeVars] using hk
      have hmem := ih kk hfree
      exact rules.neg 2 (origMetaCode (.neg P)) kk (by
        refine ⟨rfl, symCode .neg, symCode .lp, symCode .rp,
          (toTokens P).map symCode, ?_, ?_, ?_, ?_, ?_⟩
        · exact (origSymNegPred_iff_symCode _).2 rfl
        · exact (origSymLpPred_iff_symCode _).2 rfl
        · exact (origSymRpPred_iff_symCode _).2 rfl
        · simpa [origMetaCode] using hmem
        · simp [origMetaCode, toTokens, List.append_assoc])
  | imp P Q ihP ihQ =>
      intro kk hk
      have hk' : kk ∈ freeVars P ∪ freeVars Q := by simpa [freeVars] using hk
      rcases Finset.mem_union.mp hk' with hfreeP | hfreeQ
      · have hmemP := ihP kk hfreeP
        refine rules.imp 2 (origMetaCode (.imp P Q)) kk ?_
        refine ⟨rfl, symCode .lp, symCode .imp, symCode .rp,
          origMetaCode P, origMetaCode Q,
          (toTokens P).map symCode, (toTokens Q).map symCode,
          ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · exact (origSymLpPred_iff_symCode _).2 rfl
        · exact (origSymImpPred_iff_symCode _).2 rfl
        · exact (origSymRpPred_iff_symCode _).2 rfl
        · simp [origMetaCode]
        · simp [origMetaCode]
        · exact Or.inl ⟨by simpa using hmemP, ⟨Q, rfl⟩⟩
        · simp [origMetaCode, toTokens, List.append_assoc]
      · have hmemQ := ihQ kk hfreeQ
        refine rules.imp 2 (origMetaCode (.imp P Q)) kk ?_
        refine ⟨rfl, symCode .lp, symCode .imp, symCode .rp,
          origMetaCode P, origMetaCode Q,
          (toTokens P).map symCode, (toTokens Q).map symCode,
          ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · exact (origSymLpPred_iff_symCode _).2 rfl
        · exact (origSymImpPred_iff_symCode _).2 rfl
        · exact (origSymRpPred_iff_symCode _).2 rfl
        · simp [origMetaCode]
        · simp [origMetaCode]
        · exact Or.inr ⟨by simpa using hmemQ, ⟨P, rfl⟩⟩
        · simp [origMetaCode, toTokens, List.append_assoc]
  | ex i P ih =>
      intro kk hk
      have hk' : kk ≠ i ∧ kk ∈ freeVars P := by
        simpa [freeVars] using (Finset.mem_erase.mp (by simpa [freeVars] using hk))
      have hmem := ih kk hk'.2
      exact rules.ex 2 (origMetaCode (.ex i P)) kk (by
        refine ⟨rfl, symCode .ex, symCode (.var i), symCode .lp, symCode .rp,
          i, (toTokens P).map symCode, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · exact (origSymExPred_iff_symCode _).2 rfl
        · exact (origSymVarPred_iff_symCode i _).2 rfl
        · exact (origSymLpPred_iff_symCode _).2 rfl
        · exact (origSymRpPred_iff_symCode _).2 rfl
        · simpa [origMetaCode] using hmem
        · exact hk'.1
        · simp [origMetaCode, toTokens, List.append_assoc])
end

theorem origFreeInValid_closed_mem (M : UniverseModel.{u})
    (trPred : HigherObj M.Carrier → HigherObj M.Carrier → Prop) {d : ℕ}
    (G : ChoraTerm) (hG : WellScopedChoraTerm d G = true)
    (h : WellScopedChora d 0 (origFreeInClosedF.{u} G) = true)
    (x : HigherObj M.Carrier) (env : Fin d → HigherObj M.Carrier)
    (cEnv : Fin 0 → MetaClass M.Carrier)
    (hE : ChoraEvalWith M trPred (origFreeInClosedF.{u} G) h x env cEnv)
    {kv cv kk : ℕ} (hV : OrigFreeInValid kv cv kk) :
    higherMem M (baseObj M (M.natEmbed (code3 kv cv kk)))
      (ChoraEvalTerm M G hG x env) := by
  have rules := origFreeInClosedF_ruleEvals M trPred G hG h x env cEnv hE
  rcases hV with ⟨rfl, t, rfl, hfree⟩ | ⟨rfl, ts, rfl, hfree⟩ | ⟨rfl, P, rfl, hfree⟩
  · exact origFreeInClosed_term_mem M trPred G hG x env cEnv rules t kk hfree
  · exact origFreeInClosed_list_mem M trPred G hG x env cEnv rules ts kk hfree
  · exact origFreeInClosed_form_mem M trPred G hG x env cEnv rules P kk hfree
