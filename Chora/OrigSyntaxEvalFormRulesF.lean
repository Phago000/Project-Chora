/-
Copyright (c) 2026 Project Chora. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Project Chora
-/
module

public import Chora.OrigSyntaxEvalTermRulesF
public import Chora.OrigSyntaxEvalFormBodyF

/-!
# Evaluation of the formula-constructor rules
-/
set_option linter.style.longLine false
set_option linter.unusedSimpArgs false
set_option linter.style.multiGoal false
set_option linter.style.longLine false
set_option linter.style.numericProjections false
set_option linter.longDeclaration false
@[expose] public section

theorem origSyntaxBotRuleF_eval_nat (M : UniverseModel.{u})
    (trPred : HigherObj M.Carrier → HigherObj M.Carrier → Prop) {d : ℕ}
    (G : ChoraTerm) (hG : WellScopedChoraTerm d G = true)
    (h : WellScopedChora d 0 (origSyntaxBotRuleF.{u} G) = true)
    (x : HigherObj M.Carrier) (env : Fin d → HigherObj M.Carrier)
    (cEnv : Fin 0 → MetaClass M.Carrier) :
    ChoraEvalWith M trPred (origSyntaxBotRuleF.{u} G) h x env cEnv ↔
      ∀ kv cv av : ℕ, (kv = 2 ∧ av = 0 ∧
        ∃ sv : ℕ, OrigSymBotPred sv ∧ cv = origEncode [sv]) →
        higherMem M (baseObj M (M.natEmbed (code3 kv cv av)))
          (ChoraEvalTerm M G hG x env) := by
  unfold origSyntaxBotRuleF
  exact origSyntaxRuleF_eval_gen M trPred origSyntaxBotBodyF.{u}
    (fun kv cv av _ => kv = 2 ∧ av = 0 ∧
      ∃ sv : ℕ, OrigSymBotPred sv ∧ cv = origEncode [sv])
    (origSyntaxBotBodyF_eval_gen M trPred) G hG h x env cEnv

theorem origSyntaxMemRuleF_eval_nat (M : UniverseModel.{u})
    (trPred : HigherObj M.Carrier → HigherObj M.Carrier → Prop) {d : ℕ}
    (G : ChoraTerm) (hG : WellScopedChoraTerm d G = true)
    (h : WellScopedChora d 0 (origSyntaxMemRuleF.{u} G) = true)
    (x : HigherObj M.Carrier) (env : Fin d → HigherObj M.Carrier)
    (cEnv : Fin 0 → MetaClass M.Carrier) :
    ChoraEvalWith M trPred (origSyntaxMemRuleF.{u} G) h x env cEnv ↔
      ∀ kv cv av : ℕ, (kv = 2 ∧ av = 0 ∧
        ∃ sl sm sr t1v t2v : ℕ, ∃ T1 T2 : List ℕ,
          OrigSymLpPred sl ∧ OrigSymMemPred sm ∧ OrigSymRpPred sr ∧
          higherMem M (baseObj M (M.natEmbed (code3 0 t1v 0)))
            (ChoraEvalTerm M G hG x env) ∧
          higherMem M (baseObj M (M.natEmbed (code3 0 t2v 0)))
            (ChoraEvalTerm M G hG x env) ∧
          t1v = origEncode T1 ∧ t2v = origEncode T2 ∧
          cv = origEncode ([sl] ++ T1 ++ [sm] ++ T2 ++ [sr])) →
        higherMem M (baseObj M (M.natEmbed (code3 kv cv av)))
          (ChoraEvalTerm M G hG x env) := by
  unfold origSyntaxMemRuleF
  exact origSyntaxRuleF_eval_gen M trPred
    (origSyntaxBinBodyF.{u} origSymMemR origSyntaxTermChildF)
    (fun kv cv av gv => kv = 2 ∧ av = 0 ∧
      ∃ sl sm sr t1v t2v : ℕ, ∃ T1 T2 : List ℕ,
        OrigSymLpPred sl ∧ OrigSymMemPred sm ∧ OrigSymRpPred sr ∧
        higherMem M (baseObj M (M.natEmbed (code3 0 t1v 0))) gv ∧
        higherMem M (baseObj M (M.natEmbed (code3 0 t2v 0))) gv ∧
        t1v = origEncode T1 ∧ t2v = origEncode T2 ∧
        cv = origEncode ([sl] ++ T1 ++ [sm] ++ T2 ++ [sr]))
    (origSyntaxBinBodyF_eval_gen M trPred origSymMemR origSyntaxTermChildF 0
      (origSyntaxTermChildF_childEval M trPred)) G hG h x env cEnv

theorem origSyntaxRelRuleF_eval_nat (M : UniverseModel.{u})
    (trPred : HigherObj M.Carrier → HigherObj M.Carrier → Prop) {d : ℕ}
    (G : ChoraTerm) (hG : WellScopedChoraTerm d G = true)
    (h : WellScopedChora d 0 (origSyntaxRelRuleF.{u} G) = true)
    (x : HigherObj M.Carrier) (env : Fin d → HigherObj M.Carrier)
    (cEnv : Fin 0 → MetaClass M.Carrier) :
    ChoraEvalWith M trPred (origSyntaxRelRuleF.{u} G) h x env cEnv ↔
      ∀ kv cv av : ℕ, (kv = 2 ∧ av = 0 ∧
        ∃ iv lv sv : ℕ, ∃ argsC : List ℕ,
          OrigSymRelPred iv lv sv ∧
          higherMem M (baseObj M (M.natEmbed (code3 1 (origEncode argsC) lv)))
            (ChoraEvalTerm M G hG x env) ∧
          cv = origEncode ([sv] ++ argsC)) →
        higherMem M (baseObj M (M.natEmbed (code3 kv cv av)))
          (ChoraEvalTerm M G hG x env) := by
  unfold origSyntaxRelRuleF
  exact origSyntaxRuleF_eval_gen M trPred
    (origSyntaxIdx3BodyF.{u} origSymRelR 2)
    (fun kv cv av gv => kv = 2 ∧ av = 0 ∧
      ∃ iv lv sv : ℕ, ∃ argsC : List ℕ,
        OrigSymRelPred iv lv sv ∧
        higherMem M (baseObj M (M.natEmbed (code3 1 (origEncode argsC) lv))) gv ∧
        cv = origEncode ([sv] ++ argsC))
    (origSyntaxIdx3BodyF_eval_gen origSymRelR M trPred 2) G hG h x env cEnv

theorem origSyntaxNegRuleF_eval_nat (M : UniverseModel.{u})
    (trPred : HigherObj M.Carrier → HigherObj M.Carrier → Prop) {d : ℕ}
    (G : ChoraTerm) (hG : WellScopedChoraTerm d G = true)
    (h : WellScopedChora d 0 (origSyntaxNegRuleF.{u} G) = true)
    (x : HigherObj M.Carrier) (env : Fin d → HigherObj M.Carrier)
    (cEnv : Fin 0 → MetaClass M.Carrier) :
    ChoraEvalWith M trPred (origSyntaxNegRuleF.{u} G) h x env cEnv ↔
      ∀ kv cv av : ℕ, (kv = 2 ∧ av = 0 ∧
        ∃ su sl sr : ℕ, ∃ C : List ℕ,
          OrigSymNegPred su ∧ OrigSymLpPred sl ∧ OrigSymRpPred sr ∧
          higherMem M (baseObj M (M.natEmbed (code3 2 (origEncode C) 0)))
            (ChoraEvalTerm M G hG x env) ∧
          cv = origEncode ([su] ++ [sl] ++ C ++ [sr])) →
        higherMem M (baseObj M (M.natEmbed (code3 kv cv av)))
          (ChoraEvalTerm M G hG x env) := by
  unfold origSyntaxNegRuleF
  exact origSyntaxRuleF_eval_gen M trPred
    (origSyntaxWrapBodyF.{u} origSymNegR 2 origSyntaxFormChildF)
    (fun kv cv av gv => kv = 2 ∧ av = 0 ∧
      ∃ su sl sr : ℕ, ∃ C : List ℕ,
        OrigSymNegPred su ∧ OrigSymLpPred sl ∧ OrigSymRpPred sr ∧
        higherMem M (baseObj M (M.natEmbed (code3 2 (origEncode C) 0))) gv ∧
        cv = origEncode ([su] ++ [sl] ++ C ++ [sr]))
    (origSyntaxWrapBodyF_eval_gen M trPred origSymNegR 2 origSyntaxFormChildF 2
      (origSyntaxFormChildF_childEval M trPred)) G hG h x env cEnv

theorem origSyntaxImpRuleF_eval_nat (M : UniverseModel.{u})
    (trPred : HigherObj M.Carrier → HigherObj M.Carrier → Prop) {d : ℕ}
    (G : ChoraTerm) (hG : WellScopedChoraTerm d G = true)
    (h : WellScopedChora d 0 (origSyntaxImpRuleF.{u} G) = true)
    (x : HigherObj M.Carrier) (env : Fin d → HigherObj M.Carrier)
    (cEnv : Fin 0 → MetaClass M.Carrier) :
    ChoraEvalWith M trPred (origSyntaxImpRuleF.{u} G) h x env cEnv ↔
      ∀ kv cv av : ℕ, (kv = 2 ∧ av = 0 ∧
        ∃ sl sm sr t1v t2v : ℕ, ∃ T1 T2 : List ℕ,
          OrigSymLpPred sl ∧ OrigSymImpPred sm ∧ OrigSymRpPred sr ∧
          higherMem M (baseObj M (M.natEmbed (code3 2 t1v 0)))
            (ChoraEvalTerm M G hG x env) ∧
          higherMem M (baseObj M (M.natEmbed (code3 2 t2v 0)))
            (ChoraEvalTerm M G hG x env) ∧
          t1v = origEncode T1 ∧ t2v = origEncode T2 ∧
          cv = origEncode ([sl] ++ T1 ++ [sm] ++ T2 ++ [sr])) →
        higherMem M (baseObj M (M.natEmbed (code3 kv cv av)))
          (ChoraEvalTerm M G hG x env) := by
  unfold origSyntaxImpRuleF
  exact origSyntaxRuleF_eval_gen M trPred
    (origSyntaxBinBodyF.{u} origSymImpR origSyntaxFormChildF)
    (fun kv cv av gv => kv = 2 ∧ av = 0 ∧
      ∃ sl sm sr t1v t2v : ℕ, ∃ T1 T2 : List ℕ,
        OrigSymLpPred sl ∧ OrigSymImpPred sm ∧ OrigSymRpPred sr ∧
        higherMem M (baseObj M (M.natEmbed (code3 2 t1v 0))) gv ∧
        higherMem M (baseObj M (M.natEmbed (code3 2 t2v 0))) gv ∧
        t1v = origEncode T1 ∧ t2v = origEncode T2 ∧
        cv = origEncode ([sl] ++ T1 ++ [sm] ++ T2 ++ [sr]))
    (origSyntaxBinBodyF_eval_gen M trPred origSymImpR origSyntaxFormChildF 2
      (origSyntaxFormChildF_childEval M trPred)) G hG h x env cEnv

theorem origSyntaxExRuleF_eval_nat (M : UniverseModel.{u})
    (trPred : HigherObj M.Carrier → HigherObj M.Carrier → Prop) {d : ℕ}
    (G : ChoraTerm) (hG : WellScopedChoraTerm d G = true)
    (h : WellScopedChora d 0 (origSyntaxExRuleF.{u} G) = true)
    (x : HigherObj M.Carrier) (env : Fin d → HigherObj M.Carrier)
    (cEnv : Fin 0 → MetaClass M.Carrier) :
    ChoraEvalWith M trPred (origSyntaxExRuleF.{u} G) h x env cEnv ↔
      ∀ kv cv av : ℕ, (kv = 2 ∧ av = 0 ∧
        ∃ se sv sl sr Pv : ℕ, ∃ C : List ℕ,
          OrigSymExPred se ∧ (∃ iv : ℕ, OrigSymVarPred iv sv) ∧
          OrigSymLpPred sl ∧ OrigSymRpPred sr ∧
          higherMem M (baseObj M (M.natEmbed (code3 2 Pv 0)))
            (ChoraEvalTerm M G hG x env) ∧
          Pv = origEncode C ∧ cv = origEncode ([se] ++ [sv] ++ [sl] ++ C ++ [sr])) →
        higherMem M (baseObj M (M.natEmbed (code3 kv cv av)))
          (ChoraEvalTerm M G hG x env) := by
  unfold origSyntaxExRuleF
  exact origSyntaxRuleF_eval_gen M trPred origSyntaxExBodyF.{u}
    (fun kv cv av gv => kv = 2 ∧ av = 0 ∧
      ∃ se sv sl sr Pv : ℕ, ∃ C : List ℕ,
        OrigSymExPred se ∧ (∃ iv : ℕ, OrigSymVarPred iv sv) ∧
        OrigSymLpPred sl ∧ OrigSymRpPred sr ∧
        higherMem M (baseObj M (M.natEmbed (code3 2 Pv 0))) gv ∧
        Pv = origEncode C ∧ cv = origEncode ([se] ++ [sv] ++ [sl] ++ C ++ [sr]))
    (origSyntaxExBodyF_eval_gen M trPred) G hG h x env cEnv
