/-
Copyright (c) 2026 Project Chora. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Project Chora
-/
module

public import Chora.OrigFreeInEvalTermBodyVarUnaryF
public import Chora.OrigFreeInEvalTermBodyIdx3F
public import Chora.OrigFreeInEvalTermBodyConsF

/-!
# Semantic predicates for the term/list free-in rules
-/
set_option linter.style.longLine false
set_option linter.unusedSimpArgs false
set_option linter.style.multiGoal false
set_option linter.style.numericProjections false
set_option linter.longDeclaration false
@[expose] public section

/-- Semantic body condition of the free-in variable rule. -/
def OrigFreeInVarSem (M : UniverseModel.{u}) (kv cv kk : ℕ)
    (_gv : HigherObj M.Carrier) : Prop :=
  kv = 0 ∧ cv = origEncode [symCode (.var kk)]

/-- Semantic body condition of a unary free-in rule. -/
def OrigFreeInUnarySem (M : UniverseModel.{u}) (R : ℕ → Prop) (kc ck : ℕ)
    (kv cv kk : ℕ) (gv : HigherObj M.Carrier) : Prop :=
  kv = kc ∧
    ∃ su sl sr : ℕ, ∃ C : List ℕ,
      R su ∧ OrigSymLpPred sl ∧ OrigSymRpPred sr ∧
      higherMem M (baseObj M (M.natEmbed (code3 ck (origEncode C) kk))) gv ∧
      cv = origEncode ([su] ++ [sl] ++ C ++ [sr])

/-- Semantic body condition of an indexed-symbol free-in rule. -/
def OrigFreeInIdx3Sem (M : UniverseModel.{u}) (R : ℕ → ℕ → ℕ → Prop) (kc ck : ℕ)
    (kv cv kk : ℕ) (gv : HigherObj M.Carrier) : Prop :=
  kv = kc ∧
    ∃ iv lv sv argsCode : ℕ, ∃ ts : OrigTermList,
      R iv lv sv ∧ argsCode = origSyntaxListCode ts ∧ lv = ts.len ∧
      higherMem M (baseObj M (M.natEmbed (code3 ck argsCode kk))) gv ∧
      cv = origEncode ([sv] ++ (toTokensTermList ts).map symCode)

/-- Semantic body condition of the free-in cons rule, with both sibling guards. -/
def OrigFreeInConsSem (M : UniverseModel.{u}) (kv cv kk : ℕ)
    (gv : HigherObj M.Carrier) : Prop :=
  kv = 1 ∧
    ((∃ sl sr tv tsv : ℕ, ∃ T : List ℕ, ∃ ts : OrigTermList,
        OrigSymLpPred sl ∧ OrigSymRpPred sr ∧
        higherMem M (baseObj M (M.natEmbed (code3 0 tv kk))) gv ∧
        tv = origEncode T ∧ tsv = origSyntaxListCode ts ∧
        cv = origEncode ([sl] ++ T ++ [sr] ++ (toTokensTermList ts).map symCode)) ∨
      (∃ sl sr tv tsv : ℕ, ∃ t : OrigTerm, ∃ tsC : List ℕ,
        OrigSymLpPred sl ∧ OrigSymRpPred sr ∧
        higherMem M (baseObj M (M.natEmbed (code3 1 tsv kk))) gv ∧
        tv = origSyntaxTermCode t ∧ tsv = origEncode tsC ∧
        cv = origEncode ([sl] ++ (toTokensTerm t).map symCode ++ [sr] ++ tsC)))
