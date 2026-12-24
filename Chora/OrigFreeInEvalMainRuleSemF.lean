/-
Copyright (c) 2026 Project Chora. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Project Chora
-/
module

public import Chora.OrigFreeInEvalFormRulesF

/-!
# Semantic rule interface for the free-in closure
-/
set_option linter.style.longLine false
set_option linter.unusedSimpArgs false
set_option linter.style.multiGoal false
set_option linter.style.numericProjections false
set_option linter.longDeclaration false
@[expose] public section

/-- The ten semantic implications imposed by a closed free-in graph. -/
structure OrigFreeInRuleSem (M : UniverseModel.{u}) (gv : HigherObj M.Carrier) : Prop where
  var : ∀ kv cv kk : ℕ, OrigFreeInVarSem M kv cv kk gv →
    higherMem M (baseObj M (M.natEmbed (code3 kv cv kk))) gv
  univ : ∀ kv cv kk : ℕ, OrigFreeInUnarySem M OrigSymUnivPred 0 0 kv cv kk gv →
    higherMem M (baseObj M (M.natEmbed (code3 kv cv kk))) gv
  theta : ∀ kv cv kk : ℕ, OrigFreeInUnarySem M OrigSymThetaPred 0 0 kv cv kk gv →
    higherMem M (baseObj M (M.natEmbed (code3 kv cv kk))) gv
  func : ∀ kv cv kk : ℕ, OrigFreeInIdx3Sem M OrigSymFuncPred 0 1 kv cv kk gv →
    higherMem M (baseObj M (M.natEmbed (code3 kv cv kk))) gv
  cons : ∀ kv cv kk : ℕ, OrigFreeInConsSem M kv cv kk gv →
    higherMem M (baseObj M (M.natEmbed (code3 kv cv kk))) gv
  mem : ∀ kv cv kk : ℕ, OrigFreeInMemSem M kv cv kk gv →
    higherMem M (baseObj M (M.natEmbed (code3 kv cv kk))) gv
  rel : ∀ kv cv kk : ℕ, OrigFreeInRelSem M kv cv kk gv →
    higherMem M (baseObj M (M.natEmbed (code3 kv cv kk))) gv
  neg : ∀ kv cv kk : ℕ, OrigFreeInNegSem M kv cv kk gv →
    higherMem M (baseObj M (M.natEmbed (code3 kv cv kk))) gv
  imp : ∀ kv cv kk : ℕ, OrigFreeInImpSem M kv cv kk gv →
    higherMem M (baseObj M (M.natEmbed (code3 kv cv kk))) gv
  ex : ∀ kv cv kk : ℕ, OrigFreeInExSem M kv cv kk gv →
    higherMem M (baseObj M (M.natEmbed (code3 kv cv kk))) gv
