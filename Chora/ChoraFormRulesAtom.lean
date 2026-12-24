/-
Copyright (c) 2026 Project Chora. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Project Chora
-/
module

public import Chora.ChoraFormRulesAtomBase
public import Chora.ChoraFormRulesAtomConseqFwd
public import Chora.ChoraFormRulesAtomConseqRev
public import Chora.ChoraFormRulesAtomCMemConseqFwd
public import Chora.ChoraFormRulesAtomCMemConseqRev
public import Chora.ChoraFormRulesAtomBinEval
public import Chora.ChoraFormRulesAtomCMemEval

/-!
# Atomic closure rules for Chora formula codes

The five non-class atomic constructors share one tagged-pair rule, while the
class-membership atom has a separate rule.  The linear split modules keep each
individual Lean file within the Stage 3C compilation-time budget.
-/
