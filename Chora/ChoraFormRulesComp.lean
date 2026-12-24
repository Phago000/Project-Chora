/-
Copyright (c) 2026 Project Chora. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Project Chora
-/
module

public import Chora.ChoraFormRulesCompBase
public import Chora.ChoraFormRulesCompN
public import Chora.ChoraFormRulesCompC
public import Chora.ChoraFormRulesCompQ
public import Chora.ChoraFormRulesCompQClass

/-!
# Composite closure rules for Chora formula codes

The negation, conjunction, existential and class-existential constructors are
closed by four rules over `choraCode4MemF`.  The linear split modules keep each
individual Lean file within the Stage 3C compilation-time budget.
-/ 
