/-
Copyright (c) 2026 Project Chora. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Project Chora
-/
module
public import Chora.OrigHenkinAtFValidA
public import Chora.OrigHenkinAtFValidB
/-!
# Valid-branch evaluation of the object-language Henkin value formula

This module re-exports the helper layer (`OrigHenkinAtFValidA`) and the main
valid-branch evaluation theorem (`OrigHenkinAtFValidB`).  All public names and
signatures of the original single-file module remain available, in particular
`origHenkinAtValidF_eval` and `val_eq_witnessSet_of_witnessF`, now stated for
the carrier-restricted closure `OrigSatClosedInU`.
-/
set_option linter.style.longLine false
set_option linter.unusedSimpArgs false
set_option linter.style.multiGoal false
set_option linter.style.numericProjections false
set_option linter.longDeclaration false
set_option linter.constructorNameAsVariable false
set_option linter.unusedVariables false
@[expose] public section
