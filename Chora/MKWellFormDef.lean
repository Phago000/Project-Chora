/-
Copyright (c) 2026 Project Chora. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Project Chora
-/
module

public import Chora.MKWellFormCode
public import Chora.MKWellFormDefs
public import Chora.MKWellFormSem
public import Chora.MKWellFormRuleEval
public import Chora.MKWellFormEval
public import Chora.MKWellFormClosedEval
public import Chora.MKWellFormLenLeEval

/-!
# Mirrored MK well-formedness and closed-formula predicates

This entry module re-exports the strictly decreasing natural-number encoding
`sdMkAstNat`, the parameterized grammar closure `wMkFormF`, and the plug-in
closed-code formulas `mkValidClosedF` and `mkValidClosedLenLeF` together with
their exact evaluation theorems.
-/
