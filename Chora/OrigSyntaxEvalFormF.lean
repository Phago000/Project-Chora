/-
Copyright (c) 2026 Project Chora. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Project Chora
-/
module

public import Chora.OrigSyntaxEvalFormAuxF
public import Chora.OrigSyntaxEvalFormTailsF
public import Chora.OrigSyntaxEvalFormExTailF
public import Chora.OrigSyntaxEvalFormBodyF
public import Chora.OrigSyntaxEvalFormRulesF
public import Chora.OrigSyntaxEvalFormCodesF
public import Chora.OrigSyntaxEvalFormClosedBaseF
public import Chora.OrigSyntaxEvalFormTermListF
public import Chora.OrigSyntaxEvalFormFormulaF
public import Chora.OrigSyntaxEvalFormValidTermF
public import Chora.OrigSyntaxEvalFormValidFormF
public import Chora.OrigSyntaxEvalFormClosureF
public import Chora.OrigSyntaxEvalFormMainF

/-!
# Formula-level evaluation of the original-syntax closure

This module re-exports the complete evaluation layer for the six formula
constructor rules (`bot`, `mem`, `rel`, `neg`, `imp`, `ex`), the semantic
validity predicate, closure of the canonical syntax class, and the main
evaluation theorem `origSyntaxGenF_eval_nat` together with the public aliases
`origSyntaxF_eval_nat`, `origNoThetaSyntaxF_eval_nat`, and
`origNoThetaFormF_eval_nat`.
-/
