/-
Copyright (c) 2026 Project Chora. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Project Chora
-/
import Chora

/-! Project Chora v0.1.1 additive axiom audit (67 declarations: OrigZFCU1 + unparenthesised `.mem` infix bridges). -/

set_option linter.privateModule false
set_option linter.style.longLine false
set_option linter.unusedSimpArgs false

-- Complete full-ordinal object-language U₁ (`Chora/OrigZFCU1.lean`)
#print axioms zfcExtensionalityFormula
#print axioms zfcEmptyFormula
#print axioms zfcPairingFormula
#print axioms zfcUnionFormula
#print axioms zfcPowersetFormula
#print axioms zfcInfinityFormula
#print axioms zfcFoundationFormula
#print axioms zfcChoiceFormula
#print axioms zfcExtensionalityFormula_hasTheta
#print axioms zfcEmptyFormula_hasTheta
#print axioms zfcPairingFormula_hasTheta
#print axioms zfcUnionFormula_hasTheta
#print axioms zfcPowersetFormula_hasTheta
#print axioms zfcInfinityFormula_hasTheta
#print axioms zfcFoundationFormula_hasTheta
#print axioms zfcChoiceFormula_hasTheta
#print axioms zfcExtensionalityFormula_freeVars
#print axioms zfcEmptyFormula_freeVars
#print axioms zfcPairingFormula_freeVars
#print axioms zfcUnionFormula_freeVars
#print axioms zfcPowersetFormula_freeVars
#print axioms zfcInfinityFormula_freeVars
#print axioms zfcFoundationFormula_freeVars
#print axioms zfcChoiceFormula_freeVars
#print axioms origU_satisfies_extensionality
#print axioms origU_satisfies_empty
#print axioms origU_satisfies_pairing
#print axioms origU_satisfies_union
#print axioms origU_satisfies_powerset
#print axioms origU_satisfies_infinity
#print axioms origU_satisfies_foundation
#print axioms origU_satisfies_choice
#print axioms origU_satisfies_ZFC_U1
#print axioms OrigExtendedSeparationParam
#print axioms origExtendedSeparationParam
#print axioms origU_choice_fn
#print axioms V_leastTI_FullModel_satisfies_origT_complete

-- Unparenthesised `.mem` infix syntax, free-in, and satisfaction bridges (Stage 5C-2 v0.1.1)
#print axioms origSyntaxInfixTailF
#print axioms origSyntaxInfixTailF_wellScoped
#print axioms origSyntaxInfixTailF_noTr
#print axioms origSyntaxInfixTailF_len_le
#print axioms origSyntaxInfixBodyF
#print axioms origSyntaxInfixBodyF_wellScoped
#print axioms origSyntaxInfixBodyF_noTr
#print axioms origSyntaxInfixBodyF_len_le
#print axioms origSyntaxInfixTailF_eval_gen
#print axioms origSyntaxInfixBodyF_eval_gen
#print axioms origSyntaxInfixTailF_len_le_num
#print axioms origSyntaxInfixBodyF_len_le_num
#print axioms origFreeInInfixTailF
#print axioms origFreeInInfixTailF_wellScoped
#print axioms origFreeInInfixTailF_noTr
#print axioms origFreeInInfixTailF_len_le
#print axioms origFreeInInfixBodyF
#print axioms origFreeInInfixBodyF_wellScoped
#print axioms origFreeInInfixBodyF_noTr
#print axioms origFreeInInfixBodyF_len_le
#print axioms OrigFreeInInfixSem
#print axioms origFreeInInfixTailF_eval_gen
#print axioms origFreeInInfixBodyF_eval_gen
#print axioms origFreeInInfixTailF_num
#print axioms origFreeInInfixBodyF_num
#print axioms origCodeInfixF
#print axioms origCodeInfixF_wellScoped
#print axioms origCodeInfixF_noTr
#print axioms origCodeInfixF_len_le
#print axioms FormInfixCode
