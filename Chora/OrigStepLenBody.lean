/-
Copyright (c) 2026 Project Chora. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Project Chora
-/
module
public import Chora.OrigStepLenGadget
/-!
# Numeric bounds for the syntax constructor bodies, rules and guard

The eight constructor bodies and thirteen rules are bounded numerically from
the gadget and tail bounds of `OrigStepLenGadget`.  The final public theorem
`origSyntaxGuardZeroF_len_le_num` bounds the zero-arity syntax guard by
`10 ^ 60`.
-/
set_option linter.style.longLine false
set_option linter.unusedSimpArgs false
set_option linter.style.multiGoal false
set_option linter.style.numericProjections false
set_option linter.longDeclaration false
@[expose] public section

/-! ## Constructor bodies -/

private theorem origSyntaxNameBodyF_len_le_num.{u} {R : ℕ → ℕ → Prop} (r : ChoraRel2.{u} R)
    (kind code arity G : ChoraTerm)
    (hC : r.C ≤ 10 ^ 50) (hK : r.K ≤ 10 ^ 50)
    (hk : (encodeChoraTerm kind).length ≤ 30) (hc : (encodeChoraTerm code).length ≤ 30)
    (ha : (encodeChoraTerm arity).length ≤ 30) (_hG : (encodeChoraTerm G).length ≤ 30) :
    (origSyntaxNameBodyF.{u} r kind code arity G).len ≤ 10 ^ 54 := by
  have h := origSyntaxNameBodyF_len_le r kind code arity G
  have hk1 := constNatF_len_le 0 kind
  have ha1 := constNatF_len_le 0 arity
  have hc1 := stdNatF_len_le code
  have h0 := var_len 0
  have hv : (stdNatF (var 0)).len ≤ 1480 := by
    have h' := stdNatF_len_le (var 0)
    rw [h0] at h'
    omega
  have hlc := liftTerm_len_le 1 code
  have hSI : (origSyntaxSymIdxF.{u} r (var 0) (liftTerm 1 code)).len ≤ 10 ^ 52 :=
    origSyntaxSymIdxF_len_le_num r (var 0) (liftTerm 1 code) hC hK (by omega) (by omega)
  refine le_trans h ?_
  omega

private theorem origSyntaxWrapBodyF_len_le_num.{u} {R : ℕ → Prop} (head : ChoraRel1.{u} R)
    (kc : ℕ) (child : ChoraTerm → ChoraTerm → ChoraFormula)
    (kind code arity G : ChoraTerm)
    (hheadC : head.C ≤ 10 ^ 50) (hheadK : head.K ≤ 10 ^ 50) (hkc : kc ≤ 2)
    (hchild : (child (var 1) (liftTerm 2 (liftTerm 2 G))).len ≤ 10 ^ 8)
    (hk : (encodeChoraTerm kind).length ≤ 30) (hc : (encodeChoraTerm code).length ≤ 30)
    (ha : (encodeChoraTerm arity).length ≤ 30) (hG : (encodeChoraTerm G).length ≤ 30) :
    (origSyntaxWrapBodyF.{u} head kc child kind code arity G).len ≤ 10 ^ 55 := by
  have h := origSyntaxWrapBodyF_len_le head kc child kind code arity G
  have hk1 := constNatF_len_le kc kind
  have ha1 := constNatF_len_le 0 arity
  have hc1 := stdNatF_len_le code
  have h0 := var_len 0
  have h1 := var_len 1
  have hv0 : (stdNatF (var 0)).len ≤ 1480 := by
    have h' := stdNatF_len_le (var 0)
    rw [h0] at h'
    omega
  have hv1 : (stdNatF (var 1)).len ≤ 1520 := by
    have h' := stdNatF_len_le (var 1)
    rw [h1] at h'
    omega
  have hSA1 : (origSyntaxSymAtF.{u} head (var 1)).len ≤ 10 ^ 52 :=
    origSyntaxSymAtF_len_le_num head (var 1) hheadC hheadK (by omega)
  have hSA2 : (origSyntaxSymAtF.{u} origSymLpR (var 0)).len ≤ 10 ^ 52 :=
    origSyntaxSymAtF_len_le_num origSymLpR (var 0) origSymLpR_C_le origSymLpR_K_le (by omega)
  have hlc := liftTerm_len_le 2 code
  have hlg := liftTerm_len_le 2 G
  have hWT : (origSyntaxWrapTailF.{u} child (var 1) (var 0) (liftTerm 2 code)
      (liftTerm 2 G)).len ≤ 10 ^ 54 :=
    origSyntaxWrapTailF_len_le_num child (var 1) (var 0) (liftTerm 2 code) (liftTerm 2 G)
      hchild (by omega) (by omega) (by omega) (by omega)
  refine le_trans h ?_
  omega

private theorem origSyntaxIdx3BodyF_len_le_num.{u} {R : ℕ → ℕ → ℕ → Prop}
    (r : ChoraRel3.{u} R) (kc : ℕ) (kind code arity G : ChoraTerm)
    (hC : r.C ≤ 10 ^ 50) (hK : r.K ≤ 10 ^ 50) (hkc : kc ≤ 2)
    (hk : (encodeChoraTerm kind).length ≤ 30) (hc : (encodeChoraTerm code).length ≤ 30)
    (ha : (encodeChoraTerm arity).length ≤ 30) (hG : (encodeChoraTerm G).length ≤ 30) :
    (origSyntaxIdx3BodyF.{u} r kc kind code arity G).len ≤ 10 ^ 55 := by
  have h := origSyntaxIdx3BodyF_len_le r kc kind code arity G
  have hk1 := constNatF_len_le kc kind
  have ha1 := constNatF_len_le 0 arity
  have hc1 := stdNatF_len_le code
  have h0 := var_len 0
  have h1 := var_len 1
  have hv0 : (stdNatF (var 0)).len ≤ 1480 := by
    have h' := stdNatF_len_le (var 0)
    rw [h0] at h'
    omega
  have hv1 : (stdNatF (var 1)).len ≤ 1520 := by
    have h' := stdNatF_len_le (var 1)
    rw [h1] at h'
    omega
  have hlc := liftTerm_len_le 2 code
  have hlg := liftTerm_len_le 2 G
  have hIT : (origSyntaxIdx3TailF.{u} r (var 1) (var 0) (liftTerm 2 code)
      (liftTerm 2 G)).len ≤ 10 ^ 54 :=
    origSyntaxIdx3TailF_len_le_num r (var 1) (var 0) (liftTerm 2 code) (liftTerm 2 G)
      hC hK (by omega) (by omega) (by omega) (by omega)
  refine le_trans h ?_
  omega

private theorem origSyntaxNilBodyF_len_le_num (kind code arity G : ChoraTerm)
    (hk : (encodeChoraTerm kind).length ≤ 30) (hc : (encodeChoraTerm code).length ≤ 30)
    (ha : (encodeChoraTerm arity).length ≤ 30) :
    (origSyntaxNilBodyF kind code arity G).len ≤ 10 ^ 5 := by
  have h := origSyntaxNilBodyF_len_le kind code arity G
  have h1 := constNatF_len_le 1 kind
  have h2 := constNatF_len_le 0 arity
  have h3 := constNatF_len_le 0 code
  refine le_trans h ?_
  omega

private theorem origSyntaxConsBodyF_len_le_num.{u} (kind code arity G : ChoraTerm)
    (hk : (encodeChoraTerm kind).length ≤ 30) (hc : (encodeChoraTerm code).length ≤ 30)
    (ha : (encodeChoraTerm arity).length ≤ 30) (hG : (encodeChoraTerm G).length ≤ 30) :
    (origSyntaxConsBodyF.{u} kind code arity G).len ≤ 10 ^ 55 := by
  have h := origSyntaxConsBodyF_len_le kind code arity G
  have hk1 := constNatF_len_le 1 kind
  have hc1 := stdNatF_len_le code
  have ha1 := stdNatF_len_le arity
  have h0 := var_len 0
  have h1 := var_len 1
  have hv0 : (stdNatF (var 0)).len ≤ 1480 := by
    have h' := stdNatF_len_le (var 0)
    rw [h0] at h'
    omega
  have hv1 : (stdNatF (var 1)).len ≤ 1520 := by
    have h' := stdNatF_len_le (var 1)
    rw [h1] at h'
    omega
  have hSA : (origSyntaxSymAtF.{u} origSymLpR (var 1)).len ≤ 10 ^ 52 :=
    origSyntaxSymAtF_len_le_num origSymLpR (var 1) origSymLpR_C_le origSymLpR_K_le (by omega)
  have hlc := liftTerm_len_le 2 code
  have hla := liftTerm_len_le 2 arity
  have hlg := liftTerm_len_le 2 G
  have hTC : (origSyntaxTermChildF (var 0) (liftTerm 2 G)).len ≤ 10 ^ 8 :=
    origSyntaxTermChildF_len_le_num (var 0) (liftTerm 2 G) (by omega) (by omega)
  have hCT : (origSyntaxConsTailF.{u} (var 1) (var 0) (liftTerm 2 code) (liftTerm 2 arity)
      (liftTerm 2 G)).len ≤ 10 ^ 54 :=
    origSyntaxConsTailF_len_le_num (var 1) (var 0) (liftTerm 2 code) (liftTerm 2 arity)
      (liftTerm 2 G) (by omega) (by omega) (by omega) (by omega) (by omega)
  refine le_trans h ?_
  omega

private theorem origSyntaxBotBodyF_len_le_num.{u} (kind code arity G : ChoraTerm)
    (hk : (encodeChoraTerm kind).length ≤ 30) (hc : (encodeChoraTerm code).length ≤ 30)
    (ha : (encodeChoraTerm arity).length ≤ 30) :
    (origSyntaxBotBodyF.{u} kind code arity G).len ≤ 10 ^ 54 := by
  have h := origSyntaxBotBodyF_len_le kind code arity G
  have h1 := constNatF_len_le 2 kind
  have h2 := constNatF_len_le 0 arity
  have h3 := stdNatF_len_le code
  have hSA : (origSyntaxSymAtF.{u} origSymBotR code).len ≤ 10 ^ 52 :=
    origSyntaxSymAtF_len_le_num origSymBotR code origSymBotR_C_le origSymBotR_K_le (by omega)
  refine le_trans h ?_
  omega

private theorem origSyntaxBinBodyF_len_le_num.{u} {R : ℕ → Prop} (mid : ChoraRel1.{u} R)
    (child : ChoraTerm → ChoraTerm → ChoraFormula) (kind code arity G : ChoraTerm)
    (hmidC : mid.C ≤ 10 ^ 50) (hmidK : mid.K ≤ 10 ^ 50)
    (hchild1 : (child (var 0) (liftTerm 2 G)).len ≤ 10 ^ 8)
    (hchild2 : (child (var 0) (liftTerm 2 (liftTerm 2 G))).len ≤ 10 ^ 8)
    (hk : (encodeChoraTerm kind).length ≤ 30) (hc : (encodeChoraTerm code).length ≤ 30)
    (ha : (encodeChoraTerm arity).length ≤ 30) (hG : (encodeChoraTerm G).length ≤ 30) :
    (origSyntaxBinBodyF.{u} mid child kind code arity G).len ≤ 10 ^ 56 := by
  have h := origSyntaxBinBodyF_len_le mid child kind code arity G
  have hk1 := constNatF_len_le 2 kind
  have ha1 := constNatF_len_le 0 arity
  have hc1 := stdNatF_len_le code
  have h0 := var_len 0
  have h1 := var_len 1
  have hv0 : (stdNatF (var 0)).len ≤ 1480 := by
    have h' := stdNatF_len_le (var 0)
    rw [h0] at h'
    omega
  have hv1 : (stdNatF (var 1)).len ≤ 1520 := by
    have h' := stdNatF_len_le (var 1)
    rw [h1] at h'
    omega
  have hSA : (origSyntaxSymAtF.{u} origSymLpR (var 1)).len ≤ 10 ^ 52 :=
    origSyntaxSymAtF_len_le_num origSymLpR (var 1) origSymLpR_C_le origSymLpR_K_le (by omega)
  have hlc := liftTerm_len_le 2 code
  have hlg := liftTerm_len_le 2 G
  have hBT : (origSyntaxBinTailF.{u} mid child (var 1) (var 0) (liftTerm 2 code)
      (liftTerm 2 G)).len ≤ 10 ^ 55 :=
    origSyntaxBinTailF_len_le_num mid child (var 1) (var 0) (liftTerm 2 code) (liftTerm 2 G)
      hmidC hmidK hchild2 (by omega) (by omega) (by omega) (by omega)
  refine le_trans h ?_
  omega

theorem origSyntaxInfixBodyF_len_le_num.{u} {R : ℕ → Prop} (mid : ChoraRel1.{u} R)
    (child : ChoraTerm → ChoraTerm → ChoraFormula) (kind code arity G : ChoraTerm)
    (hmidC : mid.C ≤ 10 ^ 50) (hmidK : mid.K ≤ 10 ^ 50)
    (hchild1 : (child (var 0) (liftTerm 1 G)).len ≤ 10 ^ 8)
    (hchild2 : (child (var 0) (liftTerm 2 (liftTerm 1 G))).len ≤ 10 ^ 8)
    (hk : (encodeChoraTerm kind).length ≤ 30) (hc : (encodeChoraTerm code).length ≤ 30)
    (ha : (encodeChoraTerm arity).length ≤ 30) (hG : (encodeChoraTerm G).length ≤ 30) :
    (origSyntaxInfixBodyF.{u} mid child kind code arity G).len ≤ 10 ^ 55 := by
  have h := origSyntaxInfixBodyF_len_le mid child kind code arity G
  have hk1 := constNatF_len_le 2 kind
  have ha1 := constNatF_len_le 0 arity
  have hc1 := stdNatF_len_le code
  have h0 := var_len 0
  have hv0 : (stdNatF (var 0)).len ≤ 1480 := by
    have h' := stdNatF_len_le (var 0)
    rw [h0] at h'
    omega
  have hlc := liftTerm_len_le 1 code
  have hlg := liftTerm_len_le 1 G
  have hIT : (origSyntaxInfixTailF.{u} mid child (var 0) (liftTerm 1 code)
      (liftTerm 1 G)).len ≤ 10 ^ 54 :=
    origSyntaxInfixTailF_len_le_num mid child (var 0) (liftTerm 1 code) (liftTerm 1 G)
      hmidC hmidK hchild2 (by omega) (by omega) (by omega)
  refine le_trans h ?_
  omega

private theorem origSyntaxExBodyF_len_le_num.{u} (kind code arity G : ChoraTerm)
    (hk : (encodeChoraTerm kind).length ≤ 30) (hc : (encodeChoraTerm code).length ≤ 30)
    (ha : (encodeChoraTerm arity).length ≤ 30) (hG : (encodeChoraTerm G).length ≤ 30) :
    (origSyntaxExBodyF.{u} kind code arity G).len ≤ 10 ^ 56 := by
  have h := origSyntaxExBodyF_len_le kind code arity G
  have hk1 := constNatF_len_le 2 kind
  have ha1 := constNatF_len_le 0 arity
  have hc1 := stdNatF_len_le code
  have h0 := var_len 0
  have h1 := var_len 1
  have hv0 : (stdNatF (var 0)).len ≤ 1480 := by
    have h' := stdNatF_len_le (var 0)
    rw [h0] at h'
    omega
  have hv1 : (stdNatF (var 1)).len ≤ 1520 := by
    have h' := stdNatF_len_le (var 1)
    rw [h1] at h'
    omega
  have hSA : (origSyntaxSymAtF.{u} origSymExR (var 1)).len ≤ 10 ^ 52 :=
    origSyntaxSymAtF_len_le_num origSymExR (var 1) origSymExR_C_le origSymExR_K_le (by omega)
  have hAV : (origSyntaxAnyVarF.{u} (var 0)).len ≤ 10 ^ 52 :=
    origSyntaxAnyVarF_len_le_num (var 0) (by omega)
  have hlc := liftTerm_len_le 2 code
  have hlg := liftTerm_len_le 2 G
  have hET : (origSyntaxExTailF.{u} (var 1) (var 0) (liftTerm 2 code)
      (liftTerm 2 G)).len ≤ 10 ^ 55 :=
    origSyntaxExTailF_len_le_num (var 1) (var 0) (liftTerm 2 code) (liftTerm 2 G)
      (by omega) (by omega) (by omega) (by omega)
  refine le_trans h ?_
  omega

/-! ## Constructor rules and the guard -/

theorem origSyntaxMemF_len_le_num (kind code arity G : ChoraTerm)
    (hk : (encodeChoraTerm kind).length ≤ 100) (hc : (encodeChoraTerm code).length ≤ 100)
    (ha : (encodeChoraTerm arity).length ≤ 100) (hG : (encodeChoraTerm G).length ≤ 100) :
    (origSyntaxMemF kind code arity G).len ≤ 10 ^ 8 := by
  have h := origSyntaxMemF_len_le kind code arity G
  refine le_trans h ?_
  omega

private theorem origSyntaxRuleCKF_len_le_num
    (B : ChoraTerm → ChoraTerm → ChoraTerm → ChoraTerm → ChoraFormula)
    (hB : (B (liftTerm 2 (var 0)) (var 1) (var 0)
      (liftTerm 2 (liftTerm 1 (var 0)))).len ≤ 10 ^ 56) :
    (origSyntaxRuleCKF B (var 0) (liftTerm 1 (var 0))).len ≤ 2 * 10 ^ 56 := by
  have h := origSyntaxRuleCKF_len_le B (var 0) (liftTerm 1 (var 0))
  have h0 := var_len 0
  have h1 := var_len 1
  have ha := liftTerm_len_le 2 (var 0)
  have hb := liftTerm_len_le 2 (liftTerm 1 (var 0))
  have hc := liftTerm_len_le 1 (var 0)
  have hm : (origSyntaxMemF (liftTerm 2 (var 0)) (var 1) (var 0)
      (liftTerm 2 (liftTerm 1 (var 0)))).len ≤ 10 ^ 8 :=
    origSyntaxMemF_len_le_num _ _ _ _ (by omega) (by omega) (by omega) (by omega)
  refine le_trans h ?_
  omega

private theorem origSyntaxVarRuleF_len_le_num :
    (origSyntaxVarRuleF.{u} (var 0)).len ≤ 3 * 10 ^ 56 := by
  have h := origSyntaxVarRuleF_len_le (var 0)
  have h0 := var_len 0
  have h1 := var_len 1
  have hk := liftTerm_len_le 2 (var 0)
  have hg := liftTerm_len_le 1 (var 0)
  have hg2 := liftTerm_len_le 2 (liftTerm 1 (var 0))
  have hB : (origSyntaxNameBodyF.{u} origSymVarR (liftTerm 2 (var 0)) (var 1) (var 0)
      (liftTerm 2 (liftTerm 1 (var 0)))).len ≤ 10 ^ 56 :=
    le_trans (origSyntaxNameBodyF_len_le_num origSymVarR (liftTerm 2 (var 0)) (var 1) (var 0)
      (liftTerm 2 (liftTerm 1 (var 0))) origSymVarR_C_le origSymVarR_K_le
      (by omega) (by omega) (by omega) (by omega)) (by norm_num)
  have hck := origSyntaxRuleCKF_len_le_num (origSyntaxNameBodyF.{u} origSymVarR) hB
  refine le_trans h ?_
  omega

private theorem origSyntaxConstRuleF_len_le_num :
    (origSyntaxConstRuleF.{u} (var 0)).len ≤ 3 * 10 ^ 56 := by
  have h := origSyntaxConstRuleF_len_le (var 0)
  have h0 := var_len 0
  have h1 := var_len 1
  have hk := liftTerm_len_le 2 (var 0)
  have hg := liftTerm_len_le 1 (var 0)
  have hg2 := liftTerm_len_le 2 (liftTerm 1 (var 0))
  have hB : (origSyntaxNameBodyF.{u} origSymConstR (liftTerm 2 (var 0)) (var 1) (var 0)
      (liftTerm 2 (liftTerm 1 (var 0)))).len ≤ 10 ^ 56 :=
    le_trans (origSyntaxNameBodyF_len_le_num origSymConstR (liftTerm 2 (var 0)) (var 1) (var 0)
      (liftTerm 2 (liftTerm 1 (var 0))) origSymConstR_C_le origSymConstR_K_le
      (by omega) (by omega) (by omega) (by omega)) (by norm_num)
  have hck := origSyntaxRuleCKF_len_le_num (origSyntaxNameBodyF.{u} origSymConstR) hB
  refine le_trans h ?_
  omega

private theorem origSyntaxUnivRuleF_len_le_num :
    (origSyntaxUnivRuleF.{u} (var 0)).len ≤ 3 * 10 ^ 56 := by
  have h := origSyntaxUnivRuleF_len_le (var 0)
  have h0 := var_len 0
  have h1 := var_len 1
  have hk := liftTerm_len_le 2 (var 0)
  have hg := liftTerm_len_le 1 (var 0)
  have hg2 := liftTerm_len_le 2 (liftTerm 1 (var 0))
  have hg3 := liftTerm_len_le 2 (liftTerm 2 (liftTerm 1 (var 0)))
  have hg4 := liftTerm_len_le 2 (liftTerm 2 (liftTerm 2 (liftTerm 1 (var 0))))
  have hB : (origSyntaxWrapBodyF.{u} origSymUnivR 0 origSyntaxTermChildF
      (liftTerm 2 (var 0)) (var 1) (var 0) (liftTerm 2 (liftTerm 1 (var 0)))).len ≤ 10 ^ 56 :=
    le_trans (origSyntaxWrapBodyF_len_le_num origSymUnivR 0 origSyntaxTermChildF
      (liftTerm 2 (var 0)) (var 1) (var 0) (liftTerm 2 (liftTerm 1 (var 0)))
      origSymUnivR_C_le origSymUnivR_K_le (by norm_num)
      (origSyntaxTermChildF_len_le_num (var 1)
        (liftTerm 2 (liftTerm 2 (liftTerm 2 (liftTerm 1 (var 0))))) (by omega) (by omega))
      (by omega) (by omega) (by omega) (by omega)) (by norm_num)
  have hck := origSyntaxRuleCKF_len_le_num
    (origSyntaxWrapBodyF.{u} origSymUnivR 0 origSyntaxTermChildF) hB
  refine le_trans h ?_
  omega

private theorem origSyntaxThetaRuleF_len_le_num :
    (origSyntaxThetaRuleF.{u} (var 0)).len ≤ 3 * 10 ^ 56 := by
  have h := origSyntaxThetaRuleF_len_le (var 0)
  have h0 := var_len 0
  have h1 := var_len 1
  have hk := liftTerm_len_le 2 (var 0)
  have hg := liftTerm_len_le 1 (var 0)
  have hg2 := liftTerm_len_le 2 (liftTerm 1 (var 0))
  have hg3 := liftTerm_len_le 2 (liftTerm 2 (liftTerm 1 (var 0)))
  have hg4 := liftTerm_len_le 2 (liftTerm 2 (liftTerm 2 (liftTerm 1 (var 0))))
  have hB : (origSyntaxWrapBodyF.{u} origSymThetaR 0 origSyntaxTermChildF
      (liftTerm 2 (var 0)) (var 1) (var 0) (liftTerm 2 (liftTerm 1 (var 0)))).len ≤ 10 ^ 56 :=
    le_trans (origSyntaxWrapBodyF_len_le_num origSymThetaR 0 origSyntaxTermChildF
      (liftTerm 2 (var 0)) (var 1) (var 0) (liftTerm 2 (liftTerm 1 (var 0)))
      origSymThetaR_C_le origSymThetaR_K_le (by norm_num)
      (origSyntaxTermChildF_len_le_num (var 1)
        (liftTerm 2 (liftTerm 2 (liftTerm 2 (liftTerm 1 (var 0))))) (by omega) (by omega))
      (by omega) (by omega) (by omega) (by omega)) (by norm_num)
  have hck := origSyntaxRuleCKF_len_le_num
    (origSyntaxWrapBodyF.{u} origSymThetaR 0 origSyntaxTermChildF) hB
  refine le_trans h ?_
  omega

private theorem origSyntaxFuncRuleF_len_le_num :
    (origSyntaxFuncRuleF.{u} (var 0)).len ≤ 3 * 10 ^ 56 := by
  have h := origSyntaxFuncRuleF_len_le (var 0)
  have h0 := var_len 0
  have h1 := var_len 1
  have hk := liftTerm_len_le 2 (var 0)
  have hg := liftTerm_len_le 1 (var 0)
  have hg2 := liftTerm_len_le 2 (liftTerm 1 (var 0))
  have hB : (origSyntaxIdx3BodyF.{u} origSymFuncR 0 (liftTerm 2 (var 0)) (var 1) (var 0)
      (liftTerm 2 (liftTerm 1 (var 0)))).len ≤ 10 ^ 56 :=
    le_trans (origSyntaxIdx3BodyF_len_le_num origSymFuncR 0 (liftTerm 2 (var 0)) (var 1) (var 0)
      (liftTerm 2 (liftTerm 1 (var 0))) origSymFuncR_C_le origSymFuncR_K_le (by norm_num)
      (by omega) (by omega) (by omega) (by omega)) (by norm_num)
  have hck := origSyntaxRuleCKF_len_le_num (origSyntaxIdx3BodyF.{u} origSymFuncR 0) hB
  refine le_trans h ?_
  omega

private theorem origSyntaxNilRuleF_len_le_num :
    (origSyntaxNilRuleF (var 0)).len ≤ 3 * 10 ^ 56 := by
  have h := origSyntaxNilRuleF_len_le (var 0)
  have h0 := var_len 0
  have h1 := var_len 1
  have hk := liftTerm_len_le 2 (var 0)
  have hg := liftTerm_len_le 1 (var 0)
  have hg2 := liftTerm_len_le 2 (liftTerm 1 (var 0))
  have hB : (origSyntaxNilBodyF (liftTerm 2 (var 0)) (var 1) (var 0)
      (liftTerm 2 (liftTerm 1 (var 0)))).len ≤ 10 ^ 56 :=
    le_trans (origSyntaxNilBodyF_len_le_num (liftTerm 2 (var 0)) (var 1) (var 0)
      (liftTerm 2 (liftTerm 1 (var 0))) (by omega) (by omega) (by omega)) (by norm_num)
  have hck := origSyntaxRuleCKF_len_le_num origSyntaxNilBodyF hB
  refine le_trans h ?_
  omega

private theorem origSyntaxConsRuleF_len_le_num :
    (origSyntaxConsRuleF.{u} (var 0)).len ≤ 3 * 10 ^ 56 := by
  have h := origSyntaxConsRuleF_len_le (var 0)
  have h0 := var_len 0
  have h1 := var_len 1
  have hk := liftTerm_len_le 2 (var 0)
  have hg := liftTerm_len_le 1 (var 0)
  have hg2 := liftTerm_len_le 2 (liftTerm 1 (var 0))
  have hB : (origSyntaxConsBodyF.{u} (liftTerm 2 (var 0)) (var 1) (var 0)
      (liftTerm 2 (liftTerm 1 (var 0)))).len ≤ 10 ^ 56 :=
    le_trans (origSyntaxConsBodyF_len_le_num (liftTerm 2 (var 0)) (var 1) (var 0)
      (liftTerm 2 (liftTerm 1 (var 0))) (by omega) (by omega) (by omega) (by omega))
      (by norm_num)
  have hck := origSyntaxRuleCKF_len_le_num origSyntaxConsBodyF.{u} hB
  refine le_trans h ?_
  omega

private theorem origSyntaxBotRuleF_len_le_num :
    (origSyntaxBotRuleF.{u} (var 0)).len ≤ 3 * 10 ^ 56 := by
  have h := origSyntaxBotRuleF_len_le (var 0)
  have h0 := var_len 0
  have h1 := var_len 1
  have hk := liftTerm_len_le 2 (var 0)
  have hg := liftTerm_len_le 1 (var 0)
  have hg2 := liftTerm_len_le 2 (liftTerm 1 (var 0))
  have hB : (origSyntaxBotBodyF.{u} (liftTerm 2 (var 0)) (var 1) (var 0)
      (liftTerm 2 (liftTerm 1 (var 0)))).len ≤ 10 ^ 56 :=
    le_trans (origSyntaxBotBodyF_len_le_num (liftTerm 2 (var 0)) (var 1) (var 0)
      (liftTerm 2 (liftTerm 1 (var 0))) (by omega) (by omega) (by omega)) (by norm_num)
  have hck := origSyntaxRuleCKF_len_le_num origSyntaxBotBodyF.{u} hB
  refine le_trans h ?_
  omega

private theorem origSyntaxMemRuleF_len_le_num :
    (origSyntaxMemRuleF.{u} (var 0)).len ≤ 3 * 10 ^ 56 := by
  have h := origSyntaxMemRuleF_len_le (var 0)
  have h0 := var_len 0
  have h1 := var_len 1
  have hk := liftTerm_len_le 2 (var 0)
  have hg := liftTerm_len_le 1 (var 0)
  have hg2 := liftTerm_len_le 2 (liftTerm 1 (var 0))
  have hg3 := liftTerm_len_le 1 (liftTerm 2 (liftTerm 1 (var 0)))
  have hg4 := liftTerm_len_le 2 (liftTerm 1 (liftTerm 2 (liftTerm 1 (var 0))))
  have hB : (origSyntaxInfixBodyF.{u} origSymMemR origSyntaxTermChildF
      (liftTerm 2 (var 0)) (var 1) (var 0) (liftTerm 2 (liftTerm 1 (var 0)))).len ≤ 10 ^ 56 :=
    le_trans (origSyntaxInfixBodyF_len_le_num origSymMemR origSyntaxTermChildF
      (liftTerm 2 (var 0)) (var 1) (var 0) (liftTerm 2 (liftTerm 1 (var 0)))
      origSymMemR_C_le origSymMemR_K_le
      (origSyntaxTermChildF_len_le_num (var 0)
        (liftTerm 1 (liftTerm 2 (liftTerm 1 (var 0)))) (by omega) (by omega))
      (origSyntaxTermChildF_len_le_num (var 0)
        (liftTerm 2 (liftTerm 1 (liftTerm 2 (liftTerm 1 (var 0))))) (by omega) (by omega))
      (by omega) (by omega) (by omega) (by omega)) (by norm_num)
  have hck := origSyntaxRuleCKF_len_le_num
    (origSyntaxInfixBodyF.{u} origSymMemR origSyntaxTermChildF) hB
  refine le_trans h ?_
  omega

private theorem origSyntaxRelRuleF_len_le_num :
    (origSyntaxRelRuleF.{u} (var 0)).len ≤ 3 * 10 ^ 56 := by
  have h := origSyntaxRelRuleF_len_le (var 0)
  have h0 := var_len 0
  have h1 := var_len 1
  have hk := liftTerm_len_le 2 (var 0)
  have hg := liftTerm_len_le 1 (var 0)
  have hg2 := liftTerm_len_le 2 (liftTerm 1 (var 0))
  have hB : (origSyntaxIdx3BodyF.{u} origSymRelR 2 (liftTerm 2 (var 0)) (var 1) (var 0)
      (liftTerm 2 (liftTerm 1 (var 0)))).len ≤ 10 ^ 56 :=
    le_trans (origSyntaxIdx3BodyF_len_le_num origSymRelR 2 (liftTerm 2 (var 0)) (var 1) (var 0)
      (liftTerm 2 (liftTerm 1 (var 0))) origSymRelR_C_le origSymRelR_K_le (by norm_num)
      (by omega) (by omega) (by omega) (by omega)) (by norm_num)
  have hck := origSyntaxRuleCKF_len_le_num (origSyntaxIdx3BodyF.{u} origSymRelR 2) hB
  refine le_trans h ?_
  omega

private theorem origSyntaxNegRuleF_len_le_num :
    (origSyntaxNegRuleF.{u} (var 0)).len ≤ 3 * 10 ^ 56 := by
  have h := origSyntaxNegRuleF_len_le (var 0)
  have h0 := var_len 0
  have h1 := var_len 1
  have hk := liftTerm_len_le 2 (var 0)
  have hg := liftTerm_len_le 1 (var 0)
  have hg2 := liftTerm_len_le 2 (liftTerm 1 (var 0))
  have hg3 := liftTerm_len_le 2 (liftTerm 2 (liftTerm 1 (var 0)))
  have hg4 := liftTerm_len_le 2 (liftTerm 2 (liftTerm 2 (liftTerm 1 (var 0))))
  have hB : (origSyntaxWrapBodyF.{u} origSymNegR 2 origSyntaxFormChildF
      (liftTerm 2 (var 0)) (var 1) (var 0) (liftTerm 2 (liftTerm 1 (var 0)))).len ≤ 10 ^ 56 :=
    le_trans (origSyntaxWrapBodyF_len_le_num origSymNegR 2 origSyntaxFormChildF
      (liftTerm 2 (var 0)) (var 1) (var 0) (liftTerm 2 (liftTerm 1 (var 0)))
      origSymNegR_C_le origSymNegR_K_le (by norm_num)
      (origSyntaxFormChildF_len_le_num (var 1)
        (liftTerm 2 (liftTerm 2 (liftTerm 2 (liftTerm 1 (var 0))))) (by omega) (by omega))
      (by omega) (by omega) (by omega) (by omega)) (by norm_num)
  have hck := origSyntaxRuleCKF_len_le_num
    (origSyntaxWrapBodyF.{u} origSymNegR 2 origSyntaxFormChildF) hB
  refine le_trans h ?_
  omega

private theorem origSyntaxImpRuleF_len_le_num :
    (origSyntaxImpRuleF.{u} (var 0)).len ≤ 3 * 10 ^ 56 := by
  have h := origSyntaxImpRuleF_len_le (var 0)
  have h0 := var_len 0
  have h1 := var_len 1
  have hk := liftTerm_len_le 2 (var 0)
  have hg := liftTerm_len_le 1 (var 0)
  have hg2 := liftTerm_len_le 2 (liftTerm 1 (var 0))
  have hg3 := liftTerm_len_le 2 (liftTerm 2 (liftTerm 1 (var 0)))
  have hg4 := liftTerm_len_le 2 (liftTerm 2 (liftTerm 2 (liftTerm 1 (var 0))))
  have hB : (origSyntaxBinBodyF.{u} origSymImpR origSyntaxFormChildF
      (liftTerm 2 (var 0)) (var 1) (var 0) (liftTerm 2 (liftTerm 1 (var 0)))).len ≤ 10 ^ 56 :=
    origSyntaxBinBodyF_len_le_num origSymImpR origSyntaxFormChildF
      (liftTerm 2 (var 0)) (var 1) (var 0) (liftTerm 2 (liftTerm 1 (var 0)))
      origSymImpR_C_le origSymImpR_K_le
      (origSyntaxFormChildF_len_le_num (var 0)
        (liftTerm 2 (liftTerm 2 (liftTerm 1 (var 0)))) (by omega) (by omega))
      (origSyntaxFormChildF_len_le_num (var 0)
        (liftTerm 2 (liftTerm 2 (liftTerm 2 (liftTerm 1 (var 0))))) (by omega) (by omega))
      (by omega) (by omega) (by omega) (by omega)
  have hck := origSyntaxRuleCKF_len_le_num
    (origSyntaxBinBodyF.{u} origSymImpR origSyntaxFormChildF) hB
  refine le_trans h ?_
  omega

private theorem origSyntaxExRuleF_len_le_num :
    (origSyntaxExRuleF.{u} (var 0)).len ≤ 3 * 10 ^ 56 := by
  have h := origSyntaxExRuleF_len_le (var 0)
  have h0 := var_len 0
  have h1 := var_len 1
  have hk := liftTerm_len_le 2 (var 0)
  have hg := liftTerm_len_le 1 (var 0)
  have hg2 := liftTerm_len_le 2 (liftTerm 1 (var 0))
  have hB : (origSyntaxExBodyF.{u} (liftTerm 2 (var 0)) (var 1) (var 0)
      (liftTerm 2 (liftTerm 1 (var 0)))).len ≤ 10 ^ 56 :=
    origSyntaxExBodyF_len_le_num (liftTerm 2 (var 0)) (var 1) (var 0)
      (liftTerm 2 (liftTerm 1 (var 0))) (by omega) (by omega) (by omega) (by omega)
  have hck := origSyntaxRuleCKF_len_le_num origSyntaxExBodyF.{u} hB
  refine le_trans h ?_
  omega

private theorem origSyntaxTermRulesF_len_le_num (allowTheta : Bool) :
    (origSyntaxTermRulesF.{u} allowTheta (var 0)).len ≤ 10 ^ 58 := by
  have h := origSyntaxTermRulesF_len_le allowTheta (var 0)
  have h1 := origSyntaxVarRuleF_len_le_num
  have h2 := origSyntaxConstRuleF_len_le_num
  have h3 := origSyntaxUnivRuleF_len_le_num
  have h4 := origSyntaxFuncRuleF_len_le_num
  have h5 := origSyntaxThetaRuleF_len_le_num
  refine le_trans h ?_
  omega

private theorem origSyntaxListRulesF_len_le_num :
    (origSyntaxListRulesF.{u} (var 0)).len ≤ 10 ^ 58 := by
  have h := origSyntaxListRulesF_len_le (var 0)
  have h1 := origSyntaxNilRuleF_len_le_num
  have h2 := origSyntaxConsRuleF_len_le_num
  refine le_trans h ?_
  omega

private theorem origSyntaxFormRulesF_len_le_num :
    (origSyntaxFormRulesF.{u} (var 0)).len ≤ 10 ^ 58 := by
  have h := origSyntaxFormRulesF_len_le (var 0)
  have h1 := origSyntaxBotRuleF_len_le_num
  have h2 := origSyntaxMemRuleF_len_le_num
  have h3 := origSyntaxRelRuleF_len_le_num
  have h4 := origSyntaxNegRuleF_len_le_num
  have h5 := origSyntaxImpRuleF_len_le_num
  have h6 := origSyntaxExRuleF_len_le_num
  refine le_trans h ?_
  omega

theorem origSyntaxClosedF_len_le_num.{u} (allowTheta : Bool) :
    (origSyntaxClosedF.{u} allowTheta (var 0)).len ≤ 10 ^ 59 := by
  have h := origSyntaxClosedF_len_le allowTheta (var 0)
  have h1 := origSyntaxTermRulesF_len_le_num allowTheta
  have h2 := origSyntaxListRulesF_len_le_num
  have h3 := origSyntaxFormRulesF_len_le_num
  refine le_trans h ?_
  omega

theorem origSyntaxGenF_len_le_num.{u} (allowTheta : Bool) (kind code arity : ChoraTerm)
    (hk : (encodeChoraTerm kind).length ≤ 70) (hc : (encodeChoraTerm code).length ≤ 70)
    (ha : (encodeChoraTerm arity).length ≤ 70) :
    (origSyntaxGenF.{u} allowTheta kind code arity).len ≤ 2 * 10 ^ 59 := by
  have h := origSyntaxGenF_len_le allowTheta kind code arity
  have hcl := origSyntaxClosedF_len_le_num allowTheta
  have h0 := var_len 0
  have hm : (origSyntaxMemF (liftTerm 1 kind) (liftTerm 1 code) (liftTerm 1 arity)
      (var 0)).len ≤ 10 ^ 8 :=
    origSyntaxMemF_len_le_num _ _ _ _
      (by have h2 := liftTerm_len_le 1 kind; omega)
      (by have h2 := liftTerm_len_le 1 code; omega)
      (by have h2 := liftTerm_len_le 1 arity; omega) (by omega)
  refine le_trans h ?_
  omega

theorem origSyntaxGuardZeroF_len_le_num.{u} (ck : ℕ) (code : ChoraTerm)
    (hck : ck ≤ 2) (hcode : (encodeChoraTerm code).length ≤ 30) :
    (origSyntaxGuardZeroF.{u} ck code).len ≤ 10 ^ 60 := by
  have h := origSyntaxGuardZeroF_len_le ck code
  have h0 := var_len 0
  have h1 := var_len 1
  have hl := liftTerm_len_le 2 code
  have hc1 := constNatF_len_le ck (var 1)
  have hc0 := constNatF_len_le 0 (var 0)
  have hF : (origSyntaxF.{u} (var 1) (liftTerm 2 code) (var 0)).len ≤ 2 * 10 ^ 59 :=
    origSyntaxGenF_len_le_num.{u} true (var 1) (liftTerm 2 code) (var 0)
      (by omega) (by omega) (by omega)
  refine le_trans h ?_
  omega
