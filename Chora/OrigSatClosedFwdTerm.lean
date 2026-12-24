/-
Copyright (c) 2026 Project Chora. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Project Chora
-/
module
public import Chora.OrigSatClosedFwdAux
public import Chora.OrigSatClosedFwdRhs
/-!
# Forward extraction of the original term closure

From `OrigSatTermClosedAtLocal` at an arbitrary class environment we recover
each of the five semantic term clauses of `OrigSatTermClosedInU`, without any
hypothesis relating the class environment to the canonical classes.
-/ 
set_option linter.style.longLine false
set_option linter.unusedSimpArgs false
set_option linter.style.multiGoal false
set_option linter.style.numericProjections false
set_option linter.longDeclaration false
set_option linter.unusedVariables false
@[expose] public section

universe u
/-! ## The variable clause -/ 

private theorem termVarClosed_of_ruleEval {h : ∃ κ : Ordinal.{0}, TI κ}
    {M : LNGNAdmissibleModel.{1}} (hDom : OrigDomModel h M)
    (trPred : HigherObj M.Carrier → HigherObj M.Carrier → Prop) {cd : ℕ}
    (cIdx : ChoraIndex) (hcd : cIdx.toNat < cd)
    (x : HigherObj M.Carrier) (cEnv : Fin cd → MetaClass M.Carrier)
    (hRule : origSatTermRuleEval M.toUniverseModel trPred cd cIdx
      origSatTermVarExtraF.{1} origSatTermVarRhsF x cEnv) :
    ∀ (k : ℕ) (E : HigherObj M.Carrier) (env : ℕ → M.Carrier),
      TotalEnvMatches M.toUniverseModel E env →
      (∀ j : ℕ, M.mem (env j) (univCarrier M (origCnf k))) →
      ∀ (i : ℕ) (val : M.Carrier),
        OrigTermSatSem M.toUniverseModel (cEnv ⟨cIdx.toNat, hcd⟩) k
            (.var i) val E ↔
          val = env i := by
  intro k E env hTE hInU i val
  have v5 : WellScopedChoraTerm 6 (var 5) = true :=
    wellScoped_var (d := 6) (k := 5) (by omega)
  have v4 : WellScopedChoraTerm 6 (var 4) = true :=
    wellScoped_var (d := 6) (k := 4) (by omega)
  have v3 : WellScopedChoraTerm 6 (var 3) = true :=
    wellScoped_var (d := 6) (k := 3) (by omega)
  have v2 : WellScopedChoraTerm 6 (var 2) = true :=
    wellScoped_var (d := 6) (k := 2) (by omega)
  have v1 : WellScopedChoraTerm 6 (var 1) = true :=
    wellScoped_var (d := 6) (k := 1) (by omega)
  have v0 : WellScopedChoraTerm 6 (var 0) = true :=
    wellScoped_var (d := 6) (k := 0) (by omega)
  have hG : WellScopedChora 6 cd
      (origSatDomGuardOrigF (var 5) (var 4) (var 3)) = true :=
    wellScopedChora_mono_cd (Nat.zero_le cd)
      (origSatDomGuardOrigF_wellScoped v5 v4 v3)
  have hX : WellScopedChora 6 cd
      (origSatTermVarExtraF.{1} (var 5) (var 4) (var 3) (var 2) (var 1) (var 0)) = true :=
    origSatTermVarExtraF_wellScoped v5 v4 v3 v2 v1 v0
  have hS : WellScopedChora 6 cd
      (origTermSatAtF cIdx (var 5) (var 0) (var 2) (var 3)) = true :=
    origTermSatAtF_wellScoped hcd v5 v0 v2 v3
  have hRw : WellScopedChora 6 cd
      (origSatTermVarRhsF (var 5) (var 4) (var 3) (var 2) (var 1) (var 0)) = true :=
    origSatTermVarRhsF_wellScoped v5 v4 v3 v2 v1 v0
  have hg := origSatDomGuard_vars_eval_of hDom trPred cIdx hcd x cEnv
    (baseObj M.toUniverseModel (M.natEmbed k)) (baseObj M.toUniverseModel (univCarrier M (origCnf k))) E
    (baseObj M.toUniverseModel val) (baseObj M.toUniverseModel (M.natEmbed i))
    (baseObj M.toUniverseModel (M.natEmbed (origTermCode (.var i)))) k env rfl rfl hTE hInU hG
  have hx : ChoraEvalWith M.toUniverseModel trPred
      (origSatTermVarExtraF.{1} (var 5) (var 4) (var 3) (var 2) (var 1) (var 0)) hX x
      (origRuleEnv (baseObj M.toUniverseModel (M.natEmbed k))
        (baseObj M.toUniverseModel (univCarrier M (origCnf k))) E (baseObj M.toUniverseModel val)
        (baseObj M.toUniverseModel (M.natEmbed i))
        (baseObj M.toUniverseModel (M.natEmbed (origTermCode (.var i)))) Fin.elim0) cEnv :=
    (origSatTermVarExtraF_eval (cd := cd) M.toUniverseModel trPred x cEnv
      (baseObj M.toUniverseModel (M.natEmbed k)) (baseObj M.toUniverseModel (univCarrier M (origCnf k))) E
      (baseObj M.toUniverseModel val) (baseObj M.toUniverseModel (M.natEmbed i))
      (baseObj M.toUniverseModel (M.natEmbed (origTermCode (.var i)))) hX).2
      ⟨val, i, origTermCode (.var i), symCode (.var i), rfl, rfl, rfl,
        (origSymVarPred_iff_symCode i (symCode (.var i))).2 rfl,
        by simp [origTermCode, toTokensTerm]⟩
  rw [← termSatAt_vars_iff_sem trPred cIdx hcd x cEnv
    (baseObj M.toUniverseModel (M.natEmbed k)) (baseObj M.toUniverseModel (univCarrier M (origCnf k))) E
    (baseObj M.toUniverseModel val) (baseObj M.toUniverseModel (M.natEmbed i))
    (baseObj M.toUniverseModel (M.natEmbed (origTermCode (.var i)))) k (.var i) val rfl rfl rfl hS]
  rw [show ChoraEvalWith M.toUniverseModel trPred
      (origTermSatAtF cIdx (var 5) (var 0) (var 2) (var 3)) hS x
      (origRuleEnv (baseObj M.toUniverseModel (M.natEmbed k))
        (baseObj M.toUniverseModel (univCarrier M (origCnf k))) E (baseObj M.toUniverseModel val)
        (baseObj M.toUniverseModel (M.natEmbed i))
        (baseObj M.toUniverseModel (M.natEmbed (origTermCode (.var i)))) Fin.elim0) cEnv ↔
    ChoraEvalWith M.toUniverseModel trPred
      (origSatTermVarRhsF (var 5) (var 4) (var 3) (var 2) (var 1) (var 0)) hRw x
      (origRuleEnv (baseObj M.toUniverseModel (M.natEmbed k))
        (baseObj M.toUniverseModel (univCarrier M (origCnf k))) E (baseObj M.toUniverseModel val)
        (baseObj M.toUniverseModel (M.natEmbed i))
        (baseObj M.toUniverseModel (M.natEmbed (origTermCode (.var i)))) Fin.elim0) cEnv from
    hRule _ _ _ _ _ _ hG hX hS hRw hg hx]
  unfold origSatTermVarRhsF
  rw [origEnvLookupF_eval_cd M.toUniverseModel trPred (var 3) (var 1) (var 2)
    v3 v1 v2 hRw x _ cEnv]
  rw [termVar1 M.toUniverseModel _ _ _ _ _ _ x v1, termVar2 M.toUniverseModel _ _ _ _ _ _ x v2]
  constructor
  · rintro ⟨kv, yv, h1, h2, hlook⟩
    have hkv : i = kv := M.toUniverseModel.natEmbed_inj
      (baseObj_injective M.toUniverseModel h1)
    have hyv : val = yv := baseObj_injective M.toUniverseModel h2
    subst kv
    subst yv
    exact (hTE.2.2 i val).1 hlook
  · intro hval
    exact ⟨i, val, rfl, hval.symm ▸ rfl,
      (hTE.2.2 i val).2 hval⟩

/-! ## Constants and function symbols -/ 

private theorem termConstClosed_of_ruleEval {h : ∃ κ : Ordinal.{0}, TI κ}
    {M : LNGNAdmissibleModel.{1}} (hDom : OrigDomModel h M)
    (trPred : HigherObj M.Carrier → HigherObj M.Carrier → Prop) {cd : ℕ}
    (cIdx : ChoraIndex) (hcd : cIdx.toNat < cd)
    (x : HigherObj M.Carrier) (cEnv : Fin cd → MetaClass M.Carrier)
    (hRule : origSatTermRuleEval M.toUniverseModel trPred cd cIdx
      origSatTermConstExtraF.{1} origSatTermConstRhsF x cEnv) :
    ∀ (k : ℕ) (E : HigherObj M.Carrier) (env : ℕ → M.Carrier),
      TotalEnvMatches M.toUniverseModel E env →
      (∀ j : ℕ, M.mem (env j) (univCarrier M (origCnf k))) →
      ∀ (i : ℕ) (val : M.Carrier),
        OrigTermSatSem M.toUniverseModel (cEnv ⟨cIdx.toNat, hcd⟩) k
            (.const i) val E ↔
          val = M.natEmbed 0 := by
  intro k E env hTE hInU i val
  have v5 : WellScopedChoraTerm 6 (var 5) = true :=
    wellScoped_var (d := 6) (k := 5) (by omega)
  have v4 : WellScopedChoraTerm 6 (var 4) = true :=
    wellScoped_var (d := 6) (k := 4) (by omega)
  have v3 : WellScopedChoraTerm 6 (var 3) = true :=
    wellScoped_var (d := 6) (k := 3) (by omega)
  have v2 : WellScopedChoraTerm 6 (var 2) = true :=
    wellScoped_var (d := 6) (k := 2) (by omega)
  have v1 : WellScopedChoraTerm 6 (var 1) = true :=
    wellScoped_var (d := 6) (k := 1) (by omega)
  have v0 : WellScopedChoraTerm 6 (var 0) = true :=
    wellScoped_var (d := 6) (k := 0) (by omega)
  have hG : WellScopedChora 6 cd
      (origSatDomGuardOrigF (var 5) (var 4) (var 3)) = true :=
    wellScopedChora_mono_cd (Nat.zero_le cd)
      (origSatDomGuardOrigF_wellScoped v5 v4 v3)
  have hX : WellScopedChora 6 cd
      (origSatTermConstExtraF.{1} (var 5) (var 4) (var 3) (var 2) (var 1) (var 0)) = true :=
    origSatTermConstExtraF_wellScoped v5 v4 v3 v2 v1 v0
  have hS : WellScopedChora 6 cd
      (origTermSatAtF cIdx (var 5) (var 0) (var 2) (var 3)) = true :=
    origTermSatAtF_wellScoped hcd v5 v0 v2 v3
  have hRw : WellScopedChora 6 cd
      (origSatTermConstRhsF (var 5) (var 4) (var 3) (var 2) (var 1) (var 0)) = true :=
    origSatTermConstRhsF_wellScoped v5 v4 v3 v2 v1 v0
  have hg := origSatDomGuard_vars_eval_of hDom trPred cIdx hcd x cEnv
    (baseObj M.toUniverseModel (M.natEmbed k)) (baseObj M.toUniverseModel (univCarrier M (origCnf k))) E
    (baseObj M.toUniverseModel val) (baseObj M.toUniverseModel (M.natEmbed i))
    (baseObj M.toUniverseModel (M.natEmbed (origTermCode (.const i)))) k env rfl rfl hTE hInU hG
  have hx : ChoraEvalWith M.toUniverseModel trPred
      (origSatTermConstExtraF.{1} (var 5) (var 4) (var 3) (var 2) (var 1) (var 0)) hX x
      (origRuleEnv (baseObj M.toUniverseModel (M.natEmbed k))
        (baseObj M.toUniverseModel (univCarrier M (origCnf k))) E (baseObj M.toUniverseModel val)
        (baseObj M.toUniverseModel (M.natEmbed i))
        (baseObj M.toUniverseModel (M.natEmbed (origTermCode (.const i)))) Fin.elim0) cEnv :=
    (origSatTermConstExtraF_eval (cd := cd) M.toUniverseModel trPred x cEnv
      (baseObj M.toUniverseModel (M.natEmbed k)) (baseObj M.toUniverseModel (univCarrier M (origCnf k))) E
      (baseObj M.toUniverseModel val) (baseObj M.toUniverseModel (M.natEmbed i))
      (baseObj M.toUniverseModel (M.natEmbed (origTermCode (.const i)))) hX).2
      ⟨val, i, origTermCode (.const i), symCode (.const i), rfl, rfl, rfl,
        (origSymConstPred_iff_symCode i (symCode (.const i))).2 rfl,
        by simp [origTermCode, toTokensTerm]⟩
  rw [← termSatAt_vars_iff_sem trPred cIdx hcd x cEnv
    (baseObj M.toUniverseModel (M.natEmbed k)) (baseObj M.toUniverseModel (univCarrier M (origCnf k))) E
    (baseObj M.toUniverseModel val) (baseObj M.toUniverseModel (M.natEmbed i))
    (baseObj M.toUniverseModel (M.natEmbed (origTermCode (.const i)))) k (.const i) val rfl rfl rfl hS]
  rw [show ChoraEvalWith M.toUniverseModel trPred
      (origTermSatAtF cIdx (var 5) (var 0) (var 2) (var 3)) hS x
      (origRuleEnv (baseObj M.toUniverseModel (M.natEmbed k))
        (baseObj M.toUniverseModel (univCarrier M (origCnf k))) E (baseObj M.toUniverseModel val)
        (baseObj M.toUniverseModel (M.natEmbed i))
        (baseObj M.toUniverseModel (M.natEmbed (origTermCode (.const i)))) Fin.elim0) cEnv ↔
    ChoraEvalWith M.toUniverseModel trPred
      (origSatTermConstRhsF (var 5) (var 4) (var 3) (var 2) (var 1) (var 0)) hRw x
      (origRuleEnv (baseObj M.toUniverseModel (M.natEmbed k))
        (baseObj M.toUniverseModel (univCarrier M (origCnf k))) E (baseObj M.toUniverseModel val)
        (baseObj M.toUniverseModel (M.natEmbed i))
        (baseObj M.toUniverseModel (M.natEmbed (origTermCode (.const i)))) Fin.elim0) cEnv from
    hRule _ _ _ _ _ _ hG hX hS hRw hg hx]
  unfold origSatTermConstRhsF
  rw [origZeroF_eval_cd M.toUniverseModel trPred (var 2) hRw v2 x _ cEnv]
  rw [termVar2 M.toUniverseModel _ _ _ _ _ _ x v2]
  constructor
  · intro h
    exact baseObj_injective M.toUniverseModel h
  · intro h
    rw [h]

private theorem termUnivClosed_of_ruleEval {h : ∃ κ : Ordinal.{0}, TI κ}
    {M : LNGNAdmissibleModel.{1}} (hDom : OrigDomModel h M)
    (trPred : HigherObj M.Carrier → HigherObj M.Carrier → Prop) {cd : ℕ}
    (cIdx : ChoraIndex) (hcd : cIdx.toNat < cd)
    (x : HigherObj M.Carrier) (cEnv : Fin cd → MetaClass M.Carrier) (useTheta : Bool)
    (hRule : origSatTermRuleEval M.toUniverseModel trPred cd cIdx
      (origSatTermUnivExtraF.{1} useTheta) (origSatTermUnivRhsF cIdx) x cEnv) :
    ∀ (k : ℕ) (E : HigherObj M.Carrier) (env : ℕ → M.Carrier),
      TotalEnvMatches M.toUniverseModel E env →
      (∀ j : ℕ, M.mem (env j) (univCarrier M (origCnf k))) →
      ∀ (s : OrigTerm) (val : M.Carrier),
        (useTheta = false → hasThetaTerm s = false) →
        (OrigTermSatSem M.toUniverseModel (cEnv ⟨cIdx.toNat, hcd⟩) k
            (.univ s) val E ↔
          ∃ v : M.Carrier, M.mem v (univCarrier M (origCnf k)) ∧
            OrigTermSatSem M.toUniverseModel
              (cEnv ⟨cIdx.toNat, hcd⟩) k s v E ∧
            val = origUnivM hDom k v) := by
  intro k E env hTE hInU s val hpre
  have v5 : WellScopedChoraTerm 6 (var 5) = true := wellScoped_var (d := 6) (k := 5) (by omega)
  have v4 : WellScopedChoraTerm 6 (var 4) = true := wellScoped_var (d := 6) (k := 4) (by omega)
  have v3 : WellScopedChoraTerm 6 (var 3) = true := wellScoped_var (d := 6) (k := 3) (by omega)
  have v2 : WellScopedChoraTerm 6 (var 2) = true := wellScoped_var (d := 6) (k := 2) (by omega)
  have v1 : WellScopedChoraTerm 6 (var 1) = true := wellScoped_var (d := 6) (k := 1) (by omega)
  have v0 : WellScopedChoraTerm 6 (var 0) = true := wellScoped_var (d := 6) (k := 0) (by omega)
  let A := baseObj M.toUniverseModel (M.natEmbed k)
  let B := baseObj M.toUniverseModel (univCarrier M (origCnf k))
  let D := baseObj M.toUniverseModel val
  let Ee := baseObj M.toUniverseModel (M.natEmbed (origTermCode s))
  let F := baseObj M.toUniverseModel (M.natEmbed (origTermCode (.univ s)))
  have hG : WellScopedChora 6 cd
      (origSatDomGuardOrigF (var 5) (var 4) (var 3)) = true :=
    wellScopedChora_mono_cd (Nat.zero_le cd)
      (origSatDomGuardOrigF_wellScoped v5 v4 v3)
  have hX : WellScopedChora 6 cd
      (origSatTermUnivExtraF.{1} useTheta (var 5) (var 4) (var 3) (var 2) (var 1) (var 0)) = true :=
    origSatTermUnivExtraF_wellScoped (useTheta := useTheta) (d := 6) v5 v4 v3 v2 v1 v0
  have hS : WellScopedChora 6 cd
      (origTermSatAtF cIdx (var 5) (var 0) (var 2) (var 3)) = true :=
    origTermSatAtF_wellScoped hcd v5 v0 v2 v3
  have hRw : WellScopedChora 6 cd
      (origSatTermUnivRhsF cIdx (var 5) (var 4) (var 3) (var 2) (var 1) (var 0)) = true :=
    origSatTermUnivRhsF_wellScoped hcd v5 v4 v3 v2 v1 v0
  have hg := origSatDomGuard_vars_eval_of hDom trPred cIdx hcd x cEnv A B E D Ee F k env
    rfl rfl hTE hInU hG
  have hx : ChoraEvalWith M.toUniverseModel trPred
      (origSatTermUnivExtraF.{1} useTheta (var 5) (var 4) (var 3) (var 2) (var 1) (var 0)) hX x
      (origRuleEnv A B E D Ee F Fin.elim0) cEnv :=
    (origSatTermUnivExtraF_eval (cd := cd) M.toUniverseModel trPred useTheta A B E D Ee F hX x cEnv).2
      ⟨val, origTermCode s, origTermCode (.univ s), rfl, rfl, rfl, s, hpre, rfl, rfl⟩
  rw [← termSatAt_vars_iff_sem trPred cIdx hcd x cEnv A B E D Ee F k (.univ s) val
    rfl rfl rfl hS]
  rw [show ChoraEvalWith M.toUniverseModel trPred
      (origTermSatAtF cIdx (var 5) (var 0) (var 2) (var 3)) hS x
      (origRuleEnv A B E D Ee F Fin.elim0) cEnv ↔
    ChoraEvalWith M.toUniverseModel trPred
      (origSatTermUnivRhsF cIdx (var 5) (var 4) (var 3) (var 2) (var 1) (var 0)) hRw x
      (origRuleEnv A B E D Ee F Fin.elim0) cEnv from
    hRule A B E D Ee F hG hX hS hRw hg hx]
  rw [termUnivRhs_eval_iff hDom trPred cIdx hcd x cEnv A B E D Ee F k (origTermCode s) s
  rfl rfl rfl rfl hRw]
  constructor
  · rintro ⟨v, hmem, hsem, hD⟩
    exact ⟨v, hmem, hsem, baseObj_injective M.toUniverseModel hD⟩
  · rintro ⟨v, hmem, hsem, hval⟩
    exact ⟨v, hmem, hsem, by change baseObj M.toUniverseModel val = baseObj M.toUniverseModel (origUnivM hDom k v); rw [hval]⟩

private theorem termThetaClosed_of_ruleEval {h : ∃ κ : Ordinal.{0}, TI κ}
    {M : LNGNAdmissibleModel.{1}} (hDom : OrigDomModel h M)
    (trPred : HigherObj M.Carrier → HigherObj M.Carrier → Prop)
    (cIdx : ChoraIndex) (hcd : cIdx.toNat < 2)
    (x : HigherObj M.Carrier) (cEnv : Fin 2 → MetaClass M.Carrier)
    (hSm : OrigSatClosedInU hDom false (cEnv 1) (cEnv 1))
    (hRule : origSatTermRuleEval M.toUniverseModel trPred 2 cIdx
      origSatTermThetaExtraF.{1} (origSatTermThetaRhsF cIdx) x cEnv) :
    ∀ (k : ℕ) (E : HigherObj M.Carrier) (env : ℕ → M.Carrier),
      TotalEnvMatches M.toUniverseModel E env →
      (∀ j : ℕ, M.mem (env j) (univCarrier M (origCnf k))) →
      ∀ (s : OrigTerm) (val : M.Carrier),
        (OrigTermSatSem M.toUniverseModel (cEnv ⟨cIdx.toNat, hcd⟩) k
            (.theta s) val E ↔
          ∃ v : M.Carrier, M.mem v (univCarrier M (origCnf k)) ∧
            OrigTermSatSem M.toUniverseModel (cEnv ⟨cIdx.toNat, hcd⟩) k s v E ∧
            val = origThetaM hDom k v) := by
  intro k E env hTE hInU s val
  have v5 : WellScopedChoraTerm 6 (var 5) = true := wellScoped_var (d := 6) (k := 5) (by omega)
  have v4 : WellScopedChoraTerm 6 (var 4) = true := wellScoped_var (d := 6) (k := 4) (by omega)
  have v3 : WellScopedChoraTerm 6 (var 3) = true := wellScoped_var (d := 6) (k := 3) (by omega)
  have v2 : WellScopedChoraTerm 6 (var 2) = true := wellScoped_var (d := 6) (k := 2) (by omega)
  have v1 : WellScopedChoraTerm 6 (var 1) = true := wellScoped_var (d := 6) (k := 1) (by omega)
  have v0 : WellScopedChoraTerm 6 (var 0) = true := wellScoped_var (d := 6) (k := 0) (by omega)
  let A := baseObj M.toUniverseModel (M.natEmbed k)
  let B := baseObj M.toUniverseModel (univCarrier M (origCnf k))
  let D := baseObj M.toUniverseModel val
  let Ee := baseObj M.toUniverseModel (M.natEmbed (origTermCode s))
  let F := baseObj M.toUniverseModel (M.natEmbed (origTermCode (.theta s)))
  have hG : WellScopedChora 6 2
      (origSatDomGuardOrigF (var 5) (var 4) (var 3)) = true :=
    wellScopedChora_mono_cd (Nat.zero_le 2)
      (origSatDomGuardOrigF_wellScoped v5 v4 v3)
  have hX : WellScopedChora 6 2
      (origSatTermThetaExtraF.{1} (var 5) (var 4) (var 3) (var 2) (var 1) (var 0)) = true :=
    origSatTermThetaExtraF_wellScoped (d := 6) v5 v4 v3 v2 v1 v0
  have hS : WellScopedChora 6 2
      (origTermSatAtF cIdx (var 5) (var 0) (var 2) (var 3)) = true :=
    origTermSatAtF_wellScoped hcd v5 v0 v2 v3
  have hRw : WellScopedChora 6 2
      (origSatTermThetaRhsF cIdx (var 5) (var 4) (var 3) (var 2) (var 1) (var 0)) = true :=
    origSatTermThetaRhsF_wellScoped hcd v5 v4 v3 v2 v1 v0
  have hg := origSatDomGuard_vars_eval_of hDom trPred cIdx hcd x cEnv A B E D Ee F k env
    rfl rfl hTE hInU hG
  have hx : ChoraEvalWith M.toUniverseModel trPred
      (origSatTermThetaExtraF.{1} (var 5) (var 4) (var 3) (var 2) (var 1) (var 0)) hX x
      (origRuleEnv A B E D Ee F Fin.elim0) cEnv :=
    (origSatTermThetaExtraF_eval (cd := 2) M.toUniverseModel trPred A B E D Ee F hX x cEnv).2
      ⟨val, origTermCode s, origTermCode (.theta s), rfl, rfl, rfl, s, rfl, rfl⟩
  rw [← termSatAt_vars_iff_sem trPred cIdx hcd x cEnv A B E D Ee F k (.theta s) val
    rfl rfl rfl hS]
  rw [show ChoraEvalWith M.toUniverseModel trPred
      (origTermSatAtF cIdx (var 5) (var 0) (var 2) (var 3)) hS x
      (origRuleEnv A B E D Ee F Fin.elim0) cEnv ↔
    ChoraEvalWith M.toUniverseModel trPred
      (origSatTermThetaRhsF cIdx (var 5) (var 4) (var 3) (var 2) (var 1) (var 0)) hRw x
      (origRuleEnv A B E D Ee F Fin.elim0) cEnv from
    hRule A B E D Ee F hG hX hS hRw hg hx]
  rw [termThetaRhs_eval_iff hDom trPred cIdx hcd x cEnv A B E D Ee F k (origTermCode s) s val
    rfl rfl rfl rfl rfl hSm hRw]
  constructor
  · rintro ⟨v, hmem, hsem, hD⟩
    exact ⟨v, hmem, hsem, baseObj_injective M.toUniverseModel hD⟩
  · rintro ⟨v, hmem, hsem, hval⟩
    exact ⟨v, hmem, hsem, by change baseObj M.toUniverseModel val = baseObj M.toUniverseModel (origThetaM hDom k v); rw [hval]⟩

/-! ## Function-symbol terms -/ 

private theorem termFuncClosed_of_ruleEval {h : ∃ κ : Ordinal.{0}, TI κ}
    {M : LNGNAdmissibleModel.{1}} (hDom : OrigDomModel h M)
    (trPred : HigherObj M.Carrier → HigherObj M.Carrier → Prop) {cd : ℕ}
    (cIdx : ChoraIndex) (hcd : cIdx.toNat < cd)
    (x : HigherObj M.Carrier) (cEnv : Fin cd → MetaClass M.Carrier) (useTheta : Bool)
    (hRule : origSatTermRuleEval M.toUniverseModel trPred cd cIdx
      (origSatTermFuncExtraF.{1} useTheta) origSatTermFuncRhsF x cEnv) :
    ∀ (k : ℕ) (E : HigherObj M.Carrier) (env : ℕ → M.Carrier),
      TotalEnvMatches M.toUniverseModel E env →
      (∀ j : ℕ, M.mem (env j) (univCarrier M (origCnf k))) →
      ∀ (i : ℕ) (args : OrigTermList) (val : M.Carrier),
        (useTheta = false → hasThetaTerm (.func i args) = false) →
        (OrigTermSatSem M.toUniverseModel (cEnv ⟨cIdx.toNat, hcd⟩) k
            (.func i args) val E ↔
          val = M.natEmbed 0) := by
  intro k E env hTE hInU i args val hpre
  have v5 : WellScopedChoraTerm 6 (var 5) = true := wellScoped_var (d := 6) (k := 5) (by omega)
  have v4 : WellScopedChoraTerm 6 (var 4) = true := wellScoped_var (d := 6) (k := 4) (by omega)
  have v3 : WellScopedChoraTerm 6 (var 3) = true := wellScoped_var (d := 6) (k := 3) (by omega)
  have v2 : WellScopedChoraTerm 6 (var 2) = true := wellScoped_var (d := 6) (k := 2) (by omega)
  have v1 : WellScopedChoraTerm 6 (var 1) = true := wellScoped_var (d := 6) (k := 1) (by omega)
  have v0 : WellScopedChoraTerm 6 (var 0) = true := wellScoped_var (d := 6) (k := 0) (by omega)
  let A := baseObj M.toUniverseModel (M.natEmbed k)
  let B := baseObj M.toUniverseModel (univCarrier M (origCnf k))
  let D := baseObj M.toUniverseModel val
  let Ee := baseObj M.toUniverseModel (M.natEmbed (origSyntaxListCode args))
  let F := baseObj M.toUniverseModel (M.natEmbed (origTermCode (.func i args)))
  have hG : WellScopedChora 6 cd
      (origSatDomGuardOrigF (var 5) (var 4) (var 3)) = true :=
    wellScopedChora_mono_cd (Nat.zero_le cd)
      (origSatDomGuardOrigF_wellScoped v5 v4 v3)
  have hX : WellScopedChora 6 cd
      (origSatTermFuncExtraF.{1} useTheta (var 5) (var 4) (var 3) (var 2) (var 1) (var 0)) = true :=
    origSatTermFuncExtraF_wellScoped (useTheta := useTheta) (d := 6) v5 v4 v3 v2 v1 v0
  have hS : WellScopedChora 6 cd
      (origTermSatAtF cIdx (var 5) (var 0) (var 2) (var 3)) = true :=
    origTermSatAtF_wellScoped hcd v5 v0 v2 v3
  have hRw : WellScopedChora 6 cd
      (origSatTermFuncRhsF (var 5) (var 4) (var 3) (var 2) (var 1) (var 0)) = true :=
    origSatTermFuncRhsF_wellScoped v5 v4 v3 v2 v1 v0
  have hg := origSatDomGuard_vars_eval_of hDom trPred cIdx hcd x cEnv A B E D Ee F k env
    rfl rfl hTE hInU hG
  have hx : ChoraEvalWith M.toUniverseModel trPred
      (origSatTermFuncExtraF.{1} useTheta (var 5) (var 4) (var 3) (var 2) (var 1) (var 0)) hX x
      (origRuleEnv A B E D Ee F Fin.elim0) cEnv :=
    (origSatTermFuncExtraF_eval (cd := cd) M.toUniverseModel trPred useTheta A B E D Ee F hX x cEnv).2
      ⟨val, origSyntaxListCode args, origTermCode (.func i args), rfl, rfl, rfl, i, args,
        by simpa [hasThetaTerm] using hpre, rfl, rfl⟩
  rw [← termSatAt_vars_iff_sem trPred cIdx hcd x cEnv A B E D Ee F k (.func i args) val
    rfl rfl rfl hS]
  rw [show ChoraEvalWith M.toUniverseModel trPred
      (origTermSatAtF cIdx (var 5) (var 0) (var 2) (var 3)) hS x
      (origRuleEnv A B E D Ee F Fin.elim0) cEnv ↔
    ChoraEvalWith M.toUniverseModel trPred
      (origSatTermFuncRhsF (var 5) (var 4) (var 3) (var 2) (var 1) (var 0)) hRw x
      (origRuleEnv A B E D Ee F Fin.elim0) cEnv from
    hRule A B E D Ee F hG hX hS hRw hg hx]
  unfold origSatTermFuncRhsF
  rw [origZeroF_eval_cd M.toUniverseModel trPred (var 2) hRw v2 x _ cEnv]
  rw [termVar2 M.toUniverseModel _ _ _ _ _ _ x v2]
  constructor
  · intro h
    exact baseObj_injective M.toUniverseModel h
  · intro h
    change baseObj M.toUniverseModel val = baseObj M.toUniverseModel (M.natEmbed 0)
    rw [h]

/-! ## Assembling the five term clauses -/ 

/-- The theta-free local term rules yield the strongly closed term class. -/ 
theorem origSatTermClosedInUStrong_of_local_false {h : ∃ κ : Ordinal.{0}, TI κ}
    {M : LNGNAdmissibleModel.{1}} (hDom : OrigDomModel h M)
    (trPred : HigherObj M.Carrier → HigherObj M.Carrier → Prop) {cd : ℕ}
    (cIdx : ChoraIndex) (hcd : cIdx.toNat < cd)
    (x : HigherObj M.Carrier) (cEnv : Fin cd → MetaClass M.Carrier)
    (hLocal : OrigSatTermClosedAtLocal M.toUniverseModel trPred cd false cIdx x cEnv) :
    OrigSatTermClosedInUStrong hDom false (cEnv ⟨cIdx.toNat, hcd⟩) := by
  unfold OrigSatTermClosedAtLocal at hLocal
  rcases hLocal with ⟨hv, hc, hf, hu⟩
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact termVarClosed_of_ruleEval hDom trPred cIdx hcd x cEnv hv
  · exact termConstClosed_of_ruleEval hDom trPred cIdx hcd x cEnv hc
  · exact termUnivClosed_of_ruleEval hDom trPred cIdx hcd x cEnv false hu
  · intro k E env hTE hInU s val hpre
    exact absurd (hpre rfl) (by simp [hasThetaTerm])
  · exact termFuncClosed_of_ruleEval hDom trPred cIdx hcd x cEnv false hf

/-- The theta-enabled local term rules yield the strongly closed term class,
using the theta-free closure supplied by `hSm`. -/ 
theorem origSatTermClosedInUStrong_of_local_true {h : ∃ κ : Ordinal.{0}, TI κ}
    {M : LNGNAdmissibleModel.{1}} (hDom : OrigDomModel h M)
    (trPred : HigherObj M.Carrier → HigherObj M.Carrier → Prop)
    (cIdx : ChoraIndex) (hcd : cIdx.toNat < 2)
    (x : HigherObj M.Carrier) (cEnv : Fin 2 → MetaClass M.Carrier)
    (hSm : OrigSatClosedInU hDom false (cEnv 1) (cEnv 1))
    (hLocal : OrigSatTermClosedAtLocal M.toUniverseModel trPred 2 true cIdx x cEnv) :
    OrigSatTermClosedInUStrong hDom true (cEnv ⟨cIdx.toNat, hcd⟩) := by
  unfold OrigSatTermClosedAtLocal at hLocal
  rcases hLocal with ⟨hv, hc, hf, hu, ht⟩
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact termVarClosed_of_ruleEval hDom trPred cIdx hcd x cEnv hv
  · exact termConstClosed_of_ruleEval hDom trPred cIdx hcd x cEnv hc
  · exact termUnivClosed_of_ruleEval hDom trPred cIdx hcd x cEnv true hu
  · intro k E env hTE hInU s val _
    exact termThetaClosed_of_ruleEval hDom trPred cIdx hcd x cEnv hSm ht k E env hTE hInU s val
  · exact termFuncClosed_of_ruleEval hDom trPred cIdx hcd x cEnv true hf
