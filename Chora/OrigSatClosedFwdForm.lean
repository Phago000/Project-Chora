/-
Copyright (c) 2026 Project Chora. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Project Chora
-/
module
public import Chora.OrigSatClosedFwdFormAux
public import Chora.OrigSatClosedFwdFormRhs
/-!
# Forward extraction of the original formula closure

From `OrigSatFormClosedAtLocal` at an arbitrary class environment we recover
each of the six semantic formula clauses of `OrigSatFormClosedInU`.
-/ 
set_option linter.style.longLine false
set_option linter.unusedSimpArgs false
set_option linter.style.multiGoal false
set_option linter.style.numericProjections false
set_option linter.longDeclaration false
set_option linter.unusedVariables false
@[expose] public section

universe u

/-- Reading the formula satisfaction atom at the six-variable rule
environment as the semantic formula predicate. -/ 
private theorem formSatAt_vars_iff_sem {M : UniverseModel.{u}}
    (trPred : HigherObj M.Carrier → HigherObj M.Carrier → Prop) {cd : ℕ}
    (cIdx : ChoraIndex) (hcd : cIdx.toNat < cd)
    (x : HigherObj M.Carrier) (cEnv : Fin cd → MetaClass M.Carrier)
    (A B C D E F : HigherObj M.Carrier) (k : ℕ) (P : OrigFormula)
    (hA : A = baseObj M (M.natEmbed k))
    (hF : F = baseObj M (M.natEmbed (origMetaCode P)))
    (hS : WellScopedChora 6 cd
      (origFormSatAtF cIdx (var 5) (var 0) (var 3)) = true) :
    ChoraEvalWith M trPred
        (origFormSatAtF cIdx (var 5) (var 0) (var 3)) hS x
        (origRuleEnv A B C D E F Fin.elim0) cEnv ↔
      OrigFormSatSem M (cEnv ⟨cIdx.toNat, hcd⟩) k P C := by
  have v5 : WellScopedChoraTerm 6 (var 5) = true := wellScoped_var (d := 6) (k := 5) (by omega)
  have v0 : WellScopedChoraTerm 6 (var 0) = true := wellScoped_var (d := 6) (by omega)
  have v3 : WellScopedChoraTerm 6 (var 3) = true := wellScoped_var (d := 6) (k := 3) (by omega)
  exact formSatAt_eval_iff_sem trPred cIdx hcd x cEnv (var 5) (var 0) (var 3)
    v5 v0 v3 hS (origRuleEnv A B C D E F Fin.elim0) k P C
    (by rw [termVar5 M A B C D E F x v5]; exact hA)
    (by rw [termVar0 M A B C D E F x v0]; exact hF)
    (termVar3 M A B C D E F x v3)

/-! ## The false formula -/ 

private theorem formBotClosed_of_ruleEval {h : ∃ κ : Ordinal.{0}, TI κ}
    {M : LNGNAdmissibleModel.{1}} (hDom : OrigDomModel h M)
    (trPred : HigherObj M.Carrier → HigherObj M.Carrier → Prop) {cd : ℕ}
    (cIdx : ChoraIndex) (hcd : cIdx.toNat < cd)
    (x : HigherObj M.Carrier) (cEnv : Fin cd → MetaClass M.Carrier)
    (hRule : origSatFormRuleEval M.toUniverseModel trPred cd cIdx
      origSatFormBotExtraGF.{1} origSatFormBotRhsF x cEnv) :
    ∀ k E env, TotalEnvMatches M.toUniverseModel E env →
      (∀ j : ℕ, M.mem (env j) (univCarrier M (origCnf k))) →
        (OrigFormSatSem M.toUniverseModel (cEnv ⟨cIdx.toNat, hcd⟩) k .bot E ↔ False) := by
  intro k E env hTE hInU
  have v5 : WellScopedChoraTerm 6 (var 5) = true := wellScoped_var (d := 6) (k := 5) (by omega)
  have v4 : WellScopedChoraTerm 6 (var 4) = true := wellScoped_var (d := 6) (k := 4) (by omega)
  have v3 : WellScopedChoraTerm 6 (var 3) = true := wellScoped_var (d := 6) (k := 3) (by omega)
  have v2 : WellScopedChoraTerm 6 (var 2) = true := wellScoped_var (d := 6) (k := 2) (by omega)
  have v1 : WellScopedChoraTerm 6 (var 1) = true := wellScoped_var (d := 6) (k := 1) (by omega)
  have v0 : WellScopedChoraTerm 6 (var 0) = true := wellScoped_var (d := 6) (by omega)
  let A := baseObj M.toUniverseModel (M.natEmbed k)
  let B := baseObj M.toUniverseModel (univCarrier M (origCnf k))
  let D := baseObj M.toUniverseModel (M.natEmbed 0)
  let Ee := baseObj M.toUniverseModel (M.natEmbed 0)
  let F := baseObj M.toUniverseModel (M.natEmbed (origMetaCode .bot))
  let env6 : Fin 6 → HigherObj M.Carrier :=
    origRuleEnv A B E D Ee F Fin.elim0
  have hG : WellScopedChora 6 cd
      (origSatDomGuardOrigF (var 5) (var 4) (var 3)) = true :=
    wellScopedChora_mono_cd (Nat.zero_le cd)
      (origSatDomGuardOrigF_wellScoped v5 v4 v3)
  have hX := origSatFormBotExtraGF_wellScoped (cd := cd) v5 v4 v3 v2 v1 v0
  have hS := origFormSatAtF_wellScoped (d := 6) (cd := cd) hcd v5 v0 v3
  have hRw := origSatFormBotRhsF_wellScoped (cd := cd) v5 v4 v3 v2 v1 v0
  have hg := origSatDomGuard_vars_eval_of hDom trPred cIdx hcd x cEnv A B E D Ee F k env
    rfl rfl hTE hInU hG
  have hx := formBotExtraGF_eval_of trPred A B E D Ee F x cEnv (origMetaCode .bot)
    hX rfl formSymCode_bot_of
  rw [← formSatAt_vars_iff_sem trPred cIdx hcd x cEnv A B E D Ee F k .bot rfl rfl hS]
  rw [show ChoraEvalWith M.toUniverseModel trPred
      (origFormSatAtF cIdx (var 5) (var 0) (var 3)) hS x env6 cEnv ↔
    ChoraEvalWith M.toUniverseModel trPred
      (origSatFormBotRhsF (var 5) (var 4) (var 3) (var 2) (var 1) (var 0)) hRw x env6 cEnv from
    hRule A B E D Ee F hG hX hS hRw hg hx]
  rw [origSatFormBotRhsF_eval M.toUniverseModel trPred A B E D Ee F hRw x cEnv]

/-! ## Relation atoms -/ 

private theorem formRelClosed_of_ruleEval {h : ∃ κ : Ordinal.{0}, TI κ}
    {M : LNGNAdmissibleModel.{1}} (hDom : OrigDomModel h M)
    (trPred : HigherObj M.Carrier → HigherObj M.Carrier → Prop) {cd : ℕ}
    (cIdx : ChoraIndex) (hcd : cIdx.toNat < cd)
    (x : HigherObj M.Carrier) (cEnv : Fin cd → MetaClass M.Carrier) (useTheta : Bool)
    (hRule : origSatFormRuleEval M.toUniverseModel trPred cd cIdx
      (origSatFormRelExtraGF.{1} useTheta) origSatFormRelRhsF x cEnv) :
    ∀ k E env, TotalEnvMatches M.toUniverseModel E env →
      (∀ j : ℕ, M.mem (env j) (univCarrier M (origCnf k))) →
      ∀ (i : ℕ) (args : OrigTermList),
        (useTheta = false → hasTheta (.rel i args) = false) →
        (OrigFormSatSem M.toUniverseModel (cEnv ⟨cIdx.toNat, hcd⟩) k
            (.rel i args) E ↔ False) := by
  intro k E env hTE hInU i args hpre
  have v5 : WellScopedChoraTerm 6 (var 5) = true := wellScoped_var (d := 6) (k := 5) (by omega)
  have v4 : WellScopedChoraTerm 6 (var 4) = true := wellScoped_var (d := 6) (k := 4) (by omega)
  have v3 : WellScopedChoraTerm 6 (var 3) = true := wellScoped_var (d := 6) (k := 3) (by omega)
  have v2 : WellScopedChoraTerm 6 (var 2) = true := wellScoped_var (d := 6) (k := 2) (by omega)
  have v1 : WellScopedChoraTerm 6 (var 1) = true := wellScoped_var (d := 6) (k := 1) (by omega)
  have v0 : WellScopedChoraTerm 6 (var 0) = true := wellScoped_var (d := 6) (by omega)
  let A := baseObj M.toUniverseModel (M.natEmbed k)
  let B := baseObj M.toUniverseModel (univCarrier M (origCnf k))
  let D := baseObj M.toUniverseModel (M.natEmbed (origSyntaxListCode args))
  let Ee := baseObj M.toUniverseModel (M.natEmbed 0)
  let F := baseObj M.toUniverseModel (M.natEmbed (origMetaCode (.rel i args)))
  let env6 : Fin 6 → HigherObj M.Carrier :=
    origRuleEnv A B E D Ee F Fin.elim0
  have hG : WellScopedChora 6 cd
      (origSatDomGuardOrigF (var 5) (var 4) (var 3)) = true :=
    wellScopedChora_mono_cd (Nat.zero_le cd)
      (origSatDomGuardOrigF_wellScoped v5 v4 v3)
  have hX := origSatFormRelExtraGF_wellScoped (useTheta := useTheta) (d := 6) (cd := cd) v5 v4 v3 v2 v1 v0
  have hS := origFormSatAtF_wellScoped (d := 6) (cd := cd) hcd v5 v0 v3
  have hRw := origSatFormRelRhsF_wellScoped (cd := cd) v5 v4 v3 v2 v1 v0
  have hg := origSatDomGuard_vars_eval_of hDom trPred cIdx hcd x cEnv A B E D Ee F k env
    rfl rfl hTE hInU hG
  have hpre' : useTheta = false → hasThetaTermList args = false := fun hb => by
    have hp := hpre hb
    simpa [hasTheta] using hp
  have hx := formRelExtraGF_eval_of trPred useTheta A B E D Ee F x cEnv
    (origSyntaxListCode args) (origMetaCode (.rel i args)) hX rfl rfl
    (formRelCode_of useTheta i args hpre')
  rw [← formSatAt_vars_iff_sem trPred cIdx hcd x cEnv A B E D Ee F k (.rel i args) rfl rfl hS]
  rw [show ChoraEvalWith M.toUniverseModel trPred
      (origFormSatAtF cIdx (var 5) (var 0) (var 3)) hS x env6 cEnv ↔
    ChoraEvalWith M.toUniverseModel trPred
      (origSatFormRelRhsF (var 5) (var 4) (var 3) (var 2) (var 1) (var 0)) hRw x env6 cEnv from
    hRule A B E D Ee F hG hX hS hRw hg hx]
  rw [origSatFormRelRhsF_eval M.toUniverseModel trPred A B E D Ee F hRw x cEnv]

/-! ## Membership formulas -/ 

private theorem formMemClosed_of_ruleEval {h : ∃ κ : Ordinal.{0}, TI κ}
    {M : LNGNAdmissibleModel.{1}} (hDom : OrigDomModel h M)
    (trPred : HigherObj M.Carrier → HigherObj M.Carrier → Prop) {cd : ℕ}
    (cIdx : ChoraIndex) (hcd : cIdx.toNat < cd)
    (x : HigherObj M.Carrier) (cEnv : Fin cd → MetaClass M.Carrier) (useTheta : Bool)
    (hRule : origSatFormRuleEval M.toUniverseModel trPred cd cIdx
      (origSatFormMemExtraGF.{1} useTheta) (origSatFormMemRhsF cIdx) x cEnv) :
    ∀ k E env, TotalEnvMatches M.toUniverseModel E env →
      (∀ j : ℕ, M.mem (env j) (univCarrier M (origCnf k))) →
      ∀ (t₁ t₂ : OrigTerm),
        (useTheta = false → hasTheta (.mem t₁ t₂) = false) →
        (OrigFormSatSem M.toUniverseModel (cEnv ⟨cIdx.toNat, hcd⟩) k
            (.mem t₁ t₂) E ↔
          ∃ v₁ v₂ : M.Carrier,
            OrigTermSatSem M.toUniverseModel (cEnv ⟨cIdx.toNat, hcd⟩) k t₁ v₁ E ∧
              OrigTermSatSem M.toUniverseModel (cEnv ⟨cIdx.toNat, hcd⟩) k t₂ v₂ E ∧
                M.mem v₁ v₂) := by
  intro k E env hTE hInU t₁ t₂ hpre
  have v5 : WellScopedChoraTerm 6 (var 5) = true := wellScoped_var (d := 6) (k := 5) (by omega)
  have v4 : WellScopedChoraTerm 6 (var 4) = true := wellScoped_var (d := 6) (k := 4) (by omega)
  have v3 : WellScopedChoraTerm 6 (var 3) = true := wellScoped_var (d := 6) (k := 3) (by omega)
  have v2 : WellScopedChoraTerm 6 (var 2) = true := wellScoped_var (d := 6) (k := 2) (by omega)
  have v1 : WellScopedChoraTerm 6 (var 1) = true := wellScoped_var (d := 6) (k := 1) (by omega)
  have v0 : WellScopedChoraTerm 6 (var 0) = true := wellScoped_var (d := 6) (by omega)
  let A := baseObj M.toUniverseModel (M.natEmbed k)
  let B := baseObj M.toUniverseModel (univCarrier M (origCnf k))
  let D := baseObj M.toUniverseModel (M.natEmbed (origTermCode t₁))
  let Ee := baseObj M.toUniverseModel (M.natEmbed (origTermCode t₂))
  let F := baseObj M.toUniverseModel (M.natEmbed (origMetaCode (.mem t₁ t₂)))
  let env6 : Fin 6 → HigherObj M.Carrier :=
    origRuleEnv A B E D Ee F Fin.elim0
  have hG : WellScopedChora 6 cd
      (origSatDomGuardOrigF (var 5) (var 4) (var 3)) = true :=
    wellScopedChora_mono_cd (Nat.zero_le cd)
      (origSatDomGuardOrigF_wellScoped v5 v4 v3)
  have hX := origSatFormMemExtraGF_wellScoped (useTheta := useTheta) (d := 6) (cd := cd)
    v5 v4 v3 v2 v1 v0
  have hS := origFormSatAtF_wellScoped (d := 6) (cd := cd) hcd v5 v0 v3
  have hRw := origSatFormMemRhsF_wellScoped hcd (d := 6) (cd := cd) v5 v4 v3 v2 v1 v0
  have hg := origSatDomGuard_vars_eval_of hDom trPred cIdx hcd x cEnv A B E D Ee F k env
    rfl rfl hTE hInU hG
  have hpre1 : useTheta = false → hasThetaTerm t₁ = false := fun hb => by
    have hp := hpre hb
    exact (Bool.or_eq_false_iff.mp (by simpa [hasTheta] using hp)).1
  have hpre2 : useTheta = false → hasThetaTerm t₂ = false := fun hb => by
    have hp := hpre hb
    exact (Bool.or_eq_false_iff.mp (by simpa [hasTheta] using hp)).2
  have hx := formMemExtraGF_eval_of trPred useTheta A B E D Ee F x cEnv
    (origTermCode t₁) (origTermCode t₂) (origMetaCode (.mem t₁ t₂)) hX rfl rfl rfl
    (formSyntaxChildCode_term_of hpre1) (formSyntaxChildCode_term_of hpre2)
    (formBinCode_mem_of t₁ t₂)
  rw [← formSatAt_vars_iff_sem trPred cIdx hcd x cEnv A B E D Ee F k (.mem t₁ t₂) rfl rfl hS]
  rw [show ChoraEvalWith M.toUniverseModel trPred
      (origFormSatAtF cIdx (var 5) (var 0) (var 3)) hS x env6 cEnv ↔
    ChoraEvalWith M.toUniverseModel trPred
      (origSatFormMemRhsF cIdx (var 5) (var 4) (var 3) (var 2) (var 1) (var 0)) hRw x env6 cEnv from
    hRule A B E D Ee F hG hX hS hRw hg hx]
  rw [formMemRhs_eval_iff trPred cIdx hcd x cEnv A B E D Ee F k t₁ t₂ rfl rfl rfl hRw]

/-! ## Negation -/ 

private theorem formNegClosed_of_ruleEval {h : ∃ κ : Ordinal.{0}, TI κ}
    {M : LNGNAdmissibleModel.{1}} (hDom : OrigDomModel h M)
    (trPred : HigherObj M.Carrier → HigherObj M.Carrier → Prop) {cd : ℕ}
    (cIdx : ChoraIndex) (hcd : cIdx.toNat < cd)
    (x : HigherObj M.Carrier) (cEnv : Fin cd → MetaClass M.Carrier) (useTheta : Bool)
    (hRule : origSatFormRuleEval M.toUniverseModel trPred cd cIdx
      (origSatFormNegExtraGF.{1} useTheta) (origSatFormNegRhsF cIdx) x cEnv) :
    ∀ k E env, TotalEnvMatches M.toUniverseModel E env →
      (∀ j : ℕ, M.mem (env j) (univCarrier M (origCnf k))) →
      ∀ (P : OrigFormula),
        (useTheta = false → hasTheta (.neg P) = false) →
        (OrigFormSatSem M.toUniverseModel (cEnv ⟨cIdx.toNat, hcd⟩) k
            (.neg P) E ↔
          ¬ OrigFormSatSem M.toUniverseModel (cEnv ⟨cIdx.toNat, hcd⟩) k P E) := by
  intro k E env hTE hInU P hpre
  have v5 : WellScopedChoraTerm 6 (var 5) = true := wellScoped_var (d := 6) (k := 5) (by omega)
  have v4 : WellScopedChoraTerm 6 (var 4) = true := wellScoped_var (d := 6) (k := 4) (by omega)
  have v3 : WellScopedChoraTerm 6 (var 3) = true := wellScoped_var (d := 6) (k := 3) (by omega)
  have v2 : WellScopedChoraTerm 6 (var 2) = true := wellScoped_var (d := 6) (k := 2) (by omega)
  have v1 : WellScopedChoraTerm 6 (var 1) = true := wellScoped_var (d := 6) (k := 1) (by omega)
  have v0 : WellScopedChoraTerm 6 (var 0) = true := wellScoped_var (d := 6) (by omega)
  let A := baseObj M.toUniverseModel (M.natEmbed k)
  let B := baseObj M.toUniverseModel (univCarrier M (origCnf k))
  let D := baseObj M.toUniverseModel (M.natEmbed (origMetaCode P))
  let Ee := baseObj M.toUniverseModel (M.natEmbed 0)
  let F := baseObj M.toUniverseModel (M.natEmbed (origMetaCode (.neg P)))
  let env6 : Fin 6 → HigherObj M.Carrier :=
    origRuleEnv A B E D Ee F Fin.elim0
  have hG : WellScopedChora 6 cd
      (origSatDomGuardOrigF (var 5) (var 4) (var 3)) = true :=
    wellScopedChora_mono_cd (Nat.zero_le cd)
      (origSatDomGuardOrigF_wellScoped v5 v4 v3)
  have hX := origSatFormNegExtraGF_wellScoped (useTheta := useTheta) (d := 6) (cd := cd)
    v5 v4 v3 v2 v1 v0
  have hS := origFormSatAtF_wellScoped (d := 6) (cd := cd) hcd v5 v0 v3
  have hRw := origSatFormNegRhsF_wellScoped hcd (d := 6) (cd := cd) v5 v4 v3 v2 v1 v0
  have hg := origSatDomGuard_vars_eval_of hDom trPred cIdx hcd x cEnv A B E D Ee F k env
    rfl rfl hTE hInU hG
  have hpreP : useTheta = false → hasTheta P = false := fun hb => by
    have hp := hpre hb
    simpa [hasTheta] using hp
  have hx := formNegExtraGF_eval_of trPred useTheta A B E D Ee F x cEnv
    (origMetaCode P) (origMetaCode (.neg P)) hX rfl rfl
    (formSyntaxChildCode_form_of hpreP) (formNegCode_of P)
  rw [← formSatAt_vars_iff_sem trPred cIdx hcd x cEnv A B E D Ee F k (.neg P) rfl rfl hS]
  rw [show ChoraEvalWith M.toUniverseModel trPred
      (origFormSatAtF cIdx (var 5) (var 0) (var 3)) hS x env6 cEnv ↔
    ChoraEvalWith M.toUniverseModel trPred
      (origSatFormNegRhsF cIdx (var 5) (var 4) (var 3) (var 2) (var 1) (var 0)) hRw x env6 cEnv from
    hRule A B E D Ee F hG hX hS hRw hg hx]
  rw [formNegRhs_eval_iff trPred cIdx hcd x cEnv A B E D Ee F k P rfl rfl hRw]

/-! ## Implication -/ 

private theorem formImpClosed_of_ruleEval {h : ∃ κ : Ordinal.{0}, TI κ}
    {M : LNGNAdmissibleModel.{1}} (hDom : OrigDomModel h M)
    (trPred : HigherObj M.Carrier → HigherObj M.Carrier → Prop) {cd : ℕ}
    (cIdx : ChoraIndex) (hcd : cIdx.toNat < cd)
    (x : HigherObj M.Carrier) (cEnv : Fin cd → MetaClass M.Carrier) (useTheta : Bool)
    (hRule : origSatFormRuleEval M.toUniverseModel trPred cd cIdx
      (origSatFormImpExtraGF.{1} useTheta) (origSatFormImpRhsF cIdx) x cEnv) :
    ∀ k E env, TotalEnvMatches M.toUniverseModel E env →
      (∀ j : ℕ, M.mem (env j) (univCarrier M (origCnf k))) →
      ∀ (P Q : OrigFormula),
        (useTheta = false → hasTheta (.imp P Q) = false) →
        (OrigFormSatSem M.toUniverseModel (cEnv ⟨cIdx.toNat, hcd⟩) k
            (.imp P Q) E ↔
          (OrigFormSatSem M.toUniverseModel (cEnv ⟨cIdx.toNat, hcd⟩) k P E →
            OrigFormSatSem M.toUniverseModel (cEnv ⟨cIdx.toNat, hcd⟩) k Q E)) := by
  intro k E env hTE hInU P Q hpre
  have v5 : WellScopedChoraTerm 6 (var 5) = true := wellScoped_var (d := 6) (k := 5) (by omega)
  have v4 : WellScopedChoraTerm 6 (var 4) = true := wellScoped_var (d := 6) (k := 4) (by omega)
  have v3 : WellScopedChoraTerm 6 (var 3) = true := wellScoped_var (d := 6) (k := 3) (by omega)
  have v2 : WellScopedChoraTerm 6 (var 2) = true := wellScoped_var (d := 6) (k := 2) (by omega)
  have v1 : WellScopedChoraTerm 6 (var 1) = true := wellScoped_var (d := 6) (k := 1) (by omega)
  have v0 : WellScopedChoraTerm 6 (var 0) = true := wellScoped_var (d := 6) (by omega)
  let A := baseObj M.toUniverseModel (M.natEmbed k)
  let B := baseObj M.toUniverseModel (univCarrier M (origCnf k))
  let D := baseObj M.toUniverseModel (M.natEmbed (origMetaCode P))
  let Ee := baseObj M.toUniverseModel (M.natEmbed (origMetaCode Q))
  let F := baseObj M.toUniverseModel (M.natEmbed (origMetaCode (.imp P Q)))
  let env6 : Fin 6 → HigherObj M.Carrier :=
    origRuleEnv A B E D Ee F Fin.elim0
  have hG : WellScopedChora 6 cd
      (origSatDomGuardOrigF (var 5) (var 4) (var 3)) = true :=
    wellScopedChora_mono_cd (Nat.zero_le cd)
      (origSatDomGuardOrigF_wellScoped v5 v4 v3)
  have hX := origSatFormImpExtraGF_wellScoped (useTheta := useTheta) (d := 6) (cd := cd)
    v5 v4 v3 v2 v1 v0
  have hS := origFormSatAtF_wellScoped (d := 6) (cd := cd) hcd v5 v0 v3
  have hRw := origSatFormImpRhsF_wellScoped hcd (d := 6) (cd := cd) v5 v4 v3 v2 v1 v0
  have hg := origSatDomGuard_vars_eval_of hDom trPred cIdx hcd x cEnv A B E D Ee F k env
    rfl rfl hTE hInU hG
  have hpreP : useTheta = false → hasTheta P = false := fun hb => by
    have hp := hpre hb
    exact (Bool.or_eq_false_iff.mp (by simpa [hasTheta] using hp)).1
  have hpreQ : useTheta = false → hasTheta Q = false := fun hb => by
    have hp := hpre hb
    exact (Bool.or_eq_false_iff.mp (by simpa [hasTheta] using hp)).2
  have hx := formImpExtraGF_eval_of trPred useTheta A B E D Ee F x cEnv
    (origMetaCode P) (origMetaCode Q) (origMetaCode (.imp P Q)) hX rfl rfl rfl
    (formSyntaxChildCode_form_of hpreP) (formSyntaxChildCode_form_of hpreQ)
    (formBinCode_imp_of P Q)
  rw [← formSatAt_vars_iff_sem trPred cIdx hcd x cEnv A B E D Ee F k (.imp P Q) rfl rfl hS]
  rw [show ChoraEvalWith M.toUniverseModel trPred
      (origFormSatAtF cIdx (var 5) (var 0) (var 3)) hS x env6 cEnv ↔
    ChoraEvalWith M.toUniverseModel trPred
      (origSatFormImpRhsF cIdx (var 5) (var 4) (var 3) (var 2) (var 1) (var 0)) hRw x env6 cEnv from
    hRule A B E D Ee F hG hX hS hRw hg hx]
  rw [formImpRhs_eval_iff trPred cIdx hcd x cEnv A B E D Ee F k P Q rfl rfl rfl hRw]

/-! ## Existential formulas -/ 

private theorem formExClosed_of_ruleEval {h : ∃ κ : Ordinal.{0}, TI κ}
    {M : LNGNAdmissibleModel.{1}} (hDom : OrigDomModel h M)
    (trPred : HigherObj M.Carrier → HigherObj M.Carrier → Prop) {cd : ℕ}
    (cIdx : ChoraIndex) (hcd : cIdx.toNat < cd)
    (x : HigherObj M.Carrier) (cEnv : Fin cd → MetaClass M.Carrier) (useTheta : Bool)
    (hRule : origSatFormRuleEval M.toUniverseModel trPred cd cIdx
      (origSatFormExExtraGF.{1} useTheta) (origSatFormExRhsF cIdx) x cEnv) :
    ∀ k E env, TotalEnvMatches M.toUniverseModel E env →
      (∀ j : ℕ, M.mem (env j) (univCarrier M (origCnf k))) →
      ∀ (i : ℕ) (P : OrigFormula),
        (useTheta = false → hasTheta (.ex i P) = false) →
        (OrigFormSatSem M.toUniverseModel (cEnv ⟨cIdx.toNat, hcd⟩) k
            (.ex i P) E ↔
          ∃ y : M.Carrier, M.mem y (univCarrier M (origCnf k)) ∧
            ∃ E' : HigherObj M.Carrier,
              TotalEnvMatches M.toUniverseModel E' (Function.update env i y) ∧
                OrigFormSatSem M.toUniverseModel (cEnv ⟨cIdx.toNat, hcd⟩) k P E') := by
  intro k E env hTE hInU i P hpre
  have v5 : WellScopedChoraTerm 6 (var 5) = true := wellScoped_var (d := 6) (k := 5) (by omega)
  have v4 : WellScopedChoraTerm 6 (var 4) = true := wellScoped_var (d := 6) (k := 4) (by omega)
  have v3 : WellScopedChoraTerm 6 (var 3) = true := wellScoped_var (d := 6) (k := 3) (by omega)
  have v2 : WellScopedChoraTerm 6 (var 2) = true := wellScoped_var (d := 6) (k := 2) (by omega)
  have v1 : WellScopedChoraTerm 6 (var 1) = true := wellScoped_var (d := 6) (k := 1) (by omega)
  have v0 : WellScopedChoraTerm 6 (var 0) = true := wellScoped_var (d := 6) (by omega)
  let A := baseObj M.toUniverseModel (M.natEmbed k)
  let K := univCarrier M (origCnf k)
  let B := baseObj M.toUniverseModel K
  let D := baseObj M.toUniverseModel (M.natEmbed i)
  let Ee := baseObj M.toUniverseModel (M.natEmbed (origMetaCode P))
  let F := baseObj M.toUniverseModel (M.natEmbed (origMetaCode (.ex i P)))
  let env6 : Fin 6 → HigherObj M.Carrier :=
    origRuleEnv A B E D Ee F Fin.elim0
  have hG : WellScopedChora 6 cd
      (origSatDomGuardOrigF (var 5) (var 4) (var 3)) = true :=
    wellScopedChora_mono_cd (Nat.zero_le cd)
      (origSatDomGuardOrigF_wellScoped v5 v4 v3)
  have hX := origSatFormExExtraGF_wellScoped (useTheta := useTheta) (d := 6) (cd := cd)
    v5 v4 v3 v2 v1 v0
  have hS := origFormSatAtF_wellScoped (d := 6) (cd := cd) hcd v5 v0 v3
  have hRw := origSatFormExRhsF_wellScoped hcd (d := 6) (cd := cd) v5 v4 v3 v2 v1 v0
  have hg := origSatDomGuard_vars_eval_of hDom trPred cIdx hcd x cEnv A B E D Ee F k env
    rfl rfl hTE hInU hG
  have hpreP : useTheta = false → hasTheta P = false := fun hb => by
    have hp := hpre hb
    simpa [hasTheta] using hp
  have hx := formExExtraGF_eval_of trPred useTheta A B E D Ee F x cEnv
    i (origMetaCode P) (origMetaCode (.ex i P)) hX rfl rfl rfl
    (formSyntaxChildCode_form_of hpreP) (formExCode_of i P)
  rw [← formSatAt_vars_iff_sem trPred cIdx hcd x cEnv A B E D Ee F k (.ex i P) rfl rfl hS]
  rw [show ChoraEvalWith M.toUniverseModel trPred
      (origFormSatAtF cIdx (var 5) (var 0) (var 3)) hS x env6 cEnv ↔
    ChoraEvalWith M.toUniverseModel trPred
      (origSatFormExRhsF cIdx (var 5) (var 4) (var 3) (var 2) (var 1) (var 0)) hRw x env6 cEnv from
    hRule A B E D Ee F hG hX hS hRw hg hx]
  rw [formExRhs_eval_iff trPred cIdx hcd x cEnv A B E D Ee F K k i (origMetaCode P)
    i P env rfl rfl rfl rfl rfl rfl hTE hRw]

/-! ## Assembling the six formula clauses -/ 

theorem origSatFormClosedInU_of_local {h : ∃ κ : Ordinal.{0}, TI κ}
    {M : LNGNAdmissibleModel.{1}} (hDom : OrigDomModel h M)
    (trPred : HigherObj M.Carrier → HigherObj M.Carrier → Prop) {cd : ℕ}
    (cIdx : ChoraIndex) (hcd : cIdx.toNat < cd)
    (x : HigherObj M.Carrier) (cEnv : Fin cd → MetaClass M.Carrier) (useTheta : Bool)
    (hLocal : OrigSatFormClosedAtLocal M.toUniverseModel trPred cd useTheta cIdx x cEnv) :
    OrigSatFormClosedInU hDom useTheta (cEnv ⟨cIdx.toNat, hcd⟩) := by
  unfold OrigSatFormClosedAtLocal at hLocal
  rcases hLocal with ⟨hb, hm, hr, hn, hi, he⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact formBotClosed_of_ruleEval hDom trPred cIdx hcd x cEnv hb
  · exact formMemClosed_of_ruleEval hDom trPred cIdx hcd x cEnv useTheta hm
  · exact formRelClosed_of_ruleEval hDom trPred cIdx hcd x cEnv useTheta hr
  · exact formNegClosed_of_ruleEval hDom trPred cIdx hcd x cEnv useTheta hn
  · exact formImpClosed_of_ruleEval hDom trPred cIdx hcd x cEnv useTheta hi
  · exact formExClosed_of_ruleEval hDom trPred cIdx hcd x cEnv useTheta he
