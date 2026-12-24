/-
Copyright (c) 2026 Project Chora. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Project Chora
-/
module
public import Chora.OrigSatFormEvalF
public import Chora.OrigSatClosedCore
/-!
# Atom-level evaluation of the closure formula

`OrigSatClosedLocal` is the conjunction of the atom-level rule evaluations for
the term and formula clauses.  `origSatClosedF_eval_false_local` and
`origSatClosedF_eval_true_local` evaluate `origSatClosedF` to this predicate.
-/
set_option linter.style.longLine false
set_option linter.unusedSimpArgs false
set_option linter.style.multiGoal false
set_option linter.style.numericProjections false
set_option linter.longDeclaration false
set_option linter.unusedVariables false
@[expose] public section

universe u

private theorem andF_eval_canon_simp (M : UniverseModel.{u})
    (trPred : HigherObj M.Carrier → HigherObj M.Carrier → Prop) {d cd : ℕ}
    (φ ψ : ChoraFormula) (h : WellScopedChora d cd (andF φ ψ) = true)
    (x : HigherObj M.Carrier) (env : Fin d → HigherObj M.Carrier)
    (cEnv : Fin cd → MetaClass M.Carrier) :
    ChoraEvalWith M trPred (andF φ ψ) h x env cEnv ↔
      (ChoraEvalWith M trPred φ (wf_andF_left h) x env cEnv ∧
        ChoraEvalWith M trPred ψ (wf_andF_right h) x env cEnv) :=
  andF_eval_canon M trPred φ ψ h (wf_andF_left h) (wf_andF_right h) x env cEnv

/-- Atom-level term rules at `useTheta` and `cIdx`. -/
def OrigSatTermClosedAtLocal (M : UniverseModel.{u})
    (trPred : HigherObj M.Carrier → HigherObj M.Carrier → Prop) (cd : ℕ)
    (useTheta : Bool) (cIdx : ChoraIndex) (x : HigherObj M.Carrier)
    (cEnv : Fin cd → MetaClass M.Carrier) : Prop :=
  match useTheta with
  | false =>
      origSatTermRuleEval M trPred cd cIdx origSatTermVarExtraF.{u} origSatTermVarRhsF x cEnv ∧
      origSatTermRuleEval M trPred cd cIdx origSatTermConstExtraF.{u} origSatTermConstRhsF x cEnv ∧
      origSatTermRuleEval M trPred cd cIdx (origSatTermFuncExtraF.{u} false) origSatTermFuncRhsF x cEnv ∧
      origSatTermRuleEval M trPred cd cIdx (origSatTermUnivExtraF.{u} false) (origSatTermUnivRhsF cIdx) x cEnv
  | true =>
      origSatTermRuleEval M trPred cd cIdx origSatTermVarExtraF.{u} origSatTermVarRhsF x cEnv ∧
      origSatTermRuleEval M trPred cd cIdx origSatTermConstExtraF.{u} origSatTermConstRhsF x cEnv ∧
      origSatTermRuleEval M trPred cd cIdx (origSatTermFuncExtraF.{u} true) origSatTermFuncRhsF x cEnv ∧
      origSatTermRuleEval M trPred cd cIdx (origSatTermUnivExtraF.{u} true) (origSatTermUnivRhsF cIdx) x cEnv ∧
      origSatTermRuleEval M trPred cd cIdx origSatTermThetaExtraF.{u} (origSatTermThetaRhsF cIdx) x cEnv

/-- Atom-level formula rules at `useTheta` and `cIdx`. -/
def OrigSatFormClosedAtLocal (M : UniverseModel.{u})
    (trPred : HigherObj M.Carrier → HigherObj M.Carrier → Prop) (cd : ℕ)
    (useTheta : Bool) (cIdx : ChoraIndex) (x : HigherObj M.Carrier)
    (cEnv : Fin cd → MetaClass M.Carrier) : Prop :=
  origSatFormRuleEval M trPred cd cIdx origSatFormBotExtraGF.{u} origSatFormBotRhsF x cEnv ∧
  origSatFormRuleEval M trPred cd cIdx (origSatFormMemExtraGF.{u} useTheta) (origSatFormMemRhsF cIdx) x cEnv ∧
  origSatFormRuleEval M trPred cd cIdx (origSatFormRelExtraGF.{u} useTheta) origSatFormRelRhsF x cEnv ∧
  origSatFormRuleEval M trPred cd cIdx (origSatFormNegExtraGF.{u} useTheta) (origSatFormNegRhsF cIdx) x cEnv ∧
  origSatFormRuleEval M trPred cd cIdx (origSatFormImpExtraGF.{u} useTheta) (origSatFormImpRhsF cIdx) x cEnv ∧
  origSatFormRuleEval M trPred cd cIdx (origSatFormExExtraGF.{u} useTheta) (origSatFormExRhsF cIdx) x cEnv

def OrigSatClosedAtLocal (M : UniverseModel.{u})
    (trPred : HigherObj M.Carrier → HigherObj M.Carrier → Prop) (cd : ℕ)
    (useTheta : Bool) (cIdx : ChoraIndex) (x : HigherObj M.Carrier)
    (cEnv : Fin cd → MetaClass M.Carrier) : Prop :=
  OrigSatTermClosedAtLocal M trPred cd useTheta cIdx x cEnv ∧
    OrigSatFormClosedAtLocal M trPred cd useTheta cIdx x cEnv

/-- Atom-level evaluation predicate of the whole closure formula. -/
def OrigSatClosedLocal (M : UniverseModel.{u})
    (trPred : HigherObj M.Carrier → HigherObj M.Carrier → Prop) (cd : ℕ)
    (useTheta : Bool) (x : HigherObj M.Carrier)
    (cEnv : Fin cd → MetaClass M.Carrier) : Prop :=
  match useTheta with
  | false => OrigSatClosedAtLocal M trPred cd false .z x cEnv
  | true =>
      OrigSatClosedAtLocal M trPred cd true .z x cEnv ∧
      OrigSatClosedAtLocal M trPred cd false (.s .z) x cEnv

theorem origSatTermClosedFAt_false_eval (M : UniverseModel.{u})
    (trPred : HigherObj M.Carrier → HigherObj M.Carrier → Prop) {cd : ℕ}
    (cIdx : ChoraIndex) (hcd : cIdx.toNat < cd)
    (h : WellScopedChora 0 cd (origSatTermClosedFAt.{u} false cIdx) = true)
    (x : HigherObj M.Carrier) (cEnv : Fin cd → MetaClass M.Carrier) :
    ChoraEvalWith M trPred (origSatTermClosedFAt.{u} false cIdx) h x Fin.elim0 cEnv ↔
      OrigSatTermClosedAtLocal M trPred cd false cIdx x cEnv := by
  dsimp only [origSatTermClosedFAt, OrigSatTermClosedAtLocal] at h ⊢
  repeat rw [andF_eval_canon_simp M trPred]
  rw [origSatTermVarRuleF_eval M trPred cIdx hcd,
    origSatTermConstRuleF_eval M trPred cIdx hcd,
    origSatTermFuncRuleF_eval M trPred false cIdx hcd,
    origSatTermUnivRuleF_eval M trPred false cIdx hcd]

theorem origSatTermClosedFAt_true_eval (M : UniverseModel.{u})
    (trPred : HigherObj M.Carrier → HigherObj M.Carrier → Prop) {cd : ℕ}
    (cIdx : ChoraIndex) (hcd : cIdx.toNat < cd)
    (h : WellScopedChora 0 cd (origSatTermClosedFAt.{u} true cIdx) = true)
    (x : HigherObj M.Carrier) (cEnv : Fin cd → MetaClass M.Carrier) :
    ChoraEvalWith M trPred (origSatTermClosedFAt.{u} true cIdx) h x Fin.elim0 cEnv ↔
      OrigSatTermClosedAtLocal M trPred cd true cIdx x cEnv := by
  dsimp only [origSatTermClosedFAt, OrigSatTermClosedAtLocal] at h ⊢
  repeat rw [andF_eval_canon_simp M trPred]
  rw [origSatTermVarRuleF_eval M trPred cIdx hcd,
    origSatTermConstRuleF_eval M trPred cIdx hcd,
    origSatTermFuncRuleF_eval M trPred true cIdx hcd,
    origSatTermUnivRuleF_eval M trPred true cIdx hcd,
    origSatTermThetaRuleF_eval M trPred cIdx hcd]

theorem origSatFormClosedFAt_eval (M : UniverseModel.{u})
    (trPred : HigherObj M.Carrier → HigherObj M.Carrier → Prop) {cd : ℕ}
    (useTheta : Bool) (cIdx : ChoraIndex) (hcd : cIdx.toNat < cd)
    (h : WellScopedChora 0 cd (origSatFormClosedFAt.{u} useTheta cIdx) = true)
    (x : HigherObj M.Carrier) (cEnv : Fin cd → MetaClass M.Carrier) :
    ChoraEvalWith M trPred (origSatFormClosedFAt.{u} useTheta cIdx) h x Fin.elim0 cEnv ↔
      OrigSatFormClosedAtLocal M trPred cd useTheta cIdx x cEnv := by
  cases useTheta with
  | false =>
      dsimp only [origSatFormClosedFAt, OrigSatFormClosedAtLocal] at h ⊢
      repeat rw [andF_eval_canon_simp M trPred]
      rw [origSatFormBotRuleF_eval M trPred cIdx hcd,
        origSatFormMemRuleF_eval M trPred false cIdx hcd,
        origSatFormRelRuleF_eval M trPred false cIdx hcd,
        origSatFormNegRuleF_eval M trPred false cIdx hcd,
        origSatFormImpRuleF_eval M trPred false cIdx hcd,
        origSatFormExRuleF_eval M trPred false cIdx hcd]
  | true =>
      dsimp only [origSatFormClosedFAt, OrigSatFormClosedAtLocal] at h ⊢
      repeat rw [andF_eval_canon_simp M trPred]
      rw [origSatFormBotRuleF_eval M trPred cIdx hcd,
        origSatFormMemRuleF_eval M trPred true cIdx hcd,
        origSatFormRelRuleF_eval M trPred true cIdx hcd,
        origSatFormNegRuleF_eval M trPred true cIdx hcd,
        origSatFormImpRuleF_eval M trPred true cIdx hcd,
        origSatFormExRuleF_eval M trPred true cIdx hcd]

theorem origSatClosedFAt_false_eval (M : UniverseModel.{u})
    (trPred : HigherObj M.Carrier → HigherObj M.Carrier → Prop) {cd : ℕ}
    (cIdx : ChoraIndex) (hcd : cIdx.toNat < cd)
    (h : WellScopedChora 0 cd (origSatClosedFAt.{u} false cIdx) = true)
    (x : HigherObj M.Carrier) (cEnv : Fin cd → MetaClass M.Carrier) :
    ChoraEvalWith M trPred (origSatClosedFAt.{u} false cIdx) h x Fin.elim0 cEnv ↔
      OrigSatClosedAtLocal M trPred cd false cIdx x cEnv := by
  dsimp only [origSatClosedFAt, OrigSatClosedAtLocal] at h ⊢
  rw [andF_eval_canon_simp M trPred]
  rw [origSatTermClosedFAt_false_eval M trPred cIdx hcd,
    origSatFormClosedFAt_eval M trPred false cIdx hcd]

theorem origSatClosedFAt_true_eval (M : UniverseModel.{u})
    (trPred : HigherObj M.Carrier → HigherObj M.Carrier → Prop) {cd : ℕ}
    (cIdx : ChoraIndex) (hcd : cIdx.toNat < cd)
    (h : WellScopedChora 0 cd (origSatClosedFAt.{u} true cIdx) = true)
    (x : HigherObj M.Carrier) (cEnv : Fin cd → MetaClass M.Carrier) :
    ChoraEvalWith M trPred (origSatClosedFAt.{u} true cIdx) h x Fin.elim0 cEnv ↔
      OrigSatClosedAtLocal M trPred cd true cIdx x cEnv := by
  dsimp only [origSatClosedFAt, OrigSatClosedAtLocal] at h ⊢
  rw [andF_eval_canon_simp M trPred]
  rw [origSatTermClosedFAt_true_eval M trPred cIdx hcd,
    origSatFormClosedFAt_eval M trPred true cIdx hcd]

theorem origSatClosedF_eval_false_local (M : UniverseModel.{u})
    (trPred : HigherObj M.Carrier → HigherObj M.Carrier → Prop)
    (h : WellScopedChora 0 1 (origSatClosedF.{u} false) = true)
    (x : HigherObj M.Carrier) (cEnv : Fin 1 → MetaClass M.Carrier) :
    ChoraEvalWith M trPred (origSatClosedF.{u} false) h x Fin.elim0 cEnv ↔
      OrigSatClosedLocal M trPred 1 false x cEnv := by
  dsimp only [origSatClosedF, OrigSatClosedLocal] at h ⊢
  exact origSatClosedFAt_false_eval M trPred .z (by decide) h x cEnv

theorem origSatClosedF_eval_true_local (M : UniverseModel.{u})
    (trPred : HigherObj M.Carrier → HigherObj M.Carrier → Prop)
    (h : WellScopedChora 0 2 (origSatClosedF.{u} true) = true)
    (x : HigherObj M.Carrier) (cEnv : Fin 2 → MetaClass M.Carrier) :
    ChoraEvalWith M trPred (origSatClosedF.{u} true) h x Fin.elim0 cEnv ↔
      OrigSatClosedLocal M trPred 2 true x cEnv := by
  dsimp only [origSatClosedF, OrigSatClosedLocal] at h ⊢
  rw [andF_eval_canon_simp M trPred]
  rw [origSatClosedFAt_true_eval M trPred .z (by decide),
    origSatClosedFAt_false_eval M trPred (.s .z) (by decide)]

/-! ## Canonical record semantics of the satisfaction atoms -/

section CanonSat

variable {h : ∃ κ : Ordinal.{0}, TI κ} {M : LNGNAdmissibleModel.{1}}

/-- At a canonical class index, term satisfaction atom evaluation yields the
term truth predicate, exposing the coded term, level and value. -/
theorem origTermSatAtF_eval_canonical (hDom : OrigDomModel h M) (useTheta : Bool)
    (trPred : HigherObj M.Carrier → HigherObj M.Carrier → Prop) {d cd : ℕ}
    (cIdx : ChoraIndex) (hcd : cIdx.toNat < cd)
    (cnfCode tc val Eterm : ChoraTerm)
    (hcnf : WellScopedChoraTerm d cnfCode = true)
    (htc : WellScopedChoraTerm d tc = true)
    (hval : WellScopedChoraTerm d val = true)
    (hE : WellScopedChoraTerm d Eterm = true)
    (h : WellScopedChora d cd (origTermSatAtF cIdx cnfCode tc val Eterm) = true)
    (x : HigherObj M.Carrier) (env : Fin d → HigherObj M.Carrier)
    (cEnv : Fin cd → MetaClass M.Carrier)
    (hcEnv : cEnv ⟨cIdx.toNat, hcd⟩ = origSatMetaClass hDom useTheta)
    (hEnv1 : (ChoraEvalTerm M.toUniverseModel Eterm hE x env).1 = 1)
    (hEnvL : IsLayer12Like M.toUniverseModel
      (ChoraEvalTerm M.toUniverseModel Eterm hE x env)) :
    ChoraEvalWith M.toUniverseModel trPred
        (origTermSatAtF cIdx cnfCode tc val Eterm) h x env cEnv ↔
      ∃ (cf tcv vv : M.Carrier),
        ChoraEvalTerm M.toUniverseModel cnfCode hcnf x env = baseObj M.toUniverseModel cf ∧
        ChoraEvalTerm M.toUniverseModel tc htc x env = baseObj M.toUniverseModel tcv ∧
        ChoraEvalTerm M.toUniverseModel val hval x env = baseObj M.toUniverseModel vv ∧
        ∃ (k : ℕ) (t : OrigTerm),
          cf = M.natEmbed k ∧ tcv = M.natEmbed (origTermCode t) ∧
          OrigTermTruth hDom useTheta k t vv
            (ChoraEvalTerm M.toUniverseModel Eterm hE x env) := by
  rw [origTermSatAtF_eval M.toUniverseModel trPred cIdx cnfCode tc val Eterm
    hcnf htc hval hE hcd h x env cEnv]
  constructor
  · rintro ⟨cf, tcv, vv, h1, h2, h3, r, hrec, hc⟩
    have hc' : origSatMetaClass hDom useTheta r := by rw [← hcEnv]; exact hc
    have htruth := (exists_rec5_mkSatMetaClass_iff M.toUniverseModel
      (OrigFieldTruth hDom useTheta) (M.natEmbed 0) cf tcv vv (M.natEmbed 0)
      (ChoraEvalTerm M.toUniverseModel Eterm hE x env) hEnv1 hEnvL).1
      ⟨r, hrec, hc'⟩
    unfold OrigFieldTruth at htruth
    rcases htruth with ⟨k, t, _, hk, ht, _, hT⟩ | ⟨k, P, hbad, _⟩
    · exact ⟨cf, tcv, vv, h1, h2, h3, k, t, hk, ht, hT⟩
    · have h01 := M.natEmbed_inj hbad
      omega
  · rintro ⟨cf, tcv, vv, h1, h2, h3, k, t, hk, ht, hT⟩
    have htruth : OrigFieldTruth hDom useTheta (M.natEmbed 0) cf tcv vv
        (M.natEmbed 0) (ChoraEvalTerm M.toUniverseModel Eterm hE x env) :=
      Or.inl ⟨k, t, rfl, hk, ht, rfl, hT⟩
    rcases (exists_rec5_mkSatMetaClass_iff M.toUniverseModel
      (OrigFieldTruth hDom useTheta) (M.natEmbed 0) cf tcv vv (M.natEmbed 0)
      (ChoraEvalTerm M.toUniverseModel Eterm hE x env) hEnv1 hEnvL).2 htruth with
      ⟨r, hrec, hc⟩
    exact ⟨cf, tcv, vv, h1, h2, h3, r, hrec, by rw [hcEnv]; exact hc⟩

/-- At a canonical class index, formula satisfaction atom evaluation yields the
formula truth predicate, exposing the coded formula and level. -/
theorem origFormSatAtF_eval_canonical (hDom : OrigDomModel h M) (useTheta : Bool)
    (trPred : HigherObj M.Carrier → HigherObj M.Carrier → Prop) {d cd : ℕ}
    (cIdx : ChoraIndex) (hcd : cIdx.toNat < cd)
    (cnfCode fc Eterm : ChoraTerm)
    (hcnf : WellScopedChoraTerm d cnfCode = true)
    (hfc : WellScopedChoraTerm d fc = true)
    (hE : WellScopedChoraTerm d Eterm = true)
    (h : WellScopedChora d cd (origFormSatAtF cIdx cnfCode fc Eterm) = true)
    (x : HigherObj M.Carrier) (env : Fin d → HigherObj M.Carrier)
    (cEnv : Fin cd → MetaClass M.Carrier)
    (hcEnv : cEnv ⟨cIdx.toNat, hcd⟩ = origSatMetaClass hDom useTheta)
    (hEnv1 : (ChoraEvalTerm M.toUniverseModel Eterm hE x env).1 = 1)
    (hEnvL : IsLayer12Like M.toUniverseModel
      (ChoraEvalTerm M.toUniverseModel Eterm hE x env)) :
    ChoraEvalWith M.toUniverseModel trPred
        (origFormSatAtF cIdx cnfCode fc Eterm) h x env cEnv ↔
      ∃ (cf fcv : M.Carrier),
        ChoraEvalTerm M.toUniverseModel cnfCode hcnf x env = baseObj M.toUniverseModel cf ∧
        ChoraEvalTerm M.toUniverseModel fc hfc x env = baseObj M.toUniverseModel fcv ∧
        ∃ (k : ℕ) (P : OrigFormula),
          cf = M.natEmbed k ∧ fcv = M.natEmbed (origMetaCode P) ∧
          OrigFormTruth hDom useTheta k P
            (ChoraEvalTerm M.toUniverseModel Eterm hE x env) := by
  rw [origFormSatAtF_eval M.toUniverseModel trPred cIdx cnfCode fc Eterm
    hcnf hfc hE hcd h x env cEnv]
  constructor
  · rintro ⟨cf, fcv, h1, h2, r, hrec, hc⟩
    have hc' : origSatMetaClass hDom useTheta r := by rw [← hcEnv]; exact hc
    have htruth := (exists_rec5_mkSatMetaClass_iff M.toUniverseModel
      (OrigFieldTruth hDom useTheta) (M.natEmbed 1) cf fcv (M.natEmbed 0)
      (M.natEmbed 0) (ChoraEvalTerm M.toUniverseModel Eterm hE x env)
      hEnv1 hEnvL).1 ⟨r, hrec, hc'⟩
    unfold OrigFieldTruth at htruth
    rcases htruth with ⟨k, t, hbad, _⟩ | ⟨k, P, _, hk, htc, _, _, hT⟩
    · have h01 := M.natEmbed_inj hbad
      omega
    · exact ⟨cf, fcv, h1, h2, k, P, hk, htc, hT⟩
  · rintro ⟨cf, fcv, h1, h2, k, P, hk, htc, hT⟩
    have htruth : OrigFieldTruth hDom useTheta (M.natEmbed 1) cf fcv
        (M.natEmbed 0) (M.natEmbed 0)
        (ChoraEvalTerm M.toUniverseModel Eterm hE x env) :=
      Or.inr ⟨k, P, rfl, hk, htc, rfl, rfl, hT⟩
    rcases (exists_rec5_mkSatMetaClass_iff M.toUniverseModel
      (OrigFieldTruth hDom useTheta) (M.natEmbed 1) cf fcv (M.natEmbed 0)
      (M.natEmbed 0) (ChoraEvalTerm M.toUniverseModel Eterm hE x env)
      hEnv1 hEnvL).2 htruth with ⟨r, hrec, hc⟩
    exact ⟨cf, fcv, h1, h2, r, hrec, by rw [hcEnv]; exact hc⟩

end CanonSat
