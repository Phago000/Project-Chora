/-
Copyright (c) 2026 Project Chora. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Project Chora
-/
module
public import Chora.OrigSatClosedBridgeForm
public import Chora.OrigSatTermBodyEval
/-!
# Canonical evaluation of the six formula clauses

Each formula rule is evaluated at a canonical satisfaction class.  The guarded
extensions are peeled to their numeric guards and to the unguarded extension,
whose evaluation is given by Worker 1's code-shape lemmas; the shapes are then
decoded to exact meta-codes and matched against the right-hand sides.
-/
set_option linter.style.longLine false
set_option linter.unusedSimpArgs false
set_option linter.style.multiGoal false
set_option linter.style.numericProjections false
set_option linter.longDeclaration false
set_option linter.unusedVariables false
@[expose] public section

universe u

private theorem envUpdateSem_of_matches {M : UniverseModel.{u}} {E E' : HigherObj M.Carrier}
    {env : ℕ → M.Carrier} {i : ℕ} {y : M.Carrier}
    (hE : TotalEnvMatches M E env) (hTE' : TotalEnvMatches M E' (Function.update env i y)) :
    EnvUpdateSem M E i y E' := by
  intro k z
  rw [hTE'.2.2 k z, hE.2.2 k z]
  by_cases hki : k = i
  · subst hki; simp [Function.update]
  · simp [Function.update, hki]

theorem origSatFormBotRuleEval_canon {h : ∃ κ : Ordinal.{0}, TI κ}
    {M : LNGNAdmissibleModel.{1}}
    (hDom : OrigDomModel h M) (useTheta : Bool)
    (trPred : HigherObj M.Carrier → HigherObj M.Carrier → Prop) {cd : ℕ}
    (cIdx : ChoraIndex) (hcd : cIdx.toNat < cd)
    (x : HigherObj M.Carrier) (cEnv : Fin cd → MetaClass M.Carrier)
    (hcEnv : cEnv ⟨cIdx.toNat, hcd⟩ = origSatMetaClass hDom useTheta) :
    origSatFormRuleEval M.toUniverseModel trPred cd cIdx
      origSatFormBotExtraGF.{1} origSatFormBotRhsF x cEnv := by
  intro A B C D E F hG hX hS hR hg hx
  rcases origSatFormGuard_unpack hDom trPred cIdx hcd A B C D E F hG x cEnv hg with
    ⟨k, env, hA, hB, hC1, hCL, hTE, hmem⟩
  let env6 : Fin 6 → HigherObj M.Carrier := origRuleEnv A B C D E F Fin.elim0
  have v0 : WellScopedChoraTerm 6 (var 0) = true := wellScoped_var (d := 6) (by omega)
  have hx1 := (andF_eval_canon M.toUniverseModel trPred _ _ hX (wf_andF_left hX)
    (wf_andF_right hX) x env6 cEnv).1 hx
  rcases (origStdNatF_eval_cd M.toUniverseModel trPred (var 0) (wf_andF_left hX) v0
    x env6 cEnv).1 hx1.1 with ⟨fv, hfv⟩
  have hF : F = baseObj M.toUniverseModel (M.toUniverseModel.natEmbed fv) :=
    (formEval_var0_ruleEnv M.toUniverseModel A B C D E F x v0).symm.trans hfv
  have hshape := (origSatFormBotExtraF_eval M.toUniverseModel trPred A B C D E F fv hF
    (wf_andF_right hX) x cEnv).1 hx1.2
  have hfvEq : fv = origMetaCode .bot := formSymCode_bot hshape
  rw [origSatFormBotRhsF_eval M.toUniverseModel trPred A B C D E F hR x cEnv]
  constructor
  · intro hsat
    rcases (origFormSatAt_canon_iff hDom useTheta trPred cIdx hcd A B C D E F k fv
      hA hF hC1 hCL hS x cEnv hcEnv).1 hsat with ⟨P, hP, hT⟩
    have hPeq : P = .bot := origMetaCode_injective (hP.symm.trans hfvEq)
    subst hPeq
    exact (origFormTruth_bot_iff hDom useTheta k C env hTE).1 hT
  · intro hfalse
    exact hfalse.elim

theorem origSatFormRelRuleEval_canon {h : ∃ κ : Ordinal.{0}, TI κ}
    {M : LNGNAdmissibleModel.{1}}
    (hDom : OrigDomModel h M) (useTheta : Bool)
    (trPred : HigherObj M.Carrier → HigherObj M.Carrier → Prop) {cd : ℕ}
    (cIdx : ChoraIndex) (hcd : cIdx.toNat < cd)
    (x : HigherObj M.Carrier) (cEnv : Fin cd → MetaClass M.Carrier)
    (hcEnv : cEnv ⟨cIdx.toNat, hcd⟩ = origSatMetaClass hDom useTheta) :
    origSatFormRuleEval M.toUniverseModel trPred cd cIdx
      (origSatFormRelExtraGF.{1} useTheta) origSatFormRelRhsF x cEnv := by
  intro A B C D E F hG hX hS hR hg hx
  rcases origSatFormGuard_unpack hDom trPred cIdx hcd A B C D E F hG x cEnv hg with
    ⟨k, env, hA, hB, hC1, hCL, hTE, hmem⟩
  let env6 : Fin 6 → HigherObj M.Carrier := origRuleEnv A B C D E F Fin.elim0
  have v0 : WellScopedChoraTerm 6 (var 0) = true := wellScoped_var (d := 6) (by omega)
  have v2 : WellScopedChoraTerm 6 (var 2) = true := wellScoped_var (d := 6) (k := 2) (by omega)
  have hrest1 := wf_andF_right hX
  have hx1 := (andF_eval_canon M.toUniverseModel trPred _ _ hX (wf_andF_left hX)
    hrest1 x env6 cEnv).1 hx
  rcases (origStdNatF_eval_cd M.toUniverseModel trPred (var 2) (wf_andF_left hX) v2
    x env6 cEnv).1 hx1.1 with ⟨dv, hdv⟩
  have hx2 := (andF_eval_canon M.toUniverseModel trPred _ _ hrest1 (wf_andF_left hrest1)
    (wf_andF_right hrest1) x env6 cEnv).1 hx1.2
  rcases (origStdNatF_eval_cd M.toUniverseModel trPred (var 0) (wf_andF_left hrest1) v0
    x env6 cEnv).1 hx2.1 with ⟨fv, hfv⟩
  have hD : D = baseObj M.toUniverseModel (M.toUniverseModel.natEmbed dv) :=
    (formEval_var2_ruleEnv M.toUniverseModel A B C D E F x v2).symm.trans hdv
  have hF : F = baseObj M.toUniverseModel (M.toUniverseModel.natEmbed fv) :=
    (formEval_var0_ruleEnv M.toUniverseModel A B C D E F x v0).symm.trans hfv
  have hshape := (origSatFormRelExtraF_eval M.toUniverseModel trPred useTheta A B C D E F
    dv fv hD hF (wf_andF_right hrest1) x cEnv).1 hx2.2
  rcases formRelCode_eq hshape with ⟨rn, ts, hθ, hfvEq⟩
  rw [origSatFormRelRhsF_eval M.toUniverseModel trPred A B C D E F hR x cEnv]
  constructor
  · intro hsat
    rcases (origFormSatAt_canon_iff hDom useTheta trPred cIdx hcd A B C D E F k fv
      hA hF hC1 hCL hS x cEnv hcEnv).1 hsat with ⟨P, hP, hT⟩
    have hPeq : P = .rel rn ts := origMetaCode_injective (hP.symm.trans hfvEq)
    subst hPeq
    exact (origFormTruth_rel_iff hDom useTheta k rn ts C env hTE).1 hT
  · intro hfalse
    exact hfalse.elim

theorem origSatFormMemRuleEval_canon {h : ∃ κ : Ordinal.{0}, TI κ}
    {M : LNGNAdmissibleModel.{1}}
    (hDom : OrigDomModel h M) (useTheta : Bool)
    (trPred : HigherObj M.Carrier → HigherObj M.Carrier → Prop) {cd : ℕ}
    (cIdx : ChoraIndex) (hcd : cIdx.toNat < cd)
    (x : HigherObj M.Carrier) (cEnv : Fin cd → MetaClass M.Carrier)
    (hcEnv : cEnv ⟨cIdx.toNat, hcd⟩ = origSatMetaClass hDom useTheta) :
    origSatFormRuleEval M.toUniverseModel trPred cd cIdx
      (origSatFormMemExtraGF.{1} useTheta) (origSatFormMemRhsF cIdx) x cEnv := by
  intro A B C D E F hG hX hS hR hg hx
  rcases origSatFormGuard_unpack hDom trPred cIdx hcd A B C D E F hG x cEnv hg with
    ⟨k, env, hA, hB, hC1, hCL, hTE, hmem⟩
  let env6 : Fin 6 → HigherObj M.Carrier := origRuleEnv A B C D E F Fin.elim0
  have v0 : WellScopedChoraTerm 6 (var 0) = true := wellScoped_var (d := 6) (by omega)
  have v1 : WellScopedChoraTerm 6 (var 1) = true := wellScoped_var (d := 6) (k := 1) (by omega)
  have v2 : WellScopedChoraTerm 6 (var 2) = true := wellScoped_var (d := 6) (k := 2) (by omega)
  have hrest1 := wf_andF_right hX
  have hrest2 := wf_andF_right hrest1
  have holdW := wf_andF_right hrest2
  have hx1 := (andF_eval_canon M.toUniverseModel trPred _ _ hX (wf_andF_left hX)
    hrest1 x env6 cEnv).1 hx
  rcases (origStdNatF_eval_cd M.toUniverseModel trPred (var 2) (wf_andF_left hX) v2
    x env6 cEnv).1 hx1.1 with ⟨dv, hdv⟩
  have hx2 := (andF_eval_canon M.toUniverseModel trPred _ _ hrest1 (wf_andF_left hrest1)
    hrest2 x env6 cEnv).1 hx1.2
  rcases (origStdNatF_eval_cd M.toUniverseModel trPred (var 1) (wf_andF_left hrest1) v1
    x env6 cEnv).1 hx2.1 with ⟨ev, hev⟩
  have hx3 := (andF_eval_canon M.toUniverseModel trPred _ _ hrest2 (wf_andF_left hrest2)
    holdW x env6 cEnv).1 hx2.2
  rcases (origStdNatF_eval_cd M.toUniverseModel trPred (var 0) (wf_andF_left hrest2) v0
    x env6 cEnv).1 hx3.1 with ⟨fv, hfv⟩
  have hD : D = baseObj M.toUniverseModel (M.toUniverseModel.natEmbed dv) :=
    (formEval_var2_ruleEnv M.toUniverseModel A B C D E F x v2).symm.trans hdv
  have hE : E = baseObj M.toUniverseModel (M.toUniverseModel.natEmbed ev) :=
    (formEval_var1_ruleEnv M.toUniverseModel A B C D E F x v1).symm.trans hev
  have hF : F = baseObj M.toUniverseModel (M.toUniverseModel.natEmbed fv) :=
    (formEval_var0_ruleEnv M.toUniverseModel A B C D E F x v0).symm.trans hfv
  rcases (origSatFormMemExtraF_eval M.toUniverseModel trPred useTheta A B C D E F
    dv ev fv hD hE hF holdW x cEnv).1 hx3.2 with ⟨hdc, hec, hbc⟩
  rcases formBinCode_mem hdc hec hbc with ⟨t₁, t₂, hθ₁, hθ₂, hdvEq, hevEq, hfvEq⟩
  rw [origSatFormMemRhsF_eval hDom useTheta trPred cIdx hcd A B C D E F k dv ev
    hA hD hE hC1 hCL hR x cEnv hcEnv]
  constructor
  · intro hsat
    rcases (origFormSatAt_canon_iff hDom useTheta trPred cIdx hcd A B C D E F k fv
      hA hF hC1 hCL hS x cEnv hcEnv).1 hsat with ⟨P, hP, hT⟩
    have hPeq : P = .mem t₁ t₂ := origMetaCode_injective (hP.symm.trans hfvEq)
    subst hPeq
    have hpre : useTheta = false → hasTheta (.mem t₁ t₂) = false := fun hf => by
      simp [hasTheta, hθ₁ hf, hθ₂ hf]
    rcases (origFormTruth_mem_iff hDom useTheta k t₁ t₂ C env hTE hpre).1 hT with
      ⟨v₁, v₂, hT1, hT2, hmemV⟩
    exact ⟨t₁, t₂, v₁, v₂, hdvEq, hevEq, hT1, hT2, hmemV⟩
  · rintro ⟨t₁', t₂', v₁, v₂, hdv', hev', hT1, hT2, hmemV⟩
    have ht₁ : t₁' = t₁ := origTermCode_injective (hdv'.symm.trans hdvEq)
    have ht₂ : t₂' = t₂ := origTermCode_injective (hev'.symm.trans hevEq)
    rw [ht₁] at hT1
    rw [ht₂] at hT2
    have hfvEq' : fv = origMetaCode (.mem t₁ t₂) := by
      simpa [ht₁, ht₂] using hfvEq
    have hpre : useTheta = false → hasTheta (.mem t₁ t₂) = false := fun hf => by
      simp [hasTheta, hθ₁ hf, hθ₂ hf]
    rw [origFormSatAt_canon_iff hDom useTheta trPred cIdx hcd A B C D E F k fv
      hA hF hC1 hCL hS x cEnv hcEnv]
    exact ⟨.mem t₁ t₂, hfvEq',
      (origFormTruth_mem_iff hDom useTheta k t₁ t₂ C env hTE hpre).2
        ⟨v₁, v₂, hT1, hT2, hmemV⟩⟩

theorem origSatFormNegRuleEval_canon {h : ∃ κ : Ordinal.{0}, TI κ}
    {M : LNGNAdmissibleModel.{1}}
    (hDom : OrigDomModel h M) (useTheta : Bool)
    (trPred : HigherObj M.Carrier → HigherObj M.Carrier → Prop) {cd : ℕ}
    (cIdx : ChoraIndex) (hcd : cIdx.toNat < cd)
    (x : HigherObj M.Carrier) (cEnv : Fin cd → MetaClass M.Carrier)
    (hcEnv : cEnv ⟨cIdx.toNat, hcd⟩ = origSatMetaClass hDom useTheta) :
    origSatFormRuleEval M.toUniverseModel trPred cd cIdx
      (origSatFormNegExtraGF.{1} useTheta) (origSatFormNegRhsF cIdx) x cEnv := by
  intro A B C D E F hG hX hS hR hg hx
  rcases origSatFormGuard_unpack hDom trPred cIdx hcd A B C D E F hG x cEnv hg with
    ⟨k, env, hA, hB, hC1, hCL, hTE, hmem⟩
  let env6 : Fin 6 → HigherObj M.Carrier := origRuleEnv A B C D E F Fin.elim0
  have v0 : WellScopedChoraTerm 6 (var 0) = true := wellScoped_var (d := 6) (by omega)
  have v2 : WellScopedChoraTerm 6 (var 2) = true := wellScoped_var (d := 6) (k := 2) (by omega)
  have hrest1 := wf_andF_right hX
  have hx1 := (andF_eval_canon M.toUniverseModel trPred _ _ hX (wf_andF_left hX)
    hrest1 x env6 cEnv).1 hx
  rcases (origStdNatF_eval_cd M.toUniverseModel trPred (var 2) (wf_andF_left hX) v2
    x env6 cEnv).1 hx1.1 with ⟨dv, hdv⟩
  have hx2 := (andF_eval_canon M.toUniverseModel trPred _ _ hrest1 (wf_andF_left hrest1)
    (wf_andF_right hrest1) x env6 cEnv).1 hx1.2
  rcases (origStdNatF_eval_cd M.toUniverseModel trPred (var 0) (wf_andF_left hrest1) v0
    x env6 cEnv).1 hx2.1 with ⟨fv, hfv⟩
  have hD : D = baseObj M.toUniverseModel (M.toUniverseModel.natEmbed dv) :=
    (formEval_var2_ruleEnv M.toUniverseModel A B C D E F x v2).symm.trans hdv
  have hF : F = baseObj M.toUniverseModel (M.toUniverseModel.natEmbed fv) :=
    (formEval_var0_ruleEnv M.toUniverseModel A B C D E F x v0).symm.trans hfv
  have hshape := (origSatFormNegExtraF_eval M.toUniverseModel trPred useTheta A B C D E F
    dv fv hD hF (wf_andF_right hrest1) x cEnv).1 hx2.2
  rcases formNegCode_eq hshape.1 hshape.2 with ⟨P, hθP, hdvEq, hfvEq⟩
  rw [origSatFormNegRhsF_eval hDom useTheta trPred cIdx hcd A B C D E F k dv
    hA hD hC1 hCL hR x cEnv hcEnv]
  constructor
  · intro hsat
    rcases (origFormSatAt_canon_iff hDom useTheta trPred cIdx hcd A B C D E F k fv
      hA hF hC1 hCL hS x cEnv hcEnv).1 hsat with ⟨P', hP', hT⟩
    have hPeq : P' = .neg P := origMetaCode_injective (hP'.symm.trans hfvEq)
    subst hPeq
    have hpre : useTheta = false → hasTheta (.neg P) = false := hθP
    have hneg := (origFormTruth_neg_iff hDom useTheta k P C env hTE hθP).1 hT
    rintro ⟨P'', hdv'', hT''⟩
    have hPeq' : P'' = P := origMetaCode_injective (hdv''.symm.trans hdvEq)
    rw [hPeq'] at hT''
    exact hneg hT''
  · intro hneg
    rw [origFormSatAt_canon_iff hDom useTheta trPred cIdx hcd A B C D E F k fv
      hA hF hC1 hCL hS x cEnv hcEnv]
    refine ⟨.neg P, hfvEq, ?_⟩
    refine (origFormTruth_neg_iff hDom useTheta k P C env hTE hθP).2 ?_
    intro hTP
    exact hneg ⟨P, hdvEq, hTP⟩

theorem origSatFormImpRuleEval_canon {h : ∃ κ : Ordinal.{0}, TI κ}
    {M : LNGNAdmissibleModel.{1}}
    (hDom : OrigDomModel h M) (useTheta : Bool)
    (trPred : HigherObj M.Carrier → HigherObj M.Carrier → Prop) {cd : ℕ}
    (cIdx : ChoraIndex) (hcd : cIdx.toNat < cd)
    (x : HigherObj M.Carrier) (cEnv : Fin cd → MetaClass M.Carrier)
    (hcEnv : cEnv ⟨cIdx.toNat, hcd⟩ = origSatMetaClass hDom useTheta) :
    origSatFormRuleEval M.toUniverseModel trPred cd cIdx
      (origSatFormImpExtraGF.{1} useTheta) (origSatFormImpRhsF cIdx) x cEnv := by
  intro A B C D E F hG hX hS hR hg hx
  rcases origSatFormGuard_unpack hDom trPred cIdx hcd A B C D E F hG x cEnv hg with
    ⟨k, env, hA, hB, hC1, hCL, hTE, hmem⟩
  let env6 : Fin 6 → HigherObj M.Carrier := origRuleEnv A B C D E F Fin.elim0
  have v0 : WellScopedChoraTerm 6 (var 0) = true := wellScoped_var (d := 6) (by omega)
  have v1 : WellScopedChoraTerm 6 (var 1) = true := wellScoped_var (d := 6) (k := 1) (by omega)
  have v2 : WellScopedChoraTerm 6 (var 2) = true := wellScoped_var (d := 6) (k := 2) (by omega)
  have hrest1 := wf_andF_right hX
  have hrest2 := wf_andF_right hrest1
  have holdW := wf_andF_right hrest2
  have hx1 := (andF_eval_canon M.toUniverseModel trPred _ _ hX (wf_andF_left hX)
    hrest1 x env6 cEnv).1 hx
  rcases (origStdNatF_eval_cd M.toUniverseModel trPred (var 2) (wf_andF_left hX) v2
    x env6 cEnv).1 hx1.1 with ⟨dv, hdv⟩
  have hx2 := (andF_eval_canon M.toUniverseModel trPred _ _ hrest1 (wf_andF_left hrest1)
    hrest2 x env6 cEnv).1 hx1.2
  rcases (origStdNatF_eval_cd M.toUniverseModel trPred (var 1) (wf_andF_left hrest1) v1
    x env6 cEnv).1 hx2.1 with ⟨ev, hev⟩
  have hx3 := (andF_eval_canon M.toUniverseModel trPred _ _ hrest2 (wf_andF_left hrest2)
    holdW x env6 cEnv).1 hx2.2
  rcases (origStdNatF_eval_cd M.toUniverseModel trPred (var 0) (wf_andF_left hrest2) v0
    x env6 cEnv).1 hx3.1 with ⟨fv, hfv⟩
  have hD : D = baseObj M.toUniverseModel (M.toUniverseModel.natEmbed dv) :=
    (formEval_var2_ruleEnv M.toUniverseModel A B C D E F x v2).symm.trans hdv
  have hE : E = baseObj M.toUniverseModel (M.toUniverseModel.natEmbed ev) :=
    (formEval_var1_ruleEnv M.toUniverseModel A B C D E F x v1).symm.trans hev
  have hF : F = baseObj M.toUniverseModel (M.toUniverseModel.natEmbed fv) :=
    (formEval_var0_ruleEnv M.toUniverseModel A B C D E F x v0).symm.trans hfv
  rcases (origSatFormImpExtraF_eval M.toUniverseModel trPred useTheta A B C D E F
    dv ev fv hD hE hF holdW x cEnv).1 hx3.2 with ⟨hdc, hec, hbc⟩
  rcases formBinCode_imp hdc hec hbc with ⟨P, Q, hθP, hθQ, hdvEq, hevEq, hfvEq⟩
  have hpre : useTheta = false → hasTheta (.imp P Q) = false := fun hf => by
    simp [hasTheta, hθP hf, hθQ hf]
  rw [origSatFormImpRhsF_eval hDom useTheta trPred cIdx hcd A B C D E F k dv ev
    hA hD hE hC1 hCL hR x cEnv hcEnv]
  constructor
  · intro hsat
    rcases (origFormSatAt_canon_iff hDom useTheta trPred cIdx hcd A B C D E F k fv
      hA hF hC1 hCL hS x cEnv hcEnv).1 hsat with ⟨P', hP', hT⟩
    have hPeq : P' = .imp P Q := origMetaCode_injective (hP'.symm.trans hfvEq)
    subst hPeq
    have himp := (origFormTruth_imp_iff hDom useTheta k P Q C env hTE hpre).1 hT
    rintro ⟨P'', hdv'', hT''⟩
    have hPeq' : P'' = P := origMetaCode_injective (hdv''.symm.trans hdvEq)
    rw [hPeq'] at hdv'' hT''
    exact ⟨Q, hevEq, himp hT''⟩
  · intro himp
    rw [origFormSatAt_canon_iff hDom useTheta trPred cIdx hcd A B C D E F k fv
      hA hF hC1 hCL hS x cEnv hcEnv]
    refine ⟨.imp P Q, hfvEq, ?_⟩
    refine (origFormTruth_imp_iff hDom useTheta k P Q C env hTE hpre).2 ?_
    intro hTP
    have hant := himp ⟨P, hdvEq, hTP⟩
    rcases hant with ⟨Q', hQ', hTQ⟩
    have hQe : Q' = Q := origMetaCode_injective (hQ'.symm.trans hevEq)
    rw [hQe] at hTQ
    exact hTQ

theorem origSatFormExRuleEval_canon {h : ∃ κ : Ordinal.{0}, TI κ}
    {M : LNGNAdmissibleModel.{1}}
    (hDom : OrigDomModel h M) (useTheta : Bool)
    (trPred : HigherObj M.Carrier → HigherObj M.Carrier → Prop) {cd : ℕ}
    (cIdx : ChoraIndex) (hcd : cIdx.toNat < cd)
    (x : HigherObj M.Carrier) (cEnv : Fin cd → MetaClass M.Carrier)
    (hcEnv : cEnv ⟨cIdx.toNat, hcd⟩ = origSatMetaClass hDom useTheta) :
    origSatFormRuleEval M.toUniverseModel trPred cd cIdx
      (origSatFormExExtraGF.{1} useTheta) (origSatFormExRhsF cIdx) x cEnv := by
  intro A B C D E F hG hX hS hR hg hx
  rcases origSatFormGuard_unpack hDom trPred cIdx hcd A B C D E F hG x cEnv hg with
    ⟨k, env, hA, hB, hC1, hCL, hTE, hmem⟩
  let env6 : Fin 6 → HigherObj M.Carrier := origRuleEnv A B C D E F Fin.elim0
  have v0 : WellScopedChoraTerm 6 (var 0) = true := wellScoped_var (d := 6) (by omega)
  have v1 : WellScopedChoraTerm 6 (var 1) = true := wellScoped_var (d := 6) (k := 1) (by omega)
  have v2 : WellScopedChoraTerm 6 (var 2) = true := wellScoped_var (d := 6) (k := 2) (by omega)
  have hrest1 := wf_andF_right hX
  have holdW := wf_andF_right hrest1
  have hx1 := (andF_eval_canon M.toUniverseModel trPred _ _ hX (wf_andF_left hX)
    hrest1 x env6 cEnv).1 hx
  rcases (origStdNatF_eval_cd M.toUniverseModel trPred (var 1) (wf_andF_left hX) v1
    x env6 cEnv).1 hx1.1 with ⟨ev, hev⟩
  have hx2 := (andF_eval_canon M.toUniverseModel trPred _ _ hrest1 (wf_andF_left hrest1)
    holdW x env6 cEnv).1 hx1.2
  rcases (origStdNatF_eval_cd M.toUniverseModel trPred (var 0) (wf_andF_left hrest1) v0
    x env6 cEnv).1 hx2.1 with ⟨fv, hfv⟩
  have hE : E = baseObj M.toUniverseModel (M.toUniverseModel.natEmbed ev) :=
    (formEval_var1_ruleEnv M.toUniverseModel A B C D E F x v1).symm.trans hev
  have hF : F = baseObj M.toUniverseModel (M.toUniverseModel.natEmbed fv) :=
    (formEval_var0_ruleEnv M.toUniverseModel A B C D E F x v0).symm.trans hfv
  have hold := hx2.2
  have hdx := (andF_eval_canon M.toUniverseModel trPred _ _ holdW (wf_andF_left holdW)
    (wf_andF_right holdW) x env6 cEnv).1 hold
  rcases (origStdNatF_eval_cd M.toUniverseModel trPred (var 2) (wf_andF_left holdW) v2
    x env6 cEnv).1 hdx.1 with ⟨dv, hdv⟩
  have hD : D = baseObj M.toUniverseModel (M.toUniverseModel.natEmbed dv) :=
    (formEval_var2_ruleEnv M.toUniverseModel A B C D E F x v2).symm.trans hdv
  have hxE := (origSatFormExExtraF_eval M.toUniverseModel trPred useTheta A B C D E F
    dv ev fv hD hE hF holdW x cEnv).1 hold
  rcases formExCode_eq hxE.1 hxE.2 with ⟨P, hθP, hevEq, hfvEq⟩
  rw [origSatFormExRhsF_eval hDom useTheta trPred cIdx hcd A B C D E F k dv ev
    hA hB hD hE hC1 hCL hR x cEnv hcEnv]
  constructor
  · intro hsat
    rcases (origFormSatAt_canon_iff hDom useTheta trPred cIdx hcd A B C D E F k fv
      hA hF hC1 hCL hS x cEnv hcEnv).1 hsat with ⟨P', hP', hT⟩
    have hPeq : P' = .ex dv P := origMetaCode_injective (hP'.symm.trans hfvEq)
    subst hPeq
    have hpre : useTheta = false → hasTheta (.ex dv P) = false := hθP
    rcases (origFormTruth_ex_iff hDom useTheta k dv P C env hTE hpre).1 hT with
      ⟨y, hmemY, E', hmat, hTP⟩
    refine ⟨y, E', P, hmemY, hmat.1, hmat.2.1, ?_, hevEq, hTP⟩
    exact envUpdateSem_of_matches hTE hmat
  · rintro ⟨w, E', P', hmemw, hE'1, hE'L, hupd, hev', hTP'⟩
    have hP'e : P' = P := origMetaCode_injective (hev'.symm.trans hevEq)
    rw [hP'e] at hTP'
    have hmat : TotalEnvMatches M.toUniverseModel E' (Function.update env dv w) :=
      envUpdateSem_matches hTE hE'1 hE'L hupd
    have hpre : useTheta = false → hasTheta (.ex dv P) = false := hθP
    rw [origFormSatAt_canon_iff hDom useTheta trPred cIdx hcd A B C D E F k fv
      hA hF hC1 hCL hS x cEnv hcEnv]
    exact ⟨.ex dv P, hfvEq,
      (origFormTruth_ex_iff hDom useTheta k dv P C env hTE hpre).2
        ⟨w, hmemw, E', hmat, hTP'⟩⟩
