/-
Copyright (c) 2026 Project Chora. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Project Chora
-/
module
public import Chora.OrigSatClosedCore
public import Chora.OrigSatFormClosedEvalF
public import Chora.OrigSatFormBodyEval
public import Chora.OrigSatFormBodyEval2
public import Chora.OrigSatFormBodyEval3
public import Chora.OrigSatFormBodyEval4
public import Chora.OrigSatFormBodyEval5
/-!
# Helpers for the canonical evaluation of the six formula clauses

This file contains the guard unpacking, the canonical decoding of the
formula-satisfaction atom, the truth-level semantics of each formula
constructor, and the decoding of the guarded code-shape predicates into exact
meta-codes.  The clause evaluations themselves are in
`OrigSatClosedBridgeForm2`.
-/
set_option linter.style.longLine false
set_option linter.unusedSimpArgs false
set_option linter.style.multiGoal false
set_option linter.style.numericProjections false
set_option linter.longDeclaration false
set_option linter.unusedVariables false
@[expose] public section

universe u

/-! ## Guard unpacking -/

/-- Unpacking the domain guard at a class environment. -/
theorem origSatFormGuard_unpack {h : ∃ κ : Ordinal.{0}, TI κ} {M : LNGNAdmissibleModel.{1}}
    (hDom : OrigDomModel h M)
    (trPred : HigherObj M.Carrier → HigherObj M.Carrier → Prop) {cd : ℕ}
    (cIdx : ChoraIndex) (hcd : cIdx.toNat < cd)
    (A B C D E F : HigherObj M.Carrier)
    (hG : WellScopedChora 6 cd
      (origSatDomGuardOrigF.{u} (var 5) (var 4) (var 3)) = true)
    (x : HigherObj M.Carrier) (cEnv : Fin cd → MetaClass M.Carrier)
    (hg : ChoraEvalWith M.toUniverseModel trPred
      (origSatDomGuardOrigF.{u} (var 5) (var 4) (var 3)) hG x
      (origRuleEnv A B C D E F Fin.elim0) cEnv) :
    ∃ (k : ℕ) (env : ℕ → M.Carrier),
      A = baseObj M.toUniverseModel (M.natEmbed k) ∧
      B = baseObj M.toUniverseModel (univCarrier M (origCnf k)) ∧
      C.1 = 1 ∧ IsLayer12Like M.toUniverseModel C ∧
      TotalEnvMatches M.toUniverseModel C env ∧
      (∀ j : ℕ, M.mem (env j) (univCarrier M (origCnf k))) := by
  have v3 : WellScopedChoraTerm 6 (var 3) = true := wellScoped_var (d := 6) (k := 3) (by omega)
  have v4 : WellScopedChoraTerm 6 (var 4) = true := wellScoped_var (d := 6) (k := 4) (by omega)
  have v5 : WellScopedChoraTerm 6 (var 5) = true := wellScoped_var (d := 6) (k := 5) (by omega)
  have hG0 : WellScopedChora 6 0 (origSatDomGuardOrigF.{u} (var 5) (var 4) (var 3)) = true :=
    origSatDomGuardOrigF_wellScoped (d := 6) v5 v4 v3
  have hg0 : ChoraEvalWith M.toUniverseModel trPred
      (origSatDomGuardOrigF.{u} (var 5) (var 4) (var 3)) hG0 x
      (origRuleEnv A B C D E F Fin.elim0) Fin.elim0 :=
    (choraEvalWith_cd_drop M.toUniverseModel trPred _ hG0 hG x
      (origRuleEnv A B C D E F Fin.elim0) cEnv).1 hg
  rcases (origSatDomGuardOrigF_eval M hDom.coherent trPred (var 5) (var 4) (var 3)
    v5 v4 v3 hG0 x (origRuleEnv A B C D E F Fin.elim0) Fin.elim0).1 hg0 with
    ⟨k, h1, h2, h3, h4, env, hTE, hmem⟩
  refine ⟨k, env, ?_, ?_, ?_, ?_, hTE, hmem⟩
  · rw [← formEval_var5_ruleEnv M.toUniverseModel A B C D E F x v5]; exact h1
  · rw [← formEval_var4_ruleEnv M.toUniverseModel A B C D E F x v4]; exact h2
  · rw [← formEval_var3_ruleEnv M.toUniverseModel A B C D E F x v3]; exact h3
  · rw [← formEval_var3_ruleEnv M.toUniverseModel A B C D E F x v3]; exact h4

/-! ## Canonical decoding of the formula-satisfaction atom -/

/-- Canonical evaluation of the formula-satisfaction atom, normalised to the
coded formula and its truth predicate. -/
theorem origFormSatAt_canon_iff {h : ∃ κ : Ordinal.{0}, TI κ}
    {M : LNGNAdmissibleModel.{1}}
    (hDom : OrigDomModel h M) (useTheta : Bool)
    (trPred : HigherObj M.Carrier → HigherObj M.Carrier → Prop) {cd : ℕ}
    (cIdx : ChoraIndex) (hcd : cIdx.toNat < cd)
    (A B C D E F : HigherObj M.Carrier) (k sv : ℕ)
    (hA : A = baseObj M.toUniverseModel (M.natEmbed k))
    (hF : F = baseObj M.toUniverseModel (M.natEmbed sv))
    (hC1 : C.1 = 1) (hCL : IsLayer12Like M.toUniverseModel C)
    (hS : WellScopedChora 6 cd
      (origFormSatAtF cIdx (var 5) (var 0) (var 3)) = true)
    (x : HigherObj M.Carrier) (cEnv : Fin cd → MetaClass M.Carrier)
    (hcEnv : cEnv ⟨cIdx.toNat, hcd⟩ = origSatMetaClass hDom useTheta) :
    ChoraEvalWith M.toUniverseModel trPred
        (origFormSatAtF cIdx (var 5) (var 0) (var 3)) hS x
        (origRuleEnv A B C D E F Fin.elim0) cEnv ↔
      ∃ P : OrigFormula, sv = origMetaCode P ∧ OrigFormTruth hDom useTheta k P C := by
  have v0 : WellScopedChoraTerm 6 (var 0) = true := wellScoped_var (d := 6) (by omega)
  have v3 : WellScopedChoraTerm 6 (var 3) = true := wellScoped_var (d := 6) (k := 3) (by omega)
  have v5 : WellScopedChoraTerm 6 (var 5) = true := wellScoped_var (d := 6) (k := 5) (by omega)
  let env6 : Fin 6 → HigherObj M.Carrier := origRuleEnv A B C D E F Fin.elim0
  have hEnv1 : (ChoraEvalTerm M.toUniverseModel (var 3) v3 x env6).1 = 1 := by
    rw [formEval_var3_ruleEnv M.toUniverseModel A B C D E F x v3]; exact hC1
  have hEnvL : IsLayer12Like M.toUniverseModel
      (ChoraEvalTerm M.toUniverseModel (var 3) v3 x env6) := by
    rw [formEval_var3_ruleEnv M.toUniverseModel A B C D E F x v3]; exact hCL
  rw [origFormSatAtF_eval_canonical hDom useTheta trPred cIdx hcd (var 5) (var 0) (var 3)
    v5 v0 v3 hS x env6 cEnv hcEnv hEnv1 hEnvL]
  constructor
  · rintro ⟨cf, fcv, h1, h2, k', P, hk', hcode', hT⟩
    rw [formEval_var5_ruleEnv M.toUniverseModel A B C D E F x v5, hA] at h1
    rw [formEval_var0_ruleEnv M.toUniverseModel A B C D E F x v0, hF] at h2
    have hk_eq : k = k' :=
      M.toUniverseModel.natEmbed_inj ((baseObj_injective M.toUniverseModel h1).trans hk')
    have hsv_eq : sv = origMetaCode P :=
      M.toUniverseModel.natEmbed_inj ((baseObj_injective M.toUniverseModel h2).trans hcode')
    have hceq : ChoraEvalTerm M.toUniverseModel (var 3) v3 x env6 = C :=
      formEval_var3_ruleEnv M.toUniverseModel A B C D E F x v3
    refine ⟨P, hsv_eq, ?_⟩
    rw [hceq] at hT
    rw [← hk_eq] at hT
    exact hT
  · rintro ⟨P, hsv_eq, hT⟩
    have hceq : ChoraEvalTerm M.toUniverseModel (var 3) v3 x env6 = C :=
      formEval_var3_ruleEnv M.toUniverseModel A B C D E F x v3
    refine ⟨M.toUniverseModel.natEmbed k, M.toUniverseModel.natEmbed (origMetaCode P),
      ?_, ?_, k, P, rfl, rfl, ?_⟩
    · rw [formEval_var5_ruleEnv M.toUniverseModel A B C D E F x v5, hA]
    · rw [formEval_var0_ruleEnv M.toUniverseModel A B C D E F x v0, hF, hsv_eq]
    · rw [hceq]; exact hT

/-! ## Truth-level semantics of the formula constructors -/

theorem origFormTruth_bot_iff {h : ∃ κ : Ordinal.{0}, TI κ} {M : LNGNAdmissibleModel.{1}}
    (hDom : OrigDomModel h M) (useTheta : Bool) (k : ℕ)
    (C : HigherObj M.Carrier) (env : ℕ → M.Carrier)
    (hTE : TotalEnvMatches M.toUniverseModel C env) :
    OrigFormTruth hDom useTheta k .bot C ↔ False := by
  rw [origFormTruth_iff hDom hTE]
  simp [OrigEvalWith, hasTheta]

theorem origFormTruth_rel_iff {h : ∃ κ : Ordinal.{0}, TI κ} {M : LNGNAdmissibleModel.{1}}
    (hDom : OrigDomModel h M) (useTheta : Bool) (k : ℕ) (i : ℕ) (args : OrigTermList)
    (C : HigherObj M.Carrier) (env : ℕ → M.Carrier)
    (hTE : TotalEnvMatches M.toUniverseModel C env) :
    OrigFormTruth hDom useTheta k (.rel i args) C ↔ False := by
  rw [origFormTruth_iff hDom hTE]
  simp [OrigEvalWith, hasTheta]

theorem origFormTruth_mem_iff {h : ∃ κ : Ordinal.{0}, TI κ} {M : LNGNAdmissibleModel.{1}}
    (hDom : OrigDomModel h M) (useTheta : Bool) (k : ℕ) (t₁ t₂ : OrigTerm)
    (C : HigherObj M.Carrier) (env : ℕ → M.Carrier)
    (hTE : TotalEnvMatches M.toUniverseModel C env)
    (hpre : useTheta = false → hasTheta (.mem t₁ t₂) = false) :
    OrigFormTruth hDom useTheta k (.mem t₁ t₂) C ↔
      ∃ v₁ v₂ : M.Carrier, OrigTermTruth hDom useTheta k t₁ v₁ C ∧
        OrigTermTruth hDom useTheta k t₂ v₂ C ∧ M.mem v₁ v₂ := by
  have hp1 : useTheta = false → hasThetaTerm t₁ = false := fun hf =>
    (Bool.or_eq_false_iff.mp (hpre hf)).1
  have hp2 : useTheta = false → hasThetaTerm t₂ = false := fun hf =>
    (Bool.or_eq_false_iff.mp (hpre hf)).2
  rw [origFormTruth_iff hDom hTE]
  constructor
  · rintro ⟨_, hev⟩
    simp only [OrigEvalWith] at hev
    have hmem : M.mem (OrigEvalTermM hDom useTheta k env t₁)
        (OrigEvalTermM hDom useTheta k env t₂) := by
      rw [hDom.val_mem_iff, val_OrigEvalTermM, val_OrigEvalTermM]
      exact hev
    exact ⟨_, _, (origTermTruth_iff hDom hTE).2 ⟨hp1, rfl⟩,
      (origTermTruth_iff hDom hTE).2 ⟨hp2, rfl⟩, hmem⟩
  · rintro ⟨v₁, v₂, h1, h2, hm⟩
    rw [origTermTruth_iff hDom hTE] at h1 h2
    refine ⟨hpre, ?_⟩
    simp only [OrigEvalWith]
    rw [← val_OrigEvalTermM, ← val_OrigEvalTermM, ← h1.2, ← h2.2]
    exact (hDom.val_mem_iff v₁ v₂).1 hm

theorem origFormTruth_neg_iff {h : ∃ κ : Ordinal.{0}, TI κ} {M : LNGNAdmissibleModel.{1}}
    (hDom : OrigDomModel h M) (useTheta : Bool) (k : ℕ) (P : OrigFormula)
    (C : HigherObj M.Carrier) (env : ℕ → M.Carrier)
    (hTE : TotalEnvMatches M.toUniverseModel C env)
    (hθ : useTheta = false → hasTheta P = false) :
    OrigFormTruth hDom useTheta k (.neg P) C ↔ ¬ OrigFormTruth hDom useTheta k P C := by
  have hpre : useTheta = false → hasTheta (.neg P) = false := hθ
  rw [origFormTruth_iff hDom hTE, origFormTruth_iff hDom hTE]
  constructor
  · rintro ⟨_, hev⟩ ⟨_, hevP⟩
    exact hev hevP
  · intro hneg
    refine ⟨hpre, fun hevP => hneg ⟨hθ, hevP⟩⟩

theorem origFormTruth_imp_iff {h : ∃ κ : Ordinal.{0}, TI κ} {M : LNGNAdmissibleModel.{1}}
    (hDom : OrigDomModel h M) (useTheta : Bool) (k : ℕ) (P Q : OrigFormula)
    (C : HigherObj M.Carrier) (env : ℕ → M.Carrier)
    (hTE : TotalEnvMatches M.toUniverseModel C env)
    (hpre : useTheta = false → hasTheta (.imp P Q) = false) :
    OrigFormTruth hDom useTheta k (.imp P Q) C ↔
      (OrigFormTruth hDom useTheta k P C → OrigFormTruth hDom useTheta k Q C) := by
  have hpP : useTheta = false → hasTheta P = false := fun hf =>
    (Bool.or_eq_false_iff.mp (hpre hf)).1
  have hpQ : useTheta = false → hasTheta Q = false := fun hf =>
    (Bool.or_eq_false_iff.mp (hpre hf)).2
  rw [origFormTruth_iff hDom hTE, origFormTruth_iff hDom hTE, origFormTruth_iff hDom hTE]
  constructor
  · rintro ⟨_, hev⟩ ⟨_, hevP⟩
    exact ⟨hpQ, hev hevP⟩
  · intro himp
    refine ⟨hpre, fun hevP => ?_⟩
    exact (himp ⟨hpP, hevP⟩).2

theorem origFormTruth_ex_iff {h : ∃ κ : Ordinal.{0}, TI κ} {M : LNGNAdmissibleModel.{1}}
    (hDom : OrigDomModel h M) (useTheta : Bool) (k : ℕ) (i : ℕ) (P : OrigFormula)
    (C : HigherObj M.Carrier) (env : ℕ → M.Carrier)
    (hTE : TotalEnvMatches M.toUniverseModel C env)
    (hpre : useTheta = false → hasTheta (.ex i P) = false) :
    OrigFormTruth hDom useTheta k (.ex i P) C ↔
      ∃ y : M.Carrier, M.mem y (univCarrier M (origCnf k)) ∧
        ∃ E' : HigherObj M.Carrier,
          TotalEnvMatches M.toUniverseModel E' (Function.update env i y) ∧
            OrigFormTruth hDom useTheta k P E' := by
  have hpP : useTheta = false → hasTheta P = false := hpre
  rw [origFormTruth_iff hDom hTE]
  constructor
  · rintro ⟨_, hex⟩
    rcases hex with ⟨yZ, hyU, hyE⟩
    have hval : hDom.val (origValPre hDom yZ) = yZ :=
      origValPre_val hDom (origU_subset_gamma hDom k yZ hyU)
    let y : M.Carrier := origValPre hDom yZ
    let env' : ℕ → M.Carrier := Function.update env i y
    let E' : HigherObj M.Carrier := totalEnvObj M.toUniverseModel env'
    have hmat : TotalEnvMatches M.toUniverseModel E' env' :=
      totalEnvMatches_totalEnvObj M.toUniverseModel env'
    have hdval : (fun j => hDom.val (env' j)) =
        Function.update (fun j => hDom.val (env j)) i yZ := by
      funext j
      by_cases hji : j = i
      · subst hji
        simpa [env', y, Function.update] using hval
      · simp [env', Function.update, hji]
    refine ⟨y, ?_, E', hmat, ?_⟩
    · rw [hDom.val_mem_iff, hDom.univCarrier_val]
      change hDom.val (origValPre hDom yZ) ∈ origU h (origLevel k)
      rw [hval]; exact hyU
    · rw [origFormTruth_iff hDom hmat]
      exact ⟨hpP, by rw [hdval]; exact hyE⟩
  · rintro ⟨y, hmemY, E', hmat, hTP⟩
    rcases (origFormTruth_iff hDom hmat).1 hTP with ⟨_, hev⟩
    have hyU : hDom.val y ∈ origU h (origLevel k) := by
      rw [← show hDom.val (univCarrier M (origCnf k)) = origU h (origLevel k) from
        hDom.univCarrier_val (origCnf k)]
      rw [← hDom.val_mem_iff]
      exact hmemY
    have hdval : (fun j => hDom.val (Function.update env i y j)) =
        Function.update (fun j => hDom.val (env j)) i (hDom.val y) := by
      funext j
      by_cases hji : j = i
      · subst hji; simp [Function.update]
      · simp [Function.update, hji]
    refine ⟨hpre, ?_⟩
    exact ⟨hDom.val y, hyU, by rw [← hdval]; exact hev⟩

/-! ## Decoding the guarded code-shape predicates -/

theorem formSymCode_bot {v : ℕ} (h : FormSymCode OrigSymBotPred v) :
    v = origMetaCode .bot := by
  rcases h with ⟨sv, hP, rfl⟩
  rw [(origSymBotPred_iff_symCode sv).1 hP]
  simp [origMetaCode, toTokens]

theorem formSyntaxChildCode_term {useTheta : Bool} {v : ℕ}
    (h : FormSyntaxChildCode useTheta 0 v) :
    ∃ t : OrigTerm, (useTheta = false → hasThetaTerm t = false) ∧ v = origTermCode t := by
  rcases h with ⟨_, t, hθ, hv⟩ | ⟨h1, _⟩ | ⟨h2, _⟩
  · exact ⟨t, hθ, hv⟩
  · omega
  · omega

theorem formSyntaxChildCode_form {useTheta : Bool} {v : ℕ}
    (h : FormSyntaxChildCode useTheta 2 v) :
    ∃ P : OrigFormula, (useTheta = false → hasTheta P = false) ∧ v = origMetaCode P := by
  rcases h with ⟨h0, _⟩ | ⟨_, _⟩ | ⟨_, P, hθ, hv⟩
  · omega
  · omega
  · exact ⟨P, hθ, hv⟩

theorem formRelCode_eq {useTheta : Bool} {args v : ℕ}
    (h : FormRelCode OrigSymRelPred useTheta args v) :
    ∃ (rn : ℕ) (ts : OrigTermList),
      (useTheta = false → hasThetaTermList ts = false) ∧
        v = origMetaCode (.rel rn ts) := by
  rcases h with ⟨rn, ar, ts, sv, B, hθ, hargs, har, hpred, hargB, hv⟩
  rw [(origSymRelPred_iff_symCode rn ar sv).1 hpred] at hv
  have hB : B = (toTokensTermList ts).map symCode := by
    apply origEncode_injective
    rw [← hargB]; exact hargs
  refine ⟨rn, ts, hθ, ?_⟩
  rw [hv, hB, har]
  simp [origMetaCode, toTokens, List.map_append, List.append_assoc]

theorem formBinCode_mem {useTheta : Bool} {dv ev fv : ℕ}
    (hd : FormSyntaxChildCode useTheta 0 dv) (he : FormSyntaxChildCode useTheta 0 ev)
    (hb : FormBinCode OrigSymLpPred OrigSymMemPred OrigSymRpPred dv ev fv) :
    ∃ t₁ t₂ : OrigTerm,
      (useTheta = false → hasThetaTerm t₁ = false) ∧
      (useTheta = false → hasThetaTerm t₂ = false) ∧
      dv = origTermCode t₁ ∧ ev = origTermCode t₂ ∧ fv = origMetaCode (.mem t₁ t₂) := by
  rcases formSyntaxChildCode_term hd with ⟨t₁, hθ₁, hdv⟩
  rcases formSyntaxChildCode_term he with ⟨t₂, hθ₂, hev⟩
  rcases hb with ⟨spre, smid, spost, h1, h2, h3, L, M, hp, hq, hv⟩
  rw [(origSymLpPred_iff_symCode spre).1 h1, (origSymMemPred_iff_symCode smid).1 h2,
    (origSymRpPred_iff_symCode spost).1 h3] at hv
  have hL : L = (toTokensTerm t₁).map symCode := by
    apply origEncode_injective
    rw [← hp]; exact hdv
  have hM : M = (toTokensTerm t₂).map symCode := by
    apply origEncode_injective
    rw [← hq]; exact hev
  refine ⟨t₁, t₂, hθ₁, hθ₂, hdv, hev, ?_⟩
  rw [hv, hL, hM]
  simp [origMetaCode, toTokens, List.map_append, List.append_assoc]

theorem formNegCode_eq {useTheta : Bool} {dv fv : ℕ}
    (hd : FormSyntaxChildCode useTheta 2 dv)
    (hb : FormNegCode OrigSymNegPred OrigSymLpPred OrigSymRpPred dv fv) :
    ∃ P : OrigFormula, (useTheta = false → hasTheta P = false) ∧
      dv = origMetaCode P ∧ fv = origMetaCode (.neg P) := by
  rcases formSyntaxChildCode_form hd with ⟨P, hθ, hdv⟩
  rcases hb with ⟨sneg, slp, srp, h1, h2, h3, L, hp, hv⟩
  rw [(origSymNegPred_iff_symCode sneg).1 h1, (origSymLpPred_iff_symCode slp).1 h2,
    (origSymRpPred_iff_symCode srp).1 h3] at hv
  have hL : L = (toTokens P).map symCode := by
    apply origEncode_injective
    rw [← hp]; exact hdv
  refine ⟨P, hθ, hdv, ?_⟩
  rw [hv, hL]
  simp [origMetaCode, toTokens, List.map_append, List.append_assoc]

theorem formBinCode_imp {useTheta : Bool} {dv ev fv : ℕ}
    (hd : FormSyntaxChildCode useTheta 2 dv) (he : FormSyntaxChildCode useTheta 2 ev)
    (hb : FormBinCode OrigSymLpPred OrigSymImpPred OrigSymRpPred dv ev fv) :
    ∃ P Q : OrigFormula,
      (useTheta = false → hasTheta P = false) ∧
      (useTheta = false → hasTheta Q = false) ∧
      dv = origMetaCode P ∧ ev = origMetaCode Q ∧ fv = origMetaCode (.imp P Q) := by
  rcases formSyntaxChildCode_form hd with ⟨P, hθP, hdv⟩
  rcases formSyntaxChildCode_form he with ⟨Q, hθQ, hev⟩
  rcases hb with ⟨spre, smid, spost, h1, h2, h3, L, M, hp, hq, hv⟩
  rw [(origSymLpPred_iff_symCode spre).1 h1, (origSymImpPred_iff_symCode smid).1 h2,
    (origSymRpPred_iff_symCode spost).1 h3] at hv
  have hL : L = (toTokens P).map symCode := by
    apply origEncode_injective
    rw [← hp]; exact hdv
  have hM : M = (toTokens Q).map symCode := by
    apply origEncode_injective
    rw [← hq]; exact hev
  refine ⟨P, Q, hθP, hθQ, hdv, hev, ?_⟩
  rw [hv, hL, hM]
  simp [origMetaCode, toTokens, List.map_append, List.append_assoc]

theorem formExCode_eq {useTheta : Bool} {dv ev fv : ℕ}
    (he : FormSyntaxChildCode useTheta 2 ev)
    (hb : FormExCode OrigSymExPred OrigSymLpPred OrigSymRpPred OrigSymVarPred dv ev fv) :
    ∃ P : OrigFormula, (useTheta = false → hasTheta P = false) ∧
      ev = origMetaCode P ∧ fv = origMetaCode (.ex dv P) := by
  rcases formSyntaxChildCode_form he with ⟨P, hθ, hev⟩
  rcases hb with ⟨sex, sv, slp, srp, h1, h2, h3, hvar, L, hp, hv⟩
  rw [(origSymExPred_iff_symCode sex).1 h1, (origSymVarPred_iff_symCode dv sv).1 hvar,
    (origSymLpPred_iff_symCode slp).1 h2, (origSymRpPred_iff_symCode srp).1 h3] at hv
  have hL : L = (toTokens P).map symCode := by
    apply origEncode_injective
    rw [← hp]; exact hev
  refine ⟨P, hθ, hev, ?_⟩
  rw [hv, hL]
  simp [origMetaCode, toTokens, List.map_append, List.append_assoc]
