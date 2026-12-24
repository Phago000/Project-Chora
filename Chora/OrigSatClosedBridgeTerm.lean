/-
Copyright (c) 2026 Project Chora. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Project Chora
-/
module
public import Chora.OrigSatClosedCore
public import Chora.OrigSatFormClosedEvalF
public import Chora.OrigSatTermBodyEval
public import Chora.OrigSatTermBodyEval2
public import Chora.OrigSatTermBodyEval3
/-!
# Canonical evaluation of the five term clauses

Each of the five term rule formulas is evaluated at the canonical satisfaction
class.  The clause extensions and right-hand sides are evaluated with the
term-side lemmas; the satisfaction atom is decoded with
`origTermSatAtF_eval_canonical`, and the resulting truth predicate is matched
against the clause semantics.
-/
set_option linter.style.longLine false
set_option linter.unusedSimpArgs false
set_option linter.style.multiGoal false
set_option linter.style.numericProjections false
set_option linter.longDeclaration false
set_option linter.unusedVariables false
@[expose] public section

/-! ## Rule-environment evaluations of the six variables -/

private theorem bTermEval_var0 (M : UniverseModel.{u}) (A B C D E F : HigherObj M.Carrier)
    (x : HigherObj M.Carrier) (h : WellScopedChoraTerm 6 (var 0) = true) :
    ChoraEvalTerm M (var 0) h x (origRuleEnv A B C D E F Fin.elim0) = F := by
  simp only [origRuleEnv]
  exact choraEvalTerm_var_zero M F x _ h

private theorem bTermEval_var1 (M : UniverseModel.{u}) (A B C D E F : HigherObj M.Carrier)
    (x : HigherObj M.Carrier) (h : WellScopedChoraTerm 6 (var 1) = true) :
    ChoraEvalTerm M (var 1) h x (origRuleEnv A B C D E F Fin.elim0) = E := by
  simp only [origRuleEnv]
  rw [choraEvalTerm_var_succ_auto M F x _ h]
  exact choraEvalTerm_var_zero M E x _ _

private theorem bTermEval_var2 (M : UniverseModel.{u}) (A B C D E F : HigherObj M.Carrier)
    (x : HigherObj M.Carrier) (h : WellScopedChoraTerm 6 (var 2) = true) :
    ChoraEvalTerm M (var 2) h x (origRuleEnv A B C D E F Fin.elim0) = D := by
  simp only [origRuleEnv]
  rw [choraEvalTerm_var_succ_auto M F x _ h, choraEvalTerm_var_succ_auto M E x _ _]
  exact choraEvalTerm_var_zero M D x _ _

private theorem bTermEval_var3 (M : UniverseModel.{u}) (A B C D E F : HigherObj M.Carrier)
    (x : HigherObj M.Carrier) (h : WellScopedChoraTerm 6 (var 3) = true) :
    ChoraEvalTerm M (var 3) h x (origRuleEnv A B C D E F Fin.elim0) = C := by
  simp only [origRuleEnv]
  rw [choraEvalTerm_var_succ_auto M F x _ h, choraEvalTerm_var_succ_auto M E x _ _,
    choraEvalTerm_var_succ_auto M D x _ _]
  exact choraEvalTerm_var_zero M C x _ _

private theorem bTermEval_var4 (M : UniverseModel.{u}) (A B C D E F : HigherObj M.Carrier)
    (x : HigherObj M.Carrier) (h : WellScopedChoraTerm 6 (var 4) = true) :
    ChoraEvalTerm M (var 4) h x (origRuleEnv A B C D E F Fin.elim0) = B := by
  simp only [origRuleEnv]
  rw [choraEvalTerm_var_succ_auto M F x _ h, choraEvalTerm_var_succ_auto M E x _ _,
    choraEvalTerm_var_succ_auto M D x _ _, choraEvalTerm_var_succ_auto M C x _ _]
  exact choraEvalTerm_var_zero M B x _ _

private theorem bTermEval_var5 (M : UniverseModel.{u}) (A B C D E F : HigherObj M.Carrier)
    (x : HigherObj M.Carrier) (h : WellScopedChoraTerm 6 (var 5) = true) :
    ChoraEvalTerm M (var 5) h x (origRuleEnv A B C D E F Fin.elim0) = A := by
  simp only [origRuleEnv]
  rw [choraEvalTerm_var_succ_auto M F x _ h, choraEvalTerm_var_succ_auto M E x _ _,
    choraEvalTerm_var_succ_auto M D x _ _, choraEvalTerm_var_succ_auto M C x _ _,
    choraEvalTerm_var_succ_auto M B x _ _]
  exact choraEvalTerm_var_zero M A x _ _

/-! ## Guard and satisfaction-atom decoding -/

/-- Unpacking the domain guard at a class environment. -/
private theorem origSatGuard_unpack {h : ∃ κ : Ordinal.{0}, TI κ} {M : LNGNAdmissibleModel.{1}}
    (hDom : OrigDomModel h M)
    (trPred : HigherObj M.Carrier → HigherObj M.Carrier → Prop) {cd : ℕ}
    (cIdx : ChoraIndex) (hcd : cIdx.toNat < cd)
    (A B C D E F : HigherObj M.Carrier)
    (hG : WellScopedChora 6 cd
      (origSatDomGuardOrigF.{1} (var 5) (var 4) (var 3)) = true)
    (x : HigherObj M.Carrier) (cEnv : Fin cd → MetaClass M.Carrier)
    (hg : ChoraEvalWith M.toUniverseModel trPred
      (origSatDomGuardOrigF.{1} (var 5) (var 4) (var 3)) hG x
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
  have hG0 : WellScopedChora 6 0 (origSatDomGuardOrigF.{1} (var 5) (var 4) (var 3)) = true :=
    origSatDomGuardOrigF_wellScoped (d := 6) v5 v4 v3
  have hg0 : ChoraEvalWith M.toUniverseModel trPred
      (origSatDomGuardOrigF.{1} (var 5) (var 4) (var 3)) hG0 x
      (origRuleEnv A B C D E F Fin.elim0) Fin.elim0 :=
    (choraEvalWith_cd_drop M.toUniverseModel trPred _ hG0 hG x
      (origRuleEnv A B C D E F Fin.elim0) cEnv).1 hg
  rcases (origSatDomGuardOrigF_eval M hDom.coherent trPred (var 5) (var 4) (var 3)
    v5 v4 v3 hG0 x (origRuleEnv A B C D E F Fin.elim0) Fin.elim0).1 hg0 with
    ⟨k, h1, h2, h3, h4, env, hTE, hmem⟩
  refine ⟨k, env, ?_, ?_, ?_, ?_, hTE, hmem⟩
  · rw [← bTermEval_var5 M.toUniverseModel A B C D E F x v5]; exact h1
  · rw [← bTermEval_var4 M.toUniverseModel A B C D E F x v4]; exact h2
  · rw [← bTermEval_var3 M.toUniverseModel A B C D E F x v3]; exact h3
  · rw [← bTermEval_var3 M.toUniverseModel A B C D E F x v3]; exact h4

/-- Canonical evaluation of the term-satisfaction atom, normalised to the
coded term and its truth predicate. -/
private theorem origTermSatAt_canon_iff {h : ∃ κ : Ordinal.{0}, TI κ}
    {M : LNGNAdmissibleModel.{1}}
    (hDom : OrigDomModel h M) (useTheta : Bool)
    (trPred : HigherObj M.Carrier → HigherObj M.Carrier → Prop) {cd : ℕ}
    (cIdx : ChoraIndex) (hcd : cIdx.toNat < cd)
    (A B C D E F : HigherObj M.Carrier) (k sv : ℕ) (dvv : M.Carrier)
    (hA : A = baseObj M.toUniverseModel (M.natEmbed k))
    (hF : F = baseObj M.toUniverseModel (M.natEmbed sv))
    (hD : D = baseObj M.toUniverseModel dvv)
    (hC1 : C.1 = 1) (hCL : IsLayer12Like M.toUniverseModel C)
    (hS : WellScopedChora 6 cd
      (origTermSatAtF cIdx (var 5) (var 0) (var 2) (var 3)) = true)
    (x : HigherObj M.Carrier) (cEnv : Fin cd → MetaClass M.Carrier)
    (hcEnv : cEnv ⟨cIdx.toNat, hcd⟩ = origSatMetaClass hDom useTheta) :
    ChoraEvalWith M.toUniverseModel trPred
        (origTermSatAtF cIdx (var 5) (var 0) (var 2) (var 3)) hS x
        (origRuleEnv A B C D E F Fin.elim0) cEnv ↔
      ∃ t : OrigTerm, sv = origTermCode t ∧ OrigTermTruth hDom useTheta k t dvv C := by
  have v0 : WellScopedChoraTerm 6 (var 0) = true := wellScoped_var (d := 6) (by omega)
  have v2 : WellScopedChoraTerm 6 (var 2) = true := wellScoped_var (d := 6) (k := 2) (by omega)
  have v3 : WellScopedChoraTerm 6 (var 3) = true := wellScoped_var (d := 6) (k := 3) (by omega)
  have v5 : WellScopedChoraTerm 6 (var 5) = true := wellScoped_var (d := 6) (k := 5) (by omega)
  let env6 : Fin 6 → HigherObj M.Carrier := origRuleEnv A B C D E F Fin.elim0
  have hEnv1 : (ChoraEvalTerm M.toUniverseModel (var 3) v3 x env6).1 = 1 := by
    rw [bTermEval_var3 M.toUniverseModel A B C D E F x v3]; exact hC1
  have hEnvL : IsLayer12Like M.toUniverseModel
      (ChoraEvalTerm M.toUniverseModel (var 3) v3 x env6) := by
    rw [bTermEval_var3 M.toUniverseModel A B C D E F x v3]; exact hCL
  rw [origTermSatAtF_eval_canonical hDom useTheta trPred cIdx hcd (var 5) (var 0) (var 2) (var 3)
    v5 v0 v2 v3 hS x env6 cEnv hcEnv hEnv1 hEnvL]
  constructor
  · rintro ⟨cf, tcv, vv', h1, h2, h3, k', t, hk', htcode, hT⟩
    rw [bTermEval_var5 M.toUniverseModel A B C D E F x v5, hA] at h1
    rw [bTermEval_var0 M.toUniverseModel A B C D E F x v0, hF] at h2
    rw [bTermEval_var2 M.toUniverseModel A B C D E F x v2, hD] at h3
    have hk_eq : k = k' :=
      M.toUniverseModel.natEmbed_inj ((baseObj_injective M.toUniverseModel h1).trans hk')
    have hsv_eq : sv = origTermCode t :=
      M.toUniverseModel.natEmbed_inj ((baseObj_injective M.toUniverseModel h2).trans htcode)
    have hvv_eq : dvv = vv' := baseObj_injective M.toUniverseModel h3
    have hceq : ChoraEvalTerm M.toUniverseModel (var 3) v3 x env6 = C :=
      bTermEval_var3 M.toUniverseModel A B C D E F x v3
    refine ⟨t, hsv_eq, ?_⟩
    rw [hceq] at hT
    rw [← hk_eq, ← hvv_eq] at hT
    exact hT
  · rintro ⟨t, hsv_eq, hT⟩
    have hceq : ChoraEvalTerm M.toUniverseModel (var 3) v3 x env6 = C :=
      bTermEval_var3 M.toUniverseModel A B C D E F x v3
    refine ⟨M.toUniverseModel.natEmbed k,
      M.toUniverseModel.natEmbed (origTermCode t), dvv, ?_, ?_, ?_, k, t, rfl, rfl, ?_⟩
    · rw [bTermEval_var5 M.toUniverseModel A B C D E F x v5, hA]
    · rw [bTermEval_var0 M.toUniverseModel A B C D E F x v0, hF, hsv_eq]
    · rw [bTermEval_var2 M.toUniverseModel A B C D E F x v2, hD]
    · rw [hceq]; exact hT

/-! ## Semantics of the term truth predicate per constructor -/

private theorem origTermTruth_var_iff {h : ∃ κ : Ordinal.{0}, TI κ} {M : LNGNAdmissibleModel.{1}}
    (hDom : OrigDomModel h M) (useTheta : Bool) (k ev : ℕ) (dvv : M.Carrier)
    (C : HigherObj M.Carrier) (env : ℕ → M.Carrier)
    (hTE : TotalEnvMatches M.toUniverseModel C env) :
    OrigTermTruth hDom useTheta k (.var ev) dvv C ↔ dvv = env ev := by
  rw [origTermTruth_iff hDom hTE]
  constructor
  · rintro ⟨_, hv⟩
    simpa [OrigEvalTermM] using hv
  · intro hv
    refine ⟨fun hf => by simp [hasThetaTerm], ?_⟩
    simpa [OrigEvalTermM] using hv

private theorem origTermTruth_const_iff {h : ∃ κ : Ordinal.{0}, TI κ}
    {M : LNGNAdmissibleModel.{1}}
    (hDom : OrigDomModel h M) (useTheta : Bool) (k ev : ℕ) (dvv : M.Carrier)
    (C : HigherObj M.Carrier) (env : ℕ → M.Carrier)
    (hTE : TotalEnvMatches M.toUniverseModel C env) :
    OrigTermTruth hDom useTheta k (.const ev) dvv C ↔
      dvv = M.toUniverseModel.natEmbed 0 := by
  rw [origTermTruth_iff hDom hTE]
  constructor
  · rintro ⟨_, hv⟩
    simpa [OrigEvalTermM] using hv
  · intro hv
    refine ⟨fun hf => by simp [hasThetaTerm], ?_⟩
    simpa [OrigEvalTermM] using hv

private theorem origTermTruth_func_iff {h : ∃ κ : Ordinal.{0}, TI κ}
    {M : LNGNAdmissibleModel.{1}}
    (hDom : OrigDomModel h M) (useTheta : Bool) (k : ℕ) (i : ℕ) (ts : OrigTermList)
    (dvv : M.Carrier) (C : HigherObj M.Carrier) (env : ℕ → M.Carrier)
    (hTE : TotalEnvMatches M.toUniverseModel C env)
    (hθ : useTheta = false → hasThetaTermList ts = false) :
    OrigTermTruth hDom useTheta k (.func i ts) dvv C ↔
      dvv = M.toUniverseModel.natEmbed 0 := by
  rw [origTermTruth_iff hDom hTE]
  constructor
  · rintro ⟨_, hv⟩
    simpa [OrigEvalTermM] using hv
  · intro hv
    refine ⟨?_, by simpa [OrigEvalTermM] using hv⟩
    intro hf
    simpa [hasThetaTerm] using hθ hf

private theorem origTermTruth_univ_iff {h : ∃ κ : Ordinal.{0}, TI κ}
    {M : LNGNAdmissibleModel.{1}}
    (hDom : OrigDomModel h M) (useTheta : Bool) (k : ℕ) (s : OrigTerm)
    (dvv : M.Carrier) (C : HigherObj M.Carrier) (env : ℕ → M.Carrier)
    (hTE : TotalEnvMatches M.toUniverseModel C env)
    (hθ : useTheta = false → hasThetaTerm s = false) :
    OrigTermTruth hDom useTheta k (.univ s) dvv C ↔
      ∃ v : M.Carrier, OrigTermTruth hDom useTheta k s v C ∧
        dvv = origUnivM hDom k v := by
  rw [origTermTruth_iff hDom hTE]
  constructor
  · rintro ⟨hth, hv⟩
    refine ⟨OrigEvalTermM hDom useTheta k env s, ?_, ?_⟩
    · rw [origTermTruth_iff hDom hTE]
      exact ⟨fun hf => by simpa [hasThetaTerm] using hth hf, rfl⟩
    · rw [hv]; simp [OrigEvalTermM]
  · rintro ⟨v, hv, hdvv⟩
    rw [origTermTruth_iff hDom hTE] at hv
    refine ⟨?_, ?_⟩
    · intro hf; simpa [hasThetaTerm] using hv.1 hf
    · rw [hdvv, hv.2]; simp [OrigEvalTermM]

private theorem origTermTruth_theta_iff {h : ∃ κ : Ordinal.{0}, TI κ}
    {M : LNGNAdmissibleModel.{1}}
    (hDom : OrigDomModel h M) (useTheta : Bool) (k : ℕ) (s : OrigTerm)
    (dvv : M.Carrier) (C : HigherObj M.Carrier) (env : ℕ → M.Carrier)
    (hTE : TotalEnvMatches M.toUniverseModel C env)
    (hpre : useTheta = false → hasThetaTerm (.theta s) = false) :
    OrigTermTruth hDom useTheta k (.theta s) dvv C ↔
      ∃ v : M.Carrier, OrigTermTruth hDom useTheta k s v C ∧
        dvv = origThetaM hDom k v := by
  have huse : useTheta = true := by
    cases useTheta with
    | false => have hh := hpre rfl; simp [hasThetaTerm] at hh
    | true => rfl
  subst huse
  rw [origTermTruth_iff hDom hTE]
  constructor
  · rintro ⟨hth, hv⟩
    refine ⟨OrigEvalTermM hDom true k env s, ?_, ?_⟩
    · rw [origTermTruth_iff hDom hTE]
      exact ⟨fun hf => by simp at hf, rfl⟩
    · rw [hv]; simp [OrigEvalTermM]
  · rintro ⟨v, hv, hdvv⟩
    rw [origTermTruth_iff hDom hTE] at hv
    refine ⟨fun hf => by simp at hf, ?_⟩
    rw [hdvv, hv.2]; simp [OrigEvalTermM]

/-! ## The five canonical term rule evaluations -/

theorem origSatTermVarRuleEval_canon {h : ∃ κ : Ordinal.{0}, TI κ}
    {M : LNGNAdmissibleModel.{1}}
    (hDom : OrigDomModel h M) (useTheta : Bool)
    (trPred : HigherObj M.Carrier → HigherObj M.Carrier → Prop) {cd : ℕ}
    (cIdx : ChoraIndex) (hcd : cIdx.toNat < cd)
    (x : HigherObj M.Carrier) (cEnv : Fin cd → MetaClass M.Carrier)
    (hcEnv : cEnv ⟨cIdx.toNat, hcd⟩ = origSatMetaClass hDom useTheta) :
    origSatTermRuleEval M.toUniverseModel trPred cd cIdx
      origSatTermVarExtraF.{1} origSatTermVarRhsF x cEnv := by
  intro A B C D E F hG hX hS hR hg hx
  rcases origSatGuard_unpack hDom trPred cIdx hcd A B C D E F hG x cEnv hg with
    ⟨k, env, hA, hB, hC1, hCL, hTE, hmem⟩
  rcases (origSatTermVarExtraF_eval (cd := cd) M.toUniverseModel trPred x cEnv A B C D E F hX).1 hx with
    ⟨vv, ev, fv, sv, hD, hE, hF, hsvp, hfvc⟩
  have hsym : sv = symCode (.var ev) := (origSymVarPred_iff_symCode ev sv).1 hsvp
  have hfveq : fv = origTermCode (.var ev) := by
    rw [hfvc, hsym]; simp [origTermCode, toTokensTerm]
  have v1 : WellScopedChoraTerm 6 (var 1) = true := wellScoped_var (d := 6) (k := 1) (by omega)
  have v2 : WellScopedChoraTerm 6 (var 2) = true := wellScoped_var (d := 6) (k := 2) (by omega)
  have v3 : WellScopedChoraTerm 6 (var 3) = true := wellScoped_var (d := 6) (k := 3) (by omega)
  let env6 : Fin 6 → HigherObj M.Carrier := origRuleEnv A B C D E F Fin.elim0
  constructor
  · intro hsat
    rcases (origTermSatAt_canon_iff hDom useTheta trPred cIdx hcd A B C D E F k fv vv
      hA hF hD hC1 hCL hS x cEnv hcEnv).1 hsat with ⟨t, htv, hT⟩
    have ht : t = .var ev := origTermCode_injective (htv.symm.trans hfveq)
    subst ht
    have hvv : vv = env ev := (origTermTruth_var_iff hDom useTheta k ev vv C env hTE).1 hT
    refine (origEnvLookupF_eval_cd M.toUniverseModel trPred (var 3) (var 1) (var 2)
      v3 v1 v2 hR x env6 cEnv).2 ?_
    refine ⟨ev, env ev, ?_, ?_, ?_⟩
    · rw [bTermEval_var1 M.toUniverseModel A B C D E F x v1]; exact hE
    · rw [bTermEval_var2 M.toUniverseModel A B C D E F x v2, hD, hvv]
    · rw [bTermEval_var3 M.toUniverseModel A B C D E F x v3]
      exact (hTE.2.2 ev (env ev)).2 rfl
  · intro hrhs
    rcases (origEnvLookupF_eval_cd M.toUniverseModel trPred (var 3) (var 1) (var 2)
      v3 v1 v2 hR x env6 cEnv).1 hrhs with ⟨ev', yv, hE', hD2, hlook⟩
    rw [bTermEval_var1 M.toUniverseModel A B C D E F x v1, hE] at hE'
    have heq : ev = ev' :=
      M.toUniverseModel.natEmbed_inj (baseObj_injective M.toUniverseModel hE')
    subst heq
    rw [bTermEval_var2 M.toUniverseModel A B C D E F x v2, hD] at hD2
    have hyv : vv = yv := baseObj_injective M.toUniverseModel hD2
    rw [bTermEval_var3 M.toUniverseModel A B C D E F x v3] at hlook
    have hmemv : yv = env ev := (hTE.2.2 ev yv).1 hlook
    rw [origTermSatAt_canon_iff hDom useTheta trPred cIdx hcd A B C D E F k fv vv
      hA hF hD hC1 hCL hS x cEnv hcEnv]
    refine ⟨.var ev, hfveq, ?_⟩
    exact (origTermTruth_var_iff hDom useTheta k ev vv C env hTE).2 (by rw [hyv, hmemv])

theorem origSatTermConstRuleEval_canon {h : ∃ κ : Ordinal.{0}, TI κ}
    {M : LNGNAdmissibleModel.{1}}
    (hDom : OrigDomModel h M) (useTheta : Bool)
    (trPred : HigherObj M.Carrier → HigherObj M.Carrier → Prop) {cd : ℕ}
    (cIdx : ChoraIndex) (hcd : cIdx.toNat < cd)
    (x : HigherObj M.Carrier) (cEnv : Fin cd → MetaClass M.Carrier)
    (hcEnv : cEnv ⟨cIdx.toNat, hcd⟩ = origSatMetaClass hDom useTheta) :
    origSatTermRuleEval M.toUniverseModel trPred cd cIdx
      origSatTermConstExtraF.{1} origSatTermConstRhsF x cEnv := by
  intro A B C D E F hG hX hS hR hg hx
  rcases origSatGuard_unpack hDom trPred cIdx hcd A B C D E F hG x cEnv hg with
    ⟨k, env, hA, hB, hC1, hCL, hTE, hmem⟩
  rcases (origSatTermConstExtraF_eval (cd := cd) M.toUniverseModel trPred x cEnv A B C D E F hX).1 hx with
    ⟨vv, ev, fv, sv, hD, hE, hF, hsvp, hfvc⟩
  have hsym : sv = symCode (.const ev) := (origSymConstPred_iff_symCode ev sv).1 hsvp
  have hfveq : fv = origTermCode (.const ev) := by
    rw [hfvc, hsym]; simp [origTermCode, toTokensTerm]
  have v2 : WellScopedChoraTerm 6 (var 2) = true := wellScoped_var (d := 6) (k := 2) (by omega)
  let env6 : Fin 6 → HigherObj M.Carrier := origRuleEnv A B C D E F Fin.elim0
  unfold origSatTermConstRhsF at hR ⊢
  rw [origZeroF_eval_cd M.toUniverseModel trPred (var 2) hR v2 x env6 cEnv]
  rw [bTermEval_var2 M.toUniverseModel A B C D E F x v2]
  constructor
  · intro hsat
    rcases (origTermSatAt_canon_iff hDom useTheta trPred cIdx hcd A B C D E F k fv vv
      hA hF hD hC1 hCL hS x cEnv hcEnv).1 hsat with ⟨t, htv, hT⟩
    have ht : t = .const ev := origTermCode_injective (htv.symm.trans hfveq)
    subst ht
    have hvv : vv = M.toUniverseModel.natEmbed 0 :=
      (origTermTruth_const_iff hDom useTheta k ev vv C env hTE).1 hT
    rw [hD, hvv]
  · intro hD0
    have hvv : vv = M.toUniverseModel.natEmbed 0 :=
      baseObj_injective M.toUniverseModel (hD.symm.trans hD0)
    rw [origTermSatAt_canon_iff hDom useTheta trPred cIdx hcd A B C D E F k fv vv
      hA hF hD hC1 hCL hS x cEnv hcEnv]
    exact ⟨.const ev, hfveq, (origTermTruth_const_iff hDom useTheta k ev vv C env hTE).2 hvv⟩

theorem origSatTermFuncRuleEval_canon {h : ∃ κ : Ordinal.{0}, TI κ}
    {M : LNGNAdmissibleModel.{1}}
    (hDom : OrigDomModel h M) (useTheta : Bool)
    (trPred : HigherObj M.Carrier → HigherObj M.Carrier → Prop) {cd : ℕ}
    (cIdx : ChoraIndex) (hcd : cIdx.toNat < cd)
    (x : HigherObj M.Carrier) (cEnv : Fin cd → MetaClass M.Carrier)
    (hcEnv : cEnv ⟨cIdx.toNat, hcd⟩ = origSatMetaClass hDom useTheta) :
    origSatTermRuleEval M.toUniverseModel trPred cd cIdx
      (origSatTermFuncExtraF.{1} useTheta) origSatTermFuncRhsF x cEnv := by
  intro A B C D E F hG hX hS hR hg hx
  rcases origSatGuard_unpack hDom trPred cIdx hcd A B C D E F hG x cEnv hg with
    ⟨k, env, hA, hB, hC1, hCL, hTE, hmem⟩
  have hxF := (origSatTermFuncExtraF_eval (cd := cd) M.toUniverseModel trPred useTheta A B C D E F hX x cEnv).1 hx
  unfold TermFuncCode at hxF
  rcases hxF with ⟨vv, ev, fv, hD, hE, hF, idx, ts, hts, hArgs, hCode⟩
  have v2 : WellScopedChoraTerm 6 (var 2) = true := wellScoped_var (d := 6) (k := 2) (by omega)
  let env6 : Fin 6 → HigherObj M.Carrier := origRuleEnv A B C D E F Fin.elim0
  unfold origSatTermFuncRhsF at hR ⊢
  rw [origZeroF_eval_cd M.toUniverseModel trPred (var 2) hR v2 x env6 cEnv]
  rw [bTermEval_var2 M.toUniverseModel A B C D E F x v2]
  constructor
  · intro hsat
    rcases (origTermSatAt_canon_iff hDom useTheta trPred cIdx hcd A B C D E F k fv vv
      hA hF hD hC1 hCL hS x cEnv hcEnv).1 hsat with ⟨t, htv, hT⟩
    have ht : t = .func idx ts := origTermCode_injective (htv.symm.trans hCode)
    subst ht
    have hvv : vv = M.toUniverseModel.natEmbed 0 :=
      (origTermTruth_func_iff hDom useTheta k idx ts vv C env hTE hts).1 hT
    rw [hD, hvv]
  · intro hD0
    have hvv : vv = M.toUniverseModel.natEmbed 0 :=
      baseObj_injective M.toUniverseModel (hD.symm.trans hD0)
    rw [origTermSatAt_canon_iff hDom useTheta trPred cIdx hcd A B C D E F k fv vv
      hA hF hD hC1 hCL hS x cEnv hcEnv]
    exact ⟨.func idx ts, hCode, (origTermTruth_func_iff hDom useTheta k idx ts vv C env hTE hts).2 hvv⟩

theorem origSatTermUnivRuleEval_canon {h : ∃ κ : Ordinal.{0}, TI κ}
    {M : LNGNAdmissibleModel.{1}}
    (hDom : OrigDomModel h M) (useTheta : Bool)
    (trPred : HigherObj M.Carrier → HigherObj M.Carrier → Prop) {cd : ℕ}
    (cIdx : ChoraIndex) (hcd : cIdx.toNat < cd)
    (x : HigherObj M.Carrier) (cEnv : Fin cd → MetaClass M.Carrier)
    (hcEnv : cEnv ⟨cIdx.toNat, hcd⟩ = origSatMetaClass hDom useTheta) :
    origSatTermRuleEval M.toUniverseModel trPred cd cIdx
      (origSatTermUnivExtraF.{1} useTheta) (origSatTermUnivRhsF cIdx) x cEnv := by
  intro A B C D E F hG hX hS hR hg hx
  rcases origSatGuard_unpack hDom trPred cIdx hcd A B C D E F hG x cEnv hg with
    ⟨k, env, hA, hB, hC1, hCL, hTE, hmem⟩
  have hxU := (origSatTermUnivExtraF_eval (cd := cd) M.toUniverseModel trPred useTheta A B C D E F hX x cEnv).1 hx
  unfold TermUnivCode at hxU
  rcases hxU with ⟨vv, ev, fv, hD, hE, hF, s, hsθ, hs, hfv⟩
  rw [origSatTermUnivRhsF_eval hDom useTheta trPred cIdx hcd A B C D E F k ev
    hA hB hE hC1 hCL hR x cEnv hcEnv s hs]
  constructor
  · intro hsat
    rcases (origTermSatAt_canon_iff hDom useTheta trPred cIdx hcd A B C D E F k fv vv
      hA hF hD hC1 hCL hS x cEnv hcEnv).1 hsat with ⟨t, htv, hT⟩
    have ht : t = .univ s := origTermCode_injective (htv.symm.trans hfv)
    subst ht
    rcases (origTermTruth_univ_iff hDom useTheta k s vv C env hTE hsθ).1 hT with
      ⟨v', hv', hvv⟩
    have hmemv : M.mem v' (univCarrier M (origCnf k)) := by
      rw [origTermTruth_iff hDom hTE] at hv'
      rw [hv'.2]
      exact origEvalTermM_mem_univCarrier hDom useTheta hmem s
    exact ⟨v', hmemv, hv', by rw [hD, hvv]⟩
  · rintro ⟨v', hmemv, hv', hDv'⟩
    have hvv : vv = origUnivM hDom k v' :=
      baseObj_injective M.toUniverseModel (hD.symm.trans hDv')
    rw [origTermSatAt_canon_iff hDom useTheta trPred cIdx hcd A B C D E F k fv vv
      hA hF hD hC1 hCL hS x cEnv hcEnv]
    refine ⟨.univ s, hfv, ?_⟩
    exact (origTermTruth_univ_iff hDom useTheta k s vv C env hTE hsθ).2 ⟨v', hv', hvv⟩

theorem origSatTermThetaRuleEval_canon {h : ∃ κ : Ordinal.{0}, TI κ}
    {M : LNGNAdmissibleModel.{1}}
    (hDom : OrigDomModel h M)
    (trPred : HigherObj M.Carrier → HigherObj M.Carrier → Prop)
    (cIdx : ChoraIndex) (hcd : cIdx.toNat < 2)
    (x : HigherObj M.Carrier) (cEnv : Fin 2 → MetaClass M.Carrier)
    (hcEnv : cEnv ⟨cIdx.toNat, hcd⟩ = origSatMetaClass hDom true)
    (hSm : OrigSatClosedInU hDom false (cEnv 1) (cEnv 1)) :
    origSatTermRuleEval M.toUniverseModel trPred 2 cIdx
      origSatTermThetaExtraF.{1} (origSatTermThetaRhsF cIdx) x cEnv := by
  intro A B C D E F hG hX hS hR hg hx
  rcases origSatGuard_unpack hDom trPred cIdx hcd A B C D E F hG x cEnv hg with
    ⟨k, env, hA, hB, hC1, hCL, hTE, hmem⟩
  have hxT := (origSatTermThetaExtraF_eval (cd := 2) M.toUniverseModel trPred A B C D E F hX x cEnv).1 hx
  unfold TermThetaCode at hxT
  rcases hxT with ⟨vv, ev, fv, hD, hE, hF, s, hs, hfv⟩
  rw [origSatTermThetaRhsF_eval hDom true trPred cIdx hcd A B C D E F k ev vv
    hA hB hE hD hC1 hCL hR x cEnv hcEnv hSm s hs]
  constructor
  · intro hsat
    rcases (origTermSatAt_canon_iff hDom true trPred cIdx hcd A B C D E F k fv vv
      hA hF hD hC1 hCL hS x cEnv hcEnv).1 hsat with ⟨t, htv, hT⟩
    have ht : t = .theta s := origTermCode_injective (htv.symm.trans hfv)
    subst ht
    rcases (origTermTruth_theta_iff hDom true k s vv C env hTE (fun hf => by simp at hf)).1 hT with
      ⟨v', hv', hvv⟩
    have hmemv : M.mem v' (univCarrier M (origCnf k)) := by
      rw [origTermTruth_iff hDom hTE] at hv'
      rw [hv'.2]
      exact origEvalTermM_mem_univCarrier hDom true hmem s
    exact ⟨v', hmemv, hv', by rw [hD, hvv]⟩
  · rintro ⟨v', hmemv, hv', hDv'⟩
    have hvv : vv = origThetaM hDom k v' :=
      baseObj_injective M.toUniverseModel (hD.symm.trans hDv')
    rw [origTermSatAt_canon_iff hDom true trPred cIdx hcd A B C D E F k fv vv
      hA hF hD hC1 hCL hS x cEnv hcEnv]
    refine ⟨.theta s, hfv, ?_⟩
    exact (origTermTruth_theta_iff hDom true k s vv C env hTE (fun hf => by simp at hf)).2
      ⟨v', hv', hvv⟩
