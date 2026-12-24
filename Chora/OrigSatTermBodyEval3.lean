/-
Copyright (c) 2026 Project Chora. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Project Chora
-/
module
public import Chora.OrigSatTermBodyEval2
/-!
# Semantic evaluation of the theta term clause

The theta-shift clause evaluates to `TermThetaCode` on the antecedent side.
On the right-hand side the object-language Henkin value formula is evaluated
for an arbitrary carrier-valued argument (its "formula code" slot may be any
base object, in which case the value is zero).
-/
set_option linter.style.longLine false
set_option linter.unusedSimpArgs false
set_option linter.style.multiGoal false
set_option linter.style.numericProjections false
set_option linter.longDeclaration false
set_option linter.unusedVariables false
@[expose] public section

universe u

/-! ## Rule-environment evaluations of the six variables -/

private theorem termEval_var0_ruleEnv (M : UniverseModel.{u}) (A B C D E F : HigherObj M.Carrier)
    (x : HigherObj M.Carrier) (h : WellScopedChoraTerm 6 (var 0) = true) :
    ChoraEvalTerm M (var 0) h x (origRuleEnv A B C D E F Fin.elim0) = F := by
  simp only [origRuleEnv]
  exact choraEvalTerm_var_zero M F x _ h

private theorem termEval_var1_ruleEnv (M : UniverseModel.{u}) (A B C D E F : HigherObj M.Carrier)
    (x : HigherObj M.Carrier) (h : WellScopedChoraTerm 6 (var 1) = true) :
    ChoraEvalTerm M (var 1) h x (origRuleEnv A B C D E F Fin.elim0) = E := by
  simp only [origRuleEnv]
  rw [choraEvalTerm_var_succ_auto M F x _ h]
  exact choraEvalTerm_var_zero M E x _ _

private theorem termEval_var2_ruleEnv (M : UniverseModel.{u}) (A B C D E F : HigherObj M.Carrier)
    (x : HigherObj M.Carrier) (h : WellScopedChoraTerm 6 (var 2) = true) :
    ChoraEvalTerm M (var 2) h x (origRuleEnv A B C D E F Fin.elim0) = D := by
  simp only [origRuleEnv]
  rw [choraEvalTerm_var_succ_auto M F x _ h, choraEvalTerm_var_succ_auto M E x _ _]
  exact choraEvalTerm_var_zero M D x _ _

private theorem termEval_var3_ruleEnv (M : UniverseModel.{u}) (A B C D E F : HigherObj M.Carrier)
    (x : HigherObj M.Carrier) (h : WellScopedChoraTerm 6 (var 3) = true) :
    ChoraEvalTerm M (var 3) h x (origRuleEnv A B C D E F Fin.elim0) = C := by
  simp only [origRuleEnv]
  rw [choraEvalTerm_var_succ_auto M F x _ h, choraEvalTerm_var_succ_auto M E x _ _,
    choraEvalTerm_var_succ_auto M D x _ _]
  exact choraEvalTerm_var_zero M C x _ _

private theorem termEval_var4_ruleEnv (M : UniverseModel.{u}) (A B C D E F : HigherObj M.Carrier)
    (x : HigherObj M.Carrier) (h : WellScopedChoraTerm 6 (var 4) = true) :
    ChoraEvalTerm M (var 4) h x (origRuleEnv A B C D E F Fin.elim0) = B := by
  simp only [origRuleEnv]
  rw [choraEvalTerm_var_succ_auto M F x _ h, choraEvalTerm_var_succ_auto M E x _ _,
    choraEvalTerm_var_succ_auto M D x _ _, choraEvalTerm_var_succ_auto M C x _ _]
  exact choraEvalTerm_var_zero M B x _ _

private theorem termEval_var5_ruleEnv (M : UniverseModel.{u}) (A B C D E F : HigherObj M.Carrier)
    (x : HigherObj M.Carrier) (h : WellScopedChoraTerm 6 (var 5) = true) :
    ChoraEvalTerm M (var 5) h x (origRuleEnv A B C D E F Fin.elim0) = A := by
  simp only [origRuleEnv]
  rw [choraEvalTerm_var_succ_auto M F x _ h, choraEvalTerm_var_succ_auto M E x _ _,
    choraEvalTerm_var_succ_auto M D x _ _, choraEvalTerm_var_succ_auto M C x _ _,
    choraEvalTerm_var_succ_auto M B x _ _]
  exact choraEvalTerm_var_zero M A x _ _

private theorem termMemF_eval_cd (M : UniverseModel.{u})
    (trPred : HigherObj M.Carrier → HigherObj M.Carrier → Prop) {d cd : ℕ}
    (u v : ChoraTerm) (hu : WellScopedChoraTerm d u = true)
    (hv : WellScopedChoraTerm d v = true)
    (h : WellScopedChora d cd (.m u v) = true)
    (a : HigherObj M.Carrier) (env : Fin d → HigherObj M.Carrier)
    (cEnv : Fin cd → MetaClass M.Carrier) :
    ChoraEvalWith M trPred (.m u v) h a env cEnv ↔
      higherMem M (ChoraEvalTerm M u hu a env) (ChoraEvalTerm M v hv a env) := by
  change higherMem M (ChoraEvalTerm M u ((Bool.and_eq_true _ _).mp h).1 a env)
    (ChoraEvalTerm M v ((Bool.and_eq_true _ _).mp h).2 a env) ↔ _
  rw [choraEvalTerm_proof_irrel M d u _ hu,
    choraEvalTerm_proof_irrel M d v _ hv]

/-! ## The theta function on arbitrary carrier arguments -/

private theorem origThetaM_eq_zero_of_not_unary {h : ∃ κ : Ordinal.{0}, TI κ}
    {M : LNGNAdmissibleModel.{1}} (hDom : OrigDomModel h M) {kv : ℕ} {fcv : M.Carrier}
    (hn : ¬ ∃ (nc : ℕ) (i : ℕ), fcv = M.natEmbed nc ∧ OrigUnaryNoThetaSem nc i) :
    origThetaM hDom kv fcv = M.natEmbed 0 := by
  have hval0 : hDom.val (M.natEmbed 0) = (∅ : ZFSet.{0}) := by
    rw [hDom.val_natEmbed, vnNat_zero]
  have h0mem : (∅ : ZFSet.{0}) ∈ ZFSet.vonNeumann (hDom.gamma) :=
    (hDom.val_mem_range (∅ : ZFSet.{0})).1 ⟨M.natEmbed 0, hval0⟩
  have hpre0 : origValPre hDom (∅ : ZFSet.{0}) = M.natEmbed 0 :=
    origValPre_eq hDom h0mem hval0
  have htheta : origHenkinAt h (origLevel kv) (hDom.val fcv) = ∅ := by
    unfold origHenkinAt
    by_cases hne : (origHenkinWitnessVals h (origLevel kv) (hDom.val fcv)).Nonempty
    · rw [dite_eq_left hne]
      exfalso
      rcases hne with ⟨y, P, i, hP, hfv, hc, hy⟩
      apply hn
      refine ⟨origMetaCode P, i, ?_, ?_⟩
      · apply hDom.val_injective
        rw [hc, hDom.val_natEmbed]
      · refine ⟨P, hP, rfl, ?_⟩
        intro k
        rw [hfv]
        simp
    · rw [dite_eq_right hne]
  unfold origThetaM
  rw [htheta, hpre0]

private theorem origHenkinAtValidF_fc_numeric {M : UniverseModel.{u}}
    (trPred : HigherObj M.Carrier → HigherObj M.Carrier → Prop) {d : ℕ}
    (kArg u fc w : ChoraTerm)
    (hk : WellScopedChoraTerm d kArg = true)
    (hu : WellScopedChoraTerm d u = true)
    (hfc : WellScopedChoraTerm d fc = true)
    (hw : WellScopedChoraTerm d w = true)
    (hws : WellScopedChora d 2 (origHenkinAtValidF.{u} kArg u fc w) = true)
    (a : HigherObj M.Carrier) (env : Fin d → HigherObj M.Carrier)
    (cEnv : Fin 2 → MetaClass M.Carrier) (fcv : M.Carrier)
    (hfcv : ChoraEvalTerm M fc hfc a env = baseObj M fcv)
    (hV : ChoraEvalWith M trPred (origHenkinAtValidF.{u} kArg u fc w) hws a env cEnv) :
    ∃ nc : ℕ, fcv = M.natEmbed nc := by
  unfold origHenkinAtValidF at hws hV
  have hbody1 := wf_existsF_body hws
  have hbody2 := wf_existsF_body hbody1
  have hA := wf_andF_left hbody2
  have hR1 := wf_andF_right hbody2
  have hB := wf_andF_left hR1
  have hR2 := wf_andF_right hR1
  rw [existsF_eval_canon M trPred _ hws hbody1 a env cEnv] at hV
  rcases hV with ⟨y1, hV⟩
  rw [existsF_eval_canon M trPred _ hbody1 hbody2 a (choraPushEnv y1 env) cEnv] at hV
  rcases hV with ⟨y2, hV⟩
  let env2 : Fin (d + 2) → HigherObj M.Carrier := choraPushEnv y2 (choraPushEnv y1 env)
  rw [andF_eval_canon M trPred _ _ hbody2 hA hR1 a env2 cEnv] at hV
  rcases hV with ⟨_, hV⟩
  rw [andF_eval_canon M trPred _ _ hR1 hB hR2 a env2 cEnv] at hV
  rcases hV with ⟨hBE, _⟩
  have hlf : WellScopedChoraTerm (d + 2) (liftTerm 2 fc) = true := wellScoped_liftTerm 2 hfc
  have hB0 : WellScopedChora (d + 2) 0 (stdNatF (liftTerm 2 fc)) = true :=
    stdNatF_wellScoped hlf
  rcases (stdNatF_eval M trPred (liftTerm 2 fc) hB0 hlf a env2 Fin.elim0).1 hBE with
    ⟨nc, hnc⟩
  have hnc' : ChoraEvalTerm M fc hfc a env = baseObj M (M.natEmbed nc) := by
    rw [← eval_lift2 M fc hlf y2 y1 a env hfc]
    exact hnc
  exact ⟨nc, baseObj_injective M (hfcv.symm.trans hnc')⟩

/-- Evaluation of the Henkin-value formula for an arbitrary carrier argument. -/
theorem origHenkinAtF_eval_gen {h : ∃ κ : Ordinal.{0}, TI κ} {M : LNGNAdmissibleModel.{1}}
    (hDom : OrigDomModel h M)
    (trPred : HigherObj M.Carrier → HigherObj M.Carrier → Prop) {d : ℕ}
    (kArg u fc w : ChoraTerm)
    (hk : WellScopedChoraTerm d kArg = true) (hu : WellScopedChoraTerm d u = true)
    (hfc : WellScopedChoraTerm d fc = true) (hw : WellScopedChoraTerm d w = true)
    (h : WellScopedChora d 2 (origHenkinAtF.{1} kArg u fc w) = true)
    (a : HigherObj M.Carrier) (env : Fin d → HigherObj M.Carrier)
    (cEnv : Fin 2 → MetaClass M.Carrier)
    (hSm : OrigSatClosedInU hDom false (cEnv 1) (cEnv 1))
    (kv : ℕ) (fcv wv : M.Carrier)
    (hkv : ChoraEvalTerm M.toUniverseModel kArg hk a env =
      baseObj M.toUniverseModel (M.natEmbed kv))
    (huv : ChoraEvalTerm M.toUniverseModel u hu a env =
      baseObj M.toUniverseModel (univCarrier M (origCnf kv)))
    (hfcv : ChoraEvalTerm M.toUniverseModel fc hfc a env = baseObj M.toUniverseModel fcv)
    (hwv : ChoraEvalTerm M.toUniverseModel w hw a env = baseObj M.toUniverseModel wv) :
    ChoraEvalWith M.toUniverseModel trPred (origHenkinAtF.{1} kArg u fc w) h a env cEnv ↔
      wv = origThetaM hDom kv fcv := by
  have hpair : (WellScopedChora d 2 (origHenkinAtValidF.{1} kArg u fc w) &&
      WellScopedChora d 2 (origHenkinAtInvalidF.{1} kArg u fc w)) = true := h
  have hVal : WellScopedChora d 2 (origHenkinAtValidF.{1} kArg u fc w) = true :=
    ((Bool.and_eq_true _ _).mp hpair).1
  have hInv : WellScopedChora d 2 (origHenkinAtInvalidF.{1} kArg u fc w) = true :=
    ((Bool.and_eq_true _ _).mp hpair).2
  unfold origHenkinAtF at h ⊢
  rw [orF_eval_canon M.toUniverseModel trPred _ _ h hVal hInv a env cEnv]
  by_cases hun : ∃ (nc : ℕ) (i : ℕ), fcv = M.natEmbed nc ∧ OrigUnaryNoThetaSem nc i
  · rcases hun with ⟨nc, i, hfcveq, hunary⟩
    have hfcv' : ChoraEvalTerm M.toUniverseModel fc hfc a env =
        baseObj M.toUniverseModel (M.natEmbed nc) := by
      rw [hfcv, hfcveq]
    have hwv' : ChoraEvalTerm M.toUniverseModel w hw a env =
        baseObj M.toUniverseModel wv := hwv
    constructor
    · rintro (hV | hI)
      · rcases (origHenkinAtValidF_eval hDom trPred kArg u fc w hk hu hfc hw hVal
          a env cEnv hSm kv nc wv hkv huv hfcv' hwv').1 hV with ⟨_, hwvθ⟩
        rw [hwvθ, hfcveq]
      · have hI' := (origHenkinAtInvalidF_eval M.toUniverseModel trPred kArg u fc w
          hfc hw hInv a env cEnv fcv wv hfcv hwv).1 hI
        exact absurd ⟨nc, hfcveq, i, hunary⟩ hI'.1
    · intro hwEq
      left
      exact (origHenkinAtValidF_eval hDom trPred kArg u fc w hk hu hfc hw hVal
        a env cEnv hSm kv nc wv hkv huv hfcv' hwv').2
        ⟨⟨i, hunary⟩, by rw [← hfcveq]; exact hwEq⟩
  · have hzero : origThetaM hDom kv fcv = M.natEmbed 0 :=
      origThetaM_eq_zero_of_not_unary hDom hun
    have hinv : ¬ (∃ nc : ℕ, fcv = M.natEmbed nc ∧ ∃ i : ℕ, OrigUnaryNoThetaSem nc i) := by
      rintro ⟨nc, heq, i, hi⟩
      exact hun ⟨nc, i, heq, hi⟩
    constructor
    · rintro (hV | hI)
      · rcases origHenkinAtValidF_fc_numeric trPred kArg u fc w hk hu hfc hw hVal
          a env cEnv fcv hfcv hV with ⟨nc, hfcveq⟩
        have hfcv' : ChoraEvalTerm M.toUniverseModel fc hfc a env =
            baseObj M.toUniverseModel (M.natEmbed nc) := by
          rw [hfcv, hfcveq]
        rcases (origHenkinAtValidF_eval hDom trPred kArg u fc w hk hu hfc hw hVal
          a env cEnv hSm kv nc wv hkv huv hfcv' hwv).1 hV with ⟨hunary, _⟩
        rcases hunary with ⟨i, hi⟩
        exact absurd ⟨nc, i, hfcveq, hi⟩ hun
      · have hI' := (origHenkinAtInvalidF_eval M.toUniverseModel trPred kArg u fc w
          hfc hw hInv a env cEnv fcv wv hfcv hwv).1 hI
        rw [hI'.2, hzero]
    · intro hwEq
      right
      refine (origHenkinAtInvalidF_eval M.toUniverseModel trPred kArg u fc w
        hfc hw hInv a env cEnv fcv wv hfcv hwv).2 ⟨hinv, ?_⟩
      rw [hwEq, hzero]

/-! ## Theta-shift clause -/

/-- Evaluation of the theta-clause antecedent: the value is a base object and
the code pair is a theta-shift code. -/
theorem origSatTermThetaExtraF_eval (M : UniverseModel.{u})
    (trPred : HigherObj M.Carrier → HigherObj M.Carrier → Prop) {cd : ℕ}
    (A B C D E F : HigherObj M.Carrier)
    (h : WellScopedChora 6 cd
      (origSatTermThetaExtraF.{u} (var 5) (var 4) (var 3) (var 2) (var 1) (var 0)) = true)
    (x : HigherObj M.Carrier) (cEnv : Fin cd → MetaClass M.Carrier) :
    ChoraEvalWith M trPred
        (origSatTermThetaExtraF.{u} (var 5) (var 4) (var 3) (var 2) (var 1) (var 0)) h x
        (origRuleEnv A B C D E F Fin.elim0) cEnv ↔
      ∃ (vv : M.Carrier) (ev fv : ℕ),
        D = baseObj M vv ∧ E = baseObj M (M.natEmbed ev) ∧
          F = baseObj M (M.natEmbed fv) ∧ TermThetaCode ev fv := by
  unfold origSatTermThetaExtraF at h ⊢
  unfold TermThetaCode
  have h1 := wf_andF_left h
  have hrest := wf_andF_right h
  have h2 := wf_andF_left hrest
  have hrest2 := wf_andF_right hrest
  have h3 := wf_andF_left hrest2
  have hrest3 := wf_andF_right hrest2
  have htheta := wf_andF_left hrest3
  have hchild := wf_andF_right hrest3
  have v0 : WellScopedChoraTerm 6 (var 0) = true := wellScoped_var (d := 6) (by omega)
  have v1 : WellScopedChoraTerm 6 (var 1) = true := wellScoped_var (d := 6) (k := 1) (by omega)
  have v2 : WellScopedChoraTerm 6 (var 2) = true := wellScoped_var (d := 6) (k := 2) (by omega)
  let env6 : Fin 6 → HigherObj M.Carrier := origRuleEnv A B C D E F Fin.elim0
  rw [andF_eval_canon M trPred _ _ h h1 hrest x env6 cEnv]
  rw [andF_eval_canon M trPred _ _ hrest h2 hrest2 x env6 cEnv]
  rw [andF_eval_canon M trPred _ _ hrest2 h3 hrest3 x env6 cEnv]
  rw [andF_eval_canon M trPred _ _ hrest3 htheta hchild x env6 cEnv]
  constructor
  · rintro ⟨hbaseE, hrestE⟩
    rcases hrestE with ⟨hstdEE, hrestE⟩
    rcases hrestE with ⟨hstdFE, hthetaE, hchildE⟩
    rcases (baseF_eval_exists M trPred (var 2) h1 v2 x env6 cEnv).1 hbaseE with ⟨vv, hvv⟩
    rcases (origStdNatF_eval_cd M trPred (var 1) h2 v1 x env6 cEnv).1 hstdEE with ⟨ev, hev⟩
    rcases (origStdNatF_eval_cd M trPred (var 0) h3 v0 x env6 cEnv).1 hstdFE with ⟨fv, hfv⟩
    have hD : D = baseObj M vv :=
      (termEval_var2_ruleEnv M A B C D E F x v2).symm.trans hvv
    have hE : E = baseObj M (M.natEmbed ev) :=
      (termEval_var1_ruleEnv M A B C D E F x v1).symm.trans hev
    have hF : F = baseObj M (M.natEmbed fv) :=
      (termEval_var0_ruleEnv M A B C D E F x v0).symm.trans hfv
    rcases (origSyntaxChildF_eval_cd M trPred true 0 (by decide) (var 1) v1 hchild
      x env6 cEnv ev hev).1 hchildE with ⟨_, s, hsθ, hs⟩ | ⟨h02, _⟩
    · rcases (origCodeThetaF_eval_cd M trPred (var 1) (var 0) v1 v0 htheta
        x env6 cEnv ev fv hev hfv ⟨s, hs⟩).1 hthetaE with ⟨s', hs', hfv'⟩
      have hs'e : s' = s := origTermCode_injective (hs'.symm.trans hs)
      subst hs'e
      exact ⟨vv, ev, fv, hD, hE, hF, s', hs', hfv'⟩
    · omega
  · rintro ⟨vv, ev, fv, hD, hE, hF, s, hs, hfv⟩
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · exact (baseF_eval_exists M trPred (var 2) h1 v2 x env6 cEnv).2
        ⟨vv, by rw [termEval_var2_ruleEnv]; exact hD⟩
    · exact (origStdNatF_eval_cd M trPred (var 1) h2 v1 x env6 cEnv).2
        ⟨ev, by rw [termEval_var1_ruleEnv]; exact hE⟩
    · exact (origStdNatF_eval_cd M trPred (var 0) h3 v0 x env6 cEnv).2
        ⟨fv, by rw [termEval_var0_ruleEnv]; exact hF⟩
    · refine (origCodeThetaF_eval_cd M trPred (var 1) (var 0) v1 v0 htheta
        x env6 cEnv ev fv ?_ ?_ ⟨s, hs⟩).2 ⟨s, hs, hfv⟩
      · rw [termEval_var1_ruleEnv]; exact hE
      · rw [termEval_var0_ruleEnv]; exact hF
    · refine (origSyntaxChildF_eval_cd M trPred true 0 (by decide) (var 1) v1 hchild
        x env6 cEnv ev ?_).2 (Or.inl ⟨rfl, s, fun hf => by simp at hf, hs⟩)
      rw [termEval_var1_ruleEnv]; exact hE

/-- Evaluation of the theta-clause right-hand side at the canonical
satisfaction class: there is a carrier value satisfying the subterm code, and
the value is the theta operation applied to it. -/
theorem origSatTermThetaRhsF_eval {h : ∃ κ : Ordinal.{0}, TI κ} {M : LNGNAdmissibleModel.{1}}
    (hDom : OrigDomModel h M) (useTheta : Bool)
    (trPred : HigherObj M.Carrier → HigherObj M.Carrier → Prop)
    (cIdx : ChoraIndex) (hcd : cIdx.toNat < 2)
    (A B C D E F : HigherObj M.Carrier) (k sv : ℕ) (dv : M.Carrier)
    (hA : A = baseObj M.toUniverseModel (M.natEmbed k))
    (hB : B = baseObj M.toUniverseModel (univCarrier M (origCnf k)))
    (hE : E = baseObj M.toUniverseModel (M.natEmbed sv))
    (hD : D = baseObj M.toUniverseModel dv)
    (hC1 : C.1 = 1) (hCL : IsLayer12Like M.toUniverseModel C)
    (h : WellScopedChora 6 2
      (origSatTermThetaRhsF cIdx (var 5) (var 4) (var 3) (var 2) (var 1) (var 0)) = true)
    (x : HigherObj M.Carrier) (cEnv : Fin 2 → MetaClass M.Carrier)
    (hcEnv : cEnv ⟨cIdx.toNat, hcd⟩ = origSatMetaClass hDom useTheta)
    (hSm : OrigSatClosedInU hDom false (cEnv 1) (cEnv 1))
    (s : OrigTerm) (hsv : sv = origTermCode s) :
    ChoraEvalWith M.toUniverseModel trPred
        (origSatTermThetaRhsF cIdx (var 5) (var 4) (var 3) (var 2) (var 1) (var 0)) h x
        (origRuleEnv A B C D E F Fin.elim0) cEnv ↔
      ∃ (vv : M.Carrier),
        M.mem vv (univCarrier M (origCnf k)) ∧
          OrigTermTruth hDom useTheta k s vv C ∧
          D = baseObj M.toUniverseModel (origThetaM hDom k vv) := by
  unfold origSatTermThetaRhsF at h ⊢
  have hbody := wf_existsF_body h
  have hbaseW := wf_andF_left hbody
  have hrest := wf_andF_right hbody
  have hmemW := wf_andF_left hrest
  have hrest2 := wf_andF_right hrest
  have hsatW := wf_andF_left hrest2
  have hthetaW := wf_andF_right hrest2
  have v0_6 : WellScopedChoraTerm 6 (var 0) = true := wellScoped_var (d := 6) (by omega)
  have v1_6 : WellScopedChoraTerm 6 (var 1) = true :=
    wellScoped_var (d := 6) (k := 1) (by omega)
  have v2_6 : WellScopedChoraTerm 6 (var 2) = true :=
    wellScoped_var (d := 6) (k := 2) (by omega)
  have v3_6 : WellScopedChoraTerm 6 (var 3) = true :=
    wellScoped_var (d := 6) (k := 3) (by omega)
  have v4_6 : WellScopedChoraTerm 6 (var 4) = true :=
    wellScoped_var (d := 6) (k := 4) (by omega)
  have v5_6 : WellScopedChoraTerm 6 (var 5) = true :=
    wellScoped_var (d := 6) (k := 5) (by omega)
  have hvar0_7 : WellScopedChoraTerm 7 (var 0) = true :=
    wellScoped_var (d := 7) (by omega)
  have hla : WellScopedChoraTerm 7 (liftTerm 1 (var 5)) = true := wellScoped_liftTerm 1 v5_6
  have hlb : WellScopedChoraTerm 7 (liftTerm 1 (var 4)) = true := wellScoped_liftTerm 1 v4_6
  have hlc : WellScopedChoraTerm 7 (liftTerm 1 (var 3)) = true := wellScoped_liftTerm 1 v3_6
  have hld : WellScopedChoraTerm 7 (liftTerm 1 (var 2)) = true := wellScoped_liftTerm 1 v2_6
  have hle : WellScopedChoraTerm 7 (liftTerm 1 (var 1)) = true := wellScoped_liftTerm 1 v1_6
  let env6 : Fin 6 → HigherObj M.Carrier := origRuleEnv A B C D E F Fin.elim0
  rw [existsF_eval_canon M.toUniverseModel trPred _ h hbody x env6 cEnv]
  constructor
  · rintro ⟨y, hy⟩
    let env7 : Fin 7 → HigherObj M.Carrier := choraPushEnv y env6
    rw [andF_eval_canon M.toUniverseModel trPred _ _ hbody hbaseW hrest x env7 cEnv] at hy
    rcases hy with ⟨hbaseE, hy⟩
    rw [andF_eval_canon M.toUniverseModel trPred _ _ hrest hmemW hrest2 x env7 cEnv] at hy
    rcases hy with ⟨hmemE, hy⟩
    rw [andF_eval_canon M.toUniverseModel trPred _ _ hrest2 hsatW hthetaW x env7 cEnv] at hy
    rcases hy with ⟨hsatE, hthetaE⟩
    rcases (baseF_eval_exists M.toUniverseModel trPred (var 0) hbaseW hvar0_7 x env7 cEnv).1
      hbaseE with ⟨w, hw⟩
    have hyw : y = baseObj M.toUniverseModel w :=
      (choraEvalTerm_var_zero M.toUniverseModel y x env6 hvar0_7).symm.trans hw
    have hyeq : ChoraEvalTerm M.toUniverseModel (var 0) hvar0_7 x env7 =
        baseObj M.toUniverseModel w := by
      rw [choraEvalTerm_var_zero M.toUniverseModel y x env6 hvar0_7]; exact hyw
    have hbeq : ChoraEvalTerm M.toUniverseModel (liftTerm 1 (var 4)) hlb x env7 =
        baseObj M.toUniverseModel (univCarrier M (origCnf k)) := by
      rw [eval_lift1 M.toUniverseModel (var 4) hlb y x env6 v4_6,
        termEval_var4_ruleEnv M.toUniverseModel A B C D E F x v4_6, hB]
    have hceq : ChoraEvalTerm M.toUniverseModel (liftTerm 1 (var 3)) hlc x env7 = C := by
      rw [eval_lift1 M.toUniverseModel (var 3) hlc y x env6 v3_6,
        termEval_var3_ruleEnv M.toUniverseModel A B C D E F x v3_6]
    have hmem := (termMemF_eval_cd M.toUniverseModel trPred (var 0) (liftTerm 1 (var 4))
      hvar0_7 hlb hmemW x env7 cEnv).1 hmemE
    rw [hyeq, hbeq] at hmem
    have hmem' : M.mem w (univCarrier M (origCnf k)) :=
      (higherMem_base M.toUniverseModel w (univCarrier M (origCnf k))).1 hmem
    have hEnv1 : (ChoraEvalTerm M.toUniverseModel (liftTerm 1 (var 3)) hlc x env7).1 = 1 := by
      rw [hceq]; exact hC1
    have hEnvL : IsLayer12Like M.toUniverseModel
        (ChoraEvalTerm M.toUniverseModel (liftTerm 1 (var 3)) hlc x env7) := by
      rw [hceq]; exact hCL
    rcases (origTermSatAtF_eval_canonical hDom useTheta trPred cIdx hcd
      (liftTerm 1 (var 5)) (liftTerm 1 (var 1)) (var 0) (liftTerm 1 (var 3))
      hla hle hvar0_7 hlc hsatW x env7 cEnv hcEnv hEnv1 hEnvL).1 hsatE with
      ⟨cf, tcv, vv, h1, h2, h3, k', t, hk', htcode, hT⟩
    have h1A : ChoraEvalTerm M.toUniverseModel (liftTerm 1 (var 5)) hla x env7 = A := by
      rw [eval_lift1 M.toUniverseModel (var 5) hla y x env6 v5_6,
        termEval_var5_ruleEnv M.toUniverseModel A B C D E F x v5_6]
    have h2E : ChoraEvalTerm M.toUniverseModel (liftTerm 1 (var 1)) hle x env7 = E := by
      rw [eval_lift1 M.toUniverseModel (var 1) hle y x env6 v1_6,
        termEval_var1_ruleEnv M.toUniverseModel A B C D E F x v1_6]
    rw [h1A, hA] at h1
    rw [h2E, hE] at h2
    have hk_eq : k = k' :=
      M.toUniverseModel.natEmbed_inj ((baseObj_injective M.toUniverseModel h1).trans hk')
    have hvv : vv = w := baseObj_injective M.toUniverseModel (h3.symm.trans hyeq)
    have h2' : M.toUniverseModel.natEmbed sv =
        M.toUniverseModel.natEmbed (origTermCode t) :=
      (baseObj_injective M.toUniverseModel h2).trans htcode
    have ht_eq : t = s := origTermCode_injective
      ((M.toUniverseModel.natEmbed_inj h2').symm.trans hsv)
    have hT' : OrigTermTruth hDom useTheta k s w C := by
      rw [hceq] at hT
      rw [← hk_eq, ht_eq, hvv] at hT
      exact hT
    have hdeq : ChoraEvalTerm M.toUniverseModel (liftTerm 1 (var 2)) hld x env7 = D := by
      rw [eval_lift1 M.toUniverseModel (var 2) hld y x env6 v2_6,
        termEval_var2_ruleEnv M.toUniverseModel A B C D E F x v2_6]
    have hkvE : ChoraEvalTerm M.toUniverseModel (liftTerm 1 (var 5)) hla x env7 =
        baseObj M.toUniverseModel (M.natEmbed k) := by
      rw [h1A, hA]
    have hwvE : ChoraEvalTerm M.toUniverseModel (liftTerm 1 (var 2)) hld x env7 =
        baseObj M.toUniverseModel dv := by
      rw [hdeq, hD]
    have hthetaV := (origHenkinAtF_eval_gen hDom trPred
      (liftTerm 1 (var 5)) (liftTerm 1 (var 4)) (var 0) (liftTerm 1 (var 2))
      hla hlb hvar0_7 hld hthetaW x env7 cEnv hSm k w dv hkvE hbeq hyeq hwvE).1 hthetaE
    exact ⟨w, hmem', hT', by rw [hD, hthetaV]⟩
  · rintro ⟨vv, hmemV, hT, hDv⟩
    let y : HigherObj M.Carrier := baseObj M.toUniverseModel vv
    refine ⟨y, ?_⟩
    let env7 : Fin 7 → HigherObj M.Carrier := choraPushEnv y env6
    rw [andF_eval_canon M.toUniverseModel trPred _ _ hbody hbaseW hrest x env7 cEnv]
    rw [andF_eval_canon M.toUniverseModel trPred _ _ hrest hmemW hrest2 x env7 cEnv]
    rw [andF_eval_canon M.toUniverseModel trPred _ _ hrest2 hsatW hthetaW x env7 cEnv]
    have hyeq : ChoraEvalTerm M.toUniverseModel (var 0) hvar0_7 x env7 =
        baseObj M.toUniverseModel vv := choraEvalTerm_var_zero M.toUniverseModel y x env6 hvar0_7
    have hbeq : ChoraEvalTerm M.toUniverseModel (liftTerm 1 (var 4)) hlb x env7 =
        baseObj M.toUniverseModel (univCarrier M (origCnf k)) := by
      rw [eval_lift1 M.toUniverseModel (var 4) hlb y x env6 v4_6,
        termEval_var4_ruleEnv M.toUniverseModel A B C D E F x v4_6, hB]
    have hceq : ChoraEvalTerm M.toUniverseModel (liftTerm 1 (var 3)) hlc x env7 = C := by
      rw [eval_lift1 M.toUniverseModel (var 3) hlc y x env6 v3_6,
        termEval_var3_ruleEnv M.toUniverseModel A B C D E F x v3_6]
    refine ⟨?_, ?_, ?_, ?_⟩
    · exact (baseF_eval_exists M.toUniverseModel trPred (var 0) hbaseW hvar0_7 x env7 cEnv).2
        ⟨vv, hyeq⟩
    · refine (termMemF_eval_cd M.toUniverseModel trPred (var 0) (liftTerm 1 (var 4))
        hvar0_7 hlb hmemW x env7 cEnv).2 ?_
      rw [hyeq, hbeq]
      exact (higherMem_base M.toUniverseModel vv (univCarrier M (origCnf k))).2 hmemV
    · have hEnv1 : (ChoraEvalTerm M.toUniverseModel (liftTerm 1 (var 3)) hlc x env7).1 = 1 := by
        rw [hceq]; exact hC1
      have hEnvL : IsLayer12Like M.toUniverseModel
          (ChoraEvalTerm M.toUniverseModel (liftTerm 1 (var 3)) hlc x env7) := by
        rw [hceq]; exact hCL
      refine (origTermSatAtF_eval_canonical hDom useTheta trPred cIdx hcd
        (liftTerm 1 (var 5)) (liftTerm 1 (var 1)) (var 0) (liftTerm 1 (var 3))
        hla hle hvar0_7 hlc hsatW x env7 cEnv hcEnv hEnv1 hEnvL).2 ?_
      refine ⟨M.toUniverseModel.natEmbed k,
        M.toUniverseModel.natEmbed (origTermCode s), vv, ?_, ?_, ?_,
        k, s, rfl, rfl, ?_⟩
      · rw [eval_lift1 M.toUniverseModel (var 5) hla y x env6 v5_6,
          termEval_var5_ruleEnv M.toUniverseModel A B C D E F x v5_6, hA]
      · rw [eval_lift1 M.toUniverseModel (var 1) hle y x env6 v1_6,
          termEval_var1_ruleEnv M.toUniverseModel A B C D E F x v1_6, hE, hsv]
      · exact hyeq
      · rw [hceq]; exact hT
    · have hdeq : ChoraEvalTerm M.toUniverseModel (liftTerm 1 (var 2)) hld x env7 = D := by
        rw [eval_lift1 M.toUniverseModel (var 2) hld y x env6 v2_6,
          termEval_var2_ruleEnv M.toUniverseModel A B C D E F x v2_6]
      have hkvE : ChoraEvalTerm M.toUniverseModel (liftTerm 1 (var 5)) hla x env7 =
          baseObj M.toUniverseModel (M.natEmbed k) := by
        rw [eval_lift1 M.toUniverseModel (var 5) hla y x env6 v5_6,
          termEval_var5_ruleEnv M.toUniverseModel A B C D E F x v5_6, hA]
      have hwvE : ChoraEvalTerm M.toUniverseModel (liftTerm 1 (var 2)) hld x env7 =
          baseObj M.toUniverseModel dv := by
        rw [hdeq, hD]
      have hdv : dv = origThetaM hDom k vv := by
        have hb : baseObj M.toUniverseModel dv = baseObj M.toUniverseModel (origThetaM hDom k vv) :=
          hD.symm.trans hDv
        exact baseObj_injective M.toUniverseModel hb
      refine (origHenkinAtF_eval_gen hDom trPred
        (liftTerm 1 (var 5)) (liftTerm 1 (var 4)) (var 0) (liftTerm 1 (var 2))
        hla hlb hvar0_7 hld hthetaW x env7 cEnv hSm k vv dv hkvE hbeq hyeq hwvE).2 ?_
      rw [hdv]
