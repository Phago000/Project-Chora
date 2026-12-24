/-
Copyright (c) 2026 Project Chora. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Project Chora
-/
module
public import Chora.OrigSatTermBodyEval
public import Chora.OrigSatTermCodeEvalF
public import Chora.OrigSatTermUnivCodeEvalF
public import Chora.OrigSatFormClosedEvalF
/-!
# Semantic evaluation of the function and universe term clauses

The function-symbol clause evaluates to the zero value and to the code shape
`TermFuncCode`.  The universe-shift clause evaluates to the existence of a
carrier value below the universe carrier, a true subterm and the universe
operation applied to that value.  The right-hand sides are evaluated with the
canonical record semantics at the class index `cIdx`.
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

/-! ## Function-symbol clause -/

/-- Evaluation of the function-clause antecedent at the six-push rule
environment: the value is a base object and the code is a function-term code. -/
theorem origSatTermFuncExtraF_eval (M : UniverseModel.{u})
    (trPred : HigherObj M.Carrier → HigherObj M.Carrier → Prop) {cd : ℕ}
    (useTheta : Bool) (A B C D E F : HigherObj M.Carrier)
    (h : WellScopedChora 6 cd
      (origSatTermFuncExtraF.{u} useTheta (var 5) (var 4) (var 3) (var 2) (var 1) (var 0)) = true)
    (x : HigherObj M.Carrier) (cEnv : Fin cd → MetaClass M.Carrier) :
    ChoraEvalWith M trPred
        (origSatTermFuncExtraF.{u} useTheta (var 5) (var 4) (var 3) (var 2) (var 1) (var 0)) h x
        (origRuleEnv A B C D E F Fin.elim0) cEnv ↔
      ∃ (vv : M.Carrier) (ev fv : ℕ),
        D = baseObj M vv ∧ E = baseObj M (M.natEmbed ev) ∧
          F = baseObj M (M.natEmbed fv) ∧ TermFuncCode useTheta ev fv := by
  unfold origSatTermFuncExtraF at h ⊢
  unfold TermFuncCode
  have h1 := wf_andF_left h
  have hrest := wf_andF_right h
  have h2 := wf_andF_left hrest
  have hrest2 := wf_andF_right hrest
  have h3 := wf_andF_left hrest2
  have hshape := wf_andF_right hrest2
  have v0 : WellScopedChoraTerm 6 (var 0) = true := wellScoped_var (d := 6) (by omega)
  have v1 : WellScopedChoraTerm 6 (var 1) = true := wellScoped_var (d := 6) (k := 1) (by omega)
  have v2 : WellScopedChoraTerm 6 (var 2) = true := wellScoped_var (d := 6) (k := 2) (by omega)
  let env6 : Fin 6 → HigherObj M.Carrier := origRuleEnv A B C D E F Fin.elim0
  rw [andF_eval_canon M trPred _ _ h h1 hrest x env6 cEnv]
  rw [andF_eval_canon M trPred _ _ hrest h2 hrest2 x env6 cEnv]
  rw [andF_eval_canon M trPred _ _ hrest2 h3 hshape x env6 cEnv]
  constructor
  · rintro ⟨hbaseE, hrestE⟩
    rcases hrestE with ⟨hstdEE, hrestE⟩
    rcases hrestE with ⟨hstdFE, hshapeE⟩
    rcases (baseF_eval_exists M trPred (var 2) h1 v2 x env6 cEnv).1 hbaseE with ⟨vv, hvv⟩
    rcases (origStdNatF_eval_cd M trPred (var 1) h2 v1 x env6 cEnv).1 hstdEE with ⟨ev, hev⟩
    rcases (origStdNatF_eval_cd M trPred (var 0) h3 v0 x env6 cEnv).1 hstdFE with ⟨fv, hfv⟩
    have hD : D = baseObj M vv :=
      (termEval_var2_ruleEnv M A B C D E F x v2).symm.trans hvv
    have hE : E = baseObj M (M.natEmbed ev) :=
      (termEval_var1_ruleEnv M A B C D E F x v1).symm.trans hev
    have hF : F = baseObj M (M.natEmbed fv) :=
      (termEval_var0_ruleEnv M A B C D E F x v0).symm.trans hfv
    rcases (origCodeFuncShapeF_eval_cd useTheta M trPred (var 1) (var 0) v1 v0 hshape
      x env6 cEnv ev fv hev hfv).1 hshapeE with ⟨idx, ts, hts, hArgs, hCode⟩
    exact ⟨vv, ev, fv, hD, hE, hF, idx, ts, hts, hArgs, hCode⟩
  · rintro ⟨vv, ev, fv, hD, hE, hF, idx, ts, hts, hArgs, hCode⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · exact (baseF_eval_exists M trPred (var 2) h1 v2 x env6 cEnv).2
        ⟨vv, by rw [termEval_var2_ruleEnv]; exact hD⟩
    · exact (origStdNatF_eval_cd M trPred (var 1) h2 v1 x env6 cEnv).2
        ⟨ev, by rw [termEval_var1_ruleEnv]; exact hE⟩
    · exact (origStdNatF_eval_cd M trPred (var 0) h3 v0 x env6 cEnv).2
        ⟨fv, by rw [termEval_var0_ruleEnv]; exact hF⟩
    · refine (origCodeFuncShapeF_eval_cd useTheta M trPred (var 1) (var 0) v1 v0 hshape
        x env6 cEnv ev fv ?_ ?_).2 ⟨idx, ts, hts, hArgs, hCode⟩
      · rw [termEval_var1_ruleEnv]; exact hE
      · rw [termEval_var0_ruleEnv]; exact hF

/-- Evaluation of the function-clause right-hand side: the value is zero. -/
theorem origSatTermFuncRhsF_eval (M : UniverseModel.{u})
    (trPred : HigherObj M.Carrier → HigherObj M.Carrier → Prop) {cd : ℕ}
    (A B C D E F : HigherObj M.Carrier)
    (h : WellScopedChora 6 cd
      (origSatTermFuncRhsF (var 5) (var 4) (var 3) (var 2) (var 1) (var 0)) = true)
    (x : HigherObj M.Carrier) (cEnv : Fin cd → MetaClass M.Carrier) :
    ChoraEvalWith M trPred
        (origSatTermFuncRhsF (var 5) (var 4) (var 3) (var 2) (var 1) (var 0)) h x
        (origRuleEnv A B C D E F Fin.elim0) cEnv ↔
      D = baseObj M (M.natEmbed 0) := by
  have v2 : WellScopedChoraTerm 6 (var 2) = true := wellScoped_var (d := 6) (k := 2) (by omega)
  unfold origSatTermFuncRhsF at h ⊢
  rw [origZeroF_eval_cd M trPred (var 2) h v2 x (origRuleEnv A B C D E F Fin.elim0) cEnv]
  rw [termEval_var2_ruleEnv M A B C D E F x v2]

/-! ## Universe-shift clause -/

private theorem univFnAt_origCnf_eq {h : ∃ κ : Ordinal.{0}, TI κ} {M : LNGNAdmissibleModel.{1}}
    (hDom : OrigDomModel h M) (k : ℕ) (w : M.Carrier)
    (hmem : M.mem w (univCarrier M (origCnf k))) :
    M.univFnAt (origCnf k) w = origUnivM hDom k w := by
  apply hDom.val_injective
  have hmem' : hDom.val w ∈ origU h (origCnf k).val.toOrdinal := by
    rw [← hDom.univCarrier_val (origCnf k)]
    exact (hDom.val_mem_iff w (univCarrier M (origCnf k))).1 hmem
  rw [hDom.univFnAt_val (origCnf k) w hmem']
  rw [val_origUnivM]
  rfl

/-- Evaluation of the universe-clause antecedent: the value is a base object and
the code pair is a universe-shift code. -/
theorem origSatTermUnivExtraF_eval (M : UniverseModel.{u})
    (trPred : HigherObj M.Carrier → HigherObj M.Carrier → Prop) {cd : ℕ}
    (useTheta : Bool) (A B C D E F : HigherObj M.Carrier)
    (h : WellScopedChora 6 cd
      (origSatTermUnivExtraF.{u} useTheta (var 5) (var 4) (var 3) (var 2) (var 1) (var 0)) = true)
    (x : HigherObj M.Carrier) (cEnv : Fin cd → MetaClass M.Carrier) :
    ChoraEvalWith M trPred
        (origSatTermUnivExtraF.{u} useTheta (var 5) (var 4) (var 3) (var 2) (var 1) (var 0)) h x
        (origRuleEnv A B C D E F Fin.elim0) cEnv ↔
      ∃ (vv : M.Carrier) (ev fv : ℕ),
        D = baseObj M vv ∧ E = baseObj M (M.natEmbed ev) ∧
          F = baseObj M (M.natEmbed fv) ∧ TermUnivCode useTheta ev fv := by
  unfold origSatTermUnivExtraF at h ⊢
  unfold TermUnivCode
  have h1 := wf_andF_left h
  have hrest := wf_andF_right h
  have h2 := wf_andF_left hrest
  have hrest2 := wf_andF_right hrest
  have h3 := wf_andF_left hrest2
  have hrest3 := wf_andF_right hrest2
  have huniv := wf_andF_left hrest3
  have hchild := wf_andF_right hrest3
  have v0 : WellScopedChoraTerm 6 (var 0) = true := wellScoped_var (d := 6) (by omega)
  have v1 : WellScopedChoraTerm 6 (var 1) = true := wellScoped_var (d := 6) (k := 1) (by omega)
  have v2 : WellScopedChoraTerm 6 (var 2) = true := wellScoped_var (d := 6) (k := 2) (by omega)
  let env6 : Fin 6 → HigherObj M.Carrier := origRuleEnv A B C D E F Fin.elim0
  rw [andF_eval_canon M trPred _ _ h h1 hrest x env6 cEnv]
  rw [andF_eval_canon M trPred _ _ hrest h2 hrest2 x env6 cEnv]
  rw [andF_eval_canon M trPred _ _ hrest2 h3 hrest3 x env6 cEnv]
  rw [andF_eval_canon M trPred _ _ hrest3 huniv hchild x env6 cEnv]
  constructor
  · rintro ⟨hbaseE, hrestE⟩
    rcases hrestE with ⟨hstdEE, hrestE⟩
    rcases hrestE with ⟨hstdFE, hunivE, hchildE⟩
    rcases (baseF_eval_exists M trPred (var 2) h1 v2 x env6 cEnv).1 hbaseE with ⟨vv, hvv⟩
    rcases (origStdNatF_eval_cd M trPred (var 1) h2 v1 x env6 cEnv).1 hstdEE with ⟨ev, hev⟩
    rcases (origStdNatF_eval_cd M trPred (var 0) h3 v0 x env6 cEnv).1 hstdFE with ⟨fv, hfv⟩
    have hD : D = baseObj M vv :=
      (termEval_var2_ruleEnv M A B C D E F x v2).symm.trans hvv
    have hE : E = baseObj M (M.natEmbed ev) :=
      (termEval_var1_ruleEnv M A B C D E F x v1).symm.trans hev
    have hF : F = baseObj M (M.natEmbed fv) :=
      (termEval_var0_ruleEnv M A B C D E F x v0).symm.trans hfv
    rcases (origSyntaxChildF_eval_cd M trPred useTheta 0 (by decide) (var 1) v1 hchild
      x env6 cEnv ev hev).1 hchildE with ⟨_, s, hsθ, hs⟩ | ⟨h02, _⟩
    · rcases (origCodeUnivF_eval_cd M trPred (var 1) (var 0) v1 v0 huniv
        x env6 cEnv ev fv hev hfv ⟨s, hs⟩).1 hunivE with ⟨s', hs', hfv'⟩
      have hs'e : s' = s := origTermCode_injective (hs'.symm.trans hs)
      subst hs'e
      exact ⟨vv, ev, fv, hD, hE, hF, s', hsθ, hs', hfv'⟩
    · omega
  · rintro ⟨vv, ev, fv, hD, hE, hF, s, hsθ, hs, hfv⟩
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · exact (baseF_eval_exists M trPred (var 2) h1 v2 x env6 cEnv).2
        ⟨vv, by rw [termEval_var2_ruleEnv]; exact hD⟩
    · exact (origStdNatF_eval_cd M trPred (var 1) h2 v1 x env6 cEnv).2
        ⟨ev, by rw [termEval_var1_ruleEnv]; exact hE⟩
    · exact (origStdNatF_eval_cd M trPred (var 0) h3 v0 x env6 cEnv).2
        ⟨fv, by rw [termEval_var0_ruleEnv]; exact hF⟩
    · refine (origCodeUnivF_eval_cd M trPred (var 1) (var 0) v1 v0 huniv
        x env6 cEnv ev fv ?_ ?_ ⟨s, hs⟩).2 ⟨s, hs, hfv⟩
      · rw [termEval_var1_ruleEnv]; exact hE
      · rw [termEval_var0_ruleEnv]; exact hF
    · refine (origSyntaxChildF_eval_cd M trPred useTheta 0 (by decide) (var 1) v1 hchild
        x env6 cEnv ev ?_).2 (Or.inl ⟨rfl, s, hsθ, hs⟩)
      rw [termEval_var1_ruleEnv]; exact hE

/-- Evaluation of the universe-clause right-hand side at the canonical
satisfaction class: there is a carrier value satisfying the subterm code, and
the value is the universe operation applied to it. -/
theorem origSatTermUnivRhsF_eval {h : ∃ κ : Ordinal.{0}, TI κ} {M : LNGNAdmissibleModel.{1}}
    (hDom : OrigDomModel h M) (useTheta : Bool)
    (trPred : HigherObj M.Carrier → HigherObj M.Carrier → Prop) {cd : ℕ}
    (cIdx : ChoraIndex) (hcd : cIdx.toNat < cd)
    (A B C D E F : HigherObj M.Carrier) (k sv : ℕ)
    (hA : A = baseObj M.toUniverseModel (M.natEmbed k))
    (hB : B = baseObj M.toUniverseModel (univCarrier M (origCnf k)))
    (hE : E = baseObj M.toUniverseModel (M.natEmbed sv))
    (hC1 : C.1 = 1) (hCL : IsLayer12Like M.toUniverseModel C)
    (h : WellScopedChora 6 cd
      (origSatTermUnivRhsF cIdx (var 5) (var 4) (var 3) (var 2) (var 1) (var 0)) = true)
    (x : HigherObj M.Carrier) (cEnv : Fin cd → MetaClass M.Carrier)
    (hcEnv : cEnv ⟨cIdx.toNat, hcd⟩ = origSatMetaClass hDom useTheta)
    (s : OrigTerm) (hsv : sv = origTermCode s) :
    ChoraEvalWith M.toUniverseModel trPred
        (origSatTermUnivRhsF cIdx (var 5) (var 4) (var 3) (var 2) (var 1) (var 0)) h x
        (origRuleEnv A B C D E F Fin.elim0) cEnv ↔
      ∃ (vv : M.Carrier),
        M.mem vv (univCarrier M (origCnf k)) ∧
          OrigTermTruth hDom useTheta k s vv C ∧
          D = baseObj M.toUniverseModel (origUnivM hDom k vv) := by
  unfold origSatTermUnivRhsF at h ⊢
  have hbody := wf_existsF_body h
  have hbaseW := wf_andF_left hbody
  have hrest := wf_andF_right hbody
  have hmemW := wf_andF_left hrest
  have hrest2 := wf_andF_right hrest
  have hsatW := wf_andF_left hrest2
  have hunivW := wf_andF_right hrest2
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
    rw [andF_eval_canon M.toUniverseModel trPred _ _ hrest2 hsatW hunivW x env7 cEnv] at hy
    rcases hy with ⟨hsatE, hunivE⟩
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
    have huw : WellScopedChora 7 0
        (univAtF (liftTerm 1 (var 4)) (var 0) (liftTerm 1 (var 2))) = true :=
      univAtF_wellScoped hlb hvar0_7 hld
    have huniv0 : ChoraEvalWith M.toUniverseModel trPred
        (univAtF (liftTerm 1 (var 4)) (var 0) (liftTerm 1 (var 2))) huw x env7 Fin.elim0 :=
      (choraEvalWith_cd_drop M.toUniverseModel trPred _ huw hunivW x env7 cEnv).1 hunivE
    have huniv := (univAtF_eval_in M hDom.coherent trPred
      (liftTerm 1 (var 4)) (var 0) (liftTerm 1 (var 2)) hlb hvar0_7 hld huw
      x env7 Fin.elim0 (origCnf k) w hbeq hyeq hmem').1 huniv0
    rw [hdeq, univFnAt_origCnf_eq hDom k w hmem'] at huniv
    exact ⟨w, hmem', hT', huniv⟩
  · rintro ⟨vv, hmemV, hT, hDv⟩
    let y : HigherObj M.Carrier := baseObj M.toUniverseModel vv
    refine ⟨y, ?_⟩
    let env7 : Fin 7 → HigherObj M.Carrier := choraPushEnv y env6
    rw [andF_eval_canon M.toUniverseModel trPred _ _ hbody hbaseW hrest x env7 cEnv]
    rw [andF_eval_canon M.toUniverseModel trPred _ _ hrest hmemW hrest2 x env7 cEnv]
    rw [andF_eval_canon M.toUniverseModel trPred _ _ hrest2 hsatW hunivW x env7 cEnv]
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
      have huw : WellScopedChora 7 0
          (univAtF (liftTerm 1 (var 4)) (var 0) (liftTerm 1 (var 2))) = true :=
        univAtF_wellScoped hlb hvar0_7 hld
      refine (choraEvalWith_cd_drop M.toUniverseModel trPred _ huw hunivW x env7 cEnv).2 ?_
      refine (univAtF_eval_in M hDom.coherent trPred
        (liftTerm 1 (var 4)) (var 0) (liftTerm 1 (var 2)) hlb hvar0_7 hld huw
        x env7 Fin.elim0 (origCnf k) vv hbeq hyeq hmemV).2 ?_
      rw [hdeq, hDv, univFnAt_origCnf_eq hDom k vv hmemV]
