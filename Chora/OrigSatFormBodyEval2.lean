/-
Copyright (c) 2026 Project Chora. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Project Chora
-/
module
public import Chora.OrigSatFormBodyEval
/-!
# Semantic evaluation of the existential formula clause right-hand side

Continues `OrigSatFormBodyEval` with the canonical evaluation of
`origSatFormExRhsF`, using the block and layer predicates together with
`envUpdateF_eval` and `origFormSatAtF_eval_canonical`.
-/
set_option linter.style.longLine false
set_option linter.unusedSimpArgs false
set_option linter.style.multiGoal false
set_option linter.style.numericProjections false
set_option linter.longDeclaration false
set_option linter.unusedVariables false
@[expose] public section

theorem origSatFormExRhsF_eval {h : ∃ κ : Ordinal.{0}, TI κ} {M : LNGNAdmissibleModel.{1}}
    (hDom : OrigDomModel h M) (useTheta : Bool)
    (trPred : HigherObj M.Carrier → HigherObj M.Carrier → Prop) {cd : ℕ}
    (cIdx : ChoraIndex) (hcd : cIdx.toNat < cd)
    (A B C D E F : HigherObj M.Carrier) (k dv ev : ℕ)
    (hA : A = baseObj M.toUniverseModel (M.natEmbed k))
    (hB : B = baseObj M.toUniverseModel (univCarrier M (origCnf k)))
    (hD : D = baseObj M.toUniverseModel (M.natEmbed dv))
    (hE : E = baseObj M.toUniverseModel (M.natEmbed ev))
    (hC1 : C.1 = 1) (hCL : IsLayer12Like M.toUniverseModel C)
    (h : WellScopedChora 6 cd (origSatFormExRhsF cIdx (var 5) (var 4) (var 3) (var 2) (var 1) (var 0)) = true)
    (x : HigherObj M.Carrier) (cEnv : Fin cd → MetaClass M.Carrier)
    (hcEnv : cEnv ⟨cIdx.toNat, hcd⟩ = origSatMetaClass hDom useTheta) :
    ChoraEvalWith M.toUniverseModel trPred
        (origSatFormExRhsF cIdx (var 5) (var 4) (var 3) (var 2) (var 1) (var 0)) h x
        (origRuleEnv A B C D E F Fin.elim0) cEnv ↔
      ∃ (w : M.Carrier) (E' : HigherObj M.Carrier) (P : OrigFormula),
        M.mem w (univCarrier M (origCnf k)) ∧ E'.1 = 1 ∧
        IsLayer12Like M.toUniverseModel E' ∧
        EnvUpdateSem M.toUniverseModel C dv w E' ∧
        ev = origMetaCode P ∧ OrigFormTruth hDom useTheta k P E' := by
  have hvar5 : WellScopedChoraTerm 6 (var 5) = true := wellScoped_var (d := 6) (k := 5) (by omega)
  have hvar4 : WellScopedChoraTerm 6 (var 4) = true := wellScoped_var (d := 6) (k := 4) (by omega)
  have hvar2 : WellScopedChoraTerm 6 (var 2) = true := wellScoped_var (d := 6) (k := 2) (by omega)
  have hvar1 : WellScopedChoraTerm 6 (var 1) = true := wellScoped_var (d := 6) (k := 1) (by omega)
  have hvar3 : WellScopedChoraTerm 6 (var 3) = true := wellScoped_var (d := 6) (k := 3) (by omega)
  have e5 : ChoraEvalTerm M.toUniverseModel (var 5) hvar5 x (origRuleEnv A B C D E F Fin.elim0) = A :=
    formEval_var5_ruleEnv M.toUniverseModel A B C D E F x hvar5
  have e4 : ChoraEvalTerm M.toUniverseModel (var 4) hvar4 x (origRuleEnv A B C D E F Fin.elim0) = B :=
    formEval_var4_ruleEnv M.toUniverseModel A B C D E F x hvar4
  have e2 : ChoraEvalTerm M.toUniverseModel (var 2) hvar2 x (origRuleEnv A B C D E F Fin.elim0) = D :=
    formEval_var2_ruleEnv M.toUniverseModel A B C D E F x hvar2
  have e1 : ChoraEvalTerm M.toUniverseModel (var 1) hvar1 x (origRuleEnv A B C D E F Fin.elim0) = E :=
    formEval_var1_ruleEnv M.toUniverseModel A B C D E F x hvar1
  have e3 : ChoraEvalTerm M.toUniverseModel (var 3) hvar3 x (origRuleEnv A B C D E F Fin.elim0) = C :=
    formEval_var3_ruleEnv M.toUniverseModel A B C D E F x hvar3
  have hvar1_8 : WellScopedChoraTerm 8 (var 1) = true := wellScoped_var (d := 8) (k := 1) (by omega)
  have hvar0_8 : WellScopedChoraTerm 8 (var 0) = true := wellScoped_var (d := 8) (by omega)
  have hl5 : WellScopedChoraTerm 8 (liftTerm 2 (var 5)) = true := wellScoped_liftTerm 2 hvar5
  have hl4 : WellScopedChoraTerm 8 (liftTerm 2 (var 4)) = true := wellScoped_liftTerm 2 hvar4
  have hl3 : WellScopedChoraTerm 8 (liftTerm 2 (var 3)) = true := wellScoped_liftTerm 2 hvar3
  have hl2 : WellScopedChoraTerm 8 (liftTerm 2 (var 2)) = true := wellScoped_liftTerm 2 hvar2
  have hl1 : WellScopedChoraTerm 8 (liftTerm 2 (var 1)) = true := wellScoped_liftTerm 2 hvar1
  unfold origSatFormExRhsF at h ⊢
  have hb := wf_existsF_body h
  have hb2 := wf_existsF_body hb
  have hbase1W := wf_andF_left hb2
  have hr1 := wf_andF_right hb2
  have hmemW := wf_andF_left hr1
  have hr2 := wf_andF_right hr1
  have hblkW := wf_andF_left hr2
  have hr3 := wf_andF_right hr2
  have hLAYW := wf_andF_left hr3
  have hr4 := wf_andF_right hr3
  have hupdW := wf_andF_left hr4
  have hsatW := wf_andF_right hr4
  rw [existsF_eval_canon M.toUniverseModel trPred _ h hb x (origRuleEnv A B C D E F Fin.elim0) cEnv]
  constructor
  · rintro ⟨y1, hy1⟩
    rw [existsF_eval_canon M.toUniverseModel trPred _ hb hb2 x
      (choraPushEnv y1 (origRuleEnv A B C D E F Fin.elim0)) cEnv] at hy1
    rcases hy1 with ⟨y0, hy0⟩
    let env8 : Fin 8 → HigherObj M.Carrier :=
      choraPushEnv y0 (choraPushEnv y1 (origRuleEnv A B C D E F Fin.elim0))
    have henv8 : env8 = choraPushEnv y0 (choraPushEnv y1 (origRuleEnv A B C D E F Fin.elim0)) := rfl
    rw [← henv8] at hy0
    have y1e : ChoraEvalTerm M.toUniverseModel (var 1) hvar1_8 x env8 = y1 := by
      rw [choraEvalTerm_var_succ_auto M.toUniverseModel y0 x
        (choraPushEnv y1 (origRuleEnv A B C D E F Fin.elim0)) hvar1_8]
      exact choraEvalTerm_var_zero M.toUniverseModel y1 x _ _
    have y0e : ChoraEvalTerm M.toUniverseModel (var 0) hvar0_8 x env8 = y0 :=
      choraEvalTerm_var_zero M.toUniverseModel y0 x _ hvar0_8
    have e5' : ChoraEvalTerm M.toUniverseModel (liftTerm 2 (var 5)) hl5 x env8 = A := by
      rw [eval_lift2 M.toUniverseModel (var 5) hl5 y0 y1 x _ hvar5, e5]
    have e4' : ChoraEvalTerm M.toUniverseModel (liftTerm 2 (var 4)) hl4 x env8 = B := by
      rw [eval_lift2 M.toUniverseModel (var 4) hl4 y0 y1 x _ hvar4, e4]
    have e2' : ChoraEvalTerm M.toUniverseModel (liftTerm 2 (var 2)) hl2 x env8 = D := by
      rw [eval_lift2 M.toUniverseModel (var 2) hl2 y0 y1 x _ hvar2, e2]
    have e1' : ChoraEvalTerm M.toUniverseModel (liftTerm 2 (var 1)) hl1 x env8 = E := by
      rw [eval_lift2 M.toUniverseModel (var 1) hl1 y0 y1 x _ hvar1, e1]
    have e3' : ChoraEvalTerm M.toUniverseModel (liftTerm 2 (var 3)) hl3 x env8 = C := by
      rw [eval_lift2 M.toUniverseModel (var 3) hl3 y0 y1 x _ hvar3, e3]
    rw [andF_eval_canon M.toUniverseModel trPred _ _ hb2 hbase1W hr1 x env8 cEnv] at hy0
    rcases hy0 with ⟨hb1E, hr1E⟩
    rw [andF_eval_canon M.toUniverseModel trPred _ _ hr1 hmemW hr2 x env8 cEnv] at hr1E
    rcases hr1E with ⟨hmemE, hr2E⟩
    rw [andF_eval_canon M.toUniverseModel trPred _ _ hr2 hblkW hr3 x env8 cEnv] at hr2E
    rcases hr2E with ⟨hblkE, hr3E⟩
    rw [andF_eval_canon M.toUniverseModel trPred _ _ hr3 hLAYW hr4 x env8 cEnv] at hr3E
    rcases hr3E with ⟨hLAY, hr4E⟩
    rw [andF_eval_canon M.toUniverseModel trPred _ _ hr4 hupdW hsatW x env8 cEnv] at hr4E
    rcases hr4E with ⟨hupdE, hsatE⟩
    have hb1 : (ChoraEvalTerm M.toUniverseModel (var 1) hvar1_8 x env8).1 = 0 :=
      (formBaseF_eval_cd M.toUniverseModel trPred (var 1) hvar1_8 hbase1W x env8 cEnv).1 hb1E
    rw [y1e] at hb1
    rcases exists_baseObj_of_zero hb1 with ⟨w, hw⟩
    have hmem : M.mem w (univCarrier M (origCnf k)) := by
      have hm := (formMemF_eval_cd M.toUniverseModel trPred (var 1) (liftTerm 2 (var 4))
        hvar1_8 hl4 hmemW x env8 cEnv).1 hmemE
      rw [y1e, e4', hB, hw] at hm
      exact (higherMem_base M.toUniverseModel w (univCarrier M (origCnf k))).1 hm
    have hE1 : y0.1 = 1 := by
      have h := (formIsBlock1F_eval_cd M.toUniverseModel trPred (var 0) hvar0_8 hblkW x env8 cEnv).1 hblkE
      rw [y0e] at h
      exact h
    have hEL : IsLayer12Like M.toUniverseModel y0 := by
      have h := (formIsLayer12LikeF_eval_cd M.toUniverseModel trPred (var 0) hvar0_8 hLAYW x env8 cEnv).1 hLAY
      rw [y0e] at h
      exact h
    obtain ⟨iv, wv, hiv, hwv, hupd⟩ := (formEnvUpdateF_eval_cd M.toUniverseModel trPred
      (liftTerm 2 (var 3)) (liftTerm 2 (var 2)) (var 1) (var 0) hl3 hl2 hvar1_8 hvar0_8
      hupdW x env8 cEnv).1 hupdE
    rw [e2', hD] at hiv
    rw [y1e, hw] at hwv
    rw [e3', y0e] at hupd
    have hiv' : dv = iv := M.natEmbed_inj (baseObj_injective M.toUniverseModel hiv)
    have hwv' : w = wv := baseObj_injective M.toUniverseModel hwv
    rw [← hiv', ← hwv'] at hupd
    obtain ⟨cf, fcv, h1, h2, k', P, hk', hP, hT⟩ :=
      (origFormSatAtF_eval_canonical hDom useTheta trPred cIdx hcd
        (liftTerm 2 (var 5)) (liftTerm 2 (var 1)) (var 0) hl5 hl1 hvar0_8 hsatW
        x env8 cEnv hcEnv (by rw [y0e]; exact hE1) (by rw [y0e]; exact hEL)).1 hsatE
    rw [e5', hA] at h1
    rw [e1', hE] at h2
    have hk2 : k = k' := M.natEmbed_inj ((baseObj_injective M.toUniverseModel h1).trans hk')
    have hev : ev = origMetaCode P :=
      M.natEmbed_inj ((baseObj_injective M.toUniverseModel h2).trans hP)
    have hTP : OrigFormTruth hDom useTheta k P y0 := by
      subst hk2
      rw [y0e] at hT
      exact hT
    exact ⟨w, y0, P, hmem, hE1, hEL, hupd, hev, hTP⟩
  · rintro ⟨w, E', P, hmem, hE1, hEL, hupd, hev, hT⟩
    let env8 : Fin 8 → HigherObj M.Carrier :=
      choraPushEnv E' (choraPushEnv (baseObj M.toUniverseModel w) (origRuleEnv A B C D E F Fin.elim0))
    have henv8 : env8 = choraPushEnv E'
        (choraPushEnv (baseObj M.toUniverseModel w) (origRuleEnv A B C D E F Fin.elim0)) := rfl
    refine ⟨baseObj M.toUniverseModel w, ?_⟩
    rw [existsF_eval_canon M.toUniverseModel trPred _ hb hb2 x
      (choraPushEnv (baseObj M.toUniverseModel w) (origRuleEnv A B C D E F Fin.elim0)) cEnv]
    refine ⟨E', ?_⟩
    rw [← henv8]
    have y1e : ChoraEvalTerm M.toUniverseModel (var 1) hvar1_8 x env8 =
        baseObj M.toUniverseModel w := by
      rw [choraEvalTerm_var_succ_auto M.toUniverseModel E' x
        (choraPushEnv (baseObj M.toUniverseModel w) (origRuleEnv A B C D E F Fin.elim0)) hvar1_8]
      exact choraEvalTerm_var_zero M.toUniverseModel (baseObj M.toUniverseModel w) x _ _
    have y0e : ChoraEvalTerm M.toUniverseModel (var 0) hvar0_8 x env8 = E' :=
      choraEvalTerm_var_zero M.toUniverseModel E' x _ hvar0_8
    have e5' : ChoraEvalTerm M.toUniverseModel (liftTerm 2 (var 5)) hl5 x env8 = A := by
      rw [eval_lift2 M.toUniverseModel (var 5) hl5 _ _ x _ hvar5, e5]
    have e4' : ChoraEvalTerm M.toUniverseModel (liftTerm 2 (var 4)) hl4 x env8 = B := by
      rw [eval_lift2 M.toUniverseModel (var 4) hl4 _ _ x _ hvar4, e4]
    have e2' : ChoraEvalTerm M.toUniverseModel (liftTerm 2 (var 2)) hl2 x env8 = D := by
      rw [eval_lift2 M.toUniverseModel (var 2) hl2 _ _ x _ hvar2, e2]
    have e1' : ChoraEvalTerm M.toUniverseModel (liftTerm 2 (var 1)) hl1 x env8 = E := by
      rw [eval_lift2 M.toUniverseModel (var 1) hl1 _ _ x _ hvar1, e1]
    have e3' : ChoraEvalTerm M.toUniverseModel (liftTerm 2 (var 3)) hl3 x env8 = C := by
      rw [eval_lift2 M.toUniverseModel (var 3) hl3 _ _ x _ hvar3, e3]
    have hEnv1 : (ChoraEvalTerm M.toUniverseModel (var 0) hvar0_8 x env8).1 = 1 := by
      rw [y0e]; exact hE1
    have hEnvL : IsLayer12Like M.toUniverseModel
        (ChoraEvalTerm M.toUniverseModel (var 0) hvar0_8 x env8) := by
      rw [y0e]; exact hEL
    rw [andF_eval_canon M.toUniverseModel trPred _ _ hb2 hbase1W hr1 x env8 cEnv]
    constructor
    · exact (formBaseF_eval_cd M.toUniverseModel trPred (var 1) hvar1_8 hbase1W x env8 cEnv).2
        (by rw [y1e]; rfl)
    rw [andF_eval_canon M.toUniverseModel trPred _ _ hr1 hmemW hr2 x env8 cEnv]
    constructor
    · refine (formMemF_eval_cd M.toUniverseModel trPred (var 1) (liftTerm 2 (var 4))
        hvar1_8 hl4 hmemW x env8 cEnv).2 ?_
      rw [y1e, e4', hB]
      exact (higherMem_base M.toUniverseModel w (univCarrier M (origCnf k))).2 hmem
    rw [andF_eval_canon M.toUniverseModel trPred _ _ hr2 hblkW hr3 x env8 cEnv]
    constructor
    · exact (formIsBlock1F_eval_cd M.toUniverseModel trPred (var 0) hvar0_8 hblkW x env8 cEnv).2
        (by rw [y0e]; exact hE1)
    rw [andF_eval_canon M.toUniverseModel trPred _ _ hr3 hLAYW hr4 x env8 cEnv]
    constructor
    · exact (formIsLayer12LikeF_eval_cd M.toUniverseModel trPred (var 0) hvar0_8 hLAYW x env8 cEnv).2
        (by rw [y0e]; exact hEL)
    rw [andF_eval_canon M.toUniverseModel trPred _ _ hr4 hupdW hsatW x env8 cEnv]
    constructor
    · refine (formEnvUpdateF_eval_cd M.toUniverseModel trPred (liftTerm 2 (var 3))
        (liftTerm 2 (var 2)) (var 1) (var 0) hl3 hl2 hvar1_8 hvar0_8 hupdW x env8 cEnv).2 ?_
      refine ⟨dv, w, ?_, ?_, ?_⟩
      · rw [e2', hD]
      · rw [y1e]
      · rw [e3', y0e]
        exact hupd
    · refine (origFormSatAtF_eval_canonical hDom useTheta trPred cIdx hcd
        (liftTerm 2 (var 5)) (liftTerm 2 (var 1)) (var 0) hl5 hl1 hvar0_8 hsatW
        x env8 cEnv hcEnv hEnv1 hEnvL).2 ?_
      refine ⟨M.natEmbed k, M.natEmbed ev, ?_, ?_, k, P, rfl, ?_, ?_⟩
      · rw [e5', hA]
      · rw [e1', hE]
      · rw [hev]
      · rw [y0e]
        exact hT
