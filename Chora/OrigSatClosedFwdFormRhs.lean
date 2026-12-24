/-
Copyright (c) 2026 Project Chora. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Project Chora
-/
module
public import Chora.OrigSatClosedFwdAux
public import Chora.OrigSatFormBodyEval
/-!
# Forward evaluation of the formula-clause right-hand sides

At an arbitrary class environment, the right-hand sides of the formula
clauses evaluate to the semantic conditions used by `OrigSatFormClosedInU`.
-/ 
set_option linter.style.longLine false
set_option linter.unusedSimpArgs false
set_option linter.style.multiGoal false
set_option linter.style.numericProjections false
set_option linter.longDeclaration false
set_option linter.unusedVariables false
@[expose] public section

universe u

theorem formNegRhs_eval_iff {M : UniverseModel.{u}}
    (trPred : HigherObj M.Carrier → HigherObj M.Carrier → Prop) {cd : ℕ}
    (cIdx : ChoraIndex) (hcd : cIdx.toNat < cd)
    (x : HigherObj M.Carrier) (cEnv : Fin cd → MetaClass M.Carrier)
    (A B C D E F : HigherObj M.Carrier) (k : ℕ) (P : OrigFormula)
    (hA : A = baseObj M (M.natEmbed k))
    (hD : D = baseObj M (M.natEmbed (origMetaCode P)))
    (hRw : WellScopedChora 6 cd
      (origSatFormNegRhsF cIdx (var 5) (var 4) (var 3) (var 2) (var 1) (var 0)) = true) :
    ChoraEvalWith M trPred
        (origSatFormNegRhsF cIdx (var 5) (var 4) (var 3) (var 2) (var 1) (var 0)) hRw x
        (origRuleEnv A B C D E F Fin.elim0) cEnv ↔
      ¬ OrigFormSatSem M (cEnv ⟨cIdx.toNat, hcd⟩) k P C := by
  have v5 : WellScopedChoraTerm 6 (var 5) = true := wellScoped_var (d := 6) (k := 5) (by omega)
  have v3 : WellScopedChoraTerm 6 (var 3) = true := wellScoped_var (d := 6) (k := 3) (by omega)
  have v2 : WellScopedChoraTerm 6 (var 2) = true := wellScoped_var (d := 6) (k := 2) (by omega)
  have hφ : WellScopedChora 6 cd
      (origFormSatAtF cIdx (var 5) (var 2) (var 3)) = true :=
    origFormSatAtF_wellScoped hcd v5 v2 v3
  unfold origSatFormNegRhsF at hRw ⊢
  rw [notF_eval_canon M trPred _ hRw hφ x _ cEnv]
  rw [formSatAt_eval_iff_sem trPred cIdx hcd x cEnv (var 5) (var 2) (var 3) v5 v2 v3 hφ
    (origRuleEnv A B C D E F Fin.elim0) k P C
    (by rw [termVar5 M A B C D E F x v5]; exact hA)
    (by rw [termVar2 M A B C D E F x v2]; exact hD)
    (termVar3 M A B C D E F x v3)]

theorem formImpRhs_eval_iff {M : UniverseModel.{u}}
    (trPred : HigherObj M.Carrier → HigherObj M.Carrier → Prop) {cd : ℕ}
    (cIdx : ChoraIndex) (hcd : cIdx.toNat < cd)
    (x : HigherObj M.Carrier) (cEnv : Fin cd → MetaClass M.Carrier)
    (A B C D E F : HigherObj M.Carrier) (k : ℕ) (P Q : OrigFormula)
    (hA : A = baseObj M (M.natEmbed k))
    (hD : D = baseObj M (M.natEmbed (origMetaCode P)))
    (hE : E = baseObj M (M.natEmbed (origMetaCode Q)))
    (hRw : WellScopedChora 6 cd
      (origSatFormImpRhsF cIdx (var 5) (var 4) (var 3) (var 2) (var 1) (var 0)) = true) :
    ChoraEvalWith M trPred
        (origSatFormImpRhsF cIdx (var 5) (var 4) (var 3) (var 2) (var 1) (var 0)) hRw x
        (origRuleEnv A B C D E F Fin.elim0) cEnv ↔
      (OrigFormSatSem M (cEnv ⟨cIdx.toNat, hcd⟩) k P C →
        OrigFormSatSem M (cEnv ⟨cIdx.toNat, hcd⟩) k Q C) := by
  have v5 : WellScopedChoraTerm 6 (var 5) = true := wellScoped_var (d := 6) (k := 5) (by omega)
  have v3 : WellScopedChoraTerm 6 (var 3) = true := wellScoped_var (d := 6) (k := 3) (by omega)
  have v2 : WellScopedChoraTerm 6 (var 2) = true := wellScoped_var (d := 6) (k := 2) (by omega)
  have v1 : WellScopedChoraTerm 6 (var 1) = true := wellScoped_var (d := 6) (k := 1) (by omega)
  have hφ : WellScopedChora 6 cd
      (origFormSatAtF cIdx (var 5) (var 2) (var 3)) = true :=
    origFormSatAtF_wellScoped hcd v5 v2 v3
  have hψ : WellScopedChora 6 cd
      (origFormSatAtF cIdx (var 5) (var 1) (var 3)) = true :=
    origFormSatAtF_wellScoped hcd v5 v1 v3
  unfold origSatFormImpRhsF at hRw ⊢
  rw [impF_eval_canon M trPred _ _ hRw hφ hψ x _ cEnv]
  rw [formSatAt_eval_iff_sem trPred cIdx hcd x cEnv (var 5) (var 2) (var 3) v5 v2 v3 hφ
    (origRuleEnv A B C D E F Fin.elim0) k P C
    (by rw [termVar5 M A B C D E F x v5]; exact hA)
    (by rw [termVar2 M A B C D E F x v2]; exact hD)
    (termVar3 M A B C D E F x v3)]
  rw [formSatAt_eval_iff_sem trPred cIdx hcd x cEnv (var 5) (var 1) (var 3) v5 v1 v3 hψ
    (origRuleEnv A B C D E F Fin.elim0) k Q C
    (by rw [termVar5 M A B C D E F x v5]; exact hA)
    (by rw [termVar1 M A B C D E F x v1]; exact hE)
    (termVar3 M A B C D E F x v3)]

theorem formMemRhs_eval_iff {M : UniverseModel.{u}}
    (trPred : HigherObj M.Carrier → HigherObj M.Carrier → Prop) {cd : ℕ}
    (cIdx : ChoraIndex) (hcd : cIdx.toNat < cd)
    (x : HigherObj M.Carrier) (cEnv : Fin cd → MetaClass M.Carrier)
    (A B C D E F : HigherObj M.Carrier) (k : ℕ) (t₁ t₂ : OrigTerm)
    (hA : A = baseObj M (M.natEmbed k))
    (hD : D = baseObj M (M.natEmbed (origTermCode t₁)))
    (hE : E = baseObj M (M.natEmbed (origTermCode t₂)))
    (hRw : WellScopedChora 6 cd
      (origSatFormMemRhsF cIdx (var 5) (var 4) (var 3) (var 2) (var 1) (var 0)) = true) :
    ChoraEvalWith M trPred
        (origSatFormMemRhsF cIdx (var 5) (var 4) (var 3) (var 2) (var 1) (var 0)) hRw x
        (origRuleEnv A B C D E F Fin.elim0) cEnv ↔
      ∃ v₁ v₂ : M.Carrier,
        OrigTermSatSem M (cEnv ⟨cIdx.toNat, hcd⟩) k t₁ v₁ C ∧
          OrigTermSatSem M (cEnv ⟨cIdx.toNat, hcd⟩) k t₂ v₂ C ∧ M.mem v₁ v₂ := by
  unfold origSatFormMemRhsF at hRw ⊢
  have hb := wf_existsF_body hRw
  have hb2 := wf_existsF_body hb
  have hbase1W := wf_andF_left hb2
  have hr1 := wf_andF_right hb2
  have hbase0W := wf_andF_left hr1
  have hr2 := wf_andF_right hr1
  have hts1W := wf_andF_left hr2
  have hr3 := wf_andF_right hr2
  have hts2W := wf_andF_left hr3
  have hmemW := wf_andF_right hr3
  have v5 : WellScopedChoraTerm 6 (var 5) = true := wellScoped_var (d := 6) (k := 5) (by omega)
  have v3 : WellScopedChoraTerm 6 (var 3) = true := wellScoped_var (d := 6) (k := 3) (by omega)
  have v2 : WellScopedChoraTerm 6 (var 2) = true := wellScoped_var (d := 6) (k := 2) (by omega)
  have v1 : WellScopedChoraTerm 6 (var 1) = true := wellScoped_var (d := 6) (k := 1) (by omega)
  have hl5 : WellScopedChoraTerm 8 (liftTerm 2 (var 5)) = true := wellScoped_liftTerm 2 v5
  have hl3 : WellScopedChoraTerm 8 (liftTerm 2 (var 3)) = true := wellScoped_liftTerm 2 v3
  have hl2 : WellScopedChoraTerm 8 (liftTerm 2 (var 2)) = true := wellScoped_liftTerm 2 v2
  have hl1 : WellScopedChoraTerm 8 (liftTerm 2 (var 1)) = true := wellScoped_liftTerm 2 v1
  have hvar1_8 : WellScopedChoraTerm 8 (var 1) = true :=
    wellScoped_var (d := 8) (k := 1) (by omega)
  have hvar0_8 : WellScopedChoraTerm 8 (var 0) = true :=
    wellScoped_var (d := 8) (by omega)
  let env6 : Fin 6 → HigherObj M.Carrier := origRuleEnv A B C D E F Fin.elim0
  rw [existsF_eval_canon M trPred _ hRw hb x env6 cEnv]
  constructor
  · rintro ⟨y1, hy1⟩
    rw [existsF_eval_canon M trPred _ hb hb2 x (choraPushEnv y1 env6) cEnv] at hy1
    rcases hy1 with ⟨y0, hy0⟩
    let env8 : Fin 8 → HigherObj M.Carrier := choraPushEnv y0 (choraPushEnv y1 env6)
    have henv8 : env8 = choraPushEnv y0 (choraPushEnv y1 env6) := rfl
    rw [← henv8] at hy0
    have y1e : ChoraEvalTerm M (var 1) hvar1_8 x env8 = y1 := by
      change ChoraEvalTerm M (var 1) hvar1_8 x
        (choraPushEnv y0 (choraPushEnv y1 env6)) = y1
      rw [choraEvalTerm_var_succ_auto M y0 x (choraPushEnv y1 env6) hvar1_8]
      exact choraEvalTerm_var_zero M y1 x _ _
    have y0e : ChoraEvalTerm M (var 0) hvar0_8 x env8 = y0 := by
      change ChoraEvalTerm M (var 0) hvar0_8 x
        (choraPushEnv y0 (choraPushEnv y1 env6)) = y0
      exact choraEvalTerm_var_zero M y0 x _ hvar0_8
    have e5' : ChoraEvalTerm M (liftTerm 2 (var 5)) hl5 x env8 = A := by
      rw [eval_lift2 M (var 5) hl5 y0 y1 x env6 v5]
      exact termVar5 M A B C D E F x v5
    have e2' : ChoraEvalTerm M (liftTerm 2 (var 2)) hl2 x env8 = D := by
      rw [eval_lift2 M (var 2) hl2 y0 y1 x env6 v2]
      exact termVar2 M A B C D E F x v2
    have e3' : ChoraEvalTerm M (liftTerm 2 (var 3)) hl3 x env8 = C := by
      rw [eval_lift2 M (var 3) hl3 y0 y1 x env6 v3]
      exact termVar3 M A B C D E F x v3
    have e1' : ChoraEvalTerm M (liftTerm 2 (var 1)) hl1 x env8 = E := by
      rw [eval_lift2 M (var 1) hl1 y0 y1 x env6 v1]
      exact termVar1 M A B C D E F x v1
    rw [andF_eval_canon M trPred _ _ hb2 hbase1W hr1 x env8 cEnv] at hy0
    rcases hy0 with ⟨hb1E, hr1E⟩
    rw [andF_eval_canon M trPred _ _ hr1 hbase0W hr2 x env8 cEnv] at hr1E
    rcases hr1E with ⟨hb0E, hr2E⟩
    rw [andF_eval_canon M trPred _ _ hr2 hts1W hr3 x env8 cEnv] at hr2E
    rcases hr2E with ⟨ht1E, hr3E⟩
    rw [andF_eval_canon M trPred _ _ hr3 hts2W hmemW x env8 cEnv] at hr3E
    rcases hr3E with ⟨ht2E, hmemE⟩
    have hb1 : (ChoraEvalTerm M (var 1) hvar1_8 x env8).1 = 0 :=
      (formBaseF_eval_cd M trPred (var 1) hvar1_8 hbase1W x env8 cEnv).1 hb1E
    have hb0 : (ChoraEvalTerm M (var 0) hvar0_8 x env8).1 = 0 :=
      (formBaseF_eval_cd M trPred (var 0) hvar0_8 hbase0W x env8 cEnv).1 hb0E
    rw [y1e] at hb1
    rw [y0e] at hb0
    rcases exists_baseObj_of_zero hb1 with ⟨v₁, hv₁⟩
    rcases exists_baseObj_of_zero hb0 with ⟨v₂, hv₂⟩
    have hsem1 : OrigTermSatSem M (cEnv ⟨cIdx.toNat, hcd⟩) k t₁ v₁ C :=
      (termSatAt_eval_iff_sem trPred cIdx hcd x cEnv (liftTerm 2 (var 5))
        (liftTerm 2 (var 2)) (var 1) (liftTerm 2 (var 3)) hl5 hl2 hvar1_8 hl3 hts1W
        env8 k t₁ v₁ C
        (by rw [e5', hA]) (by rw [e2', hD]) hv₁ e3').1 ht1E
    have hsem2 : OrigTermSatSem M (cEnv ⟨cIdx.toNat, hcd⟩) k t₂ v₂ C :=
      (termSatAt_eval_iff_sem trPred cIdx hcd x cEnv (liftTerm 2 (var 5))
        (liftTerm 2 (var 1)) (var 0) (liftTerm 2 (var 3)) hl5 hl1 hvar0_8 hl3 hts2W
        env8 k t₂ v₂ C
        (by rw [e5', hA]) (by rw [e1', hE]) hv₂ e3').1 ht2E
    have hmem : M.mem v₁ v₂ := by
      have hm := (formMemF_eval_cd M trPred (var 1) (var 0) hvar1_8 hvar0_8
        hmemW x env8 cEnv).1 hmemE
      rw [y1e, y0e, hv₁, hv₂] at hm
      exact (higherMem_base M v₁ v₂).1 hm
    exact ⟨v₁, v₂, hsem1, hsem2, hmem⟩
  · rintro ⟨v₁, v₂, hsem1, hsem2, hmem⟩
    let env8 : Fin 8 → HigherObj M.Carrier :=
      choraPushEnv (baseObj M v₂) (choraPushEnv (baseObj M v₁) env6)
    have henv8 : env8 = choraPushEnv (baseObj M v₂)
        (choraPushEnv (baseObj M v₁) env6) := rfl
    refine ⟨baseObj M v₁, ?_⟩
    rw [existsF_eval_canon M trPred _ hb hb2 x (choraPushEnv (baseObj M v₁) env6) cEnv]
    refine ⟨baseObj M v₂, ?_⟩
    rw [← henv8] at *
    have y1e : ChoraEvalTerm M (var 1) hvar1_8 x env8 = baseObj M v₁ := by
      change ChoraEvalTerm M (var 1) hvar1_8 x
        (choraPushEnv (baseObj M v₂) (choraPushEnv (baseObj M v₁) env6)) = _
      rw [choraEvalTerm_var_succ_auto M (baseObj M v₂) x
        (choraPushEnv (baseObj M v₁) env6) hvar1_8]
      exact choraEvalTerm_var_zero M (baseObj M v₁) x _ _
    have y0e : ChoraEvalTerm M (var 0) hvar0_8 x env8 = baseObj M v₂ := by
      change ChoraEvalTerm M (var 0) hvar0_8 x
        (choraPushEnv (baseObj M v₂) (choraPushEnv (baseObj M v₁) env6)) = _
      exact choraEvalTerm_var_zero M (baseObj M v₂) x _ hvar0_8
    have e5' : ChoraEvalTerm M (liftTerm 2 (var 5)) hl5 x env8 = A := by
      rw [eval_lift2 M (var 5) hl5 (baseObj M v₂) (baseObj M v₁) x env6 v5]
      exact termVar5 M A B C D E F x v5
    have e2' : ChoraEvalTerm M (liftTerm 2 (var 2)) hl2 x env8 = D := by
      rw [eval_lift2 M (var 2) hl2 (baseObj M v₂) (baseObj M v₁) x env6 v2]
      exact termVar2 M A B C D E F x v2
    have e3' : ChoraEvalTerm M (liftTerm 2 (var 3)) hl3 x env8 = C := by
      rw [eval_lift2 M (var 3) hl3 (baseObj M v₂) (baseObj M v₁) x env6 v3]
      exact termVar3 M A B C D E F x v3
    have e1' : ChoraEvalTerm M (liftTerm 2 (var 1)) hl1 x env8 = E := by
      rw [eval_lift2 M (var 1) hl1 (baseObj M v₂) (baseObj M v₁) x env6 v1]
      exact termVar1 M A B C D E F x v1
    rw [andF_eval_canon M trPred _ _ hb2 hbase1W hr1 x env8 cEnv]
    constructor
    · exact (formBaseF_eval_cd M trPred (var 1) hvar1_8 hbase1W x env8 cEnv).2
        (by rw [y1e]; rfl)
    rw [andF_eval_canon M trPred _ _ hr1 hbase0W hr2 x env8 cEnv]
    constructor
    · exact (formBaseF_eval_cd M trPred (var 0) hvar0_8 hbase0W x env8 cEnv).2
        (by rw [y0e]; rfl)
    rw [andF_eval_canon M trPred _ _ hr2 hts1W hr3 x env8 cEnv]
    constructor
    · refine (termSatAt_eval_iff_sem trPred cIdx hcd x cEnv (liftTerm 2 (var 5))
        (liftTerm 2 (var 2)) (var 1) (liftTerm 2 (var 3)) hl5 hl2 hvar1_8 hl3 hts1W
        env8 k t₁ v₁ C (by rw [e5', hA]) (by rw [e2', hD]) y1e e3').2 hsem1
    rw [andF_eval_canon M trPred _ _ hr3 hts2W hmemW x env8 cEnv]
    constructor
    · refine (termSatAt_eval_iff_sem trPred cIdx hcd x cEnv (liftTerm 2 (var 5))
        (liftTerm 2 (var 1)) (var 0) (liftTerm 2 (var 3)) hl5 hl1 hvar0_8 hl3 hts2W
        env8 k t₂ v₂ C (by rw [e5', hA]) (by rw [e1', hE]) y0e e3').2 hsem2
    · refine (formMemF_eval_cd M trPred (var 1) (var 0) hvar1_8 hvar0_8
        hmemW x env8 cEnv).2 ?_
      rw [y1e, y0e]
      exact (higherMem_base M v₁ v₂).2 hmem
private theorem envUpdateSem_of_totalEnvMatches {M : UniverseModel.{u}}
    {E E' : HigherObj M.Carrier} {env : ℕ → M.Carrier} {i : ℕ} {y : M.Carrier}
    (hE : TotalEnvMatches M E env)
    (hTE' : TotalEnvMatches M E' (Function.update env i y)) :
    EnvUpdateSem M E i y E' := by
  intro k z
  rw [hTE'.2.2 k z, hE.2.2 k z]
  by_cases hki : k = i
  · subst hki; simp [Function.update]
  · simp [Function.update, hki]

theorem formExRhs_eval_iff {M : UniverseModel.{u}}
    (trPred : HigherObj M.Carrier → HigherObj M.Carrier → Prop) {cd : ℕ}
    (cIdx : ChoraIndex) (hcd : cIdx.toNat < cd)
    (x : HigherObj M.Carrier) (cEnv : Fin cd → MetaClass M.Carrier)
    (A B C D E F : HigherObj M.Carrier) (K : M.Carrier) (k dv ev : ℕ) (i : ℕ) (P : OrigFormula)
    (env : ℕ → M.Carrier)
    (hA : A = baseObj M (M.natEmbed k))
    (hB : B = baseObj M (K))
    (hD : D = baseObj M (M.natEmbed dv))
    (hE : E = baseObj M (M.natEmbed ev))
    (hdv : dv = i) (hev : ev = origMetaCode P)
    (hTE : TotalEnvMatches M C env)
    (hRw : WellScopedChora 6 cd
      (origSatFormExRhsF cIdx (var 5) (var 4) (var 3) (var 2) (var 1) (var 0)) = true) :
    ChoraEvalWith M trPred
        (origSatFormExRhsF cIdx (var 5) (var 4) (var 3) (var 2) (var 1) (var 0)) hRw x
        (origRuleEnv A B C D E F Fin.elim0) cEnv ↔
      ∃ y : M.Carrier, M.mem y (K) ∧
        ∃ E' : HigherObj M.Carrier,
          TotalEnvMatches M E' (Function.update env i y) ∧
            OrigFormSatSem M (cEnv ⟨cIdx.toNat, hcd⟩) k P E' := by
  have v5 : WellScopedChoraTerm 6 (var 5) = true := wellScoped_var (d := 6) (k := 5) (by omega)
  have v4 : WellScopedChoraTerm 6 (var 4) = true := wellScoped_var (d := 6) (k := 4) (by omega)
  have v3 : WellScopedChoraTerm 6 (var 3) = true := wellScoped_var (d := 6) (k := 3) (by omega)
  have v2 : WellScopedChoraTerm 6 (var 2) = true := wellScoped_var (d := 6) (k := 2) (by omega)
  have v1 : WellScopedChoraTerm 6 (var 1) = true := wellScoped_var (d := 6) (k := 1) (by omega)
  have hp5 : WellScopedChoraTerm 8 (liftTerm 2 (var 5)) = true := wellScoped_liftTerm 2 v5
  have hp4 : WellScopedChoraTerm 8 (liftTerm 2 (var 4)) = true := wellScoped_liftTerm 2 v4
  have hp3 : WellScopedChoraTerm 8 (liftTerm 2 (var 3)) = true := wellScoped_liftTerm 2 v3
  have hp2 : WellScopedChoraTerm 8 (liftTerm 2 (var 2)) = true := wellScoped_liftTerm 2 v2
  have hp1 : WellScopedChoraTerm 8 (liftTerm 2 (var 1)) = true := wellScoped_liftTerm 2 v1
  have hw1 : WellScopedChoraTerm 8 (var 1) = true := wellScoped_var (d := 8) (k := 1) (by omega)
  have hw0 : WellScopedChoraTerm 8 (var 0) = true := wellScoped_var (d := 8) (by omega)
  let env6 : Fin 6 → HigherObj M.Carrier := origRuleEnv A B C D E F Fin.elim0
  unfold origSatFormExRhsF at hRw ⊢
  have hb := wf_existsF_body hRw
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
  rw [existsF_eval_canon M trPred _ hRw hb x env6 cEnv]
  constructor
  · rintro ⟨y1, hy1⟩
    rw [existsF_eval_canon M trPred _ hb hb2 x (choraPushEnv y1 env6) cEnv] at hy1
    rcases hy1 with ⟨y0, hy0⟩
    let env8 : Fin 8 → HigherObj M.Carrier := choraPushEnv y0 (choraPushEnv y1 env6)
    have henv8 : env8 = choraPushEnv y0 (choraPushEnv y1 env6) := rfl
    rw [← henv8] at hy0
    have y1e : ChoraEvalTerm M (var 1) hw1 x env8 = y1 := by
      change ChoraEvalTerm M (var 1) hw1 x (choraPushEnv y0 (choraPushEnv y1 env6)) = y1
      rw [choraEvalTerm_var_succ_auto M y0 x (choraPushEnv y1 env6) hw1]
      exact choraEvalTerm_var_zero M y1 x _ _
    have y0e : ChoraEvalTerm M (var 0) hw0 x env8 = y0 := by
      change ChoraEvalTerm M (var 0) hw0 x (choraPushEnv y0 (choraPushEnv y1 env6)) = y0
      exact choraEvalTerm_var_zero M y0 x _ hw0
    have e5' : ChoraEvalTerm M (liftTerm 2 (var 5)) hp5 x env8 = A := by
      rw [eval_lift2 M (var 5) hp5 y0 y1 x env6 v5]
      exact termVar5 M A B C D E F x v5
    have e4' : ChoraEvalTerm M (liftTerm 2 (var 4)) hp4 x env8 = B := by
      rw [eval_lift2 M (var 4) hp4 y0 y1 x env6 v4]
      exact termVar4 M A B C D E F x v4
    have e2' : ChoraEvalTerm M (liftTerm 2 (var 2)) hp2 x env8 = D := by
      rw [eval_lift2 M (var 2) hp2 y0 y1 x env6 v2]
      exact termVar2 M A B C D E F x v2
    have e1' : ChoraEvalTerm M (liftTerm 2 (var 1)) hp1 x env8 = E := by
      rw [eval_lift2 M (var 1) hp1 y0 y1 x env6 v1]
      exact termVar1 M A B C D E F x v1
    have e3' : ChoraEvalTerm M (liftTerm 2 (var 3)) hp3 x env8 = C := by
      rw [eval_lift2 M (var 3) hp3 y0 y1 x env6 v3]
      exact termVar3 M A B C D E F x v3
    rw [andF_eval_canon M trPred _ _ hb2 hbase1W hr1 x env8 cEnv] at hy0
    rcases hy0 with ⟨hb1E, hr1E⟩
    rw [andF_eval_canon M trPred _ _ hr1 hmemW hr2 x env8 cEnv] at hr1E
    rcases hr1E with ⟨hmemE, hr2E⟩
    rw [andF_eval_canon M trPred _ _ hr2 hblkW hr3 x env8 cEnv] at hr2E
    rcases hr2E with ⟨hblkE, hr3E⟩
    rw [andF_eval_canon M trPred _ _ hr3 hLAYW hr4 x env8 cEnv] at hr3E
    rcases hr3E with ⟨hLAY, hr4E⟩
    rw [andF_eval_canon M trPred _ _ hr4 hupdW hsatW x env8 cEnv] at hr4E
    rcases hr4E with ⟨hupdE, hsatE⟩
    have hb1 : (ChoraEvalTerm M (var 1) hw1 x env8).1 = 0 :=
      (formBaseF_eval_cd M trPred (var 1) hw1 hbase1W x env8 cEnv).1 hb1E
    rw [y1e] at hb1
    rcases exists_baseObj_of_zero hb1 with ⟨w, hw⟩
    have hmem : M.mem w (K) := by
      have hm := (formMemF_eval_cd M trPred (var 1) (liftTerm 2 (var 4))
        hw1 hp4 hmemW x env8 cEnv).1 hmemE
      rw [y1e, e4', hB, hw] at hm
      exact (higherMem_base M w (K)).1 hm
    have hE1 : y0.1 = 1 := by
      have h := (formIsBlock1F_eval_cd M trPred (var 0) hw0 hblkW x env8 cEnv).1 hblkE
      rw [y0e] at h
      exact h
    have hEL : IsLayer12Like M y0 := by
      have h := (formIsLayer12LikeF_eval_cd M trPred (var 0) hw0 hLAYW x env8 cEnv).1 hLAY
      rw [y0e] at h
      exact h
    obtain ⟨iv, wv, hiv, hwv, hupd⟩ := (formEnvUpdateF_eval_cd M trPred
      (liftTerm 2 (var 3)) (liftTerm 2 (var 2)) (var 1) (var 0) hp3 hp2 hw1 hw0
      hupdW x env8 cEnv).1 hupdE
    rw [e2', hD] at hiv
    rw [y1e, hw] at hwv
    rw [e3', y0e] at hupd
    have hiv' : dv = iv := M.natEmbed_inj (baseObj_injective M hiv)
    have hwv' : w = wv := baseObj_injective M hwv
    rw [← hiv', ← hwv'] at hupd
    have hupd' : EnvUpdateSem M C i w y0 := by
      rw [hdv] at hupd
      exact hupd
    have hTE' : TotalEnvMatches M y0 (Function.update env i w) :=
      envUpdateSem_matches hTE hE1 hEL hupd'
    have hsem : OrigFormSatSem M (cEnv ⟨cIdx.toNat, hcd⟩) k P y0 :=
      (formSatAt_eval_iff_sem trPred cIdx hcd x cEnv (liftTerm 2 (var 5))
        (liftTerm 2 (var 1)) (var 0) hp5 hp1 hw0 hsatW env8 k P y0
        (by rw [e5', hA]) (by rw [e1', hE, hev]) y0e).1 hsatE
    exact ⟨w, hmem, y0, hTE', hsem⟩
  · rintro ⟨w, hmem, E', hTE', hsem⟩
    let env8 : Fin 8 → HigherObj M.Carrier :=
      choraPushEnv E' (choraPushEnv (baseObj M w) env6)
    have henv8 : env8 = choraPushEnv E'
        (choraPushEnv (baseObj M w) env6) := rfl
    refine ⟨baseObj M w, ?_⟩
    rw [existsF_eval_canon M trPred _ hb hb2 x (choraPushEnv (baseObj M w) env6) cEnv]
    refine ⟨E', ?_⟩
    rw [← henv8] at *
    have y1e : ChoraEvalTerm M (var 1) hw1 x env8 = baseObj M w := by
      change ChoraEvalTerm M (var 1) hw1 x
        (choraPushEnv E' (choraPushEnv (baseObj M w) env6)) = _
      rw [choraEvalTerm_var_succ_auto M E' x (choraPushEnv (baseObj M w) env6) hw1]
      exact choraEvalTerm_var_zero M (baseObj M w) x _ _
    have y0e : ChoraEvalTerm M (var 0) hw0 x env8 = E' := by
      change ChoraEvalTerm M (var 0) hw0 x
        (choraPushEnv E' (choraPushEnv (baseObj M w) env6)) = _
      exact choraEvalTerm_var_zero M E' x _ hw0
    have e5' : ChoraEvalTerm M (liftTerm 2 (var 5)) hp5 x env8 = A := by
      rw [eval_lift2 M (var 5) hp5 E' (baseObj M w) x env6 v5]
      exact termVar5 M A B C D E F x v5
    have e4' : ChoraEvalTerm M (liftTerm 2 (var 4)) hp4 x env8 = B := by
      rw [eval_lift2 M (var 4) hp4 E' (baseObj M w) x env6 v4]
      exact termVar4 M A B C D E F x v4
    have e2' : ChoraEvalTerm M (liftTerm 2 (var 2)) hp2 x env8 = D := by
      rw [eval_lift2 M (var 2) hp2 E' (baseObj M w) x env6 v2]
      exact termVar2 M A B C D E F x v2
    have e1' : ChoraEvalTerm M (liftTerm 2 (var 1)) hp1 x env8 = E := by
      rw [eval_lift2 M (var 1) hp1 E' (baseObj M w) x env6 v1]
      exact termVar1 M A B C D E F x v1
    have e3' : ChoraEvalTerm M (liftTerm 2 (var 3)) hp3 x env8 = C := by
      rw [eval_lift2 M (var 3) hp3 E' (baseObj M w) x env6 v3]
      exact termVar3 M A B C D E F x v3
    have hEnv1 : (ChoraEvalTerm M (var 0) hw0 x env8).1 = 1 := by
      rw [y0e]; exact hTE'.1
    have hEnvL : IsLayer12Like M (ChoraEvalTerm M (var 0) hw0 x env8) := by
      rw [y0e]; exact hTE'.2.1
    rw [andF_eval_canon M trPred _ _ hb2 hbase1W hr1 x env8 cEnv]
    constructor
    · exact (formBaseF_eval_cd M trPred (var 1) hw1 hbase1W x env8 cEnv).2
        (by rw [y1e]; rfl)
    rw [andF_eval_canon M trPred _ _ hr1 hmemW hr2 x env8 cEnv]
    constructor
    · refine (formMemF_eval_cd M trPred (var 1) (liftTerm 2 (var 4)) hw1 hp4 hmemW
        x env8 cEnv).2 ?_
      rw [y1e, e4', hB]
      exact (higherMem_base M w (K)).2 hmem
    rw [andF_eval_canon M trPred _ _ hr2 hblkW hr3 x env8 cEnv]
    constructor
    · exact (formIsBlock1F_eval_cd M trPred (var 0) hw0 hblkW x env8 cEnv).2
        (by rw [y0e]; exact hTE'.1)
    rw [andF_eval_canon M trPred _ _ hr3 hLAYW hr4 x env8 cEnv]
    constructor
    · exact (formIsLayer12LikeF_eval_cd M trPred (var 0) hw0 hLAYW x env8 cEnv).2
        (by rw [y0e]; exact hTE'.2.1)
    rw [andF_eval_canon M trPred _ _ hr4 hupdW hsatW x env8 cEnv]
    constructor
    · refine (formEnvUpdateF_eval_cd M trPred (liftTerm 2 (var 3))
        (liftTerm 2 (var 2)) (var 1) (var 0) hp3 hp2 hw1 hw0 hupdW x env8 cEnv).2 ?_
      refine ⟨dv, w, ?_, ?_, ?_⟩
      · rw [e2', hD]
      · rw [y1e]
      · rw [e3', y0e]
        rw [hdv]
        exact envUpdateSem_of_totalEnvMatches hTE hTE'
    · refine (formSatAt_eval_iff_sem trPred cIdx hcd x cEnv (liftTerm 2 (var 5))
        (liftTerm 2 (var 1)) (var 0) hp5 hp1 hw0 hsatW env8 k P E'
        (by rw [e5', hA]) (by rw [e1', hE, hev]) y0e).2 hsem
