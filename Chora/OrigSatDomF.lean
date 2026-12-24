/-
Copyright (c) 2026 Project Chora. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Project Chora
-/
module
public import Chora.OrigCnfF
public import Chora.OrigEnvFuncFEval
/-!
# The guarded domain of the original satisfaction records

`origSatDomGuardF cnfCode u E` says that `cnfCode` is a standard natural,
`u` is the universe carrier at the corresponding CNF level, and `E` is a
functional total environment contained in `u`.  `origSatDomGuardOrigF`
replaces `univCarrierAtF cnfCode u` by `origUnivAtIF cnfCode u`, so that the
carrier is indexed by `origCnf` (the enumeration used by `OrigSatClosed`)
instead of by `cnfOfNat`.
-/
set_option linter.style.longLine false
set_option linter.unusedSimpArgs false
set_option linter.style.multiGoal false
set_option linter.style.numericProjections false
set_option linter.longDeclaration false
@[expose] public section

/-- The unified domain guard for satisfaction records. -/
noncomputable def origSatDomGuardF (cnfCode u E : ChoraTerm) : ChoraFormula :=
  andF (stdNatF cnfCode) (andF (univCarrierAtF cnfCode u) (isTotalFuncEnvInUF u E))

/-- The `origCnf`-aware domain guard used by the Tarski clauses. -/
noncomputable def origSatDomGuardOrigF.{u} (cnfCode u E : ChoraTerm) : ChoraFormula :=
  andF (stdNatF cnfCode) (andF (origUnivAtIF.{u} cnfCode u) (isTotalFuncEnvInUF u E))

theorem origSatDomGuardF_wellScoped {d : ℕ} {cnfCode u E : ChoraTerm}
    (hcnf : WellScopedChoraTerm d cnfCode = true)
    (hu : WellScopedChoraTerm d u = true) (hE : WellScopedChoraTerm d E = true) :
    WellScopedChora d 0 (origSatDomGuardF cnfCode u E) = true := by
  unfold origSatDomGuardF
  apply andF_wellScoped
  · exact stdNatF_wellScoped hcnf
  apply andF_wellScoped
  · exact univCarrierAtF_wellScoped hcnf hu
  · exact isTotalFuncEnvInUF_wellScoped hu hE

theorem origSatDomGuardF_noTr (cnfCode u E : ChoraTerm) :
    noTr (origSatDomGuardF cnfCode u E) = true := by
  unfold origSatDomGuardF
  simp [andF, noTr, stdNatF_noTr, univCarrierAtF_noTr, isTotalFuncEnvInUF_noTr]

theorem origSatDomGuardF_len_le (cnfCode u E : ChoraTerm) :
    (origSatDomGuardF cnfCode u E).len ≤
      3000000000 * ((encodeChoraTerm cnfCode).length +
        (encodeChoraTerm u).length + (encodeChoraTerm E).length) + 300000000000 := by
  have h1 := stdNatF_len_le cnfCode
  have h2 := univCarrierAtF_len_le cnfCode u
  have h3 := isTotalFuncEnvInUF_len_le u E
  unfold origSatDomGuardF
  simp only [andF_len]
  omega

theorem origSatDomGuardF_eval.{u} (M : LNGNAdmissibleModel.{u})
    (hM : CoherentLNGNModel M)
    (trPred : HigherObj M.Carrier → HigherObj M.Carrier → Prop) {d : ℕ}
    (cnfCode u E : ChoraTerm) (hcnf : WellScopedChoraTerm d cnfCode = true)
    (hu : WellScopedChoraTerm d u = true) (hE : WellScopedChoraTerm d E = true)
    (h : WellScopedChora d 0 (origSatDomGuardF cnfCode u E) = true)
    (x : HigherObj M.Carrier) (env : Fin d → HigherObj M.Carrier)
    (cEnv : Fin 0 → MetaClass M.Carrier) :
    ChoraEvalWith M.toUniverseModel trPred (origSatDomGuardF cnfCode u E) h x env cEnv ↔
      ∃ cnfV : ℕ,
        ChoraEvalTerm M.toUniverseModel cnfCode hcnf x env =
            baseObj M.toUniverseModel (M.natEmbed cnfV) ∧
        ChoraEvalTerm M.toUniverseModel u hu x env =
            baseObj M.toUniverseModel (univCarrier M (cnfOfNat cnfV)) ∧
        (ChoraEvalTerm M.toUniverseModel E hE x env).1 = 1 ∧
        IsLayer12Like M.toUniverseModel (ChoraEvalTerm M.toUniverseModel E hE x env) ∧
        ∃ env' : ℕ → M.Carrier,
          TotalEnvMatches M.toUniverseModel
              (ChoraEvalTerm M.toUniverseModel E hE x env) env' ∧
            ∀ k : ℕ, M.mem (env' k) (univCarrier M (cnfOfNat cnfV)) := by
  unfold origSatDomGuardF at h ⊢
  have hStd := wf_andF_left h
  have hRest := wf_andF_right h
  have hUC := wf_andF_left hRest
  have hTot := wf_andF_right hRest
  have wStd := stdNatF_wellScoped hcnf
  have wUC := univCarrierAtF_wellScoped hcnf hu
  have wTot := isTotalFuncEnvInUF_wellScoped hu hE
  rw [andF_eval_canon M.toUniverseModel trPred _ _ h hStd hRest x env cEnv]
  rw [andF_eval_canon M.toUniverseModel trPred _ _ hRest hUC hTot x env cEnv]
  rw [stdNatF_eval M.toUniverseModel trPred cnfCode wStd hcnf x env cEnv]
  rw [isTotalFuncEnvInUF_eval M.toUniverseModel trPred u E hu hE wTot x env cEnv]
  constructor
  · rintro ⟨⟨cnfV, hcnfV⟩, hUCE, uv, huv, hSem⟩
    have hUeval : ChoraEvalTerm M.toUniverseModel u hu x env =
        baseObj M.toUniverseModel (univCarrier M (cnfOfNat cnfV)) :=
      (univCarrierAtF_eval_nat M hM trPred cnfCode u hcnf hu wUC x env cEnv cnfV hcnfV).1 hUCE
    have huvEq : uv = univCarrier M (cnfOfNat cnfV) :=
      baseObj_injective M.toUniverseModel (huv.symm.trans hUeval)
    rcases (isTotalFuncEnvInUSem_iff M.toUniverseModel
        (ChoraEvalTerm M.toUniverseModel E hE x env) uv).1 hSem with
      ⟨hE1, hEL, env', hTE, hmem⟩
    refine ⟨cnfV, hcnfV, hUeval, hE1, hEL, env', hTE, ?_⟩
    intro k
    rw [← huvEq]
    exact hmem k
  · rintro ⟨cnfV, hcnfV, hUeval, hE1, hEL, env', hTE, hmem⟩
    refine ⟨⟨cnfV, hcnfV⟩, ?_, ?_⟩
    · exact (univCarrierAtF_eval_nat M hM trPred cnfCode u hcnf hu wUC x env cEnv
        cnfV hcnfV).2 hUeval
    · refine ⟨univCarrier M (cnfOfNat cnfV), ?_, ?_⟩
      · exact hUeval
      · apply (isTotalFuncEnvInUSem_iff M.toUniverseModel
          (ChoraEvalTerm M.toUniverseModel E hE x env)
          (univCarrier M (cnfOfNat cnfV))).2
        refine ⟨hE1, hEL, env', hTE, ?_⟩
        intro k
        exact hmem k

theorem origSatDomGuardOrigF_wellScoped {d : ℕ} {cnfCode u E : ChoraTerm}
    (hcnf : WellScopedChoraTerm d cnfCode = true)
    (hu : WellScopedChoraTerm d u = true) (hE : WellScopedChoraTerm d E = true) :
    WellScopedChora d 0 (origSatDomGuardOrigF cnfCode u E) = true := by
  unfold origSatDomGuardOrigF
  apply andF_wellScoped
  · exact stdNatF_wellScoped hcnf
  apply andF_wellScoped
  · exact origUnivAtIF_wellScoped hcnf hu
  · exact isTotalFuncEnvInUF_wellScoped hu hE

theorem origSatDomGuardOrigF_noTr (cnfCode u E : ChoraTerm) :
    noTr (origSatDomGuardOrigF cnfCode u E) = true := by
  unfold origSatDomGuardOrigF
  simp [andF, noTr, stdNatF_noTr, origUnivAtIF_noTr, isTotalFuncEnvInUF_noTr]

theorem origSatDomGuardOrigF_len_le (cnfCode u E : ChoraTerm) :
    (origSatDomGuardOrigF cnfCode u E).len ≤
      3000000000000000000000000 * ((encodeChoraTerm cnfCode).length +
        (encodeChoraTerm u).length + (encodeChoraTerm E).length) +
        20000000000000000000000000 := by
  have h1 := origUnivAtIF_len_le cnfCode u
  have h2 := isTotalFuncEnvInUF_len_le u E
  have h3 := stdNatF_len_le cnfCode
  unfold origSatDomGuardOrigF
  simp only [andF_len]
  omega

theorem origSatDomGuardOrigF_eval.{u} (M : LNGNAdmissibleModel.{u})
    (hM : CoherentLNGNModel M)
    (trPred : HigherObj M.Carrier → HigherObj M.Carrier → Prop) {d : ℕ}
    (cnfCode u E : ChoraTerm) (hcnf : WellScopedChoraTerm d cnfCode = true)
    (hu : WellScopedChoraTerm d u = true) (hE : WellScopedChoraTerm d E = true)
    (h : WellScopedChora d 0 (origSatDomGuardOrigF cnfCode u E) = true)
    (x : HigherObj M.Carrier) (env : Fin d → HigherObj M.Carrier)
    (cEnv : Fin 0 → MetaClass M.Carrier) :
    ChoraEvalWith M.toUniverseModel trPred (origSatDomGuardOrigF cnfCode u E) h x env cEnv ↔
      ∃ cnfV : ℕ,
        ChoraEvalTerm M.toUniverseModel cnfCode hcnf x env =
            baseObj M.toUniverseModel (M.natEmbed cnfV) ∧
        ChoraEvalTerm M.toUniverseModel u hu x env =
            baseObj M.toUniverseModel (univCarrier M (origCnf cnfV)) ∧
        (ChoraEvalTerm M.toUniverseModel E hE x env).1 = 1 ∧
        IsLayer12Like M.toUniverseModel (ChoraEvalTerm M.toUniverseModel E hE x env) ∧
        ∃ env' : ℕ → M.Carrier,
          TotalEnvMatches M.toUniverseModel
              (ChoraEvalTerm M.toUniverseModel E hE x env) env' ∧
            ∀ k : ℕ, M.mem (env' k) (univCarrier M (origCnf cnfV)) := by
  unfold origSatDomGuardOrigF at h ⊢
  have hStd := wf_andF_left h
  have hRest := wf_andF_right h
  have hU := wf_andF_left hRest
  have hTot := wf_andF_right hRest
  have wStd := stdNatF_wellScoped hcnf
  have wU := origUnivAtIF_wellScoped hcnf hu
  have wTot := isTotalFuncEnvInUF_wellScoped hu hE
  rw [andF_eval_canon M.toUniverseModel trPred _ _ h hStd hRest x env cEnv]
  rw [andF_eval_canon M.toUniverseModel trPred _ _ hRest hU hTot x env cEnv]
  rw [stdNatF_eval M.toUniverseModel trPred cnfCode wStd hcnf x env cEnv]
  rw [isTotalFuncEnvInUF_eval M.toUniverseModel trPred u E hu hE wTot x env cEnv]
  constructor
  · rintro ⟨⟨cnfV, hcnfV⟩, hUE, uv, huv, hSem⟩
    have hUeval : ChoraEvalTerm M.toUniverseModel u hu x env =
        baseObj M.toUniverseModel (univCarrier M (origCnf cnfV)) :=
      (origUnivAtIF_eval_nat M hM trPred cnfCode u hcnf hu wU x env cEnv cnfV hcnfV).1 hUE
    have huvEq : uv = univCarrier M (origCnf cnfV) :=
      baseObj_injective M.toUniverseModel (huv.symm.trans hUeval)
    rcases (isTotalFuncEnvInUSem_iff M.toUniverseModel
        (ChoraEvalTerm M.toUniverseModel E hE x env) uv).1 hSem with
      ⟨hE1, hEL, env', hTE, hmem⟩
    refine ⟨cnfV, hcnfV, hUeval, hE1, hEL, env', hTE, ?_⟩
    intro k
    rw [← huvEq]
    exact hmem k
  · rintro ⟨cnfV, hcnfV, hUeval, hE1, hEL, env', hTE, hmem⟩
    refine ⟨⟨cnfV, hcnfV⟩, ?_, ?_⟩
    · exact (origUnivAtIF_eval_nat M hM trPred cnfCode u hcnf hu wU x env cEnv
        cnfV hcnfV).2 hUeval
    · refine ⟨univCarrier M (origCnf cnfV), ?_, ?_⟩
      · exact hUeval
      · apply (isTotalFuncEnvInUSem_iff M.toUniverseModel
          (ChoraEvalTerm M.toUniverseModel E hE x env)
          (univCarrier M (origCnf cnfV))).2
        refine ⟨hE1, hEL, env', hTE, ?_⟩
        intro k
        exact hmem k
