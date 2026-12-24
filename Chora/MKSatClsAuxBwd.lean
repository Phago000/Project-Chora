/-
Copyright (c) 2026 Project Chora. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Project Chora
-/
module
public import Chora.MKSatClsAuxDefs
/-! Exact evaluation of the class-membership clause right-hand side. -/
set_option linter.style.longLine false
set_option linter.unusedSimpArgs false
set_option linter.style.multiGoal false
set_option linter.longDeclaration false
@[expose] public section
universe u
theorem mkClauseMCRhsF_eval_bwd (M : UniverseModel.{u})
    (trPred : HigherObj M.Carrier → HigherObj M.Carrier → Prop)
    {d : ℕ} (u cIdx a E : ChoraTerm)
    (hu : WellScopedChoraTerm d u = true)
    (hc : WellScopedChoraTerm d cIdx = true)
    (ha : WellScopedChoraTerm d a = true)
    (hE : WellScopedChoraTerm d E = true)
    (h : WellScopedChora d 0 (mkClauseMCRhsF u cIdx a E) = true)
    (x : HigherObj M.Carrier) (env : Fin d → HigherObj M.Carrier)
    (cEnv : Fin 0 → MetaClass M.Carrier)
    (uv cidx : ℕ) (av : M.Carrier) (Ev : HigherObj M.Carrier)
    (huv : ChoraEvalTerm M u hu x env = baseObj M (M.natEmbed uv))
    (hcidx : ChoraEvalTerm M cIdx hc x env = baseObj M (M.natEmbed cidx))
    (hav : ChoraEvalTerm M a ha x env = baseObj M av)
    (hEv : ChoraEvalTerm M E hE x env = Ev) :
    (∃ valv : M.Carrier, MkVarEvalSem M uv av Ev valv ∧
        ClsLookupSem M Ev cidx valv) →
    ChoraEvalWith M trPred (mkClauseMCRhsF u cIdx a E) h x env cEnv := by
  unfold mkClauseMCRhsF at h ⊢
  have hbody := wf_existsF_body h
  rw [existsF_eval_canon M trPred _ h hbody x env cEnv]
  intro ⟨valv, hsem, hlook⟩
  have hbodyE : ChoraEvalWith M trPred
      (mkClsMemAtomF (liftTerm 1 u) (liftTerm 1 cIdx) (liftTerm 1 a)
        (liftTerm 1 E) (var 0)) hbody x
        (choraPushEnv (baseObj M valv) env) cEnv := by
    apply (mkClsMemAtomF_eval_exists M trPred (liftTerm 1 u)
      (liftTerm 1 cIdx) (liftTerm 1 a) (liftTerm 1 E) (var 0)
      (wellScoped_liftTerm 1 hu) (wellScoped_liftTerm 1 hc)
      (wellScoped_liftTerm 1 ha) (wellScoped_liftTerm 1 hE)
      (wellScoped_var (d := d + 1) (by omega)) hbody x
      (choraPushEnv (baseObj M valv) env) Fin.elim0 uv cidx av Ev
      (by rw [choraEvalTerm_liftTerm_succ M 0 u (baseObj M valv) x env _,
            choraEvalTerm_liftTerm_zero_auto M u _ x env]; exact huv)
      (by rw [choraEvalTerm_liftTerm_succ M 0 cIdx (baseObj M valv) x env _,
            choraEvalTerm_liftTerm_zero_auto M cIdx _ x env]; exact hcidx)
      (by rw [choraEvalTerm_liftTerm_succ M 0 a (baseObj M valv) x env _,
            choraEvalTerm_liftTerm_zero_auto M a _ x env]; exact hav)
      (by rw [choraEvalTerm_liftTerm_succ M 0 E (baseObj M valv) x env _,
            choraEvalTerm_liftTerm_zero_auto M E _ x env]; exact hEv)).2
      ⟨valv, choraEvalTerm_var_zero M (baseObj M valv) x env _, hsem, hlook⟩
  exact (existsF_eval_canon M trPred _ h hbody x env cEnv).2
    ⟨baseObj M valv, hbodyE⟩
