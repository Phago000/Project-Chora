/-
Copyright (c) 2026 Project Chora. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Project Chora
-/
module
public import Chora.OrigEnvFuncF
/-!
# Inner evaluation of the environment functionality predicate
-/
set_option linter.style.longLine false
set_option linter.unusedSimpArgs false
set_option linter.style.multiGoal false
set_option linter.style.numericProjections false
set_option linter.longDeclaration false
set_option maxRecDepth 100000
@[expose] public section

theorem envFuncInnerF_eval.{u} (M : UniverseModel.{u})
    (trPred : HigherObj M.Carrier → HigherObj M.Carrier → Prop) {d : ℕ}
    (E k : ChoraTerm) (hE : WellScopedChoraTerm d E = true)
    (hk : WellScopedChoraTerm d k = true)
    (h : WellScopedChora d 0 (envFuncInnerF E k) = true)
    (a : HigherObj M.Carrier) (env : Fin d → HigherObj M.Carrier)
    (cEnv : Fin 0 → MetaClass M.Carrier) (kv : ℕ)
    (hkv : ChoraEvalTerm M k hk a env = baseObj M (M.natEmbed kv)) :
    ChoraEvalWith M trPred (envFuncInnerF E k) h a env cEnv ↔
      ∀ (y₁ y₂ : M.Carrier),
        EnvLookupSem M (ChoraEvalTerm M E hE a env) kv y₁ →
        EnvLookupSem M (ChoraEvalTerm M E hE a env) kv y₂ → y₁ = y₂ := by
  unfold envFuncInnerF at h ⊢
  have hfor1 : WellScopedChora (d + 1) 0
      (forallF
        (impF
          (andF (andF (baseF (var 1)) (baseF (var 0)))
            (andF (envLookupF (liftTerm 2 E) (liftTerm 2 k) (var 1))
              (envLookupF (liftTerm 2 E) (liftTerm 2 k) (var 0))))
          (.e (var 1) (var 0)))) = true := h
  have hfor2 : WellScopedChora (d + 2) 0
      (impF
        (andF (andF (baseF (var 1)) (baseF (var 0)))
          (andF (envLookupF (liftTerm 2 E) (liftTerm 2 k) (var 1))
            (envLookupF (liftTerm 2 E) (liftTerm 2 k) (var 0))))
        (.e (var 1) (var 0))) = true := hfor1
  have hv1 : WellScopedChoraTerm (d + 2) (var 1) = true :=
    wellScoped_var (d := d + 2) (k := 1) (by omega)
  have hv0 : WellScopedChoraTerm (d + 2) (var 0) = true :=
    wellScoped_var (d := d + 2) (by omega)
  have hlook1 : WellScopedChora (d + 2) 0
      (envLookupF (liftTerm 2 E) (liftTerm 2 k) (var 1)) = true :=
    envLookupF_wellScoped (wellScoped_liftTerm 2 hE)
      (wellScoped_liftTerm 2 hk) hv1
  have hlook0 : WellScopedChora (d + 2) 0
      (envLookupF (liftTerm 2 E) (liftTerm 2 k) (var 0)) = true :=
    envLookupF_wellScoped (wellScoped_liftTerm 2 hE)
      (wellScoped_liftTerm 2 hk) hv0
  have hbase1 : WellScopedChora (d + 2) 0 (baseF (var 1)) = true :=
    baseF_wellScoped hv1
  have hbase0 : WellScopedChora (d + 2) 0 (baseF (var 0)) = true :=
    baseF_wellScoped hv0
  have hante : WellScopedChora (d + 2) 0
      (andF (andF (baseF (var 1)) (baseF (var 0)))
        (andF (envLookupF (liftTerm 2 E) (liftTerm 2 k) (var 1))
          (envLookupF (liftTerm 2 E) (liftTerm 2 k) (var 0)))) = true :=
    andF_wellScoped (andF_wellScoped hbase1 hbase0)
      (andF_wellScoped hlook1 hlook0)
  have heq : WellScopedChora (d + 2) 0 (.e (var 1) (var 0)) = true :=
    eqF_wellScoped hv1 hv0
  rw [forallF_eval M trPred _ h a env cEnv]
  constructor
  · intro H y₁ y₂ hy1 hy2
    have hAt1 := H (baseObj M y₁)
    rw [forallF_eval M trPred
      (impF
        (andF (andF (baseF (var 1)) (baseF (var 0)))
          (andF (envLookupF (liftTerm 2 E) (liftTerm 2 k) (var 1))
            (envLookupF (liftTerm 2 E) (liftTerm 2 k) (var 0))))
        (ChoraFormula.e (var 1) (var 0))) h] at hAt1
    have h1 := hAt1 (baseObj M y₂)
    rw [impF_eval M trPred _ _ hfor2] at h1
    have hAnte : ChoraEvalWith M trPred
        (andF (andF (baseF (var 1)) (baseF (var 0)))
          (andF (envLookupF (liftTerm 2 E) (liftTerm 2 k) (var 1))
            (envLookupF (liftTerm 2 E) (liftTerm 2 k) (var 0)))) hante a
        (choraPushEnv (baseObj M y₂) (choraPushEnv (baseObj M y₁) env)) cEnv := by
      rw [andF_eval M trPred]
      constructor
      · rw [andF_eval M trPred]
        constructor
        · exact (baseF_eval M trPred (var 1) hbase1 hv1 a _ cEnv).2 (by
            rw [choraEvalTerm_var_succ_auto M (baseObj M y₂) a _ hv1]
            rfl)
        · exact (baseF_eval M trPred (var 0) hbase0 hv0 a _ cEnv).2 (by
            rw [choraEvalTerm_var_zero M (baseObj M y₂) a _ hv0]
            rfl)
      · rw [andF_eval M trPred]
        constructor
        · have hy1l : EnvLookupSem M
              (ChoraEvalTerm M (liftTerm 2 E) (wellScoped_liftTerm 2 hE) a
                (choraPushEnv (baseObj M y₂) (choraPushEnv (baseObj M y₁) env))) kv y₁ := by
            rw [eval_lift2 M E (wellScoped_liftTerm 2 hE) (baseObj M y₂)
              (baseObj M y₁) a env hE]
            exact hy1
          refine (envLookupF_eval M trPred (liftTerm 2 E) (liftTerm 2 k) (var 1)
            (wellScoped_liftTerm 2 hE) (wellScoped_liftTerm 2 hk) hv1 hlook1 a _ cEnv).2
            ⟨kv, y₁, ?_, ?_, hy1l⟩
          · rw [eval_lift2 M k (wellScoped_liftTerm 2 hk) (baseObj M y₂)
              (baseObj M y₁) a env hk]
            exact hkv
          · exact choraEvalTerm_var_succ_auto M (baseObj M y₂) a _ hv1
        · have hy2l : EnvLookupSem M
              (ChoraEvalTerm M (liftTerm 2 E) (wellScoped_liftTerm 2 hE) a
                (choraPushEnv (baseObj M y₂) (choraPushEnv (baseObj M y₁) env))) kv y₂ := by
            rw [eval_lift2 M E (wellScoped_liftTerm 2 hE) (baseObj M y₂)
              (baseObj M y₁) a env hE]
            exact hy2
          refine (envLookupF_eval M trPred (liftTerm 2 E) (liftTerm 2 k) (var 0)
            (wellScoped_liftTerm 2 hE) (wellScoped_liftTerm 2 hk) hv0 hlook0 a _ cEnv).2
            ⟨kv, y₂, ?_, ?_, hy2l⟩
          · rw [eval_lift2 M k (wellScoped_liftTerm 2 hk) (baseObj M y₂)
              (baseObj M y₁) a env hk]
            exact hkv
          · exact choraEvalTerm_var_zero M (baseObj M y₂) a _ hv0
    have hEqE := h1 hAnte
    change ChoraEvalTerm M (var 1) hv1 a _ = ChoraEvalTerm M (var 0) hv0 a _ at hEqE
    rw [choraEvalTerm_var_succ_auto M (baseObj M y₂) a _ hv1,
      choraEvalTerm_var_zero M (baseObj M y₂) a _ hv0] at hEqE
    exact baseObj_injective M hEqE
  · intro H y₁h
    rw [forallF_eval M trPred
      (impF
        (andF (andF (baseF (var 1)) (baseF (var 0)))
          (andF (envLookupF (liftTerm 2 E) (liftTerm 2 k) (var 1))
            (envLookupF (liftTerm 2 E) (liftTerm 2 k) (var 0))))
        (ChoraFormula.e (var 1) (var 0))) h a (choraPushEnv y₁h env) cEnv]
    intro y₂h
    rw [impF_eval M trPred _ _ hfor2]
    intro hAnte
    rw [andF_eval M trPred] at hAnte
    rcases hAnte with ⟨hBasePart, hLookPart⟩
    rw [andF_eval M trPred] at hLookPart
    rcases hLookPart with ⟨hL1, hL2⟩
    rcases (envLookupF_eval M trPred (liftTerm 2 E) (liftTerm 2 k) (var 1)
      (wellScoped_liftTerm 2 hE) (wellScoped_liftTerm 2 hk) hv1 hlook1 a _ cEnv).1 hL1 with
      ⟨kv₁, y₁, hk1, hy1, hs1⟩
    rcases (envLookupF_eval M trPred (liftTerm 2 E) (liftTerm 2 k) (var 0)
      (wellScoped_liftTerm 2 hE) (wellScoped_liftTerm 2 hk) hv0 hlook0 a _ cEnv).1 hL2 with
      ⟨kv₂, y₂, hk2, hy2, hs2⟩
    have hkv₁ : kv₁ = kv := by
      rw [eval_lift2 M k (wellScoped_liftTerm 2 hk) y₂h y₁h a env hk, hkv] at hk1
      exact M.natEmbed_inj (baseObj_injective M hk1.symm)
    have hkv₂ : kv₂ = kv := by
      rw [eval_lift2 M k (wellScoped_liftTerm 2 hk) y₂h y₁h a env hk, hkv] at hk2
      exact M.natEmbed_inj (baseObj_injective M hk2.symm)
    have hy₁ : y₁h = baseObj M y₁ := by
      have h := hy1
      rw [choraEvalTerm_var_succ_auto M y₂h a (choraPushEnv y₁h env) hv1,
        choraEvalTerm_var_zero M y₁h a env _] at h
      exact h
    have hy₂ : y₂h = baseObj M y₂ := by
      have h := hy2
      rw [choraEvalTerm_var_zero M y₂h a (choraPushEnv y₁h env) hv0] at h
      exact h
    have hs1' : EnvLookupSem M (ChoraEvalTerm M E hE a env) kv y₁ := by
      have h := hs1
      rw [eval_lift2 M E (wellScoped_liftTerm 2 hE) y₂h y₁h a env hE] at h
      simpa [hkv₁] using h
    have hs2' : EnvLookupSem M (ChoraEvalTerm M E hE a env) kv y₂ := by
      have h := hs2
      rw [eval_lift2 M E (wellScoped_liftTerm 2 hE) y₂h y₁h a env hE] at h
      simpa [hkv₂] using h
    have hEq : y₁ = y₂ := H y₁ y₂ hs1' hs2'
    change ChoraEvalTerm M (var 1) hv1 a _ = ChoraEvalTerm M (var 0) hv0 a _
    rw [choraEvalTerm_var_succ_auto M y₂h a (choraPushEnv y₁h env) hv1,
      choraEvalTerm_var_zero M y₁h a env _,
      choraEvalTerm_var_zero M y₂h a (choraPushEnv y₁h env) hv0, hy₁, hy₂, hEq]

