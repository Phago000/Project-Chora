/-
Copyright (c) 2026 Project Chora. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Project Chora
-/
module
public import Chora.OrigIter10AuxHyperEval
/-!
# Evaluation of the unary `hyper10` graph
-/
set_option linter.style.longLine false
set_option linter.unusedSimpArgs false
set_option linter.style.multiGoal false
set_option linter.style.numericProjections false
set_option linter.longDeclaration false
@[expose] public section

theorem hyper10AtF_eval.{u} (M : UniverseModel.{u})
    (trPred : HigherObj M.Carrier → HigherObj M.Carrier → Prop) {d : ℕ}
    (t : ChoraTerm) (ht : WellScopedChoraTerm d t = true)
    (h : WellScopedChora d 0 (hyper10AtF t) = true)
    (x : HigherObj M.Carrier) (env : Fin d → HigherObj M.Carrier)
    (cEnv : Fin 0 → MetaClass M.Carrier) :
    ChoraEvalWith M trPred (hyper10AtF t) h x env cEnv ↔
      ChoraEvalTerm M t ht x env = baseObj M (M.natEmbed hyper10) := by
  unfold hyper10AtF at h ⊢
  have hC1 := wf_existsF_body h
  have hC2 := wf_existsF_body hC1
  have hK := wf_andF_left hC2
  have hR := wf_andF_right hC2
  have hA := wf_andF_left hR
  have hIn := wf_andF_right hR
  have hvar1_2 : WellScopedChoraTerm (d + 2) (var 1) = true :=
    wellScoped_var (d := d + 2) (k := 1) (by omega)
  have hvar0_2 : WellScopedChoraTerm (d + 2) (var 0) = true :=
    wellScoped_var (d := d + 2) (by omega)
  have ht2 : WellScopedChoraTerm (d + 2) (liftTerm 2 t) = true :=
    wellScoped_liftTerm 2 ht
  rw [existsF_eval_canon M trPred _ h hC1 x env cEnv]
  constructor
  · rintro ⟨k0, hk0⟩
    rw [existsF_eval_canon M trPred _ hC1 hC2 x (choraPushEnv k0 env) cEnv] at hk0
    rcases hk0 with ⟨a0, ha0⟩
    rw [andF_eval_canon M trPred _ _ hC2 hK hR x
      (choraPushEnv a0 (choraPushEnv k0 env)) cEnv] at ha0
    rcases ha0 with ⟨hKE, hRE⟩
    rw [andF_eval_canon M trPred _ _ hR hA hIn x _ cEnv] at hRE
    rcases hRE with ⟨hAE, hInE⟩
    have hk0E : ChoraEvalTerm M (var 1) hvar1_2 x
        (choraPushEnv a0 (choraPushEnv k0 env)) = baseObj M (M.natEmbed 10) :=
      (constNatF_eval M trPred 10 (var 1) hK hvar1_2 x _ Fin.elim0).1 hKE
    have ha0E : ChoraEvalTerm M (var 0) hvar0_2 x
        (choraPushEnv a0 (choraPushEnv k0 env)) = baseObj M (M.natEmbed 10) :=
      (constNatF_eval M trPred 10 (var 0) hA hvar0_2 x _ Fin.elim0).1 hAE
    have hInner := (hyper10InnerF_eval M trPred (var 1) (var 0) (liftTerm 2 t)
      hvar1_2 hvar0_2 ht2 hIn x (choraPushEnv a0 (choraPushEnv k0 env)) cEnv 10 10
      hk0E ha0E).1 hInE
    rcases hInner with ⟨tv, htv, hup⟩
    have htv' : ChoraEvalTerm M t ht x env = baseObj M (M.natEmbed tv) := by
      rw [eval_lift2 M t ht2 a0 k0 x env ht] at htv
      exact htv
    rw [htv']
    have htvEq : tv = hyper10 := hup.symm
    rw [htvEq]
  · intro htv
    refine ⟨baseObj M (M.natEmbed 10), ?_⟩
    rw [existsF_eval_canon M trPred _ hC1 hC2 x _ cEnv]
    refine ⟨baseObj M (M.natEmbed 10), ?_⟩
    rw [andF_eval_canon M trPred _ _ hC2 hK hR x _ cEnv]
    constructor
    · exact (constNatF_eval M trPred 10 (var 1) hK hvar1_2 x _ Fin.elim0).2 (by
        rw [choraEvalTerm_var_succ_auto M _ x (choraPushEnv (baseObj M (M.natEmbed 10)) env)
          hvar1_2]
        exact choraEvalTerm_var_zero M _ x env _)
    rw [andF_eval_canon M trPred _ _ hR hA hIn x _ cEnv]
    constructor
    · exact (constNatF_eval M trPred 10 (var 0) hA hvar0_2 x _ Fin.elim0).2
        (choraEvalTerm_var_zero M _ x _ hvar0_2)
    · refine (hyper10InnerF_eval M trPred (var 1) (var 0) (liftTerm 2 t)
        hvar1_2 hvar0_2 ht2 hIn x _ cEnv 10 10 ?_ ?_).2 ?_
      · rw [choraEvalTerm_var_succ_auto M _ x (choraPushEnv (baseObj M (M.natEmbed 10)) env)
          hvar1_2]
        exact choraEvalTerm_var_zero M _ x env _
      · exact choraEvalTerm_var_zero M _ x _ hvar0_2
      · refine ⟨hyper10, ?_, rfl⟩
        rw [eval_lift2 M t ht2 (baseObj M (M.natEmbed 10)) (baseObj M (M.natEmbed 10))
          x env ht]
        exact htv
