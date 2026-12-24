/-
Copyright (c) 2026 Project Chora. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Project Chora
-/
module
public import Chora.OrigIter10Aux
/-!
# Evaluation of the inner `hyper10` graph
-/
set_option linter.style.longLine false
set_option linter.unusedSimpArgs false
set_option linter.style.multiGoal false
set_option linter.style.numericProjections false
set_option linter.longDeclaration false
@[expose] public section

theorem hyper10InnerF_eval.{u} (M : UniverseModel.{u})
    (trPred : HigherObj M.Carrier → HigherObj M.Carrier → Prop) {d : ℕ}
    (c10a c10b t : ChoraTerm) (ha : WellScopedChoraTerm d c10a = true)
    (hb : WellScopedChoraTerm d c10b = true) (ht : WellScopedChoraTerm d t = true)
    (h : WellScopedChora d 0 (hyper10InnerF c10a c10b t) = true)
    (x : HigherObj M.Carrier) (env : Fin d → HigherObj M.Carrier)
    (cEnv : Fin 0 → MetaClass M.Carrier) (av bv : ℕ)
    (hae : ChoraEvalTerm M c10a ha x env = baseObj M (M.natEmbed av))
    (hbe : ChoraEvalTerm M c10b hb x env = baseObj M (M.natEmbed bv)) :
    ChoraEvalWith M trPred (hyper10InnerF c10a c10b t) h x env cEnv ↔
      ∃ tv : ℕ, ChoraEvalTerm M t ht x env = baseObj M (M.natEmbed tv) ∧
        knuthUp av bv 10 = tv := by
  unfold hyper10InnerF at h ⊢
  have hEx := wf_existsF_body h
  have hZ := wf_andF_left hEx
  have hG := wf_andF_right hEx
  have hvar0 : WellScopedChoraTerm (d + 1) (var 0) = true :=
    wellScoped_var (d := d + 1) (by omega)
  have hla : WellScopedChoraTerm (d + 1) (liftTerm 1 c10a) = true :=
    wellScoped_liftTerm 1 ha
  have hlb : WellScopedChoraTerm (d + 1) (liftTerm 1 c10b) = true :=
    wellScoped_liftTerm 1 hb
  have hlt : WellScopedChoraTerm (d + 1) (liftTerm 1 t) = true :=
    wellScoped_liftTerm 1 ht
  rw [existsF_eval_canon M trPred _ h hEx x env cEnv]
  constructor
  · rintro ⟨r0, hE⟩
    rw [andF_eval_canon M trPred _ _ hEx hZ hG x (choraPushEnv r0 env) cEnv] at hE
    rcases hE with ⟨hZE, hGE⟩
    have hZ0 : ChoraEvalTerm M (var 0) hvar0 x (choraPushEnv r0 env) = baseObj M (M.natEmbed 10) :=
      (constNatF_eval M trPred 10 (var 0) hZ hvar0 x _ Fin.elim0).1 hZE
    have hr0 : r0 = baseObj M (M.natEmbed 10) := by
      rw [← choraEvalTerm_var_zero M r0 x env hvar0]
      exact hZ0
    have hae1 : ChoraEvalTerm M (liftTerm 1 c10a) hla x (choraPushEnv r0 env) =
        baseObj M (M.natEmbed av) := by
      rw [eval_lift1 M c10a hla r0 x env ha]; exact hae
    have hbe1 : ChoraEvalTerm M (liftTerm 1 c10b) hlb x (choraPushEnv r0 env) =
        baseObj M (M.natEmbed bv) := by
      rw [eval_lift1 M c10b hlb r0 x env hb]; exact hbe
    have hte1 : ChoraEvalTerm M (liftTerm 1 t) hlt x (choraPushEnv r0 env) =
        ChoraEvalTerm M t ht x env := eval_lift1 M t hlt r0 x env ht
    rcases (hyperGraphF_eval M trPred (liftTerm 1 c10a) (liftTerm 1 c10b) (var 0)
      (liftTerm 1 t) hla hlb hvar0 hlt hG x _ cEnv).1 hGE with
      ⟨kv, av', bv', rv, h1, h2, h3, h4, hup⟩
    have hkv : kv = av := M.natEmbed_inj (baseObj_injective M (h1.symm.trans hae1))
    have hav' : av' = bv := M.natEmbed_inj (baseObj_injective M (h2.symm.trans hbe1))
    have hbv' : bv' = 10 := by
      have h3' : r0 = baseObj M (M.natEmbed bv') := by
        rw [← choraEvalTerm_var_zero M r0 x env hvar0]
        exact h3
      exact M.natEmbed_inj (baseObj_injective M (h3'.symm.trans hr0))
    have htv : ChoraEvalTerm M t ht x env = baseObj M (M.natEmbed rv) := by
      rw [← hte1]
      exact h4
    refine ⟨rv, htv, ?_⟩
    rw [← hkv, ← hav', ← hbv']
    exact hup
  · rintro ⟨tv, htv, hup⟩
    refine ⟨baseObj M (M.natEmbed 10), ?_⟩
    rw [andF_eval_canon M trPred _ _ hEx hZ hG x _ cEnv]
    constructor
    · exact (constNatF_eval M trPred 10 (var 0) hZ hvar0 x _ Fin.elim0).2
        (choraEvalTerm_var_zero M _ x _ hvar0)
    · refine (hyperGraphF_eval M trPred (liftTerm 1 c10a) (liftTerm 1 c10b) (var 0)
        (liftTerm 1 t) hla hlb hvar0 hlt hG x _ cEnv).2 ?_
      refine ⟨av, bv, 10, tv, ?_, ?_, ?_, ?_, hup⟩
      · rw [eval_lift1 M c10a hla _ x env ha]; exact hae
      · rw [eval_lift1 M c10b hlb _ x env hb]; exact hbe
      · exact choraEvalTerm_var_zero M _ x _ hvar0
      · rw [eval_lift1 M t hlt _ x env ht]; exact htv
