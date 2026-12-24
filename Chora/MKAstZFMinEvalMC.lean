/-
Copyright (c) 2026 Project Chora. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Project Chora
-/
module

public import Chora.MKAstZFMinEvalCore

/-!
# Evaluation of the class-membership constructor rule
-/

set_option linter.style.longLine false
set_option linter.unusedSimpArgs false
set_option linter.style.multiGoal false
set_option linter.longDeclaration false
@[expose] public section

universe u

private theorem mkNatBinSem_base (tag k₁ k₂ : ℕ) (c : HigherObj zfModel.Carrier) :
    MkNatBinSem tag (baseObj zfModel (zfModel.natEmbed k₁))
        (baseObj zfModel (zfModel.natEmbed k₂)) c ↔
      c = baseObj zfModel (zfModel.natEmbed (1 + Nat.pair tag (Nat.pair k₁ k₂))) := by
  constructor
  · rintro ⟨m, n, q, hm, hn, hc, hq⟩
    have hmk : m = k₁ := by
      apply vnNat_injective
      exact (baseObj_injective zfModel hm).symm
    have hnk : n = k₂ := by
      apply vnNat_injective
      exact (baseObj_injective zfModel hn).symm
    subst hmk
    subst hnk
    rw [hc, hq]
  · intro hc
    refine ⟨k₁, k₂, 1 + Nat.pair tag (Nat.pair k₁ k₂), rfl, rfl, hc, rfl⟩

private theorem mkZFPair2Sem_base (tag : ℕ) (a b : ZFSet.{0}) (z : HigherObj zfModel.Carrier) :
    MkZFPair2Sem tag (baseObj zfModel a) (baseObj zfModel b) z ↔
      z = baseObj zfModel (sdPair (vnNat.{0} tag) (sdPair a b)) := by
  constructor
  · rintro ⟨a', b', o', ha, hb, hz, hov⟩
    have ha' : a' = a := (baseObj_injective zfModel ha).symm
    have hb' : b' = b := (baseObj_injective zfModel hb).symm
    subst ha'
    subst hb'
    rw [hz, hov]
  · rintro rfl
    exact ⟨a, b, sdPair (vnNat.{0} tag) (sdPair a b), rfl, rfl, rfl, rfl⟩

private theorem mkLookupSem_base_iff (G : HigherObj zfModel.Carrier) (code : ℕ) (tree : ZFSet.{0}) :
    MkLookupSem G (baseObj zfModel (zfModel.natEmbed code)) (baseObj zfModel tree) ↔
      EnvLookupSem zfModel G code tree := by
  constructor
  · rintro ⟨k, y, hc, hz, hsem⟩
    have hkc : zfModel.natEmbed code = zfModel.natEmbed k := baseObj_injective zfModel hc
    have hky : code = k := by
      apply vnNat_injective
      simpa [zfModel] using hkc
    have hyt : tree = y := baseObj_injective zfModel hz
    subst hky
    subst hyt
    exact hsem
  · intro hsem
    exact ⟨code, tree, rfl, rfl, hsem⟩

/-- Evaluation of the class-membership constructor consequence. -/
theorem mkAstMCConseqF_eval
    (trPred : HigherObj zfModel.Carrier → HigherObj zfModel.Carrier → Prop)
    {d : ℕ} (v i G : ChoraTerm)
    (hv : WellScopedChoraTerm d v = true)
    (hi : WellScopedChoraTerm d i = true)
    (hG : WellScopedChoraTerm d G = true)
    (h : WellScopedChora d 0 (mkAstMCConseqF 4 2 v i G) = true)
    (x : HigherObj zfModel.Carrier) (env : Fin d → HigherObj zfModel.Carrier)
    (cEnv : Fin 0 → MetaClass zfModel.Carrier) :
    ChoraEvalWith zfModel trPred (mkAstMCConseqF 4 2 v i G) h x env cEnv ↔
      ∃ t c z : HigherObj zfModel.Carrier,
        MkVarSem (ChoraEvalTerm zfModel v hv x env) t ∧
        MkNatBinSem 4 (ChoraEvalTerm zfModel i hi x env)
          (ChoraEvalTerm zfModel v hv x env) c ∧
        MkZFPair2Sem 2 t (ChoraEvalTerm zfModel i hi x env) z ∧
        MkLookupSem (ChoraEvalTerm zfModel G hG x env) c z := by
  unfold mkAstMCConseqF at h ⊢
  have h1 := wf_existsF_body h
  rw [existsF_eval_canon (M := zfModel) (trPred := trPred) (h := h) (hφ := h1)]
  constructor
  · rintro ⟨t, Ht⟩
    have hvws := wf_andF_left h1
    have hrws := wf_andF_right h1
    rw [andF_eval_canon (M := zfModel) (trPred := trPred) (h := h1)
      (hφ := hvws) (hψ := hrws)] at Ht
    rcases Ht with ⟨Hv, Hpair⟩
    let env1 : Fin (d + 1) → HigherObj zfModel.Carrier := choraPushEnv t env
    have hvar0 : ChoraEvalTerm zfModel (var 0)
        (wellScoped_var (d := d + 1) (by omega)) x env1 = t := by
      rw [choraEvalTerm_var_zero (M := zfModel)]
    dsimp [env1] at hvar0
    have hvsem : MkVarSem (ChoraEvalTerm zfModel v hv x env) t := by
      have e := (mkAstVarF_sem trPred (liftTerm 1 v) (var 0)
        (wellScoped_liftTerm 1 hv) (wellScoped_var (d := d + 1) (by omega))
        _ x env1 cEnv).1 Hv
      rw [hvar0, eval_liftTerm_one v hv x t env] at e
      exact e
    rcases (mkAstBinConseqF_eval trPred 4 2 (liftTerm 1 i) (liftTerm 1 v)
      (var 0) (liftTerm 1 i) (liftTerm 1 G) (wellScoped_liftTerm 1 hi)
      (wellScoped_liftTerm 1 hv) (wellScoped_var (d := d + 1) (by omega))
      (wellScoped_liftTerm 1 hi) (wellScoped_liftTerm 1 hG)
      hrws x env1 cEnv).1 Hpair with ⟨c, z, hnb, hzp, hlook⟩
    rw [eval_liftTerm_one i hi x t env, eval_liftTerm_one v hv x t env] at hnb
    rw [hvar0, eval_liftTerm_one i hi x t env] at hzp
    rw [eval_liftTerm_one G hG x t env] at hlook
    exact ⟨t, c, z, hvsem, hnb, hzp, hlook⟩
  · rintro ⟨t, c, z, hvsem, hnb, hzp, hlook⟩
    refine ⟨t, ?_⟩
    have hvws := wf_andF_left h1
    have hrws := wf_andF_right h1
    rw [andF_eval_canon (M := zfModel) (trPred := trPred) (h := h1)
      (hφ := hvws) (hψ := hrws)]
    constructor
    · refine (mkAstVarF_sem trPred (liftTerm 1 v) (var 0)
        (wellScoped_liftTerm 1 hv) (wellScoped_var (d := d + 1) (by omega))
        _ x (choraPushEnv t env) cEnv).2 ?_
      rw [eval_liftTerm_one v hv x t env, choraEvalTerm_var_zero (M := zfModel)]
      exact hvsem
    · refine (mkAstBinConseqF_eval trPred 4 2 (liftTerm 1 i) (liftTerm 1 v)
        (var 0) (liftTerm 1 i) (liftTerm 1 G) (wellScoped_liftTerm 1 hi)
        (wellScoped_liftTerm 1 hv) (wellScoped_var (d := d + 1) (by omega))
        (wellScoped_liftTerm 1 hi) (wellScoped_liftTerm 1 hG)
        hrws x (choraPushEnv t env) cEnv).2 ?_
      refine ⟨c, z, ?_, ?_, ?_⟩
      · rw [eval_liftTerm_one i hi x t env, eval_liftTerm_one v hv x t env]
        exact hnb
      · rw [choraEvalTerm_var_zero (M := zfModel), eval_liftTerm_one i hi x t env]
        exact hzp
      · rw [eval_liftTerm_one G hG x t env]
        exact hlook

private theorem mkAstMCConseqF_nat_sem
    (trPred : HigherObj zfModel.Carrier → HigherObj zfModel.Carrier → Prop)
    {d : ℕ} (v i G : ChoraTerm)
    (hv : WellScopedChoraTerm d v = true) (hi : WellScopedChoraTerm d i = true)
    (hG : WellScopedChoraTerm d G = true)
    (h : WellScopedChora d 0 (mkAstMCConseqF 4 2 v i G) = true)
    (x : HigherObj zfModel.Carrier) (env : Fin d → HigherObj zfModel.Carrier)
    (cEnv : Fin 0 → MetaClass zfModel.Carrier) (kv ki : ℕ)
    (hkv : ChoraEvalTerm zfModel v hv x env = baseObj zfModel (zfModel.natEmbed kv))
    (hki : ChoraEvalTerm zfModel i hi x env = baseObj zfModel (zfModel.natEmbed ki)) :
    ChoraEvalWith zfModel trPred (mkAstMCConseqF 4 2 v i G) h x env cEnv ↔
      MkLookupSem (ChoraEvalTerm zfModel G hG x env)
        (baseObj zfModel (zfModel.natEmbed (1 + Nat.pair 4 (Nat.pair ki kv))))
        (baseObj zfModel (sdPair (vnNat.{0} 2)
          (sdPair (sdVarZF (sdVarOfNat kv)) (vnNat.{0} ki)))) := by
  rw [mkAstMCConseqF_eval trPred v i G hv hi hG h x env cEnv]
  constructor
  · rintro ⟨t, c, z, hvs, hnb, hzp, hlook⟩
    rw [hkv] at hvs
    rw [mkVarSem_nat_iff] at hvs
    subst hvs
    rw [hki, hkv, mkNatBinSem_base] at hnb
    subst hnb
    rw [hki, mkZFPair2Sem_base] at hzp
    subst hzp
    simpa using hlook
  · intro hlook
    refine ⟨baseObj zfModel (sdVarZF (sdVarOfNat kv)),
      baseObj zfModel (zfModel.natEmbed (1 + Nat.pair 4 (Nat.pair ki kv))),
      baseObj zfModel (sdPair (vnNat.{0} 2)
        (sdPair (sdVarZF (sdVarOfNat kv)) (vnNat.{0} ki))),
      ?_, ?_, ?_, ?_⟩
    · rw [hkv, mkVarSem_nat_iff]
    · rw [hki, hkv, mkNatBinSem_base]
    · rw [hki, mkZFPair2Sem_base]
    · exact hlook

/-- Evaluation of the body of the `.mc` rule. -/
theorem mkAstMCBodyF_eval
    (trPred : HigherObj zfModel.Carrier → HigherObj zfModel.Carrier → Prop)
    {d : ℕ} (v i G : ChoraTerm)
    (hv : WellScopedChoraTerm d v = true) (hi : WellScopedChoraTerm d i = true)
    (hG : WellScopedChoraTerm d G = true)
    (h : WellScopedChora d 0 (mkAstMCBodyF 4 2 v i G) = true)
    (x : HigherObj zfModel.Carrier) (env : Fin d → HigherObj zfModel.Carrier)
    (cEnv : Fin 0 → MetaClass zfModel.Carrier) :
    ChoraEvalWith zfModel trPred (mkAstMCBodyF 4 2 v i G) h x env cEnv ↔
      ∀ kv ki : ℕ,
        ChoraEvalTerm zfModel v hv x env = baseObj zfModel (zfModel.natEmbed kv) →
        ChoraEvalTerm zfModel i hi x env = baseObj zfModel (zfModel.natEmbed ki) →
        MkLookupSem (ChoraEvalTerm zfModel G hG x env)
          (baseObj zfModel (zfModel.natEmbed (1 + Nat.pair 4 (Nat.pair ki kv))))
          (baseObj zfModel (sdPair (vnNat.{0} 2)
            (sdPair (sdVarZF (sdVarOfNat kv)) (vnNat.{0} ki)))) := by
  unfold mkAstMCBodyF at h ⊢
  have hpre := wf_impF_left h
  have hcons := wf_impF_right h
  rw [impF_eval_canon (M := zfModel) (trPred := trPred) (h := h) (hφ := hpre) (hψ := hcons)]
  constructor
  · intro H kv ki hkv hki
    have hp1 := (stdNatF_eval zfModel trPred v (wf_andF_left hpre) hv x env cEnv).2 ⟨kv, hkv⟩
    have hp2 := (stdNatF_eval zfModel trPred i (wf_andF_right hpre) hi x env cEnv).2 ⟨ki, hki⟩
    have hpreEval := (andF_eval_canon zfModel trPred _ _ hpre
      (wf_andF_left hpre) (wf_andF_right hpre) x env cEnv).2 ⟨hp1, hp2⟩
    exact (mkAstMCConseqF_nat_sem trPred v i G hv hi hG hcons x env cEnv kv ki hkv hki).1
      (H hpreEval)
  · intro H hpreEval
    have hp1 := (andF_eval_canon zfModel trPred _ _ hpre
      (wf_andF_left hpre) (wf_andF_right hpre) x env cEnv).1 hpreEval
    rcases (stdNatF_eval zfModel trPred v (wf_andF_left hpre) hv x env cEnv).1 hp1.1 with
      ⟨kv, hkv⟩
    rcases (stdNatF_eval zfModel trPred i (wf_andF_right hpre) hi x env cEnv).1 hp1.2 with
      ⟨ki, hki⟩
    exact (mkAstMCConseqF_nat_sem trPred v i G hv hi hG hcons x env cEnv kv ki hkv hki).2
      (H kv ki hkv hki)

/-- Evaluation of the `.mc` rule. -/
theorem mkAstMCRuleF_eval
    (trPred : HigherObj zfModel.Carrier → HigherObj zfModel.Carrier → Prop)
    {d : ℕ} (G : ChoraTerm)
    (hG : WellScopedChoraTerm d G = true)
    (h : WellScopedChora d 0 (mkAstMCRuleF 4 2 G) = true)
    (x : HigherObj zfModel.Carrier) (env : Fin d → HigherObj zfModel.Carrier)
    (cEnv : Fin 0 → MetaClass zfModel.Carrier) :
    ChoraEvalWith zfModel trPred (mkAstMCRuleF 4 2 G) h x env cEnv ↔
      MkAstMinMC (ChoraEvalTerm zfModel G hG x env) := by
  unfold mkAstMCRuleF at h ⊢
  have h1 := wf_forallF_body h
  have h2 := wf_forallF_body h1
  rw [forallF_eval_canon (M := zfModel) (trPred := trPred) (h := h) (hφ := h1)]
  constructor
  · intro H kv ki
    let y0 := baseObj zfModel (zfModel.natEmbed kv)
    let y1 := baseObj zfModel (zfModel.natEmbed ki)
    have H0 := H y0
    rw [forallF_eval_canon (M := zfModel) (trPred := trPred) (h := h1) (hφ := h2)] at H0
    have Hinner := H0 y1
    have hvar1 : ChoraEvalTerm zfModel (var 1)
        (wellScoped_var (d := d + 2) (k := 1) (by omega)) x
        (choraPushEnv y1 (choraPushEnv y0 env)) = baseObj zfModel (zfModel.natEmbed kv) := by
      rw [choraEvalTerm_var_succ_auto (M := zfModel), choraEvalTerm_var_zero (M := zfModel)]
    have hvar0 : ChoraEvalTerm zfModel (var 0)
        (wellScoped_var (d := d + 2) (by omega)) x
        (choraPushEnv y1 (choraPushEnv y0 env)) = baseObj zfModel (zfModel.natEmbed ki) := by
      rw [choraEvalTerm_var_zero (M := zfModel)]
    have hout := (mkAstMCBodyF_eval trPred (var 1) (var 0) (liftTerm 2 G)
      (wellScoped_var (d := d + 2) (k := 1) (by omega))
      (wellScoped_var (d := d + 2) (by omega)) (wellScoped_liftTerm 2 hG) h2 x
      (choraPushEnv y1 (choraPushEnv y0 env)) cEnv).1 Hinner kv ki hvar1 hvar0
    have houtEnv := (mkLookupSem_base_iff
      (ChoraEvalTerm zfModel (liftTerm 2 G) (wellScoped_liftTerm 2 hG) x
        (choraPushEnv y1 (choraPushEnv y0 env)))
      (1 + Nat.pair 4 (Nat.pair ki kv))
      (sdPair (vnNat.{0} 2) (sdPair (sdVarZF (sdVarOfNat kv)) (vnNat.{0} ki)))).1 hout
    simpa [y0, y1, eval_liftTerm_two G hG x (baseObj zfModel (zfModel.natEmbed kv))
      (baseObj zfModel (zfModel.natEmbed ki)) env] using houtEnv
  · intro H y0
    rw [forallF_eval_canon (M := zfModel) (trPred := trPred) (h := h1) (hφ := h2)]
    intro y1
    refine (mkAstMCBodyF_eval trPred (var 1) (var 0) (liftTerm 2 G)
      (wellScoped_var (d := d + 2) (k := 1) (by omega))
      (wellScoped_var (d := d + 2) (by omega)) (wellScoped_liftTerm 2 hG) h2 x
      (choraPushEnv y1 (choraPushEnv y0 env)) cEnv).2 ?_
    intro kv ki _ _
    have hsem := H kv ki
    have hgoal : MkLookupSem (ChoraEvalTerm zfModel (liftTerm 2 G)
        (wellScoped_liftTerm 2 hG) x
        (choraPushEnv y1 (choraPushEnv y0 env)))
        (baseObj zfModel (zfModel.natEmbed (1 + Nat.pair 4 (Nat.pair ki kv))))
        (baseObj zfModel (sdPair (vnNat.{0} 2)
          (sdPair (sdVarZF (sdVarOfNat kv)) (vnNat.{0} ki)))) := by
      rw [mkLookupSem_base_iff]
      simpa [eval_liftTerm_two G hG x y0 y1 env] using hsem
    exact hgoal
