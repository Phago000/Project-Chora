/-
Copyright (c) 2026 Project Chora. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Project Chora
-/
module

public import Chora.MKAstZFMinEvalCore

/-!
# Evaluation of binary-variable constructor rules
-/

set_option linter.style.longLine false
set_option linter.unusedSimpArgs false
set_option linter.style.multiGoal false
set_option linter.longDeclaration false
@[expose] public section

universe u

/-- Evaluation of the two-existential binary-variable consequence. -/
theorem mkAstBinVarConseqF_eval
    (trPred : HigherObj zfModel.Carrier → HigherObj zfModel.Carrier → Prop)
    {d : ℕ} (codeTag treeTag : ℕ) (v₁ v₂ G : ChoraTerm)
    (hv₁ : WellScopedChoraTerm d v₁ = true)
    (hv₂ : WellScopedChoraTerm d v₂ = true)
    (hG : WellScopedChoraTerm d G = true)
    (h : WellScopedChora d 0 (mkAstBinVarConseqF codeTag treeTag v₁ v₂ G) = true)
    (x : HigherObj zfModel.Carrier) (env : Fin d → HigherObj zfModel.Carrier)
    (cEnv : Fin 0 → MetaClass zfModel.Carrier) :
    ChoraEvalWith zfModel trPred (mkAstBinVarConseqF codeTag treeTag v₁ v₂ G) h x env cEnv ↔
      ∃ t₁ t₂ c z : HigherObj zfModel.Carrier,
        MkVarSem (ChoraEvalTerm zfModel v₁ hv₁ x env) t₁ ∧
        MkVarSem (ChoraEvalTerm zfModel v₂ hv₂ x env) t₂ ∧
        MkNatBinSem codeTag (ChoraEvalTerm zfModel v₁ hv₁ x env)
          (ChoraEvalTerm zfModel v₂ hv₂ x env) c ∧
        MkZFPair2Sem treeTag t₁ t₂ z ∧
        MkLookupSem (ChoraEvalTerm zfModel G hG x env) c z := by
  unfold mkAstBinVarConseqF at h ⊢
  have h1 := wf_existsF_body h
  have h2 := wf_existsF_body h1
  rw [existsF_eval_canon (M := zfModel) (trPred := trPred) (h := h) (hφ := h1)]
  constructor
  · rintro ⟨t₁, Ht₁⟩
    rw [existsF_eval_canon (M := zfModel) (trPred := trPred) (h := h1) (hφ := h2)] at Ht₁
    rcases Ht₁ with ⟨t₂, Ht₂⟩
    have ha := wf_andF_left h2
    have hr := wf_andF_right h2
    rw [andF_eval_canon (M := zfModel) (trPred := trPred) (h := h2)
      (hφ := ha) (hψ := hr)] at Ht₂
    have hb := wf_andF_left hr
    have hc := wf_andF_right hr
    rw [andF_eval_canon (M := zfModel) (trPred := trPred) (h := hr)
      (hφ := hb) (hψ := hc)] at Ht₂
    rcases Ht₂ with ⟨Hv₁, Hv₂, Hpair⟩
    let env2 : Fin (d + 2) → HigherObj zfModel.Carrier :=
      choraPushEnv t₂ (choraPushEnv t₁ env)
    have hvar1 : ChoraEvalTerm zfModel (var 1)
        (wellScoped_var (d := d + 2) (k := 1) (by omega)) x env2 = t₁ := by
      rw [choraEvalTerm_var_succ_auto (M := zfModel), choraEvalTerm_var_zero (M := zfModel)]
    have hvar0 : ChoraEvalTerm zfModel (var 0)
        (wellScoped_var (d := d + 2) (by omega)) x env2 = t₂ := by
      rw [choraEvalTerm_var_zero (M := zfModel)]
    dsimp [env2] at hvar1 hvar0
    have hv₁sem : MkVarSem (ChoraEvalTerm zfModel v₁ hv₁ x env) t₁ := by
      have e := (mkAstVarF_sem trPred (liftTerm 2 v₁) (var 1)
        (wellScoped_liftTerm 2 hv₁) (wellScoped_var (d := d + 2) (k := 1) (by omega))
        _ x env2 cEnv).1 Hv₁
      rw [hvar1, eval_liftTerm_two v₁ hv₁ x t₁ t₂ env] at e
      exact e
    have hv₂sem : MkVarSem (ChoraEvalTerm zfModel v₂ hv₂ x env) t₂ := by
      have e := (mkAstVarF_sem trPred (liftTerm 2 v₂) (var 0)
        (wellScoped_liftTerm 2 hv₂) (wellScoped_var (d := d + 2) (by omega))
        _ x env2 cEnv).1 Hv₂
      rw [hvar0, eval_liftTerm_two v₂ hv₂ x t₁ t₂ env] at e
      exact e
    rcases (mkAstBinConseqF_eval trPred codeTag treeTag (liftTerm 2 v₁) (liftTerm 2 v₂)
      (var 1) (var 0) (liftTerm 2 G) (wellScoped_liftTerm 2 hv₁) (wellScoped_liftTerm 2 hv₂)
      (wellScoped_var (d := d + 2) (k := 1) (by omega))
      (wellScoped_var (d := d + 2) (by omega)) (wellScoped_liftTerm 2 hG)
      hc x env2 cEnv).1 Hpair with ⟨c, z, hnb, hzp, hlook⟩
    rw [eval_liftTerm_two v₁ hv₁ x t₁ t₂ env,
      eval_liftTerm_two v₂ hv₂ x t₁ t₂ env] at hnb
    rw [hvar1, hvar0] at hzp
    rw [eval_liftTerm_two G hG x t₁ t₂ env] at hlook
    exact ⟨t₁, t₂, c, z, hv₁sem, hv₂sem, hnb, hzp, hlook⟩
  · rintro ⟨t₁, t₂, c, z, hv₁sem, hv₂sem, hnb, hzp, hlook⟩
    refine ⟨t₁, ?_⟩
    rw [existsF_eval_canon (M := zfModel) (trPred := trPred) (h := h1) (hφ := h2)]
    refine ⟨t₂, ?_⟩
    have ha := wf_andF_left h2
    have hr := wf_andF_right h2
    rw [andF_eval_canon (M := zfModel) (trPred := trPred) (h := h2)
      (hφ := ha) (hψ := hr)]
    have hvar1 : ChoraEvalTerm zfModel (var 1)
        (wellScoped_var (d := d + 2) (k := 1) (by omega)) x
        (choraPushEnv t₂ (choraPushEnv t₁ env)) = t₁ := by
      rw [choraEvalTerm_var_succ_auto (M := zfModel), choraEvalTerm_var_zero (M := zfModel)]
    have hvar0 : ChoraEvalTerm zfModel (var 0)
        (wellScoped_var (d := d + 2) (by omega)) x
        (choraPushEnv t₂ (choraPushEnv t₁ env)) = t₂ := by
      rw [choraEvalTerm_var_zero (M := zfModel)]
    constructor
    · refine (mkAstVarF_sem trPred (liftTerm 2 v₁) (var 1)
        (wellScoped_liftTerm 2 hv₁) (wellScoped_var (d := d + 2) (k := 1) (by omega))
        _ x (choraPushEnv t₂ (choraPushEnv t₁ env)) cEnv).2 ?_
      rw [eval_liftTerm_two v₁ hv₁ x t₁ t₂ env, hvar1]
      exact hv₁sem
    rw [andF_eval_canon (M := zfModel) (trPred := trPred) (h := hr)
      (hφ := wf_andF_left hr) (hψ := wf_andF_right hr)]
    constructor
    · refine (mkAstVarF_sem trPred (liftTerm 2 v₂) (var 0)
        (wellScoped_liftTerm 2 hv₂) (wellScoped_var (d := d + 2) (by omega))
        _ x (choraPushEnv t₂ (choraPushEnv t₁ env)) cEnv).2 ?_
      rw [eval_liftTerm_two v₂ hv₂ x t₁ t₂ env, hvar0]
      exact hv₂sem
    · refine (mkAstBinConseqF_eval trPred codeTag treeTag (liftTerm 2 v₁) (liftTerm 2 v₂)
        (var 1) (var 0) (liftTerm 2 G) (wellScoped_liftTerm 2 hv₁) (wellScoped_liftTerm 2 hv₂)
        (wellScoped_var (d := d + 2) (k := 1) (by omega))
        (wellScoped_var (d := d + 2) (by omega)) (wellScoped_liftTerm 2 hG)
        (wf_andF_right hr) x (choraPushEnv t₂ (choraPushEnv t₁ env)) cEnv).2 ?_
      refine ⟨c, z, ?_, ?_, ?_⟩
      · rw [eval_liftTerm_two v₁ hv₁ x t₁ t₂ env,
          eval_liftTerm_two v₂ hv₂ x t₁ t₂ env]
        exact hnb
      · rw [hvar1, hvar0]
        exact hzp
      · rw [eval_liftTerm_two G hG x t₁ t₂ env]
        exact hlook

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

private theorem mkAstBinVarConseqF_nat_sem
    (trPred : HigherObj zfModel.Carrier → HigherObj zfModel.Carrier → Prop)
    {d : ℕ} (codeTag treeTag : ℕ) (v₁ v₂ G : ChoraTerm)
    (hv₁ : WellScopedChoraTerm d v₁ = true) (hv₂ : WellScopedChoraTerm d v₂ = true)
    (hG : WellScopedChoraTerm d G = true)
    (h : WellScopedChora d 0 (mkAstBinVarConseqF codeTag treeTag v₁ v₂ G) = true)
    (x : HigherObj zfModel.Carrier) (env : Fin d → HigherObj zfModel.Carrier)
    (cEnv : Fin 0 → MetaClass zfModel.Carrier) (k₁ k₂ : ℕ)
    (hk₁ : ChoraEvalTerm zfModel v₁ hv₁ x env = baseObj zfModel (zfModel.natEmbed k₁))
    (hk₂ : ChoraEvalTerm zfModel v₂ hv₂ x env = baseObj zfModel (zfModel.natEmbed k₂)) :
    ChoraEvalWith zfModel trPred (mkAstBinVarConseqF codeTag treeTag v₁ v₂ G) h x env cEnv ↔
      MkLookupSem (ChoraEvalTerm zfModel G hG x env)
        (baseObj zfModel (zfModel.natEmbed (1 + Nat.pair codeTag (Nat.pair k₁ k₂))))
        (baseObj zfModel (sdPair (vnNat.{0} treeTag)
          (sdPair (sdVarZF (sdVarOfNat k₁)) (sdVarZF (sdVarOfNat k₂))))) := by
  rw [mkAstBinVarConseqF_eval trPred codeTag treeTag v₁ v₂ G hv₁ hv₂ hG h x env cEnv]
  constructor
  · rintro ⟨t₁, t₂, c, z, hv₁s, hv₂s, hnb, hzp, hlook⟩
    simp only [hk₁, hk₂] at hv₁s hv₂s
    rw [mkVarSem_nat_iff] at hv₁s hv₂s
    subst hv₁s
    subst hv₂s
    rw [hk₁, hk₂] at hnb
    rw [mkNatBinSem_base] at hnb
    rw [mkZFPair2Sem_base] at hzp
    subst hnb
    subst hzp
    simpa [hk₁, hk₂] using hlook
  · intro hlook
    refine ⟨baseObj zfModel (sdVarZF (sdVarOfNat k₁)),
      baseObj zfModel (sdVarZF (sdVarOfNat k₂)),
      baseObj zfModel (zfModel.natEmbed (1 + Nat.pair codeTag (Nat.pair k₁ k₂))),
      baseObj zfModel (sdPair (vnNat.{0} treeTag)
        (sdPair (sdVarZF (sdVarOfNat k₁)) (sdVarZF (sdVarOfNat k₂)))),
      ?_, ?_, ?_, ?_, ?_⟩
    · rw [hk₁, mkVarSem_nat_iff]
    · rw [hk₂, mkVarSem_nat_iff]
    · rw [hk₁, hk₂, mkNatBinSem_base]
    · rw [mkZFPair2Sem_base]
    · exact hlook

/-- Evaluation of the body of a binary-variable constructor rule. -/
theorem mkAstBinVarBodyF_eval
    (trPred : HigherObj zfModel.Carrier → HigherObj zfModel.Carrier → Prop)
    {d : ℕ} (codeTag treeTag : ℕ) (v₁ v₂ G : ChoraTerm)
    (hv₁ : WellScopedChoraTerm d v₁ = true) (hv₂ : WellScopedChoraTerm d v₂ = true)
    (hG : WellScopedChoraTerm d G = true)
    (h : WellScopedChora d 0 (mkAstBinVarBodyF codeTag treeTag v₁ v₂ G) = true)
    (x : HigherObj zfModel.Carrier) (env : Fin d → HigherObj zfModel.Carrier)
    (cEnv : Fin 0 → MetaClass zfModel.Carrier) :
    ChoraEvalWith zfModel trPred (mkAstBinVarBodyF codeTag treeTag v₁ v₂ G) h x env cEnv ↔
      ∀ k₁ k₂ : ℕ,
        ChoraEvalTerm zfModel v₁ hv₁ x env = baseObj zfModel (zfModel.natEmbed k₁) →
        ChoraEvalTerm zfModel v₂ hv₂ x env = baseObj zfModel (zfModel.natEmbed k₂) →
        MkLookupSem (ChoraEvalTerm zfModel G hG x env)
          (baseObj zfModel (zfModel.natEmbed (1 + Nat.pair codeTag (Nat.pair k₁ k₂))))
          (baseObj zfModel (sdPair (vnNat.{0} treeTag)
            (sdPair (sdVarZF (sdVarOfNat k₁)) (sdVarZF (sdVarOfNat k₂))))) := by
  unfold mkAstBinVarBodyF at h ⊢
  have hpre := wf_impF_left h
  have hcons := wf_impF_right h
  rw [impF_eval_canon (M := zfModel) (trPred := trPred) (h := h) (hφ := hpre) (hψ := hcons)]
  constructor
  · intro H k₁ k₂ hk₁ hk₂
    have hp1 := (stdNatF_eval zfModel trPred v₁ (wf_andF_left hpre) hv₁ x env cEnv).2
      ⟨k₁, hk₁⟩
    have hp2 := (stdNatF_eval zfModel trPred v₂ (wf_andF_right hpre) hv₂ x env cEnv).2
      ⟨k₂, hk₂⟩
    have hpreEval := (andF_eval_canon zfModel trPred _ _ hpre
      (wf_andF_left hpre) (wf_andF_right hpre) x env cEnv).2 ⟨hp1, hp2⟩
    exact (mkAstBinVarConseqF_nat_sem trPred codeTag treeTag v₁ v₂ G hv₁ hv₂ hG
      hcons x env cEnv k₁ k₂ hk₁ hk₂).1 (H hpreEval)
  · intro H hpreEval
    have hp1 := (andF_eval_canon zfModel trPred _ _ hpre
      (wf_andF_left hpre) (wf_andF_right hpre) x env cEnv).1 hpreEval
    rcases (stdNatF_eval zfModel trPred v₁ (wf_andF_left hpre) hv₁ x env cEnv).1 hp1.1 with
      ⟨k₁, hk₁⟩
    rcases (stdNatF_eval zfModel trPred v₂ (wf_andF_right hpre) hv₂ x env cEnv).1 hp1.2 with
      ⟨k₂, hk₂⟩
    exact (mkAstBinVarConseqF_nat_sem trPred codeTag treeTag v₁ v₂ G hv₁ hv₂ hG
      hcons x env cEnv k₁ k₂ hk₁ hk₂).2 (H k₁ k₂ hk₁ hk₂)

/-- Evaluation of a binary-variable constructor rule. -/
theorem mkAstBinVarRuleF_eval
    (trPred : HigherObj zfModel.Carrier → HigherObj zfModel.Carrier → Prop)
    {d : ℕ} (codeTag treeTag : ℕ) (G : ChoraTerm)
    (hG : WellScopedChoraTerm d G = true)
    (h : WellScopedChora d 0 (mkAstBinVarRuleF codeTag treeTag G) = true)
    (x : HigherObj zfModel.Carrier) (env : Fin d → HigherObj zfModel.Carrier)
    (cEnv : Fin 0 → MetaClass zfModel.Carrier) :
    ChoraEvalWith zfModel trPred (mkAstBinVarRuleF codeTag treeTag G) h x env cEnv ↔
      MkAstMinBinVar codeTag treeTag (ChoraEvalTerm zfModel G hG x env) := by
  unfold mkAstBinVarRuleF at h ⊢
  have h1 := wf_forallF_body h
  have h2 := wf_forallF_body h1
  rw [forallF_eval_canon (M := zfModel) (trPred := trPred) (h := h) (hφ := h1)]
  constructor
  · intro H k₁ k₂
    let y0 : HigherObj zfModel.Carrier := baseObj zfModel (zfModel.natEmbed k₁)
    let y1 : HigherObj zfModel.Carrier := baseObj zfModel (zfModel.natEmbed k₂)
    have H0 := H y0
    rw [forallF_eval_canon (M := zfModel) (trPred := trPred) (h := h1) (hφ := h2)] at H0
    have Hinner := H0 y1
    have hvar1 : ChoraEvalTerm zfModel (var 1)
        (wellScoped_var (d := d + 2) (k := 1) (by omega)) x
        (choraPushEnv y1 (choraPushEnv y0 env)) = baseObj zfModel (zfModel.natEmbed k₁) := by
      rw [choraEvalTerm_var_succ_auto (M := zfModel), choraEvalTerm_var_zero (M := zfModel)]
    have hvar0 : ChoraEvalTerm zfModel (var 0)
        (wellScoped_var (d := d + 2) (by omega)) x
        (choraPushEnv y1 (choraPushEnv y0 env)) = baseObj zfModel (zfModel.natEmbed k₂) := by
      rw [choraEvalTerm_var_zero (M := zfModel)]
    have hout := (mkAstBinVarBodyF_eval trPred codeTag treeTag (var 1) (var 0) (liftTerm 2 G)
      (wellScoped_var (d := d + 2) (k := 1) (by omega))
      (wellScoped_var (d := d + 2) (by omega)) (wellScoped_liftTerm 2 hG) h2 x
      (choraPushEnv y1 (choraPushEnv y0 env))
      cEnv).1 Hinner k₁ k₂ hvar1 hvar0
    have houtEnv := (mkLookupSem_base_iff
      (ChoraEvalTerm zfModel (liftTerm 2 G) (wellScoped_liftTerm 2 hG) x
        (choraPushEnv y1 (choraPushEnv y0 env)))
      (1 + Nat.pair codeTag (Nat.pair k₁ k₂))
      (sdPair (vnNat.{0} treeTag)
        (sdPair (sdVarZF (sdVarOfNat k₁)) (sdVarZF (sdVarOfNat k₂))))).1 hout
    simpa [y0, y1, eval_liftTerm_two G hG x (baseObj zfModel (zfModel.natEmbed k₁))
      (baseObj zfModel (zfModel.natEmbed k₂)) env] using houtEnv
  · intro H y0
    rw [forallF_eval_canon (M := zfModel) (trPred := trPred) (h := h1) (hφ := h2)]
    intro y1
    refine (mkAstBinVarBodyF_eval trPred codeTag treeTag (var 1) (var 0) (liftTerm 2 G)
      (wellScoped_var (d := d + 2) (k := 1) (by omega))
      (wellScoped_var (d := d + 2) (by omega)) (wellScoped_liftTerm 2 hG) h2 x
      (choraPushEnv y1 (choraPushEnv y0 env)) cEnv).2 ?_
    intro k₁ k₂ _ _
    have hsem := H k₁ k₂
    have hgoal : MkLookupSem (ChoraEvalTerm zfModel (liftTerm 2 G)
        (wellScoped_liftTerm 2 hG) x
        (choraPushEnv y1 (choraPushEnv y0 env)))
        (baseObj zfModel (zfModel.natEmbed (1 + Nat.pair codeTag (Nat.pair k₁ k₂))))
        (baseObj zfModel (sdPair (vnNat.{0} treeTag)
          (sdPair (sdVarZF (sdVarOfNat k₁)) (sdVarZF (sdVarOfNat k₂))))) := by
      rw [mkLookupSem_base_iff]
      simpa [eval_liftTerm_two G hG x y0 y1 env] using hsem
    exact hgoal
