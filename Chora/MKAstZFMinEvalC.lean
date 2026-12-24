/-
Copyright (c) 2026 Project Chora. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Project Chora
-/
module

public import Chora.MKAstZFMinEvalAtom

/-!
# Evaluation of the conjunction constructor rule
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

/-- Evaluation of the body of the conjunction constructor rule. -/
theorem mkAstCBodyF_eval
    (trPred : HigherObj zfModel.Carrier → HigherObj zfModel.Carrier → Prop)
    {d : ℕ} (codeTag treeTag : ℕ) (c₁ z₁ c₂ z₂ G : ChoraTerm)
    (hc₁ : WellScopedChoraTerm d c₁ = true) (hz₁ : WellScopedChoraTerm d z₁ = true)
    (hc₂ : WellScopedChoraTerm d c₂ = true) (hz₂ : WellScopedChoraTerm d z₂ = true)
    (hG : WellScopedChoraTerm d G = true)
    (h : WellScopedChora d 0 (mkAstCBodyF codeTag treeTag c₁ z₁ c₂ z₂ G) = true)
    (x : HigherObj zfModel.Carrier) (env : Fin d → HigherObj zfModel.Carrier)
    (cEnv : Fin 0 → MetaClass zfModel.Carrier) :
    ChoraEvalWith zfModel trPred (mkAstCBodyF codeTag treeTag c₁ z₁ c₂ z₂ G) h x env cEnv ↔
      ∀ k₁ : ℕ, ∀ y₁ : ZFSet.{0}, ∀ k₂ : ℕ, ∀ y₂ : ZFSet.{0},
        ChoraEvalTerm zfModel c₁ hc₁ x env = baseObj zfModel (zfModel.natEmbed k₁) →
        ChoraEvalTerm zfModel z₁ hz₁ x env = baseObj zfModel y₁ →
        EnvLookupSem zfModel (ChoraEvalTerm zfModel G hG x env) k₁ y₁ →
        ChoraEvalTerm zfModel c₂ hc₂ x env = baseObj zfModel (zfModel.natEmbed k₂) →
        ChoraEvalTerm zfModel z₂ hz₂ x env = baseObj zfModel y₂ →
        EnvLookupSem zfModel (ChoraEvalTerm zfModel G hG x env) k₂ y₂ →
        EnvLookupSem zfModel (ChoraEvalTerm zfModel G hG x env)
          (1 + Nat.pair codeTag (Nat.pair k₁ k₂)) (sdPair (vnNat.{0} treeTag) (sdPair y₁ y₂)) := by
  unfold mkAstCBodyF at h ⊢
  have hpre := wf_impF_left h
  have hcons := wf_impF_right h
  rw [impF_eval_canon (M := zfModel) (trPred := trPred) (h := h) (hφ := hpre) (hψ := hcons)]
  have hLws := wf_andF_left hpre
  have hRws := wf_andF_right hpre
  constructor
  · intro H k₁ y₁ k₂ y₂ hk₁ hy₁ hl₁ hk₂ hy₂ hl₂
    have hstd1 := (stdNatF_eval zfModel trPred c₁ (wf_andF_left hLws) hc₁ x env cEnv).2 ⟨k₁, hk₁⟩
    have hbase1 := (baseF_eval zfModel trPred z₁
      (wf_andF_left (wf_andF_right hLws)) hz₁ x env cEnv).2 (by rw [hy₁]; rfl)
    have hlook1 := (envLookupF_eval zfModel trPred G c₁ z₁ hG hc₁ hz₁
      (wf_andF_right (wf_andF_right hLws)) x env cEnv).2 ⟨k₁, y₁, hk₁, hy₁, hl₁⟩
    have hA1 := (andF_eval_canon zfModel trPred _ _ hLws
      (wf_andF_left hLws) (wf_andF_right hLws) x env cEnv).2
        ⟨hstd1, (andF_eval_canon zfModel trPred _ _ (wf_andF_right hLws)
          (wf_andF_left (wf_andF_right hLws)) (wf_andF_right (wf_andF_right hLws))
          x env cEnv).2 ⟨hbase1, hlook1⟩⟩
    have hstd2 := (stdNatF_eval zfModel trPred c₂ (wf_andF_left hRws) hc₂ x env cEnv).2 ⟨k₂, hk₂⟩
    have hbase2 := (baseF_eval zfModel trPred z₂
      (wf_andF_left (wf_andF_right hRws)) hz₂ x env cEnv).2 (by rw [hy₂]; rfl)
    have hlook2 := (envLookupF_eval zfModel trPred G c₂ z₂ hG hc₂ hz₂
      (wf_andF_right (wf_andF_right hRws)) x env cEnv).2 ⟨k₂, y₂, hk₂, hy₂, hl₂⟩
    have hA2 := (andF_eval_canon zfModel trPred _ _ hRws
      (wf_andF_left hRws) (wf_andF_right hRws) x env cEnv).2
        ⟨hstd2, (andF_eval_canon zfModel trPred _ _ (wf_andF_right hRws)
          (wf_andF_left (wf_andF_right hRws)) (wf_andF_right (wf_andF_right hRws))
          x env cEnv).2 ⟨hbase2, hlook2⟩⟩
    have hpreEval := (andF_eval_canon zfModel trPred _ _ hpre
      (wf_andF_left hpre) (wf_andF_right hpre) x env cEnv).2 ⟨hA1, hA2⟩
    rcases (mkAstBinConseqF_eval trPred codeTag treeTag c₁ c₂ z₁ z₂ G
      hc₁ hc₂ hz₁ hz₂ hG hcons x env cEnv).1 (H hpreEval) with ⟨c, z, hnb, hzp, hlook⟩
    rw [hk₁, hk₂, mkNatBinSem_base] at hnb
    subst hnb
    rw [hy₁, hy₂, mkZFPair2Sem_base] at hzp
    subst hzp
    exact (mkLookupSem_base_iff _ _ _).1 hlook
  · intro H hpreEval
    have hpreEval1 := (andF_eval_canon zfModel trPred _ _ hpre
      (wf_andF_left hpre) (wf_andF_right hpre) x env cEnv).1 hpreEval
    have hA1 := (andF_eval_canon zfModel trPred _ _ hLws
      (wf_andF_left hLws) (wf_andF_right hLws) x env cEnv).1 hpreEval1.1
    have hA2 := (andF_eval_canon zfModel trPred _ _ hRws
      (wf_andF_left hRws) (wf_andF_right hRws) x env cEnv).1 hpreEval1.2
    have hlook1 := (envLookupF_eval zfModel trPred G c₁ z₁ hG hc₁ hz₁
      (wf_andF_right (wf_andF_right hLws)) x env cEnv).1
        ((andF_eval_canon zfModel trPred _ _ (wf_andF_right hLws)
          (wf_andF_left (wf_andF_right hLws)) (wf_andF_right (wf_andF_right hLws))
          x env cEnv).1 hA1.2).2
    have hlook2 := (envLookupF_eval zfModel trPred G c₂ z₂ hG hc₂ hz₂
      (wf_andF_right (wf_andF_right hRws)) x env cEnv).1
        ((andF_eval_canon zfModel trPred _ _ (wf_andF_right hRws)
          (wf_andF_left (wf_andF_right hRws)) (wf_andF_right (wf_andF_right hRws))
          x env cEnv).1 hA2.2).2
    rcases hlook1 with ⟨k₁, y₁, hk₁, hy₁, hl₁⟩
    rcases hlook2 with ⟨k₂, y₂, hk₂, hy₂, hl₂⟩
    refine (mkAstBinConseqF_eval trPred codeTag treeTag c₁ c₂ z₁ z₂ G
      hc₁ hc₂ hz₁ hz₂ hG hcons x env cEnv).2 ?_
    refine ⟨baseObj zfModel (zfModel.natEmbed (1 + Nat.pair codeTag (Nat.pair k₁ k₂))),
      baseObj zfModel (sdPair (vnNat.{0} treeTag) (sdPair y₁ y₂)), ?_, ?_, ?_⟩
    · rw [hk₁, hk₂, mkNatBinSem_base]
    · rw [hy₁, hy₂, mkZFPair2Sem_base]
    · exact (mkLookupSem_base_iff _ _ _).2 (H k₁ y₁ k₂ y₂ hk₁ hy₁ hl₁ hk₂ hy₂ hl₂)

/-- Evaluation of the inner two quantifiers of the `.c` rule. -/
theorem mkAstCInnerF_eval
    (trPred : HigherObj zfModel.Carrier → HigherObj zfModel.Carrier → Prop)
    {d : ℕ} (codeTag treeTag : ℕ) (c₁ z₁ G : ChoraTerm)
    (hc₁ : WellScopedChoraTerm d c₁ = true) (hz₁ : WellScopedChoraTerm d z₁ = true)
    (hG : WellScopedChoraTerm d G = true)
    (h : WellScopedChora d 0 (mkAstCInnerF codeTag treeTag c₁ z₁ G) = true)
    (x : HigherObj zfModel.Carrier) (env : Fin d → HigherObj zfModel.Carrier)
    (cEnv : Fin 0 → MetaClass zfModel.Carrier) :
    ChoraEvalWith zfModel trPred (mkAstCInnerF codeTag treeTag c₁ z₁ G) h x env cEnv ↔
      ∀ k₁ : ℕ, ∀ y₁ : ZFSet.{0}, ∀ k₂ : ℕ, ∀ y₂ : ZFSet.{0},
        ChoraEvalTerm zfModel c₁ hc₁ x env = baseObj zfModel (zfModel.natEmbed k₁) →
        ChoraEvalTerm zfModel z₁ hz₁ x env = baseObj zfModel y₁ →
        EnvLookupSem zfModel (ChoraEvalTerm zfModel G hG x env) k₁ y₁ →
        EnvLookupSem zfModel (ChoraEvalTerm zfModel G hG x env) k₂ y₂ →
        EnvLookupSem zfModel (ChoraEvalTerm zfModel G hG x env)
          (1 + Nat.pair codeTag (Nat.pair k₁ k₂)) (sdPair (vnNat.{0} treeTag) (sdPair y₁ y₂)) := by
  unfold mkAstCInnerF at h ⊢
  have h1 := wf_forallF_body h
  have h2 := wf_forallF_body h1
  rw [forallF_eval_canon (M := zfModel) (trPred := trPred) (h := h) (hφ := h1)]
  constructor
  · intro H k₁ y₁ k₂ y₂ hk₁ hy₁ hl₁ hl₂
    let y0 : HigherObj zfModel.Carrier := baseObj zfModel (zfModel.natEmbed k₂)
    let y1 : HigherObj zfModel.Carrier := baseObj zfModel y₂
    have H0 := H y0
    rw [forallF_eval_canon (M := zfModel) (trPred := trPred) (h := h1) (hφ := h2)] at H0
    have Hinner := H0 y1
    let env2 : Fin (d + 2) → HigherObj zfModel.Carrier :=
      choraPushEnv y1 (choraPushEnv y0 env)
    have hvar1 : ChoraEvalTerm zfModel (var 1)
        (wellScoped_var (d := d + 2) (k := 1) (by omega)) x env2 =
          baseObj zfModel (zfModel.natEmbed k₂) := by
      rw [choraEvalTerm_var_succ_auto (M := zfModel), choraEvalTerm_var_zero (M := zfModel)]
    have hvar0 : ChoraEvalTerm zfModel (var 0)
        (wellScoped_var (d := d + 2) (by omega)) x env2 = baseObj zfModel y₂ := by
      rw [choraEvalTerm_var_zero (M := zfModel)]
    have hout := (mkAstCBodyF_eval trPred codeTag treeTag (liftTerm 2 c₁) (liftTerm 2 z₁)
      (var 1) (var 0) (liftTerm 2 G)
      (wellScoped_liftTerm 2 hc₁) (wellScoped_liftTerm 2 hz₁)
      (wellScoped_var (d := d + 2) (k := 1) (by omega))
      (wellScoped_var (d := d + 2) (by omega))
      (wellScoped_liftTerm 2 hG) h2 x env2 cEnv).1 Hinner k₁ y₁ k₂ y₂ ?_ ?_ ?_ ?_ ?_ ?_
    · simpa [env2, eval_liftTerm_two G hG x y0 y1 env] using hout
    · rw [eval_liftTerm_two c₁ hc₁ x y0 y1 env]
      exact hk₁
    · rw [eval_liftTerm_two z₁ hz₁ x y0 y1 env]
      exact hy₁
    · rw [eval_liftTerm_two G hG x y0 y1 env]
      exact hl₁
    · exact hvar1
    · exact hvar0
    · rw [eval_liftTerm_two G hG x y0 y1 env]
      exact hl₂
  · intro H y0
    rw [forallF_eval_canon (M := zfModel) (trPred := trPred) (h := h1) (hφ := h2)]
    intro y1
    refine (mkAstCBodyF_eval trPred codeTag treeTag (liftTerm 2 c₁) (liftTerm 2 z₁)
      (var 1) (var 0) (liftTerm 2 G)
      (wellScoped_liftTerm 2 hc₁) (wellScoped_liftTerm 2 hz₁)
      (wellScoped_var (d := d + 2) (k := 1) (by omega))
      (wellScoped_var (d := d + 2) (by omega))
      (wellScoped_liftTerm 2 hG) h2 x (choraPushEnv y1 (choraPushEnv y0 env)) cEnv).2 ?_
    intro k₁ y₁ k₂ y₂ hk₁ hy₁ hl₁ _ _ hl₂
    rw [eval_liftTerm_two c₁ hc₁ x y0 y1 env] at hk₁
    rw [eval_liftTerm_two z₁ hz₁ x y0 y1 env] at hy₁
    rw [eval_liftTerm_two G hG x y0 y1 env] at hl₁ hl₂
    have hsem := H k₁ y₁ k₂ y₂ hk₁ hy₁ hl₁ hl₂
    rw [eval_liftTerm_two G hG x y0 y1 env]
    exact hsem

/-- Evaluation of the `.c` constructor rule. -/
theorem mkAstCRuleF_eval
    (trPred : HigherObj zfModel.Carrier → HigherObj zfModel.Carrier → Prop)
    {d : ℕ} (G : ChoraTerm)
    (hG : WellScopedChoraTerm d G = true)
    (h : WellScopedChora d 0 (mkAstCRuleF 7 4 G) = true)
    (x : HigherObj zfModel.Carrier) (env : Fin d → HigherObj zfModel.Carrier)
    (cEnv : Fin 0 → MetaClass zfModel.Carrier) :
    ChoraEvalWith zfModel trPred (mkAstCRuleF 7 4 G) h x env cEnv ↔
      MkAstMinC (ChoraEvalTerm zfModel G hG x env) := by
  unfold mkAstCRuleF at h ⊢
  have h1 := wf_forallF_body h
  have h2 := wf_forallF_body h1
  rw [forallF_eval_canon (M := zfModel) (trPred := trPred) (h := h) (hφ := h1)]
  constructor
  · intro H c₁ c₂ z₁ z₂ hl₁ hl₂
    let y0 : HigherObj zfModel.Carrier := baseObj zfModel (zfModel.natEmbed c₁)
    let y1 : HigherObj zfModel.Carrier := baseObj zfModel z₁
    have H0 := H y0
    rw [forallF_eval_canon (M := zfModel) (trPred := trPred) (h := h1) (hφ := h2)] at H0
    have Hinner := H0 y1
    let env2 : Fin (d + 2) → HigherObj zfModel.Carrier :=
      choraPushEnv y1 (choraPushEnv y0 env)
    have hvar1 : ChoraEvalTerm zfModel (var 1)
        (wellScoped_var (d := d + 2) (k := 1) (by omega)) x env2 =
          baseObj zfModel (zfModel.natEmbed c₁) := by
      rw [choraEvalTerm_var_succ_auto (M := zfModel), choraEvalTerm_var_zero (M := zfModel)]
    have hvar0 : ChoraEvalTerm zfModel (var 0)
        (wellScoped_var (d := d + 2) (by omega)) x env2 = baseObj zfModel z₁ := by
      rw [choraEvalTerm_var_zero (M := zfModel)]
    have hout := (mkAstCInnerF_eval trPred 7 4 (var 1) (var 0) (liftTerm 2 G)
      (wellScoped_var (d := d + 2) (k := 1) (by omega))
      (wellScoped_var (d := d + 2) (by omega)) (wellScoped_liftTerm 2 hG) h2 x env2 cEnv).1
        Hinner c₁ z₁ c₂ z₂ hvar1 hvar0 ?_ ?_
    · simpa [env2, y0, y1, eval_liftTerm_two G hG x y0 y1 env] using hout
    · rw [eval_liftTerm_two G hG x y0 y1 env]
      exact hl₁
    · rw [eval_liftTerm_two G hG x y0 y1 env]
      exact hl₂
  · intro H y0
    rw [forallF_eval_canon (M := zfModel) (trPred := trPred) (h := h1) (hφ := h2)]
    intro y1
    refine (mkAstCInnerF_eval trPred 7 4 (var 1) (var 0) (liftTerm 2 G)
      (wellScoped_var (d := d + 2) (k := 1) (by omega))
      (wellScoped_var (d := d + 2) (by omega)) (wellScoped_liftTerm 2 hG) h2 x
      (choraPushEnv y1 (choraPushEnv y0 env)) cEnv).2 ?_
    intro k₁ y₁ k₂ y₂ _ _ hl₁ hl₂
    rw [eval_liftTerm_two G hG x y0 y1 env] at hl₁ hl₂
    have hsem := H k₁ k₂ y₁ y₂ hl₁ hl₂
    rw [eval_liftTerm_two G hG x y0 y1 env]
    exact hsem
