/-
Copyright (c) 2026 Project Chora. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Project Chora
-/
module

public import Chora.MKAstZFMinEvalAtom

/-!
# Evaluation of the unary constructor rules
-/

set_option linter.style.longLine false
set_option linter.unusedSimpArgs false
set_option linter.style.multiGoal false
set_option linter.longDeclaration false
@[expose] public section

universe u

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

private theorem mkNatUnarySem_base (tag k : ℕ) (c : HigherObj zfModel.Carrier) :
    MkNatUnarySem tag (baseObj zfModel (zfModel.natEmbed k)) c ↔
      c = baseObj zfModel (zfModel.natEmbed (1 + Nat.pair tag k)) := by
  constructor
  · rintro ⟨m, q, hm, hc, hq⟩
    have hmk : m = k := by
      apply vnNat_injective
      exact (baseObj_injective zfModel hm).symm
    subst hmk
    rw [hc, hq]
  · intro hc
    exact ⟨k, 1 + Nat.pair tag k, rfl, hc, rfl⟩

private theorem mkZFUnarySem_base (tag : ℕ) (a : ZFSet.{0}) (z : HigherObj zfModel.Carrier) :
    MkZFUnarySem tag (baseObj zfModel a) z ↔
      z = baseObj zfModel (sdPair (vnNat.{0} tag) a) := by
  constructor
  · rintro ⟨a', o', ha, hz, ho⟩
    have ha' : a' = a := (baseObj_injective zfModel ha).symm
    subst ha'
    rw [hz, ho]
  · rintro rfl
    exact ⟨a, sdPair (vnNat.{0} tag) a, rfl, rfl, rfl⟩

/-- Evaluation of the two-existential unary consequence. -/
theorem mkAstUnaryConseqF_eval
    (trPred : HigherObj zfModel.Carrier → HigherObj zfModel.Carrier → Prop)
    {d : ℕ} (codeTag treeTag : ℕ) (c₁ z₁ G : ChoraTerm)
    (hc₁ : WellScopedChoraTerm d c₁ = true)
    (hz₁ : WellScopedChoraTerm d z₁ = true)
    (hG : WellScopedChoraTerm d G = true)
    (h : WellScopedChora d 0 (mkAstUnaryConseqF codeTag treeTag c₁ z₁ G) = true)
    (x : HigherObj zfModel.Carrier) (env : Fin d → HigherObj zfModel.Carrier)
    (cEnv : Fin 0 → MetaClass zfModel.Carrier) :
    ChoraEvalWith zfModel trPred (mkAstUnaryConseqF codeTag treeTag c₁ z₁ G) h x env cEnv ↔
      ∃ c z : HigherObj zfModel.Carrier,
        MkNatUnarySem codeTag (ChoraEvalTerm zfModel c₁ hc₁ x env) c ∧
        MkZFUnarySem treeTag (ChoraEvalTerm zfModel z₁ hz₁ x env) z ∧
        MkLookupSem (ChoraEvalTerm zfModel G hG x env) c z := by
  unfold mkAstUnaryConseqF at h ⊢
  have h1 : WellScopedChora (d + 1) 0
      (existsF
        (andF (mkAstNatUnaryF codeTag (liftTerm 2 c₁) (var 1))
          (andF (mkAstZFConstUnaryF treeTag (liftTerm 2 z₁) (var 0))
            (envLookupF (liftTerm 2 G) (var 1) (var 0))))) = true :=
    wf_existsF_body h
  rw [existsF_eval_canon (M := zfModel) (trPred := trPred) (h := h) (hφ := h1)]
  constructor
  · rintro ⟨c, Hc⟩
    have h2 : WellScopedChora (d + 2) 0
        (andF (mkAstNatUnaryF codeTag (liftTerm 2 c₁) (var 1))
          (andF (mkAstZFConstUnaryF treeTag (liftTerm 2 z₁) (var 0))
            (envLookupF (liftTerm 2 G) (var 1) (var 0)))) = true :=
      wf_existsF_body h1
    rw [existsF_eval_canon (M := zfModel) (trPred := trPred) (h := h1) (hφ := h2)] at Hc
    rcases Hc with ⟨z, Hz⟩
    have hnuws := wf_andF_left h2
    have hrestws := wf_andF_right h2
    rw [andF_eval_canon (M := zfModel) (trPred := trPred) (h := h2)
      (hφ := hnuws) (hψ := hrestws)] at Hz
    rcases Hz with ⟨Hnu, Hz⟩
    have hzuws := wf_andF_left hrestws
    have hlws := wf_andF_right hrestws
    rw [andF_eval_canon (M := zfModel) (trPred := trPred) (h := hrestws)
      (hφ := hzuws) (hψ := hlws)] at Hz
    rcases Hz with ⟨Hzu, Hlook⟩
    let env2 : Fin (d + 2) → HigherObj zfModel.Carrier :=
      choraPushEnv z (choraPushEnv c env)
    have hvar1 : ChoraEvalTerm zfModel (var 1)
        (wellScoped_var (d := d + 2) (k := 1) (by omega)) x env2 = c := by
      rw [choraEvalTerm_var_succ_auto (M := zfModel), choraEvalTerm_var_zero (M := zfModel)]
    have hvar0 : ChoraEvalTerm zfModel (var 0)
        (wellScoped_var (d := d + 2) (by omega)) x env2 = z := by
      rw [choraEvalTerm_var_zero (M := zfModel)]
    have hnu : MkNatUnarySem codeTag (ChoraEvalTerm zfModel c₁ hc₁ x env) c := by
      have e := (mkAstNatUnaryF_sem trPred codeTag (liftTerm 2 c₁) (var 1)
        (wellScoped_liftTerm 2 hc₁)
        (wellScoped_var (d := d + 2) (k := 1) (by omega)) _ x env2 cEnv).1 Hnu
      rw [hvar1, eval_liftTerm_two c₁ hc₁ x c z env] at e
      exact e
    have hzu : MkZFUnarySem treeTag (ChoraEvalTerm zfModel z₁ hz₁ x env) z := by
      have e := (mkAstZFConstUnaryF_sem trPred treeTag (liftTerm 2 z₁) (var 0)
        (wellScoped_liftTerm 2 hz₁)
        (wellScoped_var (d := d + 2) (by omega)) _ x env2 cEnv).1 Hzu
      rw [hvar0, eval_liftTerm_two z₁ hz₁ x c z env] at e
      exact e
    have hlookSem : MkLookupSem (ChoraEvalTerm zfModel G hG x env) c z := by
      have e := (envLookupF_eval zfModel trPred (liftTerm 2 G) (var 1) (var 0)
        (wellScoped_liftTerm 2 hG)
        (wellScoped_var (d := d + 2) (k := 1) (by omega))
        (wellScoped_var (d := d + 2) (by omega)) _ x env2 cEnv).1 Hlook
      dsimp [env2] at hvar1 hvar0 e
      rw [hvar1, hvar0] at e
      rw [eval_liftTerm_two G hG x c z env] at e
      exact e
    exact ⟨c, z, hnu, hzu, hlookSem⟩
  · rintro ⟨c, z, hnu, hzu, hlook⟩
    let env2 : Fin (d + 2) → HigherObj zfModel.Carrier :=
      choraPushEnv z (choraPushEnv c env)
    have hvar1 : ChoraEvalTerm zfModel (var 1)
        (wellScoped_var (d := d + 2) (k := 1) (by omega)) x env2 = c := by
      rw [choraEvalTerm_var_succ_auto (M := zfModel), choraEvalTerm_var_zero (M := zfModel)]
    have hvar0 : ChoraEvalTerm zfModel (var 0)
        (wellScoped_var (d := d + 2) (by omega)) x env2 = z := by
      rw [choraEvalTerm_var_zero (M := zfModel)]
    dsimp [env2] at hvar1 hvar0
    refine ⟨c, ?_⟩
    rw [existsF_eval_canon (M := zfModel) (trPred := trPred) (h := h1) (hφ := wf_existsF_body h1)]
    refine ⟨z, ?_⟩
    have h2 : WellScopedChora (d + 2) 0
        (andF (mkAstNatUnaryF codeTag (liftTerm 2 c₁) (var 1))
          (andF (mkAstZFConstUnaryF treeTag (liftTerm 2 z₁) (var 0))
            (envLookupF (liftTerm 2 G) (var 1) (var 0)))) = true :=
      wf_existsF_body h1
    rw [andF_eval_canon (M := zfModel) (trPred := trPred) (h := h2)
      (hφ := wf_andF_left h2) (hψ := wf_andF_right h2)]
    constructor
    · refine (mkAstNatUnaryF_sem trPred codeTag (liftTerm 2 c₁) (var 1)
        (wellScoped_liftTerm 2 hc₁)
        (wellScoped_var (d := d + 2) (k := 1) (by omega)) _ x
        (choraPushEnv z (choraPushEnv c env)) cEnv).2 ?_
      simpa [hvar1, eval_liftTerm_two c₁ hc₁ x c z env] using hnu
    rw [andF_eval_canon (M := zfModel) (trPred := trPred) (h := wf_andF_right h2)
      (hφ := wf_andF_left (wf_andF_right h2)) (hψ := wf_andF_right (wf_andF_right h2))]
    constructor
    · refine (mkAstZFConstUnaryF_sem trPred treeTag (liftTerm 2 z₁) (var 0)
        (wellScoped_liftTerm 2 hz₁)
        (wellScoped_var (d := d + 2) (by omega)) _ x
        (choraPushEnv z (choraPushEnv c env)) cEnv).2 ?_
      simpa [hvar0, eval_liftTerm_two z₁ hz₁ x c z env] using hzu
    · refine (envLookupF_eval zfModel trPred (liftTerm 2 G) (var 1) (var 0)
        (wellScoped_liftTerm 2 hG)
        (wellScoped_var (d := d + 2) (k := 1) (by omega))
        (wellScoped_var (d := d + 2) (by omega)) _ x
        (choraPushEnv z (choraPushEnv c env)) cEnv).2 ?_
      simpa [MkLookupSem, hvar1, hvar0,
        eval_liftTerm_two G hG x c z env] using hlook

private theorem mkAstUnaryConseqF_nat_sem
    (trPred : HigherObj zfModel.Carrier → HigherObj zfModel.Carrier → Prop)
    {d : ℕ} (codeTag treeTag : ℕ) (c₁ z₁ G : ChoraTerm)
    (hc₁ : WellScopedChoraTerm d c₁ = true) (hz₁ : WellScopedChoraTerm d z₁ = true)
    (hG : WellScopedChoraTerm d G = true)
    (h : WellScopedChora d 0 (mkAstUnaryConseqF codeTag treeTag c₁ z₁ G) = true)
    (x : HigherObj zfModel.Carrier) (env : Fin d → HigherObj zfModel.Carrier)
    (cEnv : Fin 0 → MetaClass zfModel.Carrier) (k : ℕ) (y : ZFSet.{0})
    (hk : ChoraEvalTerm zfModel c₁ hc₁ x env = baseObj zfModel (zfModel.natEmbed k))
    (hy : ChoraEvalTerm zfModel z₁ hz₁ x env = baseObj zfModel y) :
    ChoraEvalWith zfModel trPred (mkAstUnaryConseqF codeTag treeTag c₁ z₁ G) h x env cEnv ↔
      EnvLookupSem zfModel (ChoraEvalTerm zfModel G hG x env)
        (1 + Nat.pair codeTag k) (sdPair (vnNat.{0} treeTag) y) := by
  rw [mkAstUnaryConseqF_eval trPred codeTag treeTag c₁ z₁ G hc₁ hz₁ hG h x env cEnv]
  constructor
  · rintro ⟨c, z, hnu, hzu, hlook⟩
    rw [hk, mkNatUnarySem_base] at hnu
    rw [hy, mkZFUnarySem_base] at hzu
    subst hnu
    subst hzu
    exact (mkLookupSem_base_iff _ _ _).1 hlook
  · intro hsem
    refine ⟨baseObj zfModel (zfModel.natEmbed (1 + Nat.pair codeTag k)),
      baseObj zfModel (sdPair (vnNat.{0} treeTag) y), ?_, ?_, ?_⟩
    · rw [hk, mkNatUnarySem_base]
    · rw [hy, mkZFUnarySem_base]
    · exact (mkLookupSem_base_iff _ _ _).2 hsem

/-- Evaluation of the body of a unary constructor rule. -/
theorem mkAstUnaryBodyF_eval
    (trPred : HigherObj zfModel.Carrier → HigherObj zfModel.Carrier → Prop)
    {d : ℕ} (codeTag treeTag : ℕ) (c₁ z₁ G : ChoraTerm)
    (hc₁ : WellScopedChoraTerm d c₁ = true) (hz₁ : WellScopedChoraTerm d z₁ = true)
    (hG : WellScopedChoraTerm d G = true)
    (h : WellScopedChora d 0 (mkAstUnaryBodyF codeTag treeTag c₁ z₁ G) = true)
    (x : HigherObj zfModel.Carrier) (env : Fin d → HigherObj zfModel.Carrier)
    (cEnv : Fin 0 → MetaClass zfModel.Carrier) :
    ChoraEvalWith zfModel trPred (mkAstUnaryBodyF codeTag treeTag c₁ z₁ G) h x env cEnv ↔
      ∀ k : ℕ, ∀ y : ZFSet.{0},
        ChoraEvalTerm zfModel c₁ hc₁ x env = baseObj zfModel (zfModel.natEmbed k) →
        ChoraEvalTerm zfModel z₁ hz₁ x env = baseObj zfModel y →
        EnvLookupSem zfModel (ChoraEvalTerm zfModel G hG x env) k y →
        EnvLookupSem zfModel (ChoraEvalTerm zfModel G hG x env)
          (1 + Nat.pair codeTag k) (sdPair (vnNat.{0} treeTag) y) := by
  unfold mkAstUnaryBodyF at h ⊢
  have hpre := wf_impF_left h
  have hcons := wf_impF_right h
  rw [impF_eval_canon (M := zfModel) (trPred := trPred) (h := h) (hφ := hpre) (hψ := hcons)]
  constructor
  · intro H k y hk hy hlook
    have hstd := (stdNatF_eval zfModel trPred c₁ (wf_andF_left hpre) hc₁ x env cEnv).2 ⟨k, hk⟩
    have hbase := (baseF_eval zfModel trPred z₁
      (wf_andF_left (wf_andF_right hpre)) hz₁ x env cEnv).2 (by rw [hy]; rfl)
    have hlookEval := (envLookupF_eval zfModel trPred G c₁ z₁ hG hc₁ hz₁
      (wf_andF_right (wf_andF_right hpre)) x env cEnv).2 ⟨k, y, hk, hy, hlook⟩
    have hpreEval := (andF_eval_canon zfModel trPred _ _ hpre
      (wf_andF_left hpre) (wf_andF_right hpre) x env cEnv).2
        ⟨hstd, (andF_eval_canon zfModel trPred _ _ (wf_andF_right hpre)
          (wf_andF_left (wf_andF_right hpre)) (wf_andF_right (wf_andF_right hpre))
          x env cEnv).2 ⟨hbase, hlookEval⟩⟩
    exact (mkAstUnaryConseqF_nat_sem trPred codeTag treeTag c₁ z₁ G hc₁ hz₁ hG
      hcons x env cEnv k y hk hy).1 (H hpreEval)
  · intro H hpreEval
    have hA := (andF_eval_canon zfModel trPred _ _ hpre
      (wf_andF_left hpre) (wf_andF_right hpre) x env cEnv).1 hpreEval
    have hL := (envLookupF_eval zfModel trPred G c₁ z₁ hG hc₁ hz₁
      (wf_andF_right (wf_andF_right hpre)) x env cEnv).1
        ((andF_eval_canon zfModel trPred _ _ (wf_andF_right hpre)
          (wf_andF_left (wf_andF_right hpre)) (wf_andF_right (wf_andF_right hpre))
          x env cEnv).1 hA.2).2
    rcases hL with ⟨k, y, hk, hy, hlook⟩
    exact (mkAstUnaryConseqF_nat_sem trPred codeTag treeTag c₁ z₁ G hc₁ hz₁ hG
      hcons x env cEnv k y hk hy).2 (H k y hk hy hlook)

/-- Evaluation of a unary constructor rule. -/
theorem mkAstUnaryRuleF_eval
    (trPred : HigherObj zfModel.Carrier → HigherObj zfModel.Carrier → Prop)
    {d : ℕ} (codeTag treeTag : ℕ) (G : ChoraTerm)
    (hG : WellScopedChoraTerm d G = true)
    (h : WellScopedChora d 0 (mkAstUnaryRuleF codeTag treeTag G) = true)
    (x : HigherObj zfModel.Carrier) (env : Fin d → HigherObj zfModel.Carrier)
    (cEnv : Fin 0 → MetaClass zfModel.Carrier) :
    ChoraEvalWith zfModel trPred (mkAstUnaryRuleF codeTag treeTag G) h x env cEnv ↔
      MkAstMinUnary codeTag treeTag (ChoraEvalTerm zfModel G hG x env) := by
  unfold mkAstUnaryRuleF at h ⊢
  have h1 := wf_forallF_body h
  have h2 := wf_forallF_body h1
  rw [forallF_eval_canon (M := zfModel) (trPred := trPred) (h := h) (hφ := h1)]
  constructor
  · intro H k y hlook
    let y0 : HigherObj zfModel.Carrier := baseObj zfModel (zfModel.natEmbed k)
    let y1 : HigherObj zfModel.Carrier := baseObj zfModel y
    have H0 := H y0
    rw [forallF_eval_canon (M := zfModel) (trPred := trPred) (h := h1) (hφ := h2)] at H0
    have Hinner := H0 y1
    have hvar1 : ChoraEvalTerm zfModel (var 1)
        (wellScoped_var (d := d + 2) (k := 1) (by omega)) x
        (choraPushEnv y1 (choraPushEnv y0 env)) = baseObj zfModel (zfModel.natEmbed k) := by
      rw [choraEvalTerm_var_succ_auto (M := zfModel), choraEvalTerm_var_zero (M := zfModel)]
    have hvar0 : ChoraEvalTerm zfModel (var 0)
        (wellScoped_var (d := d + 2) (by omega)) x
        (choraPushEnv y1 (choraPushEnv y0 env)) = baseObj zfModel y := by
      rw [choraEvalTerm_var_zero (M := zfModel)]
    have hl : EnvLookupSem zfModel
        (ChoraEvalTerm zfModel (liftTerm 2 G) (wellScoped_liftTerm 2 hG) x
          (choraPushEnv y1 (choraPushEnv y0 env))) k y := by
      rw [eval_liftTerm_two G hG x y0 y1 env]
      exact hlook
    have hout := (mkAstUnaryBodyF_eval trPred codeTag treeTag (var 1) (var 0) (liftTerm 2 G)
      (wellScoped_var (d := d + 2) (k := 1) (by omega))
      (wellScoped_var (d := d + 2) (by omega)) (wellScoped_liftTerm 2 hG) h2 x
      (choraPushEnv y1 (choraPushEnv y0 env)) cEnv).1 Hinner k y hvar1 hvar0 hl
    simpa [y0, y1, eval_liftTerm_two G hG x (baseObj zfModel (zfModel.natEmbed k))
      (baseObj zfModel y) env] using hout
  · intro H y0
    rw [forallF_eval_canon (M := zfModel) (trPred := trPred) (h := h1) (hφ := h2)]
    intro y1
    refine (mkAstUnaryBodyF_eval trPred codeTag treeTag (var 1) (var 0) (liftTerm 2 G)
      (wellScoped_var (d := d + 2) (k := 1) (by omega))
      (wellScoped_var (d := d + 2) (by omega)) (wellScoped_liftTerm 2 hG) h2 x
      (choraPushEnv y1 (choraPushEnv y0 env)) cEnv).2 ?_
    intro k y _ _ hlook
    rw [eval_liftTerm_two G hG x y0 y1 env] at hlook
    have hsem := H k y hlook
    rw [eval_liftTerm_two G hG x y0 y1 env]
    exact hsem
