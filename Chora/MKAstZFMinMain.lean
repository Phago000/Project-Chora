/-
Copyright (c) 2026 Project Chora. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Project Chora
-/
module

public import Chora.MKAstZFMinEvalComp
public import Chora.MKAstZFMinLen

/-!
# Membership and main evaluation theorem for the mirrored MK syntax graph
-/

set_option linter.style.longLine false
set_option linter.unusedSimpArgs false
set_option linter.style.multiGoal false
set_option linter.longDeclaration false
@[expose] public section

universe u

/-- Membership in the canonical graph is precisely the image of the MK syntax tree code. -/
theorem mkAstCanonG_mem_iff (p : HigherObj zfModel.Carrier) :
    higherMem zfModel p mkAstCanonG ↔
      ∃ φ : SDMKFormula,
        p = kPairObj zfModel (vnNat.{0} (sdMkAstNat φ)) (sdMkAstZF φ) := by
  rcases p with ⟨mp, p2⟩
  cases mp with
  | zero =>
      simp [mkAstCanonG, higherMem, kPairObj]
  | succ mp =>
      rcases p2 with ⟨kp, S⟩
      cases mp with
      | zero =>
          cases kp with
          | zero => simp [mkAstCanonG, higherMem, kPairObj]
          | succ kp =>
              cases kp with
              | zero =>
                  simp [mkAstCanonG, higherMem, kPairObj]
              | succ kp => simp [mkAstCanonG, higherMem, kPairObj]
      | succ mp => simp [mkAstCanonG, higherMem, kPairObj]

/-- Lookup in the canonical graph corresponds exactly to the MK syntax tree code. -/
theorem envLookupSem_mkAstCanonG_iff (k : ℕ) (z : ZFSet.{0}) :
    EnvLookupSem zfModel mkAstCanonG k z ↔
      ∃ φ : SDMKFormula, k = sdMkAstNat φ ∧ z = sdMkAstZF φ := by
  constructor
  · rintro ⟨p, hp, hsem⟩
    rcases (mkAstCanonG_mem_iff p).1 hp with ⟨φ, rfl⟩
    have huniq := isKPairSem_unique zfModel hsem
      (isKPairSem_kPairObj zfModel (vnNat.{0} (sdMkAstNat φ)) (sdMkAstZF φ))
    have hk : zfModel.natEmbed k = zfModel.natEmbed (sdMkAstNat φ) := huniq.1
    exact ⟨φ, vnNat_injective hk, huniq.2⟩
  · rintro ⟨φ, rfl, rfl⟩
    exact ⟨kPairObj zfModel (vnNat.{0} (sdMkAstNat φ)) (sdMkAstZF φ),
      (mkAstCanonG_mem_iff _).2 ⟨φ, rfl⟩,
      isKPairSem_kPairObj zfModel (vnNat.{0} (sdMkAstNat φ)) (sdMkAstZF φ)⟩

/-- The canonical graph is closed under all eight syntax constructors. -/
theorem mkAstMinClosed_canonG : MkAstMinClosed mkAstCanonG := by
  unfold MkAstMinClosed
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro k₁ k₂
    refine (envLookupSem_mkAstCanonG_iff _ _).2
      ⟨.e (sdVarOfNat k₁) (sdVarOfNat k₂), ?_, ?_⟩ <;>
        simp [sdMkAstZF, sdPair]
  · intro k₁ k₂
    refine (envLookupSem_mkAstCanonG_iff _ _).2
      ⟨.m (sdVarOfNat k₁) (sdVarOfNat k₂), ?_, ?_⟩ <;>
        simp [sdMkAstZF, sdPair]
  · intro k₁ k₂
    refine (envLookupSem_mkAstCanonG_iff _ _).2
      ⟨.tr (sdVarOfNat k₁) (sdVarOfNat k₂), ?_, ?_⟩ <;>
        simp [sdMkAstZF, sdPair]
  · intro kv ki
    refine (envLookupSem_mkAstCanonG_iff _ _).2
      ⟨.mc (sdVarOfNat kv) (SDIdx.ofNat ki), ?_, ?_⟩
    · simp [SDIdx.toNat_ofNat]
    · simp [sdMkAstZF, sdPair, SDIdx.toNat_ofNat]
  · intro c z hlook
    rcases (envLookupSem_mkAstCanonG_iff c z).1 hlook with ⟨φ, rfl, rfl⟩
    refine (envLookupSem_mkAstCanonG_iff _ _).2 ⟨.n φ, ?_, ?_⟩ <;>
      simp [sdMkAstZF, sdPair]
  · intro c z hlook
    rcases (envLookupSem_mkAstCanonG_iff c z).1 hlook with ⟨φ, rfl, rfl⟩
    refine (envLookupSem_mkAstCanonG_iff _ _).2 ⟨.q φ, ?_, ?_⟩ <;>
      simp [sdMkAstZF, sdPair]
  · intro c z hlook
    rcases (envLookupSem_mkAstCanonG_iff c z).1 hlook with ⟨φ, rfl, rfl⟩
    refine (envLookupSem_mkAstCanonG_iff _ _).2 ⟨.qc φ, ?_, ?_⟩ <;>
      simp [sdMkAstZF, sdPair]
  · intro c₁ c₂ z₁ z₂ h₁ h₂
    rcases (envLookupSem_mkAstCanonG_iff c₁ z₁).1 h₁ with ⟨φ, rfl, rfl⟩
    rcases (envLookupSem_mkAstCanonG_iff c₂ z₂).1 h₂ with ⟨ψ, rfl, rfl⟩
    refine (envLookupSem_mkAstCanonG_iff _ _).2 ⟨.c φ ψ, ?_, ?_⟩ <;>
      simp [sdMkAstZF, sdPair]

/-- Every semantic closed graph contains the code and tree of every MK formula. -/
theorem mkAstMinClosed_mem_of_formula (G : HigherObj zfModel.Carrier)
    (hG : MkAstMinClosed G) :
    ∀ φ : SDMKFormula,
      EnvLookupSem zfModel G (sdMkAstNat φ) (sdMkAstZF φ) := by
  unfold MkAstMinClosed at hG
  rcases hG with ⟨h_e, h_m, h_tr, h_mc, h_n, h_q, h_qc, h_c⟩
  intro φ
  induction φ with
  | e u v =>
      have hu : sdVarOfNat (sdVarNat u) = u :=
        sdVarNat_injective (sdVarNat_sdVarOfNat (sdVarNat u))
      have hv : sdVarOfNat (sdVarNat v) = v :=
        sdVarNat_injective (sdVarNat_sdVarOfNat (sdVarNat v))
      simpa [sdMkAstZF, sdPair, hu, hv] using h_e (sdVarNat u) (sdVarNat v)
  | m u v =>
      have hu : sdVarOfNat (sdVarNat u) = u :=
        sdVarNat_injective (sdVarNat_sdVarOfNat (sdVarNat u))
      have hv : sdVarOfNat (sdVarNat v) = v :=
        sdVarNat_injective (sdVarNat_sdVarOfNat (sdVarNat v))
      simpa [sdMkAstZF, sdPair, hu, hv] using h_m (sdVarNat u) (sdVarNat v)
  | tr u v =>
      have hu : sdVarOfNat (sdVarNat u) = u :=
        sdVarNat_injective (sdVarNat_sdVarOfNat (sdVarNat u))
      have hv : sdVarOfNat (sdVarNat v) = v :=
        sdVarNat_injective (sdVarNat_sdVarOfNat (sdVarNat v))
      simpa [sdMkAstZF, sdPair, hu, hv] using h_tr (sdVarNat u) (sdVarNat v)
  | mc u c =>
      have hu : sdVarOfNat (sdVarNat u) = u :=
        sdVarNat_injective (sdVarNat_sdVarOfNat (sdVarNat u))
      simpa [sdMkAstZF, sdPair, hu] using h_mc (sdVarNat u) c.toNat
  | n φ ih =>
      simpa [sdMkAstZF, sdPair] using h_n (sdMkAstNat φ) (sdMkAstZF φ) ih
  | q φ ih =>
      simpa [sdMkAstZF, sdPair] using h_q (sdMkAstNat φ) (sdMkAstZF φ) ih
  | qc φ ih =>
      simpa [sdMkAstZF, sdPair] using h_qc (sdMkAstNat φ) (sdMkAstZF φ) ih
  | c φ ψ ihφ ihψ =>
      simpa [sdMkAstZF, sdPair] using
        h_c (sdMkAstNat φ) (sdMkAstNat ψ) (sdMkAstZF φ) (sdMkAstZF ψ) ihφ ihψ

/-- Main evaluation theorem of the closed graph formula. -/
theorem mkAstZFF_eval
    (trPred : HigherObj zfModel.Carrier → HigherObj zfModel.Carrier → Prop)
    {d : ℕ} (c z : ChoraTerm)
    (hc : WellScopedChoraTerm d c = true)
    (hz : WellScopedChoraTerm d z = true)
    (h : WellScopedChora d 0 (mkAstZFF c z) = true)
    (x : HigherObj zfModel.Carrier) (env : Fin d → HigherObj zfModel.Carrier)
    (cEnv : Fin 0 → MetaClass zfModel.Carrier) :
    ChoraEvalWith zfModel trPred (mkAstZFF c z) h x env cEnv ↔
      ∃ φ : SDMKFormula,
        ChoraEvalTerm zfModel c hc x env = baseObj zfModel (vnNat.{0} (sdMkAstNat φ)) ∧
        ChoraEvalTerm zfModel z hz x env = baseObj zfModel (sdMkAstZF φ) := by
  unfold mkAstZFF at h ⊢
  have h_std := wf_andF_left h
  have hr1 := wf_andF_right h
  have h_base := wf_andF_left hr1
  have hr2 := wf_andF_right hr1
  have h_for := wf_forallF_body hr2
  have h_impL := wf_impF_left h_for
  have h_impR := wf_impF_right h_for
  rw [andF_eval_canon (M := zfModel) (trPred := trPred) (h := h) (hφ := h_std) (hψ := hr1)]
  rw [andF_eval_canon (M := zfModel) (trPred := trPred) (h := hr1) (hφ := h_base) (hψ := hr2)]
  rw [forallF_eval_canon (M := zfModel) (trPred := trPred) (h := hr2) (hφ := h_for)]
  constructor
  · rintro ⟨_, _, Hball⟩
    let y : HigherObj zfModel.Carrier := mkAstCanonG
    let env1 : Fin (d + 1) → HigherObj zfModel.Carrier := choraPushEnv y env
    have hE : WellScopedChoraTerm (d + 1) (var 0) = true :=
      wellScoped_var (d := d + 1) (by omega)
    have hvar : ChoraEvalTerm zfModel (var 0) hE x env1 = y := by
      rw [choraEvalTerm_var_zero (M := zfModel)]
    have Himp := Hball y
    rw [impF_eval_canon (M := zfModel) (trPred := trPred) (h := h_for)
      (hφ := h_impL) (hψ := h_impR)] at Himp
    have hclosedVal : ChoraEvalWith zfModel trPred (mkAstMinClosedF (var 0)) h_impL
        x env1 cEnv :=
      (mkAstMinClosedF_eval trPred (d := d + 1) (G := var 0) hE h_impL x env1 cEnv).2 (by
        rw [hvar]
        exact mkAstMinClosed_canonG)
    have hlook : ChoraEvalWith zfModel trPred
        (envLookupF (var 0) (liftTerm 1 c) (liftTerm 1 z)) h_impR x env1 cEnv :=
      Himp hclosedVal
    rcases (envLookupF_eval zfModel trPred (var 0) (liftTerm 1 c) (liftTerm 1 z) hE
      (wellScoped_liftTerm 1 hc) (wellScoped_liftTerm 1 hz) h_impR x env1 cEnv).1 hlook
      with ⟨kv, yv, hkv, hyv, hsem⟩
    dsimp [env1, y] at hvar hkv hyv hsem
    rw [hvar] at hsem
    rw [eval_liftTerm_one c hc x mkAstCanonG env] at hkv
    rw [eval_liftTerm_one z hz x mkAstCanonG env] at hyv
    rcases (envLookupSem_mkAstCanonG_iff kv yv).1 hsem with ⟨φ, hkφ, hzv⟩
    exact ⟨φ, by rw [hkv, hkφ], by rw [hyv, hzv]⟩
  · rintro ⟨φ, hcφ, hzφ⟩
    refine ⟨?_, ?_, ?_⟩
    · exact (stdNatF_eval zfModel trPred c h_std hc x env cEnv).2 ⟨sdMkAstNat φ, hcφ⟩
    · exact (baseF_eval zfModel trPred z h_base hz x env cEnv).2 (by rw [hzφ]; rfl)
    · intro y
      let env1 : Fin (d + 1) → HigherObj zfModel.Carrier := choraPushEnv y env
      have hE : WellScopedChoraTerm (d + 1) (var 0) = true :=
        wellScoped_var (d := d + 1) (by omega)
      have hvar : ChoraEvalTerm zfModel (var 0) hE x env1 = y := by
        rw [choraEvalTerm_var_zero (M := zfModel)]
      rw [impF_eval_canon (M := zfModel) (trPred := trPred) (h := h_for)
        (hφ := h_impL) (hψ := h_impR)]
      intro hclosedEval
      have hMk : MkAstMinClosed y := by
        have hc := (mkAstMinClosedF_eval trPred (d := d + 1) (G := var 0) hE h_impL
          x env1 cEnv).1 hclosedEval
        rw [hvar] at hc
        exact hc
      refine (envLookupF_eval zfModel trPred (var 0) (liftTerm 1 c) (liftTerm 1 z) hE
        (wellScoped_liftTerm 1 hc) (wellScoped_liftTerm 1 hz) h_impR x env1 cEnv).2 ?_
      refine ⟨sdMkAstNat φ, sdMkAstZF φ, ?_, ?_, ?_⟩
      · rw [eval_liftTerm_one c hc x y env]
        exact hcφ
      · rw [eval_liftTerm_one z hz x y env]
        exact hzφ
      · rw [hvar]
        exact mkAstMinClosed_mem_of_formula y hMk φ

/-- Specialized evaluation when the code term names a fixed MK formula. -/
theorem mkAstZFF_eval_of_formula
    (trPred : HigherObj zfModel.Carrier → HigherObj zfModel.Carrier → Prop)
    {d : ℕ} (c z : ChoraTerm)
    (hc : WellScopedChoraTerm d c = true)
    (hz : WellScopedChoraTerm d z = true)
    (h : WellScopedChora d 0 (mkAstZFF c z) = true)
    (x : HigherObj zfModel.Carrier) (env : Fin d → HigherObj zfModel.Carrier)
    (cEnv : Fin 0 → MetaClass zfModel.Carrier) (φ : SDMKFormula)
    (hφ : ChoraEvalTerm zfModel c hc x env =
      baseObj zfModel (vnNat.{0} (sdMkAstNat φ))) :
    ChoraEvalWith zfModel trPred (mkAstZFF c z) h x env cEnv ↔
      ChoraEvalTerm zfModel z hz x env = baseObj zfModel (sdMkAstZF φ) := by
  rw [mkAstZFF_eval trPred c z hc hz h x env cEnv]
  constructor
  · rintro ⟨ψ, hcψ, hzψ⟩
    have heq : baseObj zfModel (vnNat.{0} (sdMkAstNat ψ)) =
        baseObj zfModel (vnNat.{0} (sdMkAstNat φ)) := by
      rw [← hcψ, hφ]
    have hnat : sdMkAstNat ψ = sdMkAstNat φ :=
      vnNat_injective (baseObj_injective zfModel heq)
    have hψφ : ψ = φ := sdMkAstNat_injective hnat
    subst hψφ
    exact hzψ
  · intro hzφ
    exact ⟨φ, hφ, hzφ⟩
