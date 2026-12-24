/-
Copyright (c) 2026 Project Chora. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Project Chora
-/
module

public import Chora.LNGNRefSatFormClausesDefs

/-!
# Evaluation of the relative formula Tarski clauses

The guarded wrappers from the definitional module are evaluated with the
canonical evaluation lemmas, then the four guarded object-language clauses
are matched against the semantic closure predicates.
-/

set_option linter.style.longLine false
set_option linter.unusedSimpArgs false
set_option linter.style.multiGoal false
set_option linter.longDeclaration false
@[expose] public section

universe u

private theorem wf_iffF_left {d cd : ℕ} {φ ψ : ChoraFormula}
    (h : WellScopedChora d cd (iffF φ ψ) = true) :
    WellScopedChora d cd φ = true := by
  have hh := h
  simp only [iffF, andF, impF, WellScopedChora, Bool.and_eq_true] at hh
  exact hh.1.1

private theorem wf_iffF_right {d cd : ℕ} {φ ψ : ChoraFormula}
    (h : WellScopedChora d cd (iffF φ ψ) = true) :
    WellScopedChora d cd ψ = true := by
  have hh := h
  simp only [iffF, andF, impF, WellScopedChora, Bool.and_eq_true] at hh
  exact hh.1.2

private theorem iffF_eval_canon (M : UniverseModel.{u})
    (trPred : HigherObj M.Carrier → HigherObj M.Carrier → Prop) {d cd : ℕ}
    (φ ψ : ChoraFormula) (h : WellScopedChora d cd (iffF φ ψ) = true)
    (hφ : WellScopedChora d cd φ = true) (hψ : WellScopedChora d cd ψ = true)
    (x : HigherObj M.Carrier) (env : Fin d → HigherObj M.Carrier)
    (cEnv : Fin cd → MetaClass M.Carrier) :
    ChoraEvalWith M trPred (iffF φ ψ) h x env cEnv ↔
      (ChoraEvalWith M trPred φ hφ x env cEnv ↔
        ChoraEvalWith M trPred ψ hψ x env cEnv) := by
  rw [iffF_eval M trPred]

/-- Canonical evaluation of the shared formula guard. -/
theorem refFormGuardF_eval (M : LNGNAdmissibleModel.{u})
    (hM : CoherentLNGNModel M)
    (trPred : HigherObj M.Carrier → HigherObj M.Carrier → Prop) {d : ℕ}
    (i u E depth a : ChoraTerm)
    (hi : WellScopedChoraTerm d i = true)
    (hu : WellScopedChoraTerm d u = true)
    (hE : WellScopedChoraTerm d E = true)
    (hd : WellScopedChoraTerm d depth = true)
    (ha : WellScopedChoraTerm d a = true)
    (h : WellScopedChora d 0 (refFormGuardF i u E depth a) = true)
    (x : HigherObj M.Carrier) (env : Fin d → HigherObj M.Carrier)
    (cEnv : Fin 0 → MetaClass M.Carrier)
    (iv dv : ℕ) (av : M.Carrier) (EObj : HigherObj M.Carrier)
    (hiv : ChoraEvalTerm M.toUniverseModel i hi x env =
      baseObj M.toUniverseModel (M.natEmbed iv))
    (hEobj : ChoraEvalTerm M.toUniverseModel E hE x env = EObj)
    (hdv : ChoraEvalTerm M.toUniverseModel depth hd x env =
      baseObj M.toUniverseModel (M.natEmbed dv))
    (hav : ChoraEvalTerm M.toUniverseModel a ha x env =
      baseObj M.toUniverseModel av) :
    ChoraEvalWith M.toUniverseModel trPred (refFormGuardF i u E depth a)
        h x env cEnv ↔
      ChoraEvalTerm M.toUniverseModel u hu x env =
          baseObj M.toUniverseModel (refU M iv) ∧
        IsEnvOfDepthInUSem M.toUniverseModel EObj dv (refU M iv) ∧
          M.mem av (refU M iv) := by
  unfold refFormGuardF at h ⊢
  have hUC := wf_andF_left h
  have hR1 := wf_andF_right h
  have hEnv := wf_andF_left hR1
  have hR2 := wf_andF_right hR1
  have hBa := wf_andF_left hR2
  have hMem := wf_andF_right hR2
  have hUC0 : WellScopedChora d 0 (univCarrierAtF i u) = true :=
    univCarrierAtF_wellScoped hi hu
  have hEnv0 : WellScopedChora d 0 (isEnvOfDepthInUF E depth u) = true :=
    isEnvOfDepthInUF_wellScoped hE hd hu
  have hBa0 : WellScopedChora d 0 (baseF a) = true := baseF_wellScoped ha
  have hMem0 : WellScopedChora d 0 (.m a u) = true := memF_wellScoped ha hu
  rw [andF_eval_canon M.toUniverseModel trPred _ _ h hUC hR1]
  rw [andF_eval_canon M.toUniverseModel trPred _ _ hR1 hEnv hR2]
  rw [andF_eval_canon M.toUniverseModel trPred _ _ hR2 hBa hMem]
  rw [univCarrierAtF_eval_nat M hM trPred i u hi hu hUC0 x env cEnv iv hiv]
  rw [isEnvOfDepthInUF_eval M.toUniverseModel trPred E depth u hE hd hu hEnv0
    x env cEnv]
  rw [baseF_eval M.toUniverseModel trPred a hBa0 ha x env cEnv]
  rw [show ChoraEvalWith M.toUniverseModel trPred (.m a u) hMem0 x env cEnv ↔
      higherMem M.toUniverseModel
        (ChoraEvalTerm M.toUniverseModel a ha x env)
        (ChoraEvalTerm M.toUniverseModel u hu x env) from Iff.rfl]
  rw [hEobj, hav]
  constructor
  · rintro ⟨hUeq, ⟨dv', uv', hdv', huEq, hS⟩, _ha0, hmem⟩
    have hdvEq : dv' = dv :=
      M.natEmbed_inj (baseObj_injective M.toUniverseModel (hdv'.symm.trans hdv))
    have huvEq : uv' = refU M iv :=
      baseObj_injective M.toUniverseModel (huEq.symm.trans hUeq)
    refine ⟨hUeq, ?_, ?_⟩
    · simpa [hdvEq, huvEq] using hS
    · have hm' : higherMem M.toUniverseModel
          (baseObj M.toUniverseModel av) (baseObj M.toUniverseModel (refU M iv)) := by
        rw [← hUeq]
        exact hmem
      simpa [baseObj, higherMem_base] using hm'
  · rintro ⟨hUeq, hS, hmem⟩
    refine ⟨hUeq, ⟨dv, refU M iv, hdv, hUeq, hS⟩, rfl, ?_⟩
    have hm' : higherMem M.toUniverseModel
        (baseObj M.toUniverseModel av) (baseObj M.toUniverseModel (refU M iv)) := by
      simpa [baseObj, higherMem_base] using hmem
    rw [hUeq]
    exact hm'

/-- Existential decomposition of the shared formula guard. -/
theorem refFormGuardF_eval_exists (M : LNGNAdmissibleModel.{u})
    (hM : CoherentLNGNModel M)
    (trPred : HigherObj M.Carrier → HigherObj M.Carrier → Prop) {d : ℕ}
    (i u E depth a : ChoraTerm)
    (hi : WellScopedChoraTerm d i = true)
    (hu : WellScopedChoraTerm d u = true)
    (hE : WellScopedChoraTerm d E = true)
    (hd : WellScopedChoraTerm d depth = true)
    (ha : WellScopedChoraTerm d a = true)
    (h : WellScopedChora d 0 (refFormGuardF i u E depth a) = true)
    (x : HigherObj M.Carrier) (env : Fin d → HigherObj M.Carrier)
    (cEnv : Fin 0 → MetaClass M.Carrier) :
    ChoraEvalWith M.toUniverseModel trPred (refFormGuardF i u E depth a)
        h x env cEnv ↔
      ∃ (iv : ℕ) (av : M.Carrier),
        ChoraEvalTerm M.toUniverseModel i hi x env =
            baseObj M.toUniverseModel (M.natEmbed iv) ∧
          ChoraEvalTerm M.toUniverseModel u hu x env =
            baseObj M.toUniverseModel (refU M iv) ∧
          ∃ dv : ℕ,
            ChoraEvalTerm M.toUniverseModel depth hd x env =
                baseObj M.toUniverseModel (M.natEmbed dv) ∧
              ChoraEvalTerm M.toUniverseModel a ha x env =
                  baseObj M.toUniverseModel av ∧
                IsEnvOfDepthInUSem M.toUniverseModel
                    (ChoraEvalTerm M.toUniverseModel E hE x env) dv (refU M iv) ∧
                  M.mem av (refU M iv) := by
  unfold refFormGuardF at h ⊢
  have hUC := wf_andF_left h
  have hR1 := wf_andF_right h
  have hEnv := wf_andF_left hR1
  have hR2 := wf_andF_right hR1
  have hBa := wf_andF_left hR2
  have hMem := wf_andF_right hR2
  have hUC0 : WellScopedChora d 0 (univCarrierAtF i u) = true :=
    univCarrierAtF_wellScoped hi hu
  have hEnv0 : WellScopedChora d 0 (isEnvOfDepthInUF E depth u) = true :=
    isEnvOfDepthInUF_wellScoped hE hd hu
  have hBa0 : WellScopedChora d 0 (baseF a) = true := baseF_wellScoped ha
  have hMem0 : WellScopedChora d 0 (.m a u) = true := memF_wellScoped ha hu
  rw [andF_eval_canon M.toUniverseModel trPred _ _ h hUC hR1]
  rw [andF_eval_canon M.toUniverseModel trPred _ _ hR1 hEnv hR2]
  rw [andF_eval_canon M.toUniverseModel trPred _ _ hR2 hBa hMem]
  rw [univCarrierAtF_eval_exists M hM trPred i u hi hu hUC0 x env cEnv]
  rw [isEnvOfDepthInUF_eval M.toUniverseModel trPred E depth u hE hd hu hEnv0
    x env cEnv]
  rw [baseF_eval M.toUniverseModel trPred a hBa0 ha x env cEnv]
  rw [show ChoraEvalWith M.toUniverseModel trPred (.m a u) hMem0 x env cEnv ↔
      higherMem M.toUniverseModel
        (ChoraEvalTerm M.toUniverseModel a ha x env)
        (ChoraEvalTerm M.toUniverseModel u hu x env) from Iff.rfl]
  constructor
  · rintro ⟨⟨iv, hiv, huEq⟩, ⟨dv, uv, hdv, huEq2, hS⟩, ha0, hmem⟩
    have huvEq : uv = refU M iv :=
      baseObj_injective M.toUniverseModel (huEq2.symm.trans huEq)
    rcases exists_baseObj_of_zero ha0 with ⟨av, hav⟩
    have hmem' : M.mem av (refU M iv) := by
      have hm := hmem
      rw [hav, huEq, baseObj, baseObj, higherMem_base] at hm
      exact hm
    have hS' : IsEnvOfDepthInUSem M.toUniverseModel
        (ChoraEvalTerm M.toUniverseModel E hE x env) dv (refU M iv) := by
      simpa [huvEq] using hS
    exact ⟨iv, av, hiv, huEq, dv, hdv, hav, hS', hmem'⟩
  · rintro ⟨iv, av, hiv, huEq, dv, hdv, hav, hS, hmem⟩
    refine ⟨⟨iv, hiv, huEq⟩, ⟨dv, refU M iv, hdv, huEq, hS⟩, ?_, ?_⟩
    · rw [hav]
      rfl
    · have hm : higherMem M.toUniverseModel
          (baseObj M.toUniverseModel av) (baseObj M.toUniverseModel (refU M iv)) := by
        simpa [baseObj, higherMem_base] using hmem
      rw [hav, huEq]
      exact hm

private theorem refFormAtomRelVars_eval (M : UniverseModel.{u})
    (trPred : HigherObj M.Carrier → HigherObj M.Carrier → Prop) {d cd : ℕ}
    (isMem : Bool)
    (h : WellScopedChora d cd
      (if isMem then ChoraFormula.m (var 1) (var 0)
        else ChoraFormula.e (var 1) (var 0)) = true)
    (x : HigherObj M.Carrier) (env : Fin d → HigherObj M.Carrier)
    (cEnv : Fin cd → MetaClass M.Carrier)
    (hV1 : WellScopedChoraTerm d (var 1) = true)
    (hV0 : WellScopedChoraTerm d (var 0) = true)
    (v1 v2 : M.Carrier)
    (hv1 : ChoraEvalTerm M (var 1) hV1 x env = baseObj M v1)
    (hv0 : ChoraEvalTerm M (var 0) hV0 x env = baseObj M v2) :
    ChoraEvalWith M trPred
        (if isMem then ChoraFormula.m (var 1) (var 0)
          else ChoraFormula.e (var 1) (var 0)) h x env cEnv ↔
      (if isMem then M.mem v1 v2 else v1 = v2) := by
  cases isMem with
  | false =>
      simp only [Bool.false_eq_true, ite_false]
      change ChoraEvalTerm M (var 1)
          ((Bool.and_eq_true _ _).mp h).1 x env =
        ChoraEvalTerm M (var 0)
          ((Bool.and_eq_true _ _).mp h).2 x env ↔ v1 = v2
      rw [choraEvalTerm_proof_irrel M d (var 1) _ hV1,
        choraEvalTerm_proof_irrel M d (var 0) _ hV0, hv1, hv0]
      constructor
      · intro hh
        exact baseObj_injective M hh
      · intro hh
        rw [hh]
  | true =>
      simp only [ite_true]
      change higherMem M
          (ChoraEvalTerm M (var 1)
            ((Bool.and_eq_true _ _).mp h).1 x env)
          (ChoraEvalTerm M (var 0)
            ((Bool.and_eq_true _ _).mp h).2 x env) ↔ M.mem v1 v2
      rw [choraEvalTerm_proof_irrel M d (var 1) _ hV1,
        choraEvalTerm_proof_irrel M d (var 0) _ hV0, hv1, hv0]
      rw [baseObj, baseObj, higherMem_base]

private theorem refFormAtomRHSF_eval (M : UniverseModel.{u})
    (trPred : HigherObj M.Carrier → HigherObj M.Carrier → Prop)
    (isMem : Bool) {d : ℕ}
    (i t₁ t₂ a E : ChoraTerm)
    (hi : WellScopedChoraTerm d i = true)
    (ht₁ : WellScopedChoraTerm d t₁ = true)
    (ht₂ : WellScopedChoraTerm d t₂ = true)
    (ha : WellScopedChoraTerm d a = true)
    (hE : WellScopedChoraTerm d E = true)
    (h : WellScopedChora d 1
      (refFormAtomRHSF isMem i t₁ t₂ a E) = true)
    (x : HigherObj M.Carrier) (env : Fin d → HigherObj M.Carrier)
    (cEnv : Fin 1 → MetaClass M.Carrier)
    (iv tc₁ tc₂ : ℕ) (av : M.Carrier) (Eobj : HigherObj M.Carrier)
    (hiv : ChoraEvalTerm M i hi x env =
      baseObj M (M.natEmbed iv))
    (htc₁ : ChoraEvalTerm M t₁ ht₁ x env =
      baseObj M (M.natEmbed tc₁))
    (htc₂ : ChoraEvalTerm M t₂ ht₂ x env =
      baseObj M (M.natEmbed tc₂))
    (hav : ChoraEvalTerm M a ha x env = baseObj M av)
    (hEobj : ChoraEvalTerm M E hE x env = Eobj) :
    ChoraEvalWith M trPred (refFormAtomRHSF isMem i t₁ t₂ a E)
        h x env cEnv ↔
      ∃ v₁ v₂ : M.Carrier,
        RefTermSatSem M (cEnv 0) iv tc₁ av v₁ Eobj ∧
        RefTermSatSem M (cEnv 0) iv tc₂ av v₂ Eobj ∧
        (if isMem then M.mem v₁ v₂ else v₁ = v₂) := by
  unfold refFormAtomRHSF at h ⊢
  have hEx1 := wf_existsF_body h
  have hEx2 := wf_existsF_body hEx1
  have hBase1 := wf_andF_left hEx2
  have hR1 := wf_andF_right hEx2
  have hBase0 := wf_andF_left hR1
  have hR2 := wf_andF_right hR1
  have hT1 := wf_andF_left hR2
  have hR3 := wf_andF_right hR2
  have hT2 := wf_andF_left hR3
  have hRel := wf_andF_right hR3
  have hV0 : WellScopedChoraTerm (d + 2) (var 0) = true :=
    wellScoped_var (d := d + 2) (by omega)
  have hV1 : WellScopedChoraTerm (d + 2) (var 1) = true :=
    wellScoped_var (d := d + 2) (k := 1) (by omega)
  have hBase10 : WellScopedChora (d + 2) 0 (baseF (var 1)) = true :=
    baseF_wellScoped hV1
  have hBase00 : WellScopedChora (d + 2) 0 (baseF (var 0)) = true :=
    baseF_wellScoped hV0
  rw [existsF_eval_canon M trPred _ h hEx1]
  simp only [existsF_eval_canon M trPred _ hEx1 hEx2,
    andF_eval_canon M trPred _ _ hEx2 hBase1 hR1,
    andF_eval_canon M trPred _ _ hR1 hBase0 hR2,
    andF_eval_canon M trPred _ _ hR2 hT1 hR3,
    andF_eval_canon M trPred _ _ hR3 hT2 hRel,
    choraEvalWith_cd_drop M trPred (baseF (var 1)) hBase10 hBase1 _ _ cEnv,
    choraEvalWith_cd_drop M trPred (baseF (var 0)) hBase00 hBase0 _ _ cEnv,
    baseF_eval M trPred (var 1) hBase10 hV1 _ _ _,
    baseF_eval M trPred (var 0) hBase00 hV0 _ _ _,
    choraEvalTerm_var_zero, choraEvalTerm_var_succ_auto]
  constructor
  · rintro ⟨y1, y2, hB1, hB0, hTS1, hTS2, hRelE⟩
    rcases exists_baseObj_of_zero hB1 with ⟨v1, rfl⟩
    rcases exists_baseObj_of_zero hB0 with ⟨v2, rfl⟩
    let env2 : Fin (d + 2) → HigherObj M.Carrier :=
      choraPushEnv (baseObj M v2) (choraPushEnv (baseObj M v1) env)
    have hi2 : ChoraEvalTerm M (liftTerm 2 i) (wellScoped_liftTerm 2 hi)
        x env2 = baseObj M (M.natEmbed iv) := by
      simpa [env2, choraEvalTerm_liftTerm_succ, choraEvalTerm_liftTerm_zero_auto,
        choraEvalTerm_proof_irrel M d i _ hi] using hiv
    have ht12 : ChoraEvalTerm M (liftTerm 2 t₁) (wellScoped_liftTerm 2 ht₁)
        x env2 = baseObj M (M.natEmbed tc₁) := by
      simpa [env2, choraEvalTerm_liftTerm_succ, choraEvalTerm_liftTerm_zero_auto,
        choraEvalTerm_proof_irrel M d t₁ _ ht₁] using htc₁
    have ht22 : ChoraEvalTerm M (liftTerm 2 t₂) (wellScoped_liftTerm 2 ht₂)
        x env2 = baseObj M (M.natEmbed tc₂) := by
      simpa [env2, choraEvalTerm_liftTerm_succ, choraEvalTerm_liftTerm_zero_auto,
        choraEvalTerm_proof_irrel M d t₂ _ ht₂] using htc₂
    have ha2 : ChoraEvalTerm M (liftTerm 2 a) (wellScoped_liftTerm 2 ha)
        x env2 = baseObj M av := by
      simpa [env2, choraEvalTerm_liftTerm_succ, choraEvalTerm_liftTerm_zero_auto,
        choraEvalTerm_proof_irrel M d a _ ha] using hav
    have hE2 : ChoraEvalTerm M (liftTerm 2 E) (wellScoped_liftTerm 2 hE)
        x env2 = Eobj := by
      simpa [env2, choraEvalTerm_liftTerm_succ, choraEvalTerm_liftTerm_zero_auto,
        choraEvalTerm_proof_irrel M d E _ hE] using hEobj
    have hVal1 : ChoraEvalTerm M (var 1) hV1 x env2 = baseObj M v1 := by
      simp [env2, choraEvalTerm_var_zero, choraEvalTerm_var_succ_auto]
    have hVal0 : ChoraEvalTerm M (var 0) hV0 x env2 = baseObj M v2 := by
      simp [env2, choraEvalTerm_var_zero]
    have hTS1' : RefTermSatSem M (cEnv 0) iv tc₁ av v1 Eobj := by
      have hh := (refTermSatF_eval_nat M trPred (liftTerm 2 i) (liftTerm 2 t₁)
        (liftTerm 2 a) (var 1) (liftTerm 2 E)
        (wellScoped_liftTerm 2 hi) (wellScoped_liftTerm 2 ht₁)
        (wellScoped_liftTerm 2 ha) hV1 (wellScoped_liftTerm 2 hE)
        hT1 x env2 cEnv iv tc₁ av v1 hi2 ht12 ha2 hVal1).1 hTS1
      rwa [hE2] at hh
    have hTS2' : RefTermSatSem M (cEnv 0) iv tc₂ av v2 Eobj := by
      have hh := (refTermSatF_eval_nat M trPred (liftTerm 2 i) (liftTerm 2 t₂)
        (liftTerm 2 a) (var 0) (liftTerm 2 E)
        (wellScoped_liftTerm 2 hi) (wellScoped_liftTerm 2 ht₂)
        (wellScoped_liftTerm 2 ha) hV0 (wellScoped_liftTerm 2 hE)
        hT2 x env2 cEnv iv tc₂ av v2 hi2 ht22 ha2 hVal0).1 hTS2
      rwa [hE2] at hh
    have hRel' := (refFormAtomRelVars_eval M trPred isMem hRel x env2 cEnv
      hV1 hV0 v1 v2 hVal1 hVal0).1 hRelE
    exact ⟨v1, v2, hTS1', hTS2', hRel'⟩
  · rintro ⟨v1, v2, hTS1, hTS2, hRel'⟩
    let env2 : Fin (d + 2) → HigherObj M.Carrier :=
      choraPushEnv (baseObj M v2) (choraPushEnv (baseObj M v1) env)
    have hi2 : ChoraEvalTerm M (liftTerm 2 i) (wellScoped_liftTerm 2 hi)
        x env2 = baseObj M (M.natEmbed iv) := by
      simpa [env2, choraEvalTerm_liftTerm_succ, choraEvalTerm_liftTerm_zero_auto,
        choraEvalTerm_proof_irrel M d i _ hi] using hiv
    have ht12 : ChoraEvalTerm M (liftTerm 2 t₁) (wellScoped_liftTerm 2 ht₁)
        x env2 = baseObj M (M.natEmbed tc₁) := by
      simpa [env2, choraEvalTerm_liftTerm_succ, choraEvalTerm_liftTerm_zero_auto,
        choraEvalTerm_proof_irrel M d t₁ _ ht₁] using htc₁
    have ht22 : ChoraEvalTerm M (liftTerm 2 t₂) (wellScoped_liftTerm 2 ht₂)
        x env2 = baseObj M (M.natEmbed tc₂) := by
      simpa [env2, choraEvalTerm_liftTerm_succ, choraEvalTerm_liftTerm_zero_auto,
        choraEvalTerm_proof_irrel M d t₂ _ ht₂] using htc₂
    have ha2 : ChoraEvalTerm M (liftTerm 2 a) (wellScoped_liftTerm 2 ha)
        x env2 = baseObj M av := by
      simpa [env2, choraEvalTerm_liftTerm_succ, choraEvalTerm_liftTerm_zero_auto,
        choraEvalTerm_proof_irrel M d a _ ha] using hav
    have hE2 : ChoraEvalTerm M (liftTerm 2 E) (wellScoped_liftTerm 2 hE)
        x env2 = Eobj := by
      simpa [env2, choraEvalTerm_liftTerm_succ, choraEvalTerm_liftTerm_zero_auto,
        choraEvalTerm_proof_irrel M d E _ hE] using hEobj
    have hVal1 : ChoraEvalTerm M (var 1) hV1 x env2 = baseObj M v1 := by
      simp [env2, choraEvalTerm_var_zero, choraEvalTerm_var_succ_auto]
    have hVal0 : ChoraEvalTerm M (var 0) hV0 x env2 = baseObj M v2 := by
      simp [env2, choraEvalTerm_var_zero]
    refine ⟨baseObj M v1, baseObj M v2, rfl, rfl, ?_, ?_, ?_⟩
    · have hTS1L : RefTermSatSem M (cEnv 0) iv tc₁ av v1
          (ChoraEvalTerm M (liftTerm 2 E) (wellScoped_liftTerm 2 hE) x env2) := by
        rw [hE2]
        exact hTS1
      exact (refTermSatF_eval_nat M trPred (liftTerm 2 i) (liftTerm 2 t₁)
        (liftTerm 2 a) (var 1) (liftTerm 2 E)
        (wellScoped_liftTerm 2 hi) (wellScoped_liftTerm 2 ht₁)
        (wellScoped_liftTerm 2 ha) hV1 (wellScoped_liftTerm 2 hE)
        hT1 x env2 cEnv iv tc₁ av v1 hi2 ht12 ha2 hVal1).2 hTS1L
    · have hTS2L : RefTermSatSem M (cEnv 0) iv tc₂ av v2
          (ChoraEvalTerm M (liftTerm 2 E) (wellScoped_liftTerm 2 hE) x env2) := by
        rw [hE2]
        exact hTS2
      exact (refTermSatF_eval_nat M trPred (liftTerm 2 i) (liftTerm 2 t₂)
        (liftTerm 2 a) (var 0) (liftTerm 2 E)
        (wellScoped_liftTerm 2 hi) (wellScoped_liftTerm 2 ht₂)
        (wellScoped_liftTerm 2 ha) hV0 (wellScoped_liftTerm 2 hE)
        hT2 x env2 cEnv iv tc₂ av v2 hi2 ht22 ha2 hVal0).2 hTS2L
    · exact (refFormAtomRelVars_eval M trPred isMem hRel x env2 cEnv
        hV1 hV0 v1 v2 hVal1 hVal0).2 hRel'

private theorem refFormQRHSF_eval (M : UniverseModel.{u})
    (trPred : HigherObj M.Carrier → HigherObj M.Carrier → Prop)
    {d : ℕ} (i u E a fc : ChoraTerm)
    (hi : WellScopedChoraTerm d i = true)
    (hu : WellScopedChoraTerm d u = true)
    (hE : WellScopedChoraTerm d E = true)
    (ha : WellScopedChoraTerm d a = true)
    (hfc : WellScopedChoraTerm d fc = true)
    (h : WellScopedChora d 1 (refFormQRHSF i u E a fc) = true)
    (x : HigherObj M.Carrier) (env : Fin d → HigherObj M.Carrier)
    (cEnv : Fin 1 → MetaClass M.Carrier)
    (iv fcV : ℕ) (av : M.Carrier) (U : M.Carrier)
    (hiv : ChoraEvalTerm M i hi x env = baseObj M (M.natEmbed iv))
    (hfcv : ChoraEvalTerm M fc hfc x env = baseObj M (M.natEmbed fcV))
    (hav : ChoraEvalTerm M a ha x env = baseObj M av)
    (huEq : ChoraEvalTerm M u hu x env = baseObj M U) :
    ChoraEvalWith M trPred (refFormQRHSF i u E a fc) h x env cEnv ↔
      ∃ y : M.Carrier, ∃ E' : HigherObj M.Carrier,
        M.mem y U ∧ E'.1 = 1 ∧
          IsLayer12Like M E' ∧
          EnvPushSem M (ChoraEvalTerm M E hE x env) y E' ∧
          RefFormSatSem M (cEnv 0) iv fcV av E' := by
  unfold refFormQRHSF at h ⊢
  have hEx1 := wf_existsF_body h
  have hEx2 := wf_existsF_body hEx1
  have hBase := wf_andF_left hEx2
  have hR1 := wf_andF_right hEx2
  have hMem := wf_andF_left hR1
  have hR2 := wf_andF_right hR1
  have hBlk := wf_andF_left hR2
  have hR3 := wf_andF_right hR2
  have hLay := wf_andF_left hR3
  have hR4 := wf_andF_right hR3
  have hPush := wf_andF_left hR4
  have hF := wf_andF_right hR4
  have h9_0 : WellScopedChoraTerm (d + 2) (var 0) = true :=
    wellScoped_var (d := d + 2) (by omega)
  have h9_1 : WellScopedChoraTerm (d + 2) (var 1) = true :=
    wellScoped_var (d := d + 2) (k := 1) (by omega)
  have hBase0 := baseF_wellScoped h9_1
  have hMem0 := memF_wellScoped (cd := 0) h9_1 (wellScoped_liftTerm 2 hu)
  have hBlk0 := isBlock1F_wellScoped h9_0
  have hLay0 := isLayer12LikeF_wellScoped h9_0
  have hPush0 := envPushF_wellScoped (wellScoped_liftTerm 2 hE) h9_1 h9_0
  have hF0 := refFormSatF_wellScoped (wellScoped_liftTerm 2 hi)
    (wellScoped_liftTerm 2 hfc) (wellScoped_liftTerm 2 ha) h9_0
  rw [existsF_eval_canon M trPred _ h hEx1]
  simp only [existsF_eval_canon M trPred _ hEx1 hEx2,
    andF_eval_canon M trPred _ _ hEx2 hBase hR1,
    andF_eval_canon M trPred _ _ hR1 hMem hR2,
    andF_eval_canon M trPred _ _ hR2 hBlk hR3,
    andF_eval_canon M trPred _ _ hR3 hLay hR4,
    andF_eval_canon M trPred _ _ hR4 hPush hF,
    choraEvalWith_cd_drop M trPred (baseF (var 1)) hBase0 hBase _ _ cEnv,
    choraEvalWith_cd_drop M trPred (.m (var 1) (liftTerm 2 u)) hMem0 hMem _ _ cEnv,
    choraEvalWith_cd_drop M trPred (isBlock1F (var 0)) hBlk0 hBlk _ _ cEnv,
    choraEvalWith_cd_drop M trPred (isLayer12LikeF (var 0)) hLay0 hLay _ _ cEnv,
    choraEvalWith_cd_drop M trPred
      (envPushF (liftTerm 2 E) (var 1) (var 0)) hPush0 hPush _ _ cEnv,
    baseF_eval M trPred (var 1) hBase0 h9_1 _ _ _,
    isBlock1F_eval M trPred (var 0) h9_0 hBlk0 _ _ _,
    isLayer12LikeF_eval M trPred (var 0) h9_0 hLay0 _ _ _,
    envPushF_eval M trPred (liftTerm 2 E) (var 1) (var 0)
      (wellScoped_liftTerm 2 hE) h9_1 h9_0 hPush0 _ _ _,
    choraEvalTerm_var_zero, choraEvalTerm_var_succ_auto,
    choraEvalTerm_liftTerm_succ, choraEvalTerm_liftTerm_zero_auto]
  constructor
  · rintro ⟨y, E', hBaseE, hMemE, hBlkE, hLayE, hPushE, hFE⟩
    rcases exists_baseObj_of_zero hBaseE with ⟨yc, rfl⟩
    let env2 : Fin (d + 2) → HigherObj M.Carrier :=
      choraPushEnv E' (choraPushEnv (baseObj M yc) env)
    have hu2 : ChoraEvalTerm M (liftTerm 2 u) (wellScoped_liftTerm 2 hu)
        x env2 = baseObj M U := by
      simpa [env2, choraEvalTerm_liftTerm_succ, choraEvalTerm_liftTerm_zero_auto,
        choraEvalTerm_proof_irrel M d u _ hu] using huEq
    have hVar1 : ChoraEvalTerm M (var 1) h9_1 x env2 = baseObj M yc := by
      simp [env2, choraEvalTerm_var_zero, choraEvalTerm_var_succ_auto]
    have hVar0 : ChoraEvalTerm M (var 0) h9_0 x env2 = E' := by
      simp [env2, choraEvalTerm_var_zero]
    have hmem : M.mem yc U := by
      have hm : higherMem M
          (ChoraEvalTerm M (var 1) h9_1 x env2)
          (ChoraEvalTerm M (liftTerm 2 u) (wellScoped_liftTerm 2 hu) x env2) := hMemE
      rw [hVar1, hu2, baseObj, baseObj, higherMem_base] at hm
      exact hm
    have hE'1 : E'.1 = 1 := by simpa [hVar0] using hBlkE
    have hLay' : IsLayer12Like M E' := by simpa [hVar0] using hLayE
    rcases hPushE with ⟨yv, hyv, hpush⟩
    have hyvEq : yv = yc :=
      (baseObj_injective M hyv).symm
    have hEshift : ChoraEvalTerm M (liftTerm 2 E) (wellScoped_liftTerm 2 hE)
        x env2 = ChoraEvalTerm M E hE x env := by
      simp [env2, choraEvalTerm_liftTerm_succ, choraEvalTerm_liftTerm_zero_auto,
        choraEvalTerm_proof_irrel M d E _ hE]
    have hpush' : EnvPushSem M (ChoraEvalTerm M E hE x env) yc E' := by
      rw [hyvEq] at hpush
      simpa [hEshift] using hpush
    have hi2 : ChoraEvalTerm M (liftTerm 2 i) (wellScoped_liftTerm 2 hi)
        x env2 = baseObj M (M.natEmbed iv) := by
      simpa [env2, choraEvalTerm_liftTerm_succ, choraEvalTerm_liftTerm_zero_auto,
        choraEvalTerm_proof_irrel M d i _ hi] using hiv
    have hfc2 : ChoraEvalTerm M (liftTerm 2 fc) (wellScoped_liftTerm 2 hfc)
        x env2 = baseObj M (M.natEmbed fcV) := by
      simpa [env2, choraEvalTerm_liftTerm_succ, choraEvalTerm_liftTerm_zero_auto,
        choraEvalTerm_proof_irrel M d fc _ hfc] using hfcv
    have ha2 : ChoraEvalTerm M (liftTerm 2 a) (wellScoped_liftTerm 2 ha)
        x env2 = baseObj M av := by
      simpa [env2, choraEvalTerm_liftTerm_succ, choraEvalTerm_liftTerm_zero_auto,
        choraEvalTerm_proof_irrel M d a _ ha] using hav
    have hSem : RefFormSatSem M (cEnv 0) iv fcV av E' := by
      have h := (refFormSatF_eval_nat M trPred (liftTerm 2 i) (liftTerm 2 fc)
        (liftTerm 2 a) (var 0) (wellScoped_liftTerm 2 hi)
        (wellScoped_liftTerm 2 hfc) (wellScoped_liftTerm 2 ha) h9_0 hF
        x env2 cEnv iv fcV av hi2 hfc2 ha2).1 hFE
      rwa [hVar0] at h
    exact ⟨yc, E', hmem, hE'1, hLay', hpush', hSem⟩
  · rintro ⟨yc, E', hmem, hE'1, hLay', hpush, hSem⟩
    let env2 : Fin (d + 2) → HigherObj M.Carrier :=
      choraPushEnv E' (choraPushEnv (baseObj M yc) env)
    have hVar1 : ChoraEvalTerm M (var 1) h9_1 x env2 = baseObj M yc := by
      simp [env2, choraEvalTerm_var_zero, choraEvalTerm_var_succ_auto]
    have hVar0 : ChoraEvalTerm M (var 0) h9_0 x env2 = E' := by
      simp [env2, choraEvalTerm_var_zero]
    have hu2 : ChoraEvalTerm M (liftTerm 2 u) (wellScoped_liftTerm 2 hu)
        x env2 = baseObj M U := by
      simpa [env2, choraEvalTerm_liftTerm_succ, choraEvalTerm_liftTerm_zero_auto,
        choraEvalTerm_proof_irrel M d u _ hu] using huEq
    have hEshift : ChoraEvalTerm M (liftTerm 2 E) (wellScoped_liftTerm 2 hE)
        x env2 = ChoraEvalTerm M E hE x env := by
      simp [env2, choraEvalTerm_liftTerm_succ, choraEvalTerm_liftTerm_zero_auto,
        choraEvalTerm_proof_irrel M d E _ hE]
    have hi2 : ChoraEvalTerm M (liftTerm 2 i) (wellScoped_liftTerm 2 hi)
        x env2 = baseObj M (M.natEmbed iv) := by
      simpa [env2, choraEvalTerm_liftTerm_succ, choraEvalTerm_liftTerm_zero_auto,
        choraEvalTerm_proof_irrel M d i _ hi] using hiv
    have hfc2 : ChoraEvalTerm M (liftTerm 2 fc) (wellScoped_liftTerm 2 hfc)
        x env2 = baseObj M (M.natEmbed fcV) := by
      simpa [env2, choraEvalTerm_liftTerm_succ, choraEvalTerm_liftTerm_zero_auto,
        choraEvalTerm_proof_irrel M d fc _ hfc] using hfcv
    have ha2 : ChoraEvalTerm M (liftTerm 2 a) (wellScoped_liftTerm 2 ha)
        x env2 = baseObj M av := by
      simpa [env2, choraEvalTerm_liftTerm_succ, choraEvalTerm_liftTerm_zero_auto,
        choraEvalTerm_proof_irrel M d a _ ha] using hav
    refine ⟨baseObj M yc, E', rfl, ?_, hE'1, hLay', ?_, ?_⟩
    · change higherMem M
          (ChoraEvalTerm M (var 1) h9_1 x env2)
          (ChoraEvalTerm M (liftTerm 2 u) (wellScoped_liftTerm 2 hu) x env2)
      rw [hVar1, hu2, baseObj, baseObj, higherMem_base]
      exact hmem
    · refine ⟨yc, ?_, ?_⟩
      · simp [hVar1]
      · simpa [hVar0, hEshift] using hpush
    · have hSem' : RefFormSatSem M (cEnv 0) iv fcV av
          (ChoraEvalTerm M (var 0) h9_0 x env2) := by
        rwa [hVar0]
      exact (refFormSatF_eval_nat M trPred (liftTerm 2 i) (liftTerm 2 fc)
        (liftTerm 2 a) (var 0) (wellScoped_liftTerm 2 hi)
        (wellScoped_liftTerm 2 hfc) (wellScoped_liftTerm 2 ha) h9_0 hF
        x env2 cEnv iv fcV av hi2 hfc2 ha2).2 hSem'

private theorem refSatFormAtomClauseF_eval_raw (M : LNGNAdmissibleModel.{u})
    (hM : CoherentLNGNModel M)
    (trPred : HigherObj M.Carrier → HigherObj M.Carrier → Prop)
    (isMem : Bool)
    (h : WellScopedChora 0 1 (refSatFormAtomClauseF isMem) = true)
    (x : HigherObj M.Carrier) (cEnv : Fin 1 → MetaClass M.Carrier) :
    ChoraEvalWith M.toUniverseModel trPred (refSatFormAtomClauseF isMem)
        h x Fin.elim0 cEnv ↔
      (∀ (iv d : ℕ) (t₁ t₂ : LNGNTerm) (a : M.Carrier)
          (E : HigherObj M.Carrier),
        WellScopedTerm d t₁ = true → WellScopedTerm d t₂ = true →
        refGuard M iv d a E →
          (RefFormSatSem M.toUniverseModel (cEnv 0) iv
              (1 + Nat.pair (if isMem then 1 else 0)
                (Nat.pair (lngnAstTerm t₁) (lngnAstTerm t₂))) a E ↔
            ∃ v₁ v₂ : M.Carrier,
              RefTermSatSem M.toUniverseModel (cEnv 0) iv
                (lngnAstTerm t₁) a v₁ E ∧
              RefTermSatSem M.toUniverseModel (cEnv 0) iv
                (lngnAstTerm t₂) a v₂ E ∧
              (if isMem then M.mem v₁ v₂ else v₁ = v₂))) := by
  unfold refSatFormAtomClauseF at h ⊢
  have h1 := wf_forallF_body h
  have h2 := wf_forallF_body h1
  have h3 := wf_forallF_body h2
  have h4 := wf_forallF_body h3
  have h5 := wf_forallF_body h4
  have h6 := wf_forallF_body h5
  have h7 := wf_forallF_body h6
  have h8 := wf_forallF_body h7
  have hAnt := wf_impF_left h8
  have hCons := wf_impF_right h8
  have hGuard := wf_andF_left hAnt
  have hTag := wf_andF_right hAnt
  have hW1 := wf_andF_left hTag
  have hTagRest := wf_andF_right hTag
  have hW2 := wf_andF_left hTagRest
  have hPair := wf_andF_right hTagRest
  have hTL := wf_iffF_left hCons
  have hTR := wf_iffF_right hCons
  rw [forallF_eval_canon M.toUniverseModel trPred _ h h1]
  simp only [forallF_eval_canon M.toUniverseModel trPred _ h1 h2]
  simp only [forallF_eval_canon M.toUniverseModel trPred _ h2 h3]
  simp only [forallF_eval_canon M.toUniverseModel trPred _ h3 h4]
  simp only [forallF_eval_canon M.toUniverseModel trPred _ h4 h5]
  simp only [forallF_eval_canon M.toUniverseModel trPred _ h5 h6]
  simp only [forallF_eval_canon M.toUniverseModel trPred _ h6 h7]
  simp only [forallF_eval_canon M.toUniverseModel trPred _ h7 h8]
  simp only [impF_eval_canon M.toUniverseModel trPred _ _ h8 hAnt hCons,
    andF_eval_canon M.toUniverseModel trPred _ _ hAnt hGuard hTag,
    andF_eval_canon M.toUniverseModel trPred _ _ hTag hW1 hTagRest,
    andF_eval_canon M.toUniverseModel trPred _ _ hTagRest hW2 hPair,
    iffF_eval_canon M.toUniverseModel trPred _ _ hCons hTL hTR]
  constructor
  · intro H iv d t₁ t₂ a E hws₁ hws₂ hg
    rcases hg with ⟨hE, hL, hIn, haU⟩
    let tag := if isMem then 1 else 0
    let t1v := lngnAstTerm t₁
    let t2v := lngnAstTerm t₂
    let fcv := 1 + Nat.pair tag (Nat.pair t1v t2v)
    let iObj : HigherObj M.Carrier := baseObj M.toUniverseModel (M.natEmbed iv)
    let uObj : HigherObj M.Carrier := baseObj M.toUniverseModel (refU M iv)
    let dObj : HigherObj M.Carrier := baseObj M.toUniverseModel (M.natEmbed d)
    let aObj : HigherObj M.Carrier := baseObj M.toUniverseModel a
    let t1Obj : HigherObj M.Carrier := baseObj M.toUniverseModel (M.natEmbed t1v)
    let t2Obj : HigherObj M.Carrier := baseObj M.toUniverseModel (M.natEmbed t2v)
    let fcObj : HigherObj M.Carrier := baseObj M.toUniverseModel (M.natEmbed fcv)
    let env8 : Fin 8 → HigherObj M.Carrier :=
      choraPushEnv fcObj (choraPushEnv t2Obj (choraPushEnv t1Obj
        (choraPushEnv aObj (choraPushEnv dObj (choraPushEnv E
          (choraPushEnv uObj (choraPushEnv iObj Fin.elim0)))))))
    have hV0 : WellScopedChoraTerm 8 (var 0) = true := wellScoped_var (d := 8) (by omega)
    have hV1 : WellScopedChoraTerm 8 (var 1) = true := wellScoped_var (d := 8) (k := 1) (by omega)
    have hV2 : WellScopedChoraTerm 8 (var 2) = true := wellScoped_var (d := 8) (k := 2) (by omega)
    have hV3 : WellScopedChoraTerm 8 (var 3) = true := wellScoped_var (d := 8) (k := 3) (by omega)
    have hV4 : WellScopedChoraTerm 8 (var 4) = true := wellScoped_var (d := 8) (k := 4) (by omega)
    have hV5 : WellScopedChoraTerm 8 (var 5) = true := wellScoped_var (d := 8) (k := 5) (by omega)
    have hV6 : WellScopedChoraTerm 8 (var 6) = true := wellScoped_var (d := 8) (k := 6) (by omega)
    have hV7 : WellScopedChoraTerm 8 (var 7) = true := wellScoped_var (d := 8) (k := 7) (by omega)
    have e0 : ChoraEvalTerm M.toUniverseModel (var 0) hV0 x env8 = fcObj := by
      simp [env8, fcObj, choraEvalTerm_var_zero]
    have e1 : ChoraEvalTerm M.toUniverseModel (var 1) hV1 x env8 = t2Obj := by
      simp [env8, t2Obj, choraEvalTerm_var_zero, choraEvalTerm_var_succ_auto]
    have e2 : ChoraEvalTerm M.toUniverseModel (var 2) hV2 x env8 = t1Obj := by
      simp [env8, t1Obj, choraEvalTerm_var_zero, choraEvalTerm_var_succ_auto]
    have e3 : ChoraEvalTerm M.toUniverseModel (var 3) hV3 x env8 = aObj := by
      simp [env8, aObj, choraEvalTerm_var_zero, choraEvalTerm_var_succ_auto]
    have e4 : ChoraEvalTerm M.toUniverseModel (var 4) hV4 x env8 = dObj := by
      simp [env8, dObj, choraEvalTerm_var_zero, choraEvalTerm_var_succ_auto]
    have e5 : ChoraEvalTerm M.toUniverseModel (var 5) hV5 x env8 = E := by
      simp [env8, choraEvalTerm_var_zero, choraEvalTerm_var_succ_auto]
    have e6 : ChoraEvalTerm M.toUniverseModel (var 6) hV6 x env8 = uObj := by
      simp [env8, uObj, choraEvalTerm_var_zero, choraEvalTerm_var_succ_auto]
    have e7 : ChoraEvalTerm M.toUniverseModel (var 7) hV7 x env8 = iObj := by
      simp [env8, iObj, choraEvalTerm_var_zero, choraEvalTerm_var_succ_auto]
    have hGuard0 : WellScopedChora 8 0
        (refFormGuardF (var 7) (var 6) (var 5) (var 4) (var 3)) = true :=
      refFormGuardF_wellScoped hV7 hV6 hV5 hV4 hV3
    have hGuardEval : ChoraEvalWith M.toUniverseModel trPred
        (refFormGuardF (var 7) (var 6) (var 5) (var 4) (var 3))
        hGuard x env8 cEnv := by
      apply (choraEvalWith_cd_drop M.toUniverseModel trPred _ hGuard0 hGuard
        x env8 cEnv).2
      apply (refFormGuardF_eval M hM trPred
        (var 7) (var 6) (var 5) (var 4) (var 3)
        hV7 hV6 hV5 hV4 hV3 hGuard0 x env8 Fin.elim0
        iv d a E
        (by simpa [iObj] using e7) e5
        (by simpa [dObj] using e4) (by simpa [aObj] using e3)).2
      refine ⟨?_, ?_, ?_⟩
      · simpa [uObj] using e6
      · simpa [e5] using hIn
      · simpa [aObj] using haU
    have hW1_0 : WellScopedChora 8 0
        (wLngnTermAtF (var 2) (var 4)) = true :=
      wLngnTermAtF_wellScoped hV2 hV4
    have hW1Eval : ChoraEvalWith M.toUniverseModel trPred
        (wLngnTermAtF (var 2) (var 4)) hW1 x env8 cEnv := by
      apply (choraEvalWith_cd_drop M.toUniverseModel trPred
        (wLngnTermAtF (var 2) (var 4)) hW1_0 hW1 x env8 cEnv).2
      rw [wLngnTermAtF_eval M.toUniverseModel trPred (var 2) (var 4)
        hV2 hV4 hW1_0 x env8 Fin.elim0]
      exact ⟨t1v, d, by simpa [t1Obj] using e2, by simpa [dObj] using e4,
        t₁, hws₁, rfl⟩
    have hW2_0 : WellScopedChora 8 0
        (wLngnTermAtF (var 1) (var 4)) = true :=
      wLngnTermAtF_wellScoped hV1 hV4
    have hW2Eval : ChoraEvalWith M.toUniverseModel trPred
        (wLngnTermAtF (var 1) (var 4)) hW2 x env8 cEnv := by
      apply (choraEvalWith_cd_drop M.toUniverseModel trPred
        (wLngnTermAtF (var 1) (var 4)) hW2_0 hW2 x env8 cEnv).2
      rw [wLngnTermAtF_eval M.toUniverseModel trPred (var 1) (var 4)
        hV1 hV4 hW2_0 x env8 Fin.elim0]
      exact ⟨t2v, d, by simpa [t2Obj] using e1, by simpa [dObj] using e4,
        t₂, hws₂, rfl⟩
    have hPair_0 : WellScopedChora 8 0
        (lngnTagPairF tag (var 2) (var 1) (var 0)) = true :=
      lngnTagPairF_wellScoped (tag := tag) hV2 hV1 hV0
    have hPairEval : ChoraEvalWith M.toUniverseModel trPred
        (lngnTagPairF tag (var 2) (var 1) (var 0)) hPair x env8 cEnv := by
      apply (choraEvalWith_cd_drop M.toUniverseModel trPred
        (lngnTagPairF tag (var 2) (var 1) (var 0)) hPair_0 hPair x env8 cEnv).2
      rw [lngnTagPairF_eval M.toUniverseModel trPred tag (var 2) (var 1) (var 0)
        hV2 hV1 hV0 hPair_0 x env8 Fin.elim0]
      exact ⟨t1v, t2v, fcv,
        by simpa [t1Obj] using e2, by simpa [t2Obj] using e1,
        by simpa [fcObj] using e0, rfl⟩
    have hInner := H iObj uObj E dObj aObj t1Obj t2Obj fcObj
      ⟨hGuardEval, hW1Eval, hW2Eval, hPairEval⟩
    have hSat : ChoraEvalWith M.toUniverseModel trPred
        (refFormSatF (var 7) (var 0) (var 3) (var 5))
        hTL x env8 cEnv ↔
        RefFormSatSem M.toUniverseModel (cEnv 0) iv fcv a E := by
      have hh := refFormSatF_eval_nat M.toUniverseModel trPred
        (var 7) (var 0) (var 3) (var 5) hV7 hV0 hV3 hV5 hTL
        x env8 cEnv iv fcv a
        (by simpa [iObj] using e7) (by simpa [fcObj] using e0)
        (by simpa [aObj] using e3)
      rwa [e5] at hh
    have hRHS := refFormAtomRHSF_eval M.toUniverseModel trPred isMem
      (var 7) (var 2) (var 1) (var 3) (var 5)
      hV7 hV2 hV1 hV3 hV5 hTR x env8 cEnv iv t1v t2v a E
      (by simpa [iObj] using e7) (by simpa [t1Obj] using e2)
      (by simpa [t2Obj] using e1) (by simpa [aObj] using e3) e5
    exact hSat.symm.trans (hInner.trans hRHS)
  · intro Hsem iObj uObj EObj dObj aObj t1Obj t2Obj fcObj hAntEval
    rcases hAntEval with ⟨hGuardEval, hW1Eval, hW2Eval, hPairEval⟩
    let tag := if isMem then 1 else 0
    let env8 : Fin 8 → HigherObj M.Carrier :=
      choraPushEnv fcObj (choraPushEnv t2Obj (choraPushEnv t1Obj
        (choraPushEnv aObj (choraPushEnv dObj (choraPushEnv EObj
          (choraPushEnv uObj (choraPushEnv iObj Fin.elim0)))))))
    have hV0 : WellScopedChoraTerm 8 (var 0) = true := wellScoped_var (d := 8) (by omega)
    have hV1 : WellScopedChoraTerm 8 (var 1) = true := wellScoped_var (d := 8) (k := 1) (by omega)
    have hV2 : WellScopedChoraTerm 8 (var 2) = true := wellScoped_var (d := 8) (k := 2) (by omega)
    have hV3 : WellScopedChoraTerm 8 (var 3) = true := wellScoped_var (d := 8) (k := 3) (by omega)
    have hV4 : WellScopedChoraTerm 8 (var 4) = true := wellScoped_var (d := 8) (k := 4) (by omega)
    have hV5 : WellScopedChoraTerm 8 (var 5) = true := wellScoped_var (d := 8) (k := 5) (by omega)
    have hV6 : WellScopedChoraTerm 8 (var 6) = true := wellScoped_var (d := 8) (k := 6) (by omega)
    have hV7 : WellScopedChoraTerm 8 (var 7) = true := wellScoped_var (d := 8) (k := 7) (by omega)
    have hGuard0 : WellScopedChora 8 0
        (refFormGuardF (var 7) (var 6) (var 5) (var 4) (var 3)) = true :=
      refFormGuardF_wellScoped hV7 hV6 hV5 hV4 hV3
    have hGV0 : ChoraEvalWith M.toUniverseModel trPred
        (refFormGuardF (var 7) (var 6) (var 5) (var 4) (var 3))
        hGuard0 x env8 Fin.elim0 :=
      (choraEvalWith_cd_drop M.toUniverseModel trPred
        (refFormGuardF (var 7) (var 6) (var 5) (var 4) (var 3))
        hGuard0 hGuard x env8 cEnv).1 hGuardEval
    rcases (refFormGuardF_eval_exists M hM trPred
      (var 7) (var 6) (var 5) (var 4) (var 3)
      hV7 hV6 hV5 hV4 hV3 hGuard0 x env8 Fin.elim0).1 hGV0 with
      ⟨iv, av, hiv, huEq, dv, hdv, hav, hIS, hmem⟩
    have e5b : ChoraEvalTerm M.toUniverseModel (var 5) hV5 x env8 = EObj := by
      simp [env8, choraEvalTerm_var_zero, choraEvalTerm_var_succ_auto]
    have hW1_0 : WellScopedChora 8 0
        (wLngnTermAtF (var 2) (var 4)) = true :=
      wLngnTermAtF_wellScoped hV2 hV4
    have hW1Eval0 : ChoraEvalWith M.toUniverseModel trPred
        (wLngnTermAtF (var 2) (var 4)) hW1_0 x env8 Fin.elim0 :=
      (choraEvalWith_cd_drop M.toUniverseModel trPred
        (wLngnTermAtF (var 2) (var 4)) hW1_0 hW1 x env8 cEnv).1 hW1Eval
    rcases (wLngnTermAtF_eval M.toUniverseModel trPred (var 2) (var 4)
      hV2 hV4 hW1_0 x env8 Fin.elim0).1 hW1Eval0 with
      ⟨tv1, dv1, he1, heD1, s1, hws1, hcode1⟩
    have dv1eq : dv1 = dv :=
      M.natEmbed_inj (baseObj_injective M.toUniverseModel (heD1.symm.trans hdv))
    subst dv1
    have hW2_0 : WellScopedChora 8 0
        (wLngnTermAtF (var 1) (var 4)) = true :=
      wLngnTermAtF_wellScoped hV1 hV4
    have hW2Eval0 : ChoraEvalWith M.toUniverseModel trPred
        (wLngnTermAtF (var 1) (var 4)) hW2_0 x env8 Fin.elim0 :=
      (choraEvalWith_cd_drop M.toUniverseModel trPred
        (wLngnTermAtF (var 1) (var 4)) hW2_0 hW2 x env8 cEnv).1 hW2Eval
    rcases (wLngnTermAtF_eval M.toUniverseModel trPred (var 1) (var 4)
      hV1 hV4 hW2_0 x env8 Fin.elim0).1 hW2Eval0 with
      ⟨tv2, dv2, he2, heD2, s2, hws2, hcode2⟩
    have dv2eq : dv2 = dv :=
      M.natEmbed_inj (baseObj_injective M.toUniverseModel (heD2.symm.trans hdv))
    subst dv2
    have hPair_0 : WellScopedChora 8 0
        (lngnTagPairF tag (var 2) (var 1) (var 0)) = true :=
      lngnTagPairF_wellScoped (tag := tag) hV2 hV1 hV0
    have hPairEval0 : ChoraEvalWith M.toUniverseModel trPred
        (lngnTagPairF tag (var 2) (var 1) (var 0)) hPair_0 x env8 Fin.elim0 :=
      (choraEvalWith_cd_drop M.toUniverseModel trPred
        (lngnTagPairF tag (var 2) (var 1) (var 0)) hPair_0 hPair
        x env8 cEnv).1 hPairEval
    rcases (lngnTagPairF_eval M.toUniverseModel trPred tag (var 2) (var 1) (var 0)
      hV2 hV1 hV0 hPair_0 x env8 Fin.elim0).1 hPairEval0 with
      ⟨a1, a2, rv, ha1, ha2, ha0, hrel⟩
    have ha1eq : a1 = tv1 :=
      M.natEmbed_inj (baseObj_injective M.toUniverseModel (ha1.symm.trans he1))
    have ha2eq : a2 = tv2 :=
      M.natEmbed_inj (baseObj_injective M.toUniverseModel (ha2.symm.trans he2))
    subst a1
    subst a2
    have hSat : ChoraEvalWith M.toUniverseModel trPred
        (refFormSatF (var 7) (var 0) (var 3) (var 5))
        hTL x env8 cEnv ↔
        RefFormSatSem M.toUniverseModel (cEnv 0) iv rv av EObj := by
      have hh := refFormSatF_eval_nat M.toUniverseModel trPred
        (var 7) (var 0) (var 3) (var 5) hV7 hV0 hV3 hV5 hTL
        x env8 cEnv iv rv av hiv ha0 hav
      rwa [e5b] at hh
    have hRHS := refFormAtomRHSF_eval M.toUniverseModel trPred isMem
      (var 7) (var 2) (var 1) (var 3) (var 5)
      hV7 hV2 hV1 hV3 hV5 hTR x env8 cEnv iv tv1 tv2 av EObj
      hiv he1 he2 hav e5b
    have hg : refGuard M iv dv av EObj :=
      ⟨hIS.1.1, hIS.1.2.1, hIS, hmem⟩
    have hsem := Hsem iv dv s1 s2 av EObj hws1 hws2 hg
    have hcodeR : rv = 1 + Nat.pair tag
        (Nat.pair (lngnAstTerm s1) (lngnAstTerm s2)) := by
      rw [hrel, hcode1, hcode2]
    have hsem' : RefFormSatSem M.toUniverseModel (cEnv 0) iv rv av EObj ↔
        ∃ v₁ v₂ : M.Carrier,
          RefTermSatSem M.toUniverseModel (cEnv 0) iv tv1 av v₁ EObj ∧
          RefTermSatSem M.toUniverseModel (cEnv 0) iv tv2 av v₂ EObj ∧
          (if isMem then M.mem v₁ v₂ else v₁ = v₂) := by
      rw [← hcodeR] at hsem
      rw [← hcode1, ← hcode2] at hsem
      exact hsem
    exact hSat.trans (hsem'.trans hRHS.symm)

private theorem refSatFormNClauseF_eval_raw (M : LNGNAdmissibleModel.{u})
    (hM : CoherentLNGNModel M)
    (trPred : HigherObj M.Carrier → HigherObj M.Carrier → Prop)
    (h : WellScopedChora 0 1 refSatFormNClauseF = true)
    (x : HigherObj M.Carrier) (cEnv : Fin 1 → MetaClass M.Carrier) :
    ChoraEvalWith M.toUniverseModel trPred refSatFormNClauseF
        h x Fin.elim0 cEnv ↔
      (∀ (iv d : ℕ) (φ : LNGNFormula) (a : M.Carrier) (E : HigherObj M.Carrier),
        WellScoped d φ = true → refGuard M iv d a E →
          (RefFormSatSem M.toUniverseModel (cEnv 0) iv
              (1 + Nat.pair 2 (lngnAst φ)) a E ↔
            ¬ RefFormSatSem M.toUniverseModel (cEnv 0) iv
              (lngnAst φ) a E)) := by
  unfold refSatFormNClauseF at h ⊢
  have h1 := wf_forallF_body h
  have h2 := wf_forallF_body h1
  have h3 := wf_forallF_body h2
  have h4 := wf_forallF_body h3
  have h5 := wf_forallF_body h4
  have h6 := wf_forallF_body h5
  have h7 := wf_forallF_body h6
  have hAnt := wf_impF_left h7
  have hCons := wf_impF_right h7
  have hGuard := wf_andF_left hAnt
  have hTag := wf_andF_right hAnt
  have hW := wf_andF_left hTag
  have hTagRest := wf_andF_right hTag
  have hTagged := hTagRest
  have hTL := wf_iffF_left hCons
  have hTR := wf_iffF_right hCons
  rw [forallF_eval_canon M.toUniverseModel trPred _ h h1]
  simp only [forallF_eval_canon M.toUniverseModel trPred _ h1 h2]
  simp only [forallF_eval_canon M.toUniverseModel trPred _ h2 h3]
  simp only [forallF_eval_canon M.toUniverseModel trPred _ h3 h4]
  simp only [forallF_eval_canon M.toUniverseModel trPred _ h4 h5]
  simp only [forallF_eval_canon M.toUniverseModel trPred _ h5 h6]
  simp only [forallF_eval_canon M.toUniverseModel trPred _ h6 h7]
  simp only [impF_eval_canon M.toUniverseModel trPred _ _ h7 hAnt hCons,
    andF_eval_canon M.toUniverseModel trPred _ _ hAnt hGuard hTag,
    andF_eval_canon M.toUniverseModel trPred _ _ hTag hW hTagRest,
    iffF_eval_canon M.toUniverseModel trPred _ _ hCons hTL hTR]
  constructor
  · intro H iv d φ a E hws hg
    rcases hg with ⟨hE, hL, hIn, haU⟩
    let cv : ℕ := lngnAst φ
    let fcv : ℕ := 1 + Nat.pair 2 cv
    let iObj : HigherObj M.Carrier := baseObj M.toUniverseModel (M.natEmbed iv)
    let uObj : HigherObj M.Carrier := baseObj M.toUniverseModel (refU M iv)
    let dObj : HigherObj M.Carrier := baseObj M.toUniverseModel (M.natEmbed d)
    let aObj : HigherObj M.Carrier := baseObj M.toUniverseModel a
    let subObj : HigherObj M.Carrier := baseObj M.toUniverseModel (M.natEmbed cv)
    let fcObj : HigherObj M.Carrier := baseObj M.toUniverseModel (M.natEmbed fcv)
    let env7 : Fin 7 → HigherObj M.Carrier :=
      choraPushEnv fcObj (choraPushEnv subObj (choraPushEnv aObj
        (choraPushEnv dObj (choraPushEnv E (choraPushEnv uObj
          (choraPushEnv iObj Fin.elim0))))))
    have hV0 : WellScopedChoraTerm 7 (var 0) = true := wellScoped_var (d := 7) (by omega)
    have hV1 : WellScopedChoraTerm 7 (var 1) = true := wellScoped_var (d := 7) (k := 1) (by omega)
    have hV2 : WellScopedChoraTerm 7 (var 2) = true := wellScoped_var (d := 7) (k := 2) (by omega)
    have hV3 : WellScopedChoraTerm 7 (var 3) = true := wellScoped_var (d := 7) (k := 3) (by omega)
    have hV4 : WellScopedChoraTerm 7 (var 4) = true := wellScoped_var (d := 7) (k := 4) (by omega)
    have hV5 : WellScopedChoraTerm 7 (var 5) = true := wellScoped_var (d := 7) (k := 5) (by omega)
    have hV6 : WellScopedChoraTerm 7 (var 6) = true := wellScoped_var (d := 7) (k := 6) (by omega)
    have e0 : ChoraEvalTerm M.toUniverseModel (var 0) hV0 x env7 = fcObj := by
      simp [env7, fcObj, choraEvalTerm_var_zero]
    have e1 : ChoraEvalTerm M.toUniverseModel (var 1) hV1 x env7 = subObj := by
      simp [env7, subObj, choraEvalTerm_var_zero, choraEvalTerm_var_succ_auto]
    have e2 : ChoraEvalTerm M.toUniverseModel (var 2) hV2 x env7 = aObj := by
      simp [env7, aObj, choraEvalTerm_var_zero, choraEvalTerm_var_succ_auto]
    have e3 : ChoraEvalTerm M.toUniverseModel (var 3) hV3 x env7 = dObj := by
      simp [env7, dObj, choraEvalTerm_var_zero, choraEvalTerm_var_succ_auto]
    have e4 : ChoraEvalTerm M.toUniverseModel (var 4) hV4 x env7 = E := by
      simp [env7, choraEvalTerm_var_zero, choraEvalTerm_var_succ_auto]
    have e5 : ChoraEvalTerm M.toUniverseModel (var 5) hV5 x env7 = uObj := by
      simp [env7, uObj, choraEvalTerm_var_zero, choraEvalTerm_var_succ_auto]
    have e6 : ChoraEvalTerm M.toUniverseModel (var 6) hV6 x env7 = iObj := by
      simp [env7, iObj, choraEvalTerm_var_zero, choraEvalTerm_var_succ_auto]
    have hGuard0 : WellScopedChora 7 0
        (refFormGuardF (var 6) (var 5) (var 4) (var 3) (var 2)) = true :=
      refFormGuardF_wellScoped hV6 hV5 hV4 hV3 hV2
    have hGuardEval : ChoraEvalWith M.toUniverseModel trPred
        (refFormGuardF (var 6) (var 5) (var 4) (var 3) (var 2))
        hGuard x env7 cEnv := by
      apply (choraEvalWith_cd_drop M.toUniverseModel trPred _ hGuard0 hGuard
        x env7 cEnv).2
      apply (refFormGuardF_eval M hM trPred
        (var 6) (var 5) (var 4) (var 3) (var 2)
        hV6 hV5 hV4 hV3 hV2 hGuard0 x env7 Fin.elim0
        iv d a E (by simpa [iObj] using e6) e4
        (by simpa [dObj] using e3) (by simpa [aObj] using e2)).2
      refine ⟨?_, ?_, ?_⟩
      · simpa [uObj] using e5
      · simpa [e4] using hIn
      · simpa [aObj] using haU
    have hW0 : WellScopedChora 7 0
        (wLngnFormAtF (var 1) (var 3)) = true :=
      wLngnFormAtF_wellScoped hV1 hV3
    have hWEval : ChoraEvalWith M.toUniverseModel trPred
        (wLngnFormAtF (var 1) (var 3)) hW x env7 cEnv := by
      apply (choraEvalWith_cd_drop M.toUniverseModel trPred
        (wLngnFormAtF (var 1) (var 3)) hW0 hW x env7 cEnv).2
      rw [wLngnFormAtF_eval M.toUniverseModel trPred (var 1) (var 3)
        hV1 hV3 hW0 x env7 Fin.elim0]
      exact ⟨cv, d, by simpa [subObj] using e1, by simpa [dObj] using e3,
        φ, hws, rfl⟩
    have hTagged0 : WellScopedChora 7 0
        (taggedCodeF 2 (var 1) (var 0)) = true :=
      taggedCodeF_wellScoped hV1 hV0
    have hTaggedEval : ChoraEvalWith M.toUniverseModel trPred
        (taggedCodeF 2 (var 1) (var 0)) hTagged x env7 cEnv := by
      apply (choraEvalWith_cd_drop M.toUniverseModel trPred
        (taggedCodeF 2 (var 1) (var 0)) hTagged0 hTagged x env7 cEnv).2
      rw [taggedCodeF_eval M.toUniverseModel trPred 2 (var 1) (var 0)
        hV1 hV0 hTagged0 x env7 Fin.elim0]
      exact ⟨cv, fcv, by simpa [subObj] using e1,
        by simpa [fcObj, fcv] using e0, rfl⟩
    have hInner := H iObj uObj E dObj aObj subObj fcObj
      ⟨hGuardEval, hWEval, hTaggedEval⟩
    have hSat : ChoraEvalWith M.toUniverseModel trPred
        (refFormSatF (var 6) (var 0) (var 2) (var 4))
        hTL x env7 cEnv ↔
        RefFormSatSem M.toUniverseModel (cEnv 0) iv fcv a E := by
      have hh := refFormSatF_eval_nat M.toUniverseModel trPred
        (var 6) (var 0) (var 2) (var 4) hV6 hV0 hV2 hV4 hTL
        x env7 cEnv iv fcv a
        (by simpa [iObj] using e6) (by simpa [fcObj] using e0)
        (by simpa [aObj] using e2)
      rwa [e4] at hh
    have hNot : ChoraEvalWith M.toUniverseModel trPred
        (notF (refFormSatF (var 6) (var 1) (var 2) (var 4)))
        hTR x env7 cEnv ↔
        ¬ RefFormSatSem M.toUniverseModel (cEnv 0) iv cv a E := by
      rw [notF_eval M.toUniverseModel trPred
        (refFormSatF (var 6) (var 1) (var 2) (var 4)) hTR x env7 cEnv]
      have hh := refFormSatF_eval_nat M.toUniverseModel trPred
        (var 6) (var 1) (var 2) (var 4) hV6 hV1 hV2 hV4 hTR
        x env7 cEnv iv cv a
        (by simpa [iObj] using e6) (by simpa [subObj] using e1)
        (by simpa [aObj] using e2)
      rw [e4] at hh
      exact not_congr hh
    change RefFormSatSem M.toUniverseModel (cEnv 0) iv
        (1 + Nat.pair 2 (lngnAst φ)) a E ↔ _
    exact hSat.symm.trans (hInner.trans hNot)
  · intro Hsem iObj uObj EObj dObj aObj subObj fcObj hAntEval
    rcases hAntEval with ⟨hGuardEval, hWEval, hTaggedEval⟩
    let env7 : Fin 7 → HigherObj M.Carrier :=
      choraPushEnv fcObj (choraPushEnv subObj (choraPushEnv aObj
        (choraPushEnv dObj (choraPushEnv EObj (choraPushEnv uObj
          (choraPushEnv iObj Fin.elim0))))))
    have hV0 : WellScopedChoraTerm 7 (var 0) = true := wellScoped_var (d := 7) (by omega)
    have hV1 : WellScopedChoraTerm 7 (var 1) = true := wellScoped_var (d := 7) (k := 1) (by omega)
    have hV2 : WellScopedChoraTerm 7 (var 2) = true := wellScoped_var (d := 7) (k := 2) (by omega)
    have hV3 : WellScopedChoraTerm 7 (var 3) = true := wellScoped_var (d := 7) (k := 3) (by omega)
    have hV4 : WellScopedChoraTerm 7 (var 4) = true := wellScoped_var (d := 7) (k := 4) (by omega)
    have hV5 : WellScopedChoraTerm 7 (var 5) = true := wellScoped_var (d := 7) (k := 5) (by omega)
    have hV6 : WellScopedChoraTerm 7 (var 6) = true := wellScoped_var (d := 7) (k := 6) (by omega)
    have hGuard0 : WellScopedChora 7 0
        (refFormGuardF (var 6) (var 5) (var 4) (var 3) (var 2)) = true :=
      refFormGuardF_wellScoped hV6 hV5 hV4 hV3 hV2
    have hGV0 : ChoraEvalWith M.toUniverseModel trPred
        (refFormGuardF (var 6) (var 5) (var 4) (var 3) (var 2))
        hGuard0 x env7 Fin.elim0 :=
      (choraEvalWith_cd_drop M.toUniverseModel trPred
        (refFormGuardF (var 6) (var 5) (var 4) (var 3) (var 2))
        hGuard0 hGuard x env7 cEnv).1 hGuardEval
    rcases (refFormGuardF_eval_exists M hM trPred
      (var 6) (var 5) (var 4) (var 3) (var 2)
      hV6 hV5 hV4 hV3 hV2 hGuard0 x env7 Fin.elim0).1 hGV0 with
      ⟨iv, av, hiv, huEq, dv, hdv, hav, hIS, hmem⟩
    have e4b : ChoraEvalTerm M.toUniverseModel (var 4) hV4 x env7 = EObj := by
      simp [env7, choraEvalTerm_var_zero, choraEvalTerm_var_succ_auto]
    have hW0 : WellScopedChora 7 0
        (wLngnFormAtF (var 1) (var 3)) = true :=
      wLngnFormAtF_wellScoped hV1 hV3
    have hWEval0 : ChoraEvalWith M.toUniverseModel trPred
        (wLngnFormAtF (var 1) (var 3)) hW0 x env7 Fin.elim0 :=
      (choraEvalWith_cd_drop M.toUniverseModel trPred
        (wLngnFormAtF (var 1) (var 3)) hW0 hW x env7 cEnv).1 hWEval
    rcases (wLngnFormAtF_eval M.toUniverseModel trPred (var 1) (var 3)
      hV1 hV3 hW0 x env7 Fin.elim0).1 hWEval0 with
      ⟨cv, dv1, he1, he3, φ, hwsφ, hcv⟩
    have dv1eq : dv1 = dv :=
      M.natEmbed_inj (baseObj_injective M.toUniverseModel (he3.symm.trans hdv))
    subst dv1
    have hTagged0 : WellScopedChora 7 0
        (taggedCodeF 2 (var 1) (var 0)) = true :=
      taggedCodeF_wellScoped hV1 hV0
    have hTaggedEval0 : ChoraEvalWith M.toUniverseModel trPred
        (taggedCodeF 2 (var 1) (var 0)) hTagged0 x env7 Fin.elim0 :=
      (choraEvalWith_cd_drop M.toUniverseModel trPred
        (taggedCodeF 2 (var 1) (var 0)) hTagged0 hTagged x env7 cEnv).1 hTaggedEval
    rcases (taggedCodeF_eval M.toUniverseModel trPred 2 (var 1) (var 0)
      hV1 hV0 hTagged0 x env7 Fin.elim0).1 hTaggedEval0 with
      ⟨pv, rv, hp1, hp0, hcode⟩
    have hpv : pv = cv :=
      M.natEmbed_inj (baseObj_injective M.toUniverseModel (hp1.symm.trans he1))
    subst pv
    have hg : refGuard M iv dv av EObj :=
      ⟨hIS.1.1, hIS.1.2.1, hIS, hmem⟩
    have hsem := Hsem iv dv φ av EObj hwsφ hg
    have hSat : ChoraEvalWith M.toUniverseModel trPred
        (refFormSatF (var 6) (var 0) (var 2) (var 4))
        hTL x env7 cEnv ↔
        RefFormSatSem M.toUniverseModel (cEnv 0) iv rv av EObj := by
      have hh := refFormSatF_eval_nat M.toUniverseModel trPred
        (var 6) (var 0) (var 2) (var 4) hV6 hV0 hV2 hV4 hTL
        x env7 cEnv iv rv av hiv hp0 hav
      rwa [e4b] at hh
    have hRHS : ChoraEvalWith M.toUniverseModel trPred
        (notF (refFormSatF (var 6) (var 1) (var 2) (var 4)))
        hTR x env7 cEnv ↔
        ¬ RefFormSatSem M.toUniverseModel (cEnv 0) iv cv av EObj := by
      rw [notF_eval M.toUniverseModel trPred
        (refFormSatF (var 6) (var 1) (var 2) (var 4)) hTR x env7 cEnv]
      have hh := refFormSatF_eval_nat M.toUniverseModel trPred
        (var 6) (var 1) (var 2) (var 4) hV6 hV1 hV2 hV4 hTR
        x env7 cEnv iv cv av hiv he1 hav
      rw [e4b] at hh
      exact not_congr hh
    have hsem' : RefFormSatSem M.toUniverseModel (cEnv 0) iv rv av EObj ↔
        ¬ RefFormSatSem M.toUniverseModel (cEnv 0) iv cv av EObj := by
      rw [← hcv] at hsem
      rw [← hcode] at hsem
      exact hsem
    exact hSat.trans (hsem'.trans hRHS.symm)

private theorem refSatFormCClauseF_eval_raw (M : LNGNAdmissibleModel.{u})
    (hM : CoherentLNGNModel M)
    (trPred : HigherObj M.Carrier → HigherObj M.Carrier → Prop)
    (h : WellScopedChora 0 1 refSatFormCClauseF = true)
    (x : HigherObj M.Carrier) (cEnv : Fin 1 → MetaClass M.Carrier) :
    ChoraEvalWith M.toUniverseModel trPred refSatFormCClauseF
        h x Fin.elim0 cEnv ↔
      (∀ (iv d : ℕ) (φ ψ : LNGNFormula) (a : M.Carrier)
          (E : HigherObj M.Carrier),
        WellScoped d φ = true → WellScoped d ψ = true →
        refGuard M iv d a E →
          (RefFormSatSem M.toUniverseModel (cEnv 0) iv
              (1 + Nat.pair 3 (Nat.pair (lngnAst φ) (lngnAst ψ))) a E ↔
            RefFormSatSem M.toUniverseModel (cEnv 0) iv
                (lngnAst φ) a E ∧
              RefFormSatSem M.toUniverseModel (cEnv 0) iv
                (lngnAst ψ) a E)) := by
  unfold refSatFormCClauseF at h ⊢
  have h1 := wf_forallF_body h
  have h2 := wf_forallF_body h1
  have h3 := wf_forallF_body h2
  have h4 := wf_forallF_body h3
  have h5 := wf_forallF_body h4
  have h6 := wf_forallF_body h5
  have h7 := wf_forallF_body h6
  have h8 := wf_forallF_body h7
  have hAnt := wf_impF_left h8
  have hCons := wf_impF_right h8
  have hGuard := wf_andF_left hAnt
  have hTag := wf_andF_right hAnt
  have hW1 := wf_andF_left hTag
  have hTagRest := wf_andF_right hTag
  have hW2 := wf_andF_left hTagRest
  have hPair := wf_andF_right hTagRest
  have hTL := wf_iffF_left hCons
  have hTR := wf_iffF_right hCons
  rw [forallF_eval_canon M.toUniverseModel trPred _ h h1]
  simp only [forallF_eval_canon M.toUniverseModel trPred _ h1 h2]
  simp only [forallF_eval_canon M.toUniverseModel trPred _ h2 h3]
  simp only [forallF_eval_canon M.toUniverseModel trPred _ h3 h4]
  simp only [forallF_eval_canon M.toUniverseModel trPred _ h4 h5]
  simp only [forallF_eval_canon M.toUniverseModel trPred _ h5 h6]
  simp only [forallF_eval_canon M.toUniverseModel trPred _ h6 h7]
  simp only [forallF_eval_canon M.toUniverseModel trPred _ h7 h8]
  simp only [impF_eval_canon M.toUniverseModel trPred _ _ h8 hAnt hCons,
    andF_eval_canon M.toUniverseModel trPred _ _ hAnt hGuard hTag,
    andF_eval_canon M.toUniverseModel trPred _ _ hTag hW1 hTagRest,
    andF_eval_canon M.toUniverseModel trPred _ _ hTagRest hW2 hPair,
    iffF_eval_canon M.toUniverseModel trPred _ _ hCons hTL hTR]
  constructor
  · intro H iv d φ ψ a E hwsφ hwsψ hg
    rcases hg with ⟨hE, hL, hIn, haU⟩
    let cv1 : ℕ := lngnAst φ
    let cv2 : ℕ := lngnAst ψ
    let fcv : ℕ := 1 + Nat.pair 3 (Nat.pair cv1 cv2)
    let iObj : HigherObj M.Carrier := baseObj M.toUniverseModel (M.natEmbed iv)
    let uObj : HigherObj M.Carrier := baseObj M.toUniverseModel (refU M iv)
    let dObj : HigherObj M.Carrier := baseObj M.toUniverseModel (M.natEmbed d)
    let aObj : HigherObj M.Carrier := baseObj M.toUniverseModel a
    let c1Obj : HigherObj M.Carrier := baseObj M.toUniverseModel (M.natEmbed cv1)
    let c2Obj : HigherObj M.Carrier := baseObj M.toUniverseModel (M.natEmbed cv2)
    let fcObj : HigherObj M.Carrier := baseObj M.toUniverseModel (M.natEmbed fcv)
    let env8 : Fin 8 → HigherObj M.Carrier :=
      choraPushEnv fcObj (choraPushEnv c2Obj (choraPushEnv c1Obj
        (choraPushEnv aObj (choraPushEnv dObj (choraPushEnv E
          (choraPushEnv uObj (choraPushEnv iObj Fin.elim0)))))))
    have hV0 : WellScopedChoraTerm 8 (var 0) = true := wellScoped_var (d := 8) (by omega)
    have hV1 : WellScopedChoraTerm 8 (var 1) = true := wellScoped_var (d := 8) (k := 1) (by omega)
    have hV2 : WellScopedChoraTerm 8 (var 2) = true := wellScoped_var (d := 8) (k := 2) (by omega)
    have hV3 : WellScopedChoraTerm 8 (var 3) = true := wellScoped_var (d := 8) (k := 3) (by omega)
    have hV4 : WellScopedChoraTerm 8 (var 4) = true := wellScoped_var (d := 8) (k := 4) (by omega)
    have hV5 : WellScopedChoraTerm 8 (var 5) = true := wellScoped_var (d := 8) (k := 5) (by omega)
    have hV6 : WellScopedChoraTerm 8 (var 6) = true := wellScoped_var (d := 8) (k := 6) (by omega)
    have hV7 : WellScopedChoraTerm 8 (var 7) = true := wellScoped_var (d := 8) (k := 7) (by omega)
    have e0 : ChoraEvalTerm M.toUniverseModel (var 0) hV0 x env8 = fcObj := by
      simp [env8, fcObj, choraEvalTerm_var_zero]
    have e1 : ChoraEvalTerm M.toUniverseModel (var 1) hV1 x env8 = c2Obj := by
      simp [env8, c2Obj, choraEvalTerm_var_zero, choraEvalTerm_var_succ_auto]
    have e2 : ChoraEvalTerm M.toUniverseModel (var 2) hV2 x env8 = c1Obj := by
      simp [env8, c1Obj, choraEvalTerm_var_zero, choraEvalTerm_var_succ_auto]
    have e3 : ChoraEvalTerm M.toUniverseModel (var 3) hV3 x env8 = aObj := by
      simp [env8, aObj, choraEvalTerm_var_zero, choraEvalTerm_var_succ_auto]
    have e4 : ChoraEvalTerm M.toUniverseModel (var 4) hV4 x env8 = dObj := by
      simp [env8, dObj, choraEvalTerm_var_zero, choraEvalTerm_var_succ_auto]
    have e5 : ChoraEvalTerm M.toUniverseModel (var 5) hV5 x env8 = E := by
      simp [env8, choraEvalTerm_var_zero, choraEvalTerm_var_succ_auto]
    have e6 : ChoraEvalTerm M.toUniverseModel (var 6) hV6 x env8 = uObj := by
      simp [env8, uObj, choraEvalTerm_var_zero, choraEvalTerm_var_succ_auto]
    have e7 : ChoraEvalTerm M.toUniverseModel (var 7) hV7 x env8 = iObj := by
      simp [env8, iObj, choraEvalTerm_var_zero, choraEvalTerm_var_succ_auto]
    have hGuard0 : WellScopedChora 8 0
        (refFormGuardF (var 7) (var 6) (var 5) (var 4) (var 3)) = true :=
      refFormGuardF_wellScoped hV7 hV6 hV5 hV4 hV3
    have hGuardEval : ChoraEvalWith M.toUniverseModel trPred
        (refFormGuardF (var 7) (var 6) (var 5) (var 4) (var 3))
        hGuard x env8 cEnv := by
      apply (choraEvalWith_cd_drop M.toUniverseModel trPred _ hGuard0 hGuard
        x env8 cEnv).2
      apply (refFormGuardF_eval M hM trPred
        (var 7) (var 6) (var 5) (var 4) (var 3)
        hV7 hV6 hV5 hV4 hV3 hGuard0 x env8 Fin.elim0
        iv d a E (by simpa [iObj] using e7) e5
        (by simpa [dObj] using e4) (by simpa [aObj] using e3)).2
      refine ⟨?_, ?_, ?_⟩
      · simpa [uObj] using e6
      · simpa [e5] using hIn
      · simpa [aObj] using haU
    have hW10 : WellScopedChora 8 0 (wLngnFormAtF (var 2) (var 4)) = true :=
      wLngnFormAtF_wellScoped hV2 hV4
    have hW1Eval : ChoraEvalWith M.toUniverseModel trPred
        (wLngnFormAtF (var 2) (var 4)) hW1 x env8 cEnv := by
      apply (choraEvalWith_cd_drop M.toUniverseModel trPred
        (wLngnFormAtF (var 2) (var 4)) hW10 hW1 x env8 cEnv).2
      rw [wLngnFormAtF_eval M.toUniverseModel trPred (var 2) (var 4)
        hV2 hV4 hW10 x env8 Fin.elim0]
      exact ⟨cv1, d, by simpa [c1Obj] using e2, by simpa [dObj] using e4,
        φ, hwsφ, rfl⟩
    have hW20 : WellScopedChora 8 0 (wLngnFormAtF (var 1) (var 4)) = true :=
      wLngnFormAtF_wellScoped hV1 hV4
    have hW2Eval : ChoraEvalWith M.toUniverseModel trPred
        (wLngnFormAtF (var 1) (var 4)) hW2 x env8 cEnv := by
      apply (choraEvalWith_cd_drop M.toUniverseModel trPred
        (wLngnFormAtF (var 1) (var 4)) hW20 hW2 x env8 cEnv).2
      rw [wLngnFormAtF_eval M.toUniverseModel trPred (var 1) (var 4)
        hV1 hV4 hW20 x env8 Fin.elim0]
      exact ⟨cv2, d, by simpa [c2Obj] using e1, by simpa [dObj] using e4,
        ψ, hwsψ, rfl⟩
    have hPair0 : WellScopedChora 8 0
        (lngnTagPairF 3 (var 2) (var 1) (var 0)) = true :=
      lngnTagPairF_wellScoped hV2 hV1 hV0
    have hPairEval : ChoraEvalWith M.toUniverseModel trPred
        (lngnTagPairF 3 (var 2) (var 1) (var 0)) hPair x env8 cEnv := by
      apply (choraEvalWith_cd_drop M.toUniverseModel trPred
        (lngnTagPairF 3 (var 2) (var 1) (var 0)) hPair0 hPair x env8 cEnv).2
      rw [lngnTagPairF_eval M.toUniverseModel trPred 3 (var 2) (var 1) (var 0)
        hV2 hV1 hV0 hPair0 x env8 Fin.elim0]
      exact ⟨cv1, cv2, fcv, by simpa [c1Obj] using e2,
        by simpa [c2Obj] using e1, by simpa [fcObj] using e0, rfl⟩
    have hInner := H iObj uObj E dObj aObj c1Obj c2Obj fcObj
      ⟨hGuardEval, hW1Eval, hW2Eval, hPairEval⟩
    have hSat : ChoraEvalWith M.toUniverseModel trPred
        (refFormSatF (var 7) (var 0) (var 3) (var 5))
        hTL x env8 cEnv ↔
        RefFormSatSem M.toUniverseModel (cEnv 0) iv fcv a E := by
      have hh := refFormSatF_eval_nat M.toUniverseModel trPred
        (var 7) (var 0) (var 3) (var 5) hV7 hV0 hV3 hV5 hTL
        x env8 cEnv iv fcv a
        (by simpa [iObj] using e7) (by simpa [fcObj] using e0)
        (by simpa [aObj] using e3)
      rwa [e5] at hh
    have hTR1 := wf_andF_left hTR
    have hTR2 := wf_andF_right hTR
    have hRHS : ChoraEvalWith M.toUniverseModel trPred
        (andF (refFormSatF (var 7) (var 2) (var 3) (var 5))
          (refFormSatF (var 7) (var 1) (var 3) (var 5)))
        hTR x env8 cEnv ↔
        RefFormSatSem M.toUniverseModel (cEnv 0) iv cv1 a E ∧
        RefFormSatSem M.toUniverseModel (cEnv 0) iv cv2 a E := by
      rw [andF_eval_canon M.toUniverseModel trPred _ _ hTR hTR1 hTR2 x env8 cEnv]
      constructor
      · rintro ⟨h1E, h2E⟩
        have h1' := (refFormSatF_eval_nat M.toUniverseModel trPred
          (var 7) (var 2) (var 3) (var 5) hV7 hV2 hV3 hV5 hTR1
          x env8 cEnv iv cv1 a (by simpa [iObj] using e7)
          (by simpa [c1Obj] using e2) (by simpa [aObj] using e3)).1 h1E
        have h2' := (refFormSatF_eval_nat M.toUniverseModel trPred
          (var 7) (var 1) (var 3) (var 5) hV7 hV1 hV3 hV5 hTR2
          x env8 cEnv iv cv2 a (by simpa [iObj] using e7)
          (by simpa [c2Obj] using e1) (by simpa [aObj] using e3)).1 h2E
        rw [e5] at h1'
        rw [e5] at h2'
        exact ⟨h1', h2'⟩
      · rintro ⟨h1, h2⟩
        refine ⟨?_, ?_⟩
        · exact (refFormSatF_eval_nat M.toUniverseModel trPred
            (var 7) (var 2) (var 3) (var 5) hV7 hV2 hV3 hV5 hTR1
            x env8 cEnv iv cv1 a (by simpa [iObj] using e7)
            (by simpa [c1Obj] using e2) (by simpa [aObj] using e3)).2 (by rwa [e5])
        · exact (refFormSatF_eval_nat M.toUniverseModel trPred
            (var 7) (var 1) (var 3) (var 5) hV7 hV1 hV3 hV5 hTR2
            x env8 cEnv iv cv2 a (by simpa [iObj] using e7)
            (by simpa [c2Obj] using e1) (by simpa [aObj] using e3)).2 (by rwa [e5])
    change RefFormSatSem M.toUniverseModel (cEnv 0) iv
        (1 + Nat.pair 3 (Nat.pair (lngnAst φ) (lngnAst ψ))) a E ↔ _
    exact hSat.symm.trans (hInner.trans hRHS)
  · intro Hsem iObj uObj EObj dObj aObj c1Obj c2Obj fcObj hAntEval
    rcases hAntEval with ⟨hGuardEval, hW1Eval, hW2Eval, hPairEval⟩
    let env8 : Fin 8 → HigherObj M.Carrier :=
      choraPushEnv fcObj (choraPushEnv c2Obj (choraPushEnv c1Obj
        (choraPushEnv aObj (choraPushEnv dObj (choraPushEnv EObj
          (choraPushEnv uObj (choraPushEnv iObj Fin.elim0)))))))
    have hV0 : WellScopedChoraTerm 8 (var 0) = true := wellScoped_var (d := 8) (by omega)
    have hV1 : WellScopedChoraTerm 8 (var 1) = true := wellScoped_var (d := 8) (k := 1) (by omega)
    have hV2 : WellScopedChoraTerm 8 (var 2) = true := wellScoped_var (d := 8) (k := 2) (by omega)
    have hV3 : WellScopedChoraTerm 8 (var 3) = true := wellScoped_var (d := 8) (k := 3) (by omega)
    have hV4 : WellScopedChoraTerm 8 (var 4) = true := wellScoped_var (d := 8) (k := 4) (by omega)
    have hV5 : WellScopedChoraTerm 8 (var 5) = true := wellScoped_var (d := 8) (k := 5) (by omega)
    have hV6 : WellScopedChoraTerm 8 (var 6) = true := wellScoped_var (d := 8) (k := 6) (by omega)
    have hV7 : WellScopedChoraTerm 8 (var 7) = true := wellScoped_var (d := 8) (k := 7) (by omega)
    have hGuard0 : WellScopedChora 8 0
        (refFormGuardF (var 7) (var 6) (var 5) (var 4) (var 3)) = true :=
      refFormGuardF_wellScoped hV7 hV6 hV5 hV4 hV3
    have hGV0 : ChoraEvalWith M.toUniverseModel trPred
        (refFormGuardF (var 7) (var 6) (var 5) (var 4) (var 3))
        hGuard0 x env8 Fin.elim0 :=
      (choraEvalWith_cd_drop M.toUniverseModel trPred
        (refFormGuardF (var 7) (var 6) (var 5) (var 4) (var 3))
        hGuard0 hGuard x env8 cEnv).1 hGuardEval
    rcases (refFormGuardF_eval_exists M hM trPred
      (var 7) (var 6) (var 5) (var 4) (var 3)
      hV7 hV6 hV5 hV4 hV3 hGuard0 x env8 Fin.elim0).1 hGV0 with
      ⟨iv, av, hiv, huEq, dv, hdv, hav, hIS, hmem⟩
    have e5b : ChoraEvalTerm M.toUniverseModel (var 5) hV5 x env8 = EObj := by
      simp [env8, choraEvalTerm_var_zero, choraEvalTerm_var_succ_auto]
    have hW10 : WellScopedChora 8 0 (wLngnFormAtF (var 2) (var 4)) = true :=
      wLngnFormAtF_wellScoped hV2 hV4
    have hW1Eval0 := (choraEvalWith_cd_drop M.toUniverseModel trPred
      (wLngnFormAtF (var 2) (var 4)) hW10 hW1 x env8 cEnv).1 hW1Eval
    rcases (wLngnFormAtF_eval M.toUniverseModel trPred (var 2) (var 4)
      hV2 hV4 hW10 x env8 Fin.elim0).1 hW1Eval0 with
      ⟨cv1, dv1, he2, he4a, φ, hwsφ, hcv1⟩
    have dv1eq : dv1 = dv :=
      M.natEmbed_inj (baseObj_injective M.toUniverseModel (he4a.symm.trans hdv))
    subst dv1
    have hW20 : WellScopedChora 8 0 (wLngnFormAtF (var 1) (var 4)) = true :=
      wLngnFormAtF_wellScoped hV1 hV4
    have hW2Eval0 := (choraEvalWith_cd_drop M.toUniverseModel trPred
      (wLngnFormAtF (var 1) (var 4)) hW20 hW2 x env8 cEnv).1 hW2Eval
    rcases (wLngnFormAtF_eval M.toUniverseModel trPred (var 1) (var 4)
      hV1 hV4 hW20 x env8 Fin.elim0).1 hW2Eval0 with
      ⟨cv2, dv2, he1, he4b, ψ, hwsψ, hcv2⟩
    have dv2eq : dv2 = dv :=
      M.natEmbed_inj (baseObj_injective M.toUniverseModel (he4b.symm.trans hdv))
    subst dv2
    have hPair0 : WellScopedChora 8 0
        (lngnTagPairF 3 (var 2) (var 1) (var 0)) = true :=
      lngnTagPairF_wellScoped hV2 hV1 hV0
    have hPairEval0 := (choraEvalWith_cd_drop M.toUniverseModel trPred
      (lngnTagPairF 3 (var 2) (var 1) (var 0)) hPair0 hPair x env8 cEnv).1 hPairEval
    rcases (lngnTagPairF_eval M.toUniverseModel trPred 3 (var 2) (var 1) (var 0)
      hV2 hV1 hV0 hPair0 x env8 Fin.elim0).1 hPairEval0 with
      ⟨p1, p2, rv, hp1, hp2, hp0, hrel⟩
    have hp1eq : p1 = cv1 :=
      M.natEmbed_inj (baseObj_injective M.toUniverseModel (hp1.symm.trans he2))
    have hp2eq : p2 = cv2 :=
      M.natEmbed_inj (baseObj_injective M.toUniverseModel (hp2.symm.trans he1))
    subst p1
    subst p2
    have hg : refGuard M iv dv av EObj :=
      ⟨hIS.1.1, hIS.1.2.1, hIS, hmem⟩
    have hsem := Hsem iv dv φ ψ av EObj hwsφ hwsψ hg
    have hSat : ChoraEvalWith M.toUniverseModel trPred
        (refFormSatF (var 7) (var 0) (var 3) (var 5))
        hTL x env8 cEnv ↔
        RefFormSatSem M.toUniverseModel (cEnv 0) iv rv av EObj := by
      have hh := refFormSatF_eval_nat M.toUniverseModel trPred
        (var 7) (var 0) (var 3) (var 5) hV7 hV0 hV3 hV5 hTL
        x env8 cEnv iv rv av hiv hp0 hav
      rwa [e5b] at hh
    have hTR1 := wf_andF_left hTR
    have hTR2 := wf_andF_right hTR
    have hRHS : ChoraEvalWith M.toUniverseModel trPred
        (andF (refFormSatF (var 7) (var 2) (var 3) (var 5))
          (refFormSatF (var 7) (var 1) (var 3) (var 5)))
        hTR x env8 cEnv ↔
        RefFormSatSem M.toUniverseModel (cEnv 0) iv cv1 av EObj ∧
        RefFormSatSem M.toUniverseModel (cEnv 0) iv cv2 av EObj := by
      rw [andF_eval_canon M.toUniverseModel trPred _ _ hTR hTR1 hTR2 x env8 cEnv]
      constructor
      · rintro ⟨h1E, h2E⟩
        have h1' := (refFormSatF_eval_nat M.toUniverseModel trPred
          (var 7) (var 2) (var 3) (var 5) hV7 hV2 hV3 hV5 hTR1
          x env8 cEnv iv cv1 av hiv he2 hav).1 h1E
        have h2' := (refFormSatF_eval_nat M.toUniverseModel trPred
          (var 7) (var 1) (var 3) (var 5) hV7 hV1 hV3 hV5 hTR2
          x env8 cEnv iv cv2 av hiv he1 hav).1 h2E
        rw [e5b] at h1'
        rw [e5b] at h2'
        exact ⟨h1', h2'⟩
      · rintro ⟨h1, h2⟩
        refine ⟨?_, ?_⟩
        · exact (refFormSatF_eval_nat M.toUniverseModel trPred
            (var 7) (var 2) (var 3) (var 5) hV7 hV2 hV3 hV5 hTR1
            x env8 cEnv iv cv1 av hiv he2 hav).2 (by rwa [e5b])
        · exact (refFormSatF_eval_nat M.toUniverseModel trPred
            (var 7) (var 1) (var 3) (var 5) hV7 hV1 hV3 hV5 hTR2
            x env8 cEnv iv cv2 av hiv he1 hav).2 (by rwa [e5b])
    have hcodeR : rv = 1 + Nat.pair 3
        (Nat.pair (lngnAst φ) (lngnAst ψ)) := by
      rw [hrel, hcv1, hcv2]
    have hsem' : RefFormSatSem M.toUniverseModel (cEnv 0) iv rv av EObj ↔
        RefFormSatSem M.toUniverseModel (cEnv 0) iv cv1 av EObj ∧
        RefFormSatSem M.toUniverseModel (cEnv 0) iv cv2 av EObj := by
      rw [← hcodeR] at hsem
      rw [← hcv1, ← hcv2] at hsem
      exact hsem
    exact hSat.trans (hsem'.trans hRHS.symm)

private theorem refSatFormQClauseF_eval_raw (M : LNGNAdmissibleModel.{u})
    (hM : CoherentLNGNModel M)
    (trPred : HigherObj M.Carrier → HigherObj M.Carrier → Prop)
    (h : WellScopedChora 0 1 refSatFormQClauseF = true)
    (x : HigherObj M.Carrier) (cEnv : Fin 1 → MetaClass M.Carrier) :
    ChoraEvalWith M.toUniverseModel trPred refSatFormQClauseF
        h x Fin.elim0 cEnv ↔
      (∀ (iv d : ℕ) (φ : LNGNFormula) (a : M.Carrier)
          (E : HigherObj M.Carrier),
        WellScoped (d + 1) φ = true → refGuard M iv d a E →
          (RefFormSatSem M.toUniverseModel (cEnv 0) iv
              (1 + Nat.pair 4 (lngnAst φ)) a E ↔
            ∃ y : M.Carrier, ∃ E' : HigherObj M.Carrier,
              M.mem y (refU M iv) ∧ E'.1 = 1 ∧
                IsLayer12Like M.toUniverseModel E' ∧
                EnvPushSem M.toUniverseModel E y E' ∧
                RefFormSatSem M.toUniverseModel (cEnv 0) iv
                  (lngnAst φ) a E')) := by
  unfold refSatFormQClauseF at h ⊢
  have h1 := wf_forallF_body h
  have h2 := wf_forallF_body h1
  have h3 := wf_forallF_body h2
  have h4 := wf_forallF_body h3
  have h5 := wf_forallF_body h4
  have h6 := wf_forallF_body h5
  have h7 := wf_forallF_body h6
  have hAnt := wf_impF_left h7
  have hCons := wf_impF_right h7
  have hGuard := wf_andF_left hAnt
  have hTag := wf_andF_right hAnt
  have hW := wf_andF_left hTag
  have hTagged := wf_andF_right hTag
  have hTL := wf_iffF_left hCons
  have hTR := wf_iffF_right hCons
  rw [forallF_eval_canon M.toUniverseModel trPred _ h h1]
  simp only [forallF_eval_canon M.toUniverseModel trPred _ h1 h2]
  simp only [forallF_eval_canon M.toUniverseModel trPred _ h2 h3]
  simp only [forallF_eval_canon M.toUniverseModel trPred _ h3 h4]
  simp only [forallF_eval_canon M.toUniverseModel trPred _ h4 h5]
  simp only [forallF_eval_canon M.toUniverseModel trPred _ h5 h6]
  simp only [forallF_eval_canon M.toUniverseModel trPred _ h6 h7]
  simp only [impF_eval_canon M.toUniverseModel trPred _ _ h7 hAnt hCons,
    andF_eval_canon M.toUniverseModel trPred _ _ hAnt hGuard hTag,
    andF_eval_canon M.toUniverseModel trPred _ _ hTag hW hTagged,
    iffF_eval_canon M.toUniverseModel trPred _ _ hCons hTL hTR]
  constructor
  · intro H iv d φ a E hws hg
    rcases hg with ⟨hE, hL, hIn, haU⟩
    let cv : ℕ := lngnAst φ
    let fcv : ℕ := 1 + Nat.pair 4 cv
    let iObj : HigherObj M.Carrier := baseObj M.toUniverseModel (M.natEmbed iv)
    let uObj : HigherObj M.Carrier := baseObj M.toUniverseModel (refU M iv)
    let dObj : HigherObj M.Carrier := baseObj M.toUniverseModel (M.natEmbed d)
    let aObj : HigherObj M.Carrier := baseObj M.toUniverseModel a
    let subObj : HigherObj M.Carrier := baseObj M.toUniverseModel (M.natEmbed cv)
    let fcObj : HigherObj M.Carrier := baseObj M.toUniverseModel (M.natEmbed fcv)
    let env7 : Fin 7 → HigherObj M.Carrier :=
      choraPushEnv fcObj (choraPushEnv subObj (choraPushEnv aObj
        (choraPushEnv dObj (choraPushEnv E (choraPushEnv uObj
          (choraPushEnv iObj Fin.elim0))))))
    have hV0 : WellScopedChoraTerm 7 (var 0) = true := wellScoped_var (d := 7) (by omega)
    have hV1 : WellScopedChoraTerm 7 (var 1) = true := wellScoped_var (d := 7) (k := 1) (by omega)
    have hV2 : WellScopedChoraTerm 7 (var 2) = true := wellScoped_var (d := 7) (k := 2) (by omega)
    have hV3 : WellScopedChoraTerm 7 (var 3) = true := wellScoped_var (d := 7) (k := 3) (by omega)
    have hV4 : WellScopedChoraTerm 7 (var 4) = true := wellScoped_var (d := 7) (k := 4) (by omega)
    have hV5 : WellScopedChoraTerm 7 (var 5) = true := wellScoped_var (d := 7) (k := 5) (by omega)
    have hV6 : WellScopedChoraTerm 7 (var 6) = true := wellScoped_var (d := 7) (k := 6) (by omega)
    have e0 : ChoraEvalTerm M.toUniverseModel (var 0) hV0 x env7 = fcObj := by
      simp [env7, fcObj, choraEvalTerm_var_zero]
    have e1 : ChoraEvalTerm M.toUniverseModel (var 1) hV1 x env7 = subObj := by
      simp [env7, subObj, choraEvalTerm_var_zero, choraEvalTerm_var_succ_auto]
    have e2 : ChoraEvalTerm M.toUniverseModel (var 2) hV2 x env7 = aObj := by
      simp [env7, aObj, choraEvalTerm_var_zero, choraEvalTerm_var_succ_auto]
    have e3 : ChoraEvalTerm M.toUniverseModel (var 3) hV3 x env7 = dObj := by
      simp [env7, dObj, choraEvalTerm_var_zero, choraEvalTerm_var_succ_auto]
    have e4 : ChoraEvalTerm M.toUniverseModel (var 4) hV4 x env7 = E := by
      simp [env7, choraEvalTerm_var_zero, choraEvalTerm_var_succ_auto]
    have e5 : ChoraEvalTerm M.toUniverseModel (var 5) hV5 x env7 = uObj := by
      simp [env7, uObj, choraEvalTerm_var_zero, choraEvalTerm_var_succ_auto]
    have e6 : ChoraEvalTerm M.toUniverseModel (var 6) hV6 x env7 = iObj := by
      simp [env7, iObj, choraEvalTerm_var_zero, choraEvalTerm_var_succ_auto]
    have hGuard0 : WellScopedChora 7 0
        (refFormGuardF (var 6) (var 5) (var 4) (var 3) (var 2)) = true :=
      refFormGuardF_wellScoped hV6 hV5 hV4 hV3 hV2
    have hGuardEval : ChoraEvalWith M.toUniverseModel trPred
        (refFormGuardF (var 6) (var 5) (var 4) (var 3) (var 2))
        hGuard x env7 cEnv := by
      apply (choraEvalWith_cd_drop M.toUniverseModel trPred _ hGuard0 hGuard
        x env7 cEnv).2
      apply (refFormGuardF_eval M hM trPred
        (var 6) (var 5) (var 4) (var 3) (var 2)
        hV6 hV5 hV4 hV3 hV2 hGuard0 x env7 Fin.elim0
        iv d a E (by simpa [iObj] using e6) e4
        (by simpa [dObj] using e3) (by simpa [aObj] using e2)).2
      refine ⟨?_, ?_, ?_⟩
      · simpa [uObj] using e5
      · simpa [e4] using hIn
      · simpa [aObj] using haU
    have hW0 : WellScopedChora 7 0
        (wLngnFormSuccAtF (var 1) (var 3)) = true :=
      wLngnFormSuccAtF_wellScoped hV1 hV3
    have hWEval : ChoraEvalWith M.toUniverseModel trPred
        (wLngnFormSuccAtF (var 1) (var 3)) hW x env7 cEnv := by
      apply (choraEvalWith_cd_drop M.toUniverseModel trPred
        (wLngnFormSuccAtF (var 1) (var 3)) hW0 hW x env7 cEnv).2
      rw [wLngnFormSuccAtF_eval M.toUniverseModel trPred (var 1) (var 3)
        hV1 hV3 hW0 x env7 Fin.elim0]
      exact ⟨cv, d, by simpa [subObj] using e1, by simpa [dObj] using e3,
        φ, hws, rfl⟩
    have hTagged0 : WellScopedChora 7 0
        (taggedCodeF 4 (var 1) (var 0)) = true :=
      taggedCodeF_wellScoped hV1 hV0
    have hTaggedEval : ChoraEvalWith M.toUniverseModel trPred
        (taggedCodeF 4 (var 1) (var 0)) hTagged x env7 cEnv := by
      apply (choraEvalWith_cd_drop M.toUniverseModel trPred
        (taggedCodeF 4 (var 1) (var 0)) hTagged0 hTagged x env7 cEnv).2
      rw [taggedCodeF_eval M.toUniverseModel trPred 4 (var 1) (var 0)
        hV1 hV0 hTagged0 x env7 Fin.elim0]
      exact ⟨cv, fcv, by simpa [subObj] using e1,
        by simpa [fcObj, fcv] using e0, rfl⟩
    have hInner := H iObj uObj E dObj aObj subObj fcObj
      ⟨hGuardEval, hWEval, hTaggedEval⟩
    have hSat : ChoraEvalWith M.toUniverseModel trPred
        (refFormSatF (var 6) (var 0) (var 2) (var 4))
        hTL x env7 cEnv ↔
        RefFormSatSem M.toUniverseModel (cEnv 0) iv fcv a E := by
      have hh := refFormSatF_eval_nat M.toUniverseModel trPred
        (var 6) (var 0) (var 2) (var 4) hV6 hV0 hV2 hV4 hTL
        x env7 cEnv iv fcv a
        (by simpa [iObj] using e6) (by simpa [fcObj] using e0)
        (by simpa [aObj] using e2)
      rwa [e4] at hh
    have hRHS := refFormQRHSF_eval M.toUniverseModel trPred
      (var 6) (var 5) (var 4) (var 2) (var 1)
      hV6 hV5 hV4 hV2 hV1 hTR x env7 cEnv iv cv a (refU M iv)
      (by simpa [iObj] using e6) (by simpa [subObj] using e1)
      (by simpa [aObj] using e2) (by simpa [uObj] using e5)
    rw [e4] at hRHS
    change RefFormSatSem M.toUniverseModel (cEnv 0) iv
        (1 + Nat.pair 4 (lngnAst φ)) a E ↔ _
    exact hSat.symm.trans (hInner.trans hRHS)
  · intro Hsem iObj uObj EObj dObj aObj subObj fcObj hAntEval
    rcases hAntEval with ⟨hGuardEval, hWEval, hTaggedEval⟩
    let env7 : Fin 7 → HigherObj M.Carrier :=
      choraPushEnv fcObj (choraPushEnv subObj (choraPushEnv aObj
        (choraPushEnv dObj (choraPushEnv EObj (choraPushEnv uObj
          (choraPushEnv iObj Fin.elim0))))))
    have hV0 : WellScopedChoraTerm 7 (var 0) = true := wellScoped_var (d := 7) (by omega)
    have hV1 : WellScopedChoraTerm 7 (var 1) = true := wellScoped_var (d := 7) (k := 1) (by omega)
    have hV2 : WellScopedChoraTerm 7 (var 2) = true := wellScoped_var (d := 7) (k := 2) (by omega)
    have hV3 : WellScopedChoraTerm 7 (var 3) = true := wellScoped_var (d := 7) (k := 3) (by omega)
    have hV4 : WellScopedChoraTerm 7 (var 4) = true := wellScoped_var (d := 7) (k := 4) (by omega)
    have hV5 : WellScopedChoraTerm 7 (var 5) = true := wellScoped_var (d := 7) (k := 5) (by omega)
    have hV6 : WellScopedChoraTerm 7 (var 6) = true := wellScoped_var (d := 7) (k := 6) (by omega)
    have hGuard0 : WellScopedChora 7 0
        (refFormGuardF (var 6) (var 5) (var 4) (var 3) (var 2)) = true :=
      refFormGuardF_wellScoped hV6 hV5 hV4 hV3 hV2
    have hGV0 : ChoraEvalWith M.toUniverseModel trPred
        (refFormGuardF (var 6) (var 5) (var 4) (var 3) (var 2))
        hGuard0 x env7 Fin.elim0 :=
      (choraEvalWith_cd_drop M.toUniverseModel trPred
        (refFormGuardF (var 6) (var 5) (var 4) (var 3) (var 2))
        hGuard0 hGuard x env7 cEnv).1 hGuardEval
    rcases (refFormGuardF_eval_exists M hM trPred
      (var 6) (var 5) (var 4) (var 3) (var 2)
      hV6 hV5 hV4 hV3 hV2 hGuard0 x env7 Fin.elim0).1 hGV0 with
      ⟨iv, av, hiv, huEq, dv, hdv, hav, hIS, hmem⟩
    have e4b : ChoraEvalTerm M.toUniverseModel (var 4) hV4 x env7 = EObj := by
      simp [env7, choraEvalTerm_var_zero, choraEvalTerm_var_succ_auto]
    have hW0 : WellScopedChora 7 0
        (wLngnFormSuccAtF (var 1) (var 3)) = true :=
      wLngnFormSuccAtF_wellScoped hV1 hV3
    have hWEval0 := (choraEvalWith_cd_drop M.toUniverseModel trPred
      (wLngnFormSuccAtF (var 1) (var 3)) hW0 hW x env7 cEnv).1 hWEval
    rcases (wLngnFormSuccAtF_eval M.toUniverseModel trPred (var 1) (var 3)
      hV1 hV3 hW0 x env7 Fin.elim0).1 hWEval0 with
      ⟨cv, dv1, he1, he3, φ, hwsφ, hcv⟩
    have dv1eq : dv1 = dv :=
      M.natEmbed_inj (baseObj_injective M.toUniverseModel (he3.symm.trans hdv))
    subst dv1
    have hTagged0 : WellScopedChora 7 0
        (taggedCodeF 4 (var 1) (var 0)) = true :=
      taggedCodeF_wellScoped hV1 hV0
    have hTaggedEval0 := (choraEvalWith_cd_drop M.toUniverseModel trPred
      (taggedCodeF 4 (var 1) (var 0)) hTagged0 hTagged x env7 cEnv).1 hTaggedEval
    rcases (taggedCodeF_eval M.toUniverseModel trPred 4 (var 1) (var 0)
      hV1 hV0 hTagged0 x env7 Fin.elim0).1 hTaggedEval0 with
      ⟨pv, rv, hp1, hp0, hcode⟩
    have hpv : pv = cv :=
      M.natEmbed_inj (baseObj_injective M.toUniverseModel (hp1.symm.trans he1))
    subst pv
    have hg : refGuard M iv dv av EObj :=
      ⟨hIS.1.1, hIS.1.2.1, hIS, hmem⟩
    have hsem := Hsem iv dv φ av EObj hwsφ hg
    have hSat : ChoraEvalWith M.toUniverseModel trPred
        (refFormSatF (var 6) (var 0) (var 2) (var 4))
        hTL x env7 cEnv ↔
        RefFormSatSem M.toUniverseModel (cEnv 0) iv rv av EObj := by
      have hh := refFormSatF_eval_nat M.toUniverseModel trPred
        (var 6) (var 0) (var 2) (var 4) hV6 hV0 hV2 hV4 hTL
        x env7 cEnv iv rv av hiv hp0 hav
      rwa [e4b] at hh
    have hRHS := refFormQRHSF_eval M.toUniverseModel trPred
      (var 6) (var 5) (var 4) (var 2) (var 1)
      hV6 hV5 hV4 hV2 hV1 hTR x env7 cEnv iv cv av (refU M iv)
      hiv he1 hav huEq
    rw [e4b] at hRHS
    have hsem' : RefFormSatSem M.toUniverseModel (cEnv 0) iv rv av EObj ↔
        ∃ y : M.Carrier, ∃ E' : HigherObj M.Carrier,
          M.mem y (refU M iv) ∧ E'.1 = 1 ∧
            IsLayer12Like M.toUniverseModel E' ∧
            EnvPushSem M.toUniverseModel EObj y E' ∧
            RefFormSatSem M.toUniverseModel (cEnv 0) iv cv av E' := by
      rw [← hcv] at hsem
      rw [← hcode] at hsem
      exact hsem
    exact hSat.trans (hsem'.trans hRHS.symm)

private theorem refSatFormAtomClauseF_false_eval (M : LNGNAdmissibleModel.{u})
    (hM : CoherentLNGNModel M)
    (trPred : HigherObj M.Carrier → HigherObj M.Carrier → Prop)
    (h : WellScopedChora 0 1 (refSatFormAtomClauseF false) = true)
    (x : HigherObj M.Carrier) (cEnv : Fin 1 → MetaClass M.Carrier) :
    ChoraEvalWith M.toUniverseModel trPred (refSatFormAtomClauseF false)
        h x Fin.elim0 cEnv ↔ RefSatFormE M (cEnv 0) := by
  simpa [RefSatFormE, lngnAst] using
    refSatFormAtomClauseF_eval_raw M hM trPred false h x cEnv

private theorem refSatFormAtomClauseF_true_eval (M : LNGNAdmissibleModel.{u})
    (hM : CoherentLNGNModel M)
    (trPred : HigherObj M.Carrier → HigherObj M.Carrier → Prop)
    (h : WellScopedChora 0 1 (refSatFormAtomClauseF true) = true)
    (x : HigherObj M.Carrier) (cEnv : Fin 1 → MetaClass M.Carrier) :
    ChoraEvalWith M.toUniverseModel trPred (refSatFormAtomClauseF true)
        h x Fin.elim0 cEnv ↔ RefSatFormM M (cEnv 0) := by
  simpa [RefSatFormM, lngnAst] using
    refSatFormAtomClauseF_eval_raw M hM trPred true h x cEnv

private theorem refSatFormNClauseF_eval (M : LNGNAdmissibleModel.{u})
    (hM : CoherentLNGNModel M)
    (trPred : HigherObj M.Carrier → HigherObj M.Carrier → Prop)
    (h : WellScopedChora 0 1 refSatFormNClauseF = true)
    (x : HigherObj M.Carrier) (cEnv : Fin 1 → MetaClass M.Carrier) :
    ChoraEvalWith M.toUniverseModel trPred refSatFormNClauseF
        h x Fin.elim0 cEnv ↔ RefSatFormN M (cEnv 0) := by
  simpa [RefSatFormN, lngnAst] using
    refSatFormNClauseF_eval_raw M hM trPred h x cEnv

private theorem refSatFormCClauseF_eval (M : LNGNAdmissibleModel.{u})
    (hM : CoherentLNGNModel M)
    (trPred : HigherObj M.Carrier → HigherObj M.Carrier → Prop)
    (h : WellScopedChora 0 1 refSatFormCClauseF = true)
    (x : HigherObj M.Carrier) (cEnv : Fin 1 → MetaClass M.Carrier) :
    ChoraEvalWith M.toUniverseModel trPred refSatFormCClauseF
        h x Fin.elim0 cEnv ↔ RefSatFormC M (cEnv 0) := by
  simpa [RefSatFormC, lngnAst] using
    refSatFormCClauseF_eval_raw M hM trPred h x cEnv

private theorem refSatFormQClauseF_eval (M : LNGNAdmissibleModel.{u})
    (hM : CoherentLNGNModel M)
    (trPred : HigherObj M.Carrier → HigherObj M.Carrier → Prop)
    (h : WellScopedChora 0 1 refSatFormQClauseF = true)
    (x : HigherObj M.Carrier) (cEnv : Fin 1 → MetaClass M.Carrier) :
    ChoraEvalWith M.toUniverseModel trPred refSatFormQClauseF
        h x Fin.elim0 cEnv ↔ RefSatFormQ M (cEnv 0) := by
  simpa [RefSatFormQ, lngnAst] using
    refSatFormQClauseF_eval_raw M hM trPred h x cEnv

/-- Exact evaluation of the combined relative Tarski closure formula. -/
theorem refSatClosedF_eval (M : LNGNAdmissibleModel.{u})
    (hM : CoherentLNGNModel M)
    (trPred : HigherObj M.Carrier → HigherObj M.Carrier → Prop)
    (h : WellScopedChora 0 1 refSatClosedF = true)
    (x : HigherObj M.Carrier) (cEnv : Fin 1 → MetaClass M.Carrier) :
    ChoraEvalWith M.toUniverseModel trPred refSatClosedF
        h x Fin.elim0 cEnv ↔
      RefSatClosed M (cEnv 0) := by
  have hC := h
  unfold refSatClosedF refSatFormClosedF at hC ⊢
  unfold RefSatClosed RefSatTermClosed RefSatFormClosed
  have hT := wf_andF_left hC
  have hF := wf_andF_right hC
  rw [andF_eval_canon M.toUniverseModel trPred _ _ hC hT hF]
  rw [refSatTermClosedF_eval M hM trPred x cEnv]
  unfold RefSatTermClosed
  have hF1 := wf_andF_left hF
  have hFR1 := wf_andF_right hF
  have hF2 := wf_andF_left hFR1
  have hFR2 := wf_andF_right hFR1
  have hN := wf_andF_left hFR2
  have hFR3 := wf_andF_right hFR2
  have hCc := wf_andF_left hFR3
  have hQ := wf_andF_right hFR3
  rw [andF_eval_canon M.toUniverseModel trPred _ _ hF hF1 hFR1]
  rw [andF_eval_canon M.toUniverseModel trPred _ _ hFR1 hF2 hFR2]
  rw [andF_eval_canon M.toUniverseModel trPred _ _ hFR2 hN hFR3]
  rw [andF_eval_canon M.toUniverseModel trPred _ _ hFR3 hCc hQ]
  simp only [refSatFormAtomClauseF_false_eval M hM trPred hF1 x cEnv,
    refSatFormAtomClauseF_true_eval M hM trPred hF2 x cEnv,
    refSatFormNClauseF_eval M hM trPred hN x cEnv,
    refSatFormCClauseF_eval M hM trPred hCc x cEnv,
    refSatFormQClauseF_eval M hM trPred hQ x cEnv]

end
