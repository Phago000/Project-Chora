/-
Copyright (c) 2026 Project Chora. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Project Chora
-/
module

public import Chora.LNGNRefSatSem

/-!
# Object-language guard for the relative term clauses

The guard bundles the carrier equality `u = U(CNF(i))`, the restricted
exact-environment predicate, base membership of the argument, and base-ness
of the result.
-/

set_option linter.style.longLine false
set_option linter.unusedSimpArgs false
set_option linter.style.multiGoal false
@[expose] public section

universe u

/-- Object-language guard shared by the relative term clauses. -/
def refTermGuardF (i u E depth a val : ChoraTerm) : ChoraFormula :=
  andF (univCarrierAtF i u)
    (andF (isEnvOfDepthInUF E depth u)
      (andF (baseF a) (andF (.m a u) (baseF val))))

theorem refTermGuardF_wellScoped {d : ℕ} {i u E depth a val : ChoraTerm}
    (hi : WellScopedChoraTerm d i = true)
    (hu : WellScopedChoraTerm d u = true)
    (hE : WellScopedChoraTerm d E = true)
    (hd : WellScopedChoraTerm d depth = true)
    (ha : WellScopedChoraTerm d a = true)
    (hval : WellScopedChoraTerm d val = true) :
    WellScopedChora d 0 (refTermGuardF i u E depth a val) = true := by
  unfold refTermGuardF
  apply andF_wellScoped
  · exact univCarrierAtF_wellScoped hi hu
  apply andF_wellScoped
  · exact isEnvOfDepthInUF_wellScoped hE hd hu
  apply andF_wellScoped
  · exact baseF_wellScoped ha
  apply andF_wellScoped
  · exact memF_wellScoped ha hu
  · exact baseF_wellScoped hval

theorem refTermGuardF_noTr (i u E depth a val : ChoraTerm) :
    noTr (refTermGuardF i u E depth a val) = true := by
  simp [refTermGuardF, andF, noTr, univCarrierAtF_noTr,
    isEnvOfDepthInUF_noTr, baseF_noTr]

theorem refTermGuardF_len_le (i u E depth a val : ChoraTerm) :
    (refTermGuardF i u E depth a val).len ≤ 1000000000000 *
      ((encodeChoraTerm i).length + (encodeChoraTerm u).length +
        (encodeChoraTerm E).length + (encodeChoraTerm depth).length +
        (encodeChoraTerm a).length + (encodeChoraTerm val).length) +
      100000000000000 := by
  have huc := univCarrierAtF_len_le i u
  have henv := isEnvOfDepthInUF_len_le E depth u
  have hba := baseF_len_le a
  have hm := memF_len a u
  have hbv := baseF_len_le val
  simp only [refTermGuardF, andF_len]
  omega

/-- Canonical evaluation of the shared term guard. -/
theorem refTermGuardF_eval (M : LNGNAdmissibleModel.{u})
    (hM : CoherentLNGNModel M)
    (trPred : HigherObj M.Carrier → HigherObj M.Carrier → Prop) {d : ℕ}
    (i u E depth a val : ChoraTerm)
    (hi : WellScopedChoraTerm d i = true)
    (hu : WellScopedChoraTerm d u = true)
    (hE : WellScopedChoraTerm d E = true)
    (hd : WellScopedChoraTerm d depth = true)
    (ha : WellScopedChoraTerm d a = true)
    (hval : WellScopedChoraTerm d val = true)
    (h : WellScopedChora d 0 (refTermGuardF i u E depth a val) = true)
    (x : HigherObj M.Carrier) (env : Fin d → HigherObj M.Carrier)
    (cEnv : Fin 0 → MetaClass M.Carrier)
    (iv dv : ℕ) (av valv : M.Carrier) (EObj : HigherObj M.Carrier)
    (hiv : ChoraEvalTerm M.toUniverseModel i hi x env =
      baseObj M.toUniverseModel (M.natEmbed iv))
    (hEobj : ChoraEvalTerm M.toUniverseModel E hE x env = EObj)
    (hdv : ChoraEvalTerm M.toUniverseModel depth hd x env =
      baseObj M.toUniverseModel (M.natEmbed dv))
    (hav : ChoraEvalTerm M.toUniverseModel a ha x env =
      baseObj M.toUniverseModel av)
    (hvv : ChoraEvalTerm M.toUniverseModel val hval x env =
      baseObj M.toUniverseModel valv) :
    ChoraEvalWith M.toUniverseModel trPred
        (refTermGuardF i u E depth a val) h x env cEnv ↔
      ChoraEvalTerm M.toUniverseModel u hu x env =
          baseObj M.toUniverseModel (refU M iv) ∧
        IsEnvOfDepthInUSem M.toUniverseModel EObj dv (refU M iv) ∧
          M.mem av (refU M iv) := by
  unfold refTermGuardF at h ⊢
  have hUC := wf_andF_left h
  have hR1 := wf_andF_right h
  have hEnv := wf_andF_left hR1
  have hR2 := wf_andF_right hR1
  have hBa := wf_andF_left hR2
  have hR3 := wf_andF_right hR2
  have hMem := wf_andF_left hR3
  have hBv := wf_andF_right hR3
  have hUC0 : WellScopedChora d 0 (univCarrierAtF i u) = true :=
    univCarrierAtF_wellScoped hi hu
  have hEnv0 : WellScopedChora d 0 (isEnvOfDepthInUF E depth u) = true :=
    isEnvOfDepthInUF_wellScoped hE hd hu
  have hBa0 : WellScopedChora d 0 (baseF a) = true := baseF_wellScoped ha
  have hMem0 : WellScopedChora d 0 (.m a u) = true := memF_wellScoped ha hu
  have hBv0 : WellScopedChora d 0 (baseF val) = true := baseF_wellScoped hval
  rw [andF_eval_canon M.toUniverseModel trPred _ _ h hUC hR1]
  rw [andF_eval_canon M.toUniverseModel trPred _ _ hR1 hEnv hR2]
  rw [andF_eval_canon M.toUniverseModel trPred _ _ hR2 hBa hR3]
  rw [andF_eval_canon M.toUniverseModel trPred _ _ hR3 hMem hBv]
  rw [univCarrierAtF_eval_nat M hM trPred i u hi hu hUC0 x env cEnv iv hiv]
  rw [isEnvOfDepthInUF_eval M.toUniverseModel trPred E depth u hE hd hu hEnv0
    x env cEnv]
  rw [baseF_eval M.toUniverseModel trPred a hBa0 ha x env cEnv]
  rw [baseF_eval M.toUniverseModel trPred val hBv0 hval x env cEnv]
  rw [show ChoraEvalWith M.toUniverseModel trPred (.m a u) hMem0 x env cEnv ↔
      higherMem M.toUniverseModel
        (ChoraEvalTerm M.toUniverseModel a ha x env)
        (ChoraEvalTerm M.toUniverseModel u hu x env) from Iff.rfl]
  rw [hEobj, hav, hvv]
  constructor
  · rintro ⟨hUeq, ⟨dv', uv', hdv', huEq, hS⟩, _ha0, hmem, _hv0⟩
    have hdvEq : dv' = dv :=
      M.natEmbed_inj (baseObj_injective M.toUniverseModel (hdv'.symm.trans hdv))
    have huvEq : uv' = refU M iv := by
      have hU : ChoraEvalTerm M.toUniverseModel u hu x env =
          baseObj M.toUniverseModel uv' := huEq
      exact baseObj_injective M.toUniverseModel (hU.symm.trans hUeq)
    refine ⟨hUeq, ?_, ?_⟩
    · simpa [hdvEq, huvEq] using hS
    · have hmem' : higherMem M.toUniverseModel
          (baseObj M.toUniverseModel av) (baseObj M.toUniverseModel (refU M iv)) := by
        rw [← hUeq]
        exact hmem
      simpa [baseObj, higherMem_base] using hmem'
  · rintro ⟨hUeq, hS, hmem⟩
    refine ⟨hUeq, ?_, rfl, ?_, rfl⟩
    · exact ⟨dv, refU M iv, hdv, hUeq, hS⟩
    · have hmem' : higherMem M.toUniverseModel
          (baseObj M.toUniverseModel av) (baseObj M.toUniverseModel (refU M iv)) := by
        simpa [baseObj, higherMem_base] using hmem
      rw [hUeq]
      exact hmem'

/-- Existential form of the universe-carrier evaluation lemma. -/
theorem univCarrierAtF_eval_exists (M : LNGNAdmissibleModel.{u})
    (hM : CoherentLNGNModel M)
    (trPred : HigherObj M.Carrier → HigherObj M.Carrier → Prop) {d : ℕ}
    (i u : ChoraTerm) (hi : WellScopedChoraTerm d i = true)
    (hu : WellScopedChoraTerm d u = true)
    (h : WellScopedChora d 0 (univCarrierAtF i u) = true)
    (x : HigherObj M.Carrier) (env : Fin d → HigherObj M.Carrier)
    (cEnv : Fin 0 → MetaClass M.Carrier) :
    ChoraEvalWith M.toUniverseModel trPred (univCarrierAtF i u) h x env cEnv ↔
      ∃ iv : ℕ,
        ChoraEvalTerm M.toUniverseModel i hi x env =
            baseObj M.toUniverseModel (M.natEmbed iv) ∧
          ChoraEvalTerm M.toUniverseModel u hu x env =
            baseObj M.toUniverseModel (univCarrier M (cnfOfNat iv)) := by
  let h0 := h
  unfold univCarrierAtF at h ⊢
  have hStd := wf_andF_left h
  have hRest := wf_andF_right h
  constructor
  · intro hE
    have hStdE := ((andF_eval_canon M.toUniverseModel trPred _ _ h hStd hRest
      x env cEnv).1 hE).1
    rw [stdNatF_eval M.toUniverseModel trPred i hStd hi x env cEnv] at hStdE
    rcases hStdE with ⟨iv, hiv⟩
    have hE' : ChoraEvalWith M.toUniverseModel trPred (univCarrierAtF i u) h0
        x env cEnv := by
      simpa only [univCarrierAtF] using hE
    exact ⟨iv, hiv, (univCarrierAtF_eval_nat M hM trPred i u hi hu h0
      x env cEnv iv hiv).1 hE'⟩
  · rintro ⟨iv, hiv, huEq⟩
    have hE' : ChoraEvalWith M.toUniverseModel trPred (univCarrierAtF i u) h0
        x env cEnv :=
      (univCarrierAtF_eval_nat M hM trPred i u hi hu h0 x env cEnv iv hiv).2 huEq
    simpa only [univCarrierAtF] using hE'

/-- Existential decomposition of the shared term guard, used to analyse
arbitrary quantified assignments in the object-language clauses. -/
theorem refTermGuardF_eval_exists (M : LNGNAdmissibleModel.{u})
    (hM : CoherentLNGNModel M)
    (trPred : HigherObj M.Carrier → HigherObj M.Carrier → Prop) {d : ℕ}
    (i u E depth a val : ChoraTerm)
    (hi : WellScopedChoraTerm d i = true)
    (hu : WellScopedChoraTerm d u = true)
    (hE : WellScopedChoraTerm d E = true)
    (hd : WellScopedChoraTerm d depth = true)
    (ha : WellScopedChoraTerm d a = true)
    (hval : WellScopedChoraTerm d val = true)
    (h : WellScopedChora d 0 (refTermGuardF i u E depth a val) = true)
    (x : HigherObj M.Carrier) (env : Fin d → HigherObj M.Carrier)
    (cEnv : Fin 0 → MetaClass M.Carrier) :
    ChoraEvalWith M.toUniverseModel trPred
        (refTermGuardF i u E depth a val) h x env cEnv ↔
      ∃ (iv : ℕ) (av valv : M.Carrier),
        ChoraEvalTerm M.toUniverseModel i hi x env =
            baseObj M.toUniverseModel (M.natEmbed iv) ∧
          ChoraEvalTerm M.toUniverseModel u hu x env =
            baseObj M.toUniverseModel (refU M iv) ∧
          ∃ dv : ℕ,
            ChoraEvalTerm M.toUniverseModel depth hd x env =
                baseObj M.toUniverseModel (M.natEmbed dv) ∧
              ChoraEvalTerm M.toUniverseModel a ha x env =
                  baseObj M.toUniverseModel av ∧
                ChoraEvalTerm M.toUniverseModel val hval x env =
                    baseObj M.toUniverseModel valv ∧
                  IsEnvOfDepthInUSem M.toUniverseModel
                      (ChoraEvalTerm M.toUniverseModel E hE x env) dv (refU M iv) ∧
                    M.mem av (refU M iv) := by
  unfold refTermGuardF at h ⊢
  have hUC := wf_andF_left h
  have hR1 := wf_andF_right h
  have hEnv := wf_andF_left hR1
  have hR2 := wf_andF_right hR1
  have hBa := wf_andF_left hR2
  have hR3 := wf_andF_right hR2
  have hMem := wf_andF_left hR3
  have hBv := wf_andF_right hR3
  have hUC0 : WellScopedChora d 0 (univCarrierAtF i u) = true :=
    univCarrierAtF_wellScoped hi hu
  have hEnv0 : WellScopedChora d 0 (isEnvOfDepthInUF E depth u) = true :=
    isEnvOfDepthInUF_wellScoped hE hd hu
  have hBa0 : WellScopedChora d 0 (baseF a) = true := baseF_wellScoped ha
  have hMem0 : WellScopedChora d 0 (.m a u) = true := memF_wellScoped ha hu
  have hBv0 : WellScopedChora d 0 (baseF val) = true := baseF_wellScoped hval
  rw [andF_eval_canon M.toUniverseModel trPred _ _ h hUC hR1]
  rw [andF_eval_canon M.toUniverseModel trPred _ _ hR1 hEnv hR2]
  rw [andF_eval_canon M.toUniverseModel trPred _ _ hR2 hBa hR3]
  rw [andF_eval_canon M.toUniverseModel trPred _ _ hR3 hMem hBv]
  rw [univCarrierAtF_eval_exists M hM trPred i u hi hu hUC0 x env cEnv]
  rw [isEnvOfDepthInUF_eval M.toUniverseModel trPred E depth u hE hd hu hEnv0
    x env cEnv]
  rw [baseF_eval M.toUniverseModel trPred a hBa0 ha x env cEnv]
  rw [baseF_eval M.toUniverseModel trPred val hBv0 hval x env cEnv]
  rw [show ChoraEvalWith M.toUniverseModel trPred (.m a u) hMem0 x env cEnv ↔
      higherMem M.toUniverseModel
        (ChoraEvalTerm M.toUniverseModel a ha x env)
        (ChoraEvalTerm M.toUniverseModel u hu x env) from Iff.rfl]
  constructor
  · rintro ⟨⟨iv, hiv, huEq⟩, ⟨dv, uv, hdv, huEq2, hS⟩, ha0, hmem, hv0⟩
    have huvEq : uv = refU M iv :=
      baseObj_injective M.toUniverseModel (huEq2.symm.trans huEq)
    rcases exists_baseObj_of_zero ha0 with ⟨av, hav⟩
    rcases exists_baseObj_of_zero hv0 with ⟨valv, hvalEq⟩
    have hmem' : M.mem av (refU M iv) := by
      have hm := hmem
      rw [hav, huEq, baseObj, baseObj, higherMem_base] at hm
      exact hm
    have hS' : IsEnvOfDepthInUSem M.toUniverseModel
        (ChoraEvalTerm M.toUniverseModel E hE x env) dv (refU M iv) := by
      simpa [huvEq] using hS
    refine ⟨iv, av, valv, hiv, huEq, dv, hdv, hav, hvalEq, hS', hmem'⟩
  · rintro ⟨iv, av, valv, hiv, huEq, dv, hdv, hav, hvalEq, hS, hmem⟩
    refine ⟨⟨iv, hiv, huEq⟩, ⟨dv, refU M iv, hdv, huEq, hS⟩, ?_, ?_, ?_⟩
    · rw [hav]
      rfl
    · have hm : higherMem M.toUniverseModel
          (baseObj M.toUniverseModel av) (baseObj M.toUniverseModel (refU M iv)) := by
        simpa [baseObj, higherMem_base] using hmem
      rw [hav, huEq]
      exact hm
    · rw [hvalEq]
      rfl

end
