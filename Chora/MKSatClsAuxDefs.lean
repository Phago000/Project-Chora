/-
Copyright (c) 2026 Project Chora. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Project Chora
-/
module
public import Chora.MKSatAtomEval
/-! The object-language Tarski clause for MK class-membership atoms. -/
set_option linter.style.longLine false
set_option linter.unusedSimpArgs false
set_option linter.style.multiGoal false
set_option linter.longDeclaration false
@[expose] public section
universe u
/-- Exact evaluation of the class-membership atom. -/
theorem mkClsMemAtomF_eval_exists (M : UniverseModel.{u})
    (trPred : HigherObj M.Carrier → HigherObj M.Carrier → Prop)
    {dep : ℕ} (uCode cIdx a E val : ChoraTerm)
    (hu : WellScopedChoraTerm dep uCode = true)
    (hc : WellScopedChoraTerm dep cIdx = true)
    (ha : WellScopedChoraTerm dep a = true)
    (hE : WellScopedChoraTerm dep E = true)
    (hval : WellScopedChoraTerm dep val = true)
    (h : WellScopedChora dep 0 (mkClsMemAtomF uCode cIdx a E val) = true)
    (x : HigherObj M.Carrier) (env : Fin dep → HigherObj M.Carrier)
    (cEnv : Fin 0 → MetaClass M.Carrier)
    (uv cidx : ℕ) (av : M.Carrier) (Ev : HigherObj M.Carrier)
    (huv : ChoraEvalTerm M uCode hu x env = baseObj M (M.natEmbed uv))
    (hcidx : ChoraEvalTerm M cIdx hc x env = baseObj M (M.natEmbed cidx))
    (hav : ChoraEvalTerm M a ha x env = baseObj M av)
    (hEv : ChoraEvalTerm M E hE x env = Ev) :
    ChoraEvalWith M trPred (mkClsMemAtomF uCode cIdx a E val) h x env cEnv ↔
      ∃ valv : M.Carrier, ChoraEvalTerm M val hval x env = baseObj M valv ∧
        MkVarEvalSem M uv av Ev valv ∧ ClsLookupSem M Ev cidx valv := by
  unfold mkClsMemAtomF at h ⊢
  have hLeftW : WellScopedChora dep 0
      (mkVarEvalF uCode a E val) = true :=
    mkVarEvalF_wellScoped hu ha hE hval
  have hRightW : WellScopedChora dep 0 (clsLookupF E cIdx val) = true :=
    clsLookupF_wellScoped hE hc hval
  have h' : WellScopedChora dep 0
      (andF (mkVarEvalF uCode a E val) (clsLookupF E cIdx val)) = true :=
    andF_wellScoped hLeftW hRightW
  rw [choraEvalWith_proof_irrel M trPred _ h h' x env cEnv]
  change ChoraEvalWith M trPred
    (andF (mkVarEvalF uCode a E val) (clsLookupF E cIdx val)) h' x env cEnv ↔ _
  rw [andF_eval_canon M trPred _ _ h' hLeftW hRightW x env cEnv]
  constructor
  · rintro ⟨hVarE, hClsE⟩
    rcases (mkVarEvalF_eval_exists M trPred uCode a E val hu ha hE hval
      hLeftW x env cEnv uv av Ev huv hav hEv).1 hVarE with
      ⟨valv, hvalv, hsem⟩
    rcases (clsLookupF_eval M trPred E cIdx val hE hc hval hRightW
      x env cEnv).1 hClsE with ⟨cv, zv, hcv, hzv, hlook⟩
    have hcv' : cv = cidx :=
      M.natEmbed_inj (baseObj_injective M (hcv.symm.trans hcidx))
    have hzv' : zv = valv :=
      baseObj_injective M (hzv.symm.trans hvalv)
    exact ⟨valv, hvalv, hsem, by simpa only [hcv', hzv', hEv] using hlook⟩
  · rintro ⟨valv, hvalv, hsem, hlook⟩
    refine ⟨?_, ?_⟩
    · exact (mkVarEvalF_eval_exists M trPred uCode a E val hu ha hE hval
        hLeftW x env cEnv uv av Ev huv hav hEv).2 ⟨valv, hvalv, hsem⟩
    · apply (clsLookupF_eval M trPred E cIdx val hE hc hval hRightW
        x env cEnv).2
      refine ⟨cidx, valv, ?_, ?_, ?_⟩
      · rw [hcidx]
      · exact hvalv
      · simpa only [hEv] using hlook
/-- Right-hand side formula for the class-membership clause. -/
def mkClauseMCRhsF (u cIdx a E : ChoraTerm) : ChoraFormula :=
  existsF (mkClsMemAtomF (liftTerm 1 u) (liftTerm 1 cIdx)
    (liftTerm 1 a) (liftTerm 1 E) (var 0))
theorem mkClauseMCRhsF_wellScoped {d : ℕ} {u cIdx a E : ChoraTerm}
    (hu : WellScopedChoraTerm d u = true)
    (hc : WellScopedChoraTerm d cIdx = true)
    (ha : WellScopedChoraTerm d a = true)
    (hE : WellScopedChoraTerm d E = true) :
    WellScopedChora d 0 (mkClauseMCRhsF u cIdx a E) = true := by
  unfold mkClauseMCRhsF
  apply existsF_wellScoped
  exact mkClsMemAtomF_wellScoped (wellScoped_liftTerm 1 hu)
    (wellScoped_liftTerm 1 hc) (wellScoped_liftTerm 1 ha)
    (wellScoped_liftTerm 1 hE) (wellScoped_var (d := d + 1) (by omega))
theorem mkClauseMCRhsF_noTr (u cIdx a E : ChoraTerm) :
    noTr (mkClauseMCRhsF u cIdx a E) = true := by
  simp [mkClauseMCRhsF, existsF, noTr, mkClsMemAtomF_noTr]
theorem mkClauseMCRhsF_len_le (u cIdx a E : ChoraTerm) :
    (mkClauseMCRhsF u cIdx a E).len ≤
      10000000 * ((encodeChoraTerm u).length + (encodeChoraTerm cIdx).length +
        (encodeChoraTerm a).length + (encodeChoraTerm E).length) +
        3000000000 := by
  have h := mkClsMemAtomF_len_le (liftTerm 1 u) (liftTerm 1 cIdx)
    (liftTerm 1 a) (liftTerm 1 E) (var 0)
  have hu := liftTerm_len_le 1 u
  have hc := liftTerm_len_le 1 cIdx
  have ha := liftTerm_len_le 1 a
  have hE := liftTerm_len_le 1 E
  have hv := var_len 0
  simp only [mkClauseMCRhsF, existsF_len] at *
  omega
