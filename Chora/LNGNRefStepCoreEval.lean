/-
Copyright (c) 2026 Project Chora. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Project Chora
-/
module

public import Chora.LNGNRefStepCore
public import Chora.LNGNRefSatFormClauses
public import Chora.ReferenceLNGN

/-!
# Evaluation of the relative step definitions

These are the relative analogues of the evaluation proofs in `FOUStepDef`.
-/

set_option linter.style.longLine false
set_option linter.unusedSimpArgs false
set_option linter.style.multiGoal false
set_option linter.longDeclaration false
set_option linter.privateModule false
set_option linter.style.emptyLine false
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
    (a : HigherObj M.Carrier) (env : Fin d → HigherObj M.Carrier)
    (cEnv : Fin cd → MetaClass M.Carrier) :
    ChoraEvalWith M trPred (iffF φ ψ) h a env cEnv ↔
      (ChoraEvalWith M trPred φ hφ a env cEnv ↔
        ChoraEvalWith M trPred ψ hψ a env cEnv) := by
  rw [iffF_eval M trPred]

private theorem eqF_eval_canon (M : UniverseModel.{u})
    (trPred : HigherObj M.Carrier → HigherObj M.Carrier → Prop) {d cd : ℕ}
    (u v : ChoraTerm) (hu : WellScopedChoraTerm d u = true)
    (hv : WellScopedChoraTerm d v = true)
    (h : WellScopedChora d cd (.e u v) = true)
    (a : HigherObj M.Carrier) (env : Fin d → HigherObj M.Carrier)
    (cEnv : Fin cd → MetaClass M.Carrier) :
    ChoraEvalWith M trPred (.e u v) h a env cEnv ↔
      ChoraEvalTerm M u hu a env = ChoraEvalTerm M v hv a env := by
  change ChoraEvalTerm M u ((Bool.and_eq_true _ _).mp h).1 a env =
    ChoraEvalTerm M v ((Bool.and_eq_true _ _).mp h).2 a env ↔ _
  rw [choraEvalTerm_proof_irrel M d u _ hu,
    choraEvalTerm_proof_irrel M d v _ hv]

private theorem memF_eval_canon (M : UniverseModel.{u})
    (trPred : HigherObj M.Carrier → HigherObj M.Carrier → Prop) {d cd : ℕ}
    (u v : ChoraTerm) (hu : WellScopedChoraTerm d u = true)
    (hv : WellScopedChoraTerm d v = true)
    (h : WellScopedChora d cd (.m u v) = true)
    (a : HigherObj M.Carrier) (env : Fin d → HigherObj M.Carrier)
    (cEnv : Fin cd → MetaClass M.Carrier) :
    ChoraEvalWith M trPred (.m u v) h a env cEnv ↔
      higherMem M (ChoraEvalTerm M u hu a env) (ChoraEvalTerm M v hv a env) := by
  change higherMem M (ChoraEvalTerm M u ((Bool.and_eq_true _ _).mp h).1 a env)
    (ChoraEvalTerm M v ((Bool.and_eq_true _ _).mp h).2 a env) ↔ _
  rw [choraEvalTerm_proof_irrel M d u _ hu,
    choraEvalTerm_proof_irrel M d v _ hv]

/-- Evaluation of the relative definition predicate. -/
theorem refDefInAtSF_eval_code (M : LNGNAdmissibleModel.{u})
    (hM : CoherentLNGNModel M)
    (trPred : HigherObj M.Carrier → HigherObj M.Carrier → Prop) {d : ℕ}
    (i fc m : ChoraTerm)
    (hi : WellScopedChoraTerm d i = true)
    (hfc : WellScopedChoraTerm d fc = true)
    (hm : WellScopedChoraTerm d m = true)
    (h : WellScopedChora d 1 (refDefInAtSF i fc m) = true)
    (x : HigherObj M.Carrier) (env : Fin d → HigherObj M.Carrier)
    (cEnv : Fin 1 → MetaClass M.Carrier)
    (hclosed : RefSatClosed M (cEnv 0))
    (φ : LNGNFormula) (hws0 : WellScoped 0 φ = true)
    (iv fcV mV : ℕ)
    (hiv : ChoraEvalTerm M.toUniverseModel i hi x env =
      baseObj M.toUniverseModel (M.natEmbed iv))
    (hfcv : ChoraEvalTerm M.toUniverseModel fc hfc x env =
      baseObj M.toUniverseModel (M.natEmbed fcV))
    (hmv : ChoraEvalTerm M.toUniverseModel m hm x env =
      baseObj M.toUniverseModel (M.natEmbed mV))
    (hfcφ : fcV = lngnAst φ) :
    ChoraEvalWith M.toUniverseModel trPred (refDefInAtSF i fc m)
        h x env cEnv ↔ LNGNDefIn M iv φ mV := by
  unfold refDefInAtSF at h ⊢
  have hI := wf_andF_left h
  have hR1 := wf_andF_right h
  have hFC := wf_andF_left hR1
  have hR2 := wf_andF_right hR1
  have hMs := wf_andF_left hR2
  have hEx := wf_andF_right hR2
  have hExBody := wf_existsF_body hEx
  have hEx1 := wf_existsF_body hExBody
  have hUC := wf_andF_left hEx1
  have hR3 := wf_andF_right hEx1
  have hBlk := wf_andF_left hR3
  have hR4 := wf_andF_right hR3
  have hLay := wf_andF_left hR4
  have hR5 := wf_andF_right hR4
  have hEmpty := wf_andF_left hR5
  have hFor := wf_andF_right hR5
  have hImp := wf_forallF_body hFor
  have hAnt := wf_impF_left hImp
  have hCons := wf_impF_right hImp
  have hFS := wf_iffF_left hCons
  have hEq := wf_iffF_right hCons
  have hV0d1 : WellScopedChoraTerm (d + 1) (var 0) = true :=
    wellScoped_var (d := d + 1) (by omega)
  have hV0d2 : WellScopedChoraTerm (d + 2) (var 0) = true :=
    wellScoped_var (d := d + 2) (by omega)
  have hV1d2 : WellScopedChoraTerm (d + 2) (var 1) = true :=
    wellScoped_var (d := d + 2) (k := 1) (by omega)
  have hV0d3 : WellScopedChoraTerm (d + 3) (var 0) = true :=
    wellScoped_var (d := d + 3) (by omega)
  have hV1d3 : WellScopedChoraTerm (d + 3) (var 1) = true :=
    wellScoped_var (d := d + 3) (k := 1) (by omega)
  have hI0 : WellScopedChora d 0 (stdNatF i) = true := stdNatF_wellScoped hi
  have hFC0 : WellScopedChora d 0 (stdNatF fc) = true := stdNatF_wellScoped hfc
  have hM0 : WellScopedChora d 0 (stdNatF m) = true := stdNatF_wellScoped hm
  have hUC0 : WellScopedChora (d + 2) 0
      (univCarrierAtF (liftTerm 2 i) (var 1)) = true :=
    univCarrierAtF_wellScoped (wellScoped_liftTerm 2 hi) hV1d2
  have hBlk0 : WellScopedChora (d + 2) 0 (isBlock1F (var 0)) = true :=
    isBlock1F_wellScoped hV0d2
  have hLay0 : WellScopedChora (d + 2) 0 (isLayer12LikeF (var 0)) = true :=
    isLayer12LikeF_wellScoped hV0d2
  have hEmpty0 : WellScopedChora (d + 2) 0 (envEmptyF (var 0)) = true :=
    envEmptyF_wellScoped hV0d2
  have hAnt0 : WellScopedChora (d + 3) 0
      (andF (baseF (var 0)) (.m (var 0) (var 2))) = true := by
    apply andF_wellScoped
    · exact baseF_wellScoped hV0d3
    · exact memF_wellScoped hV0d3
        (wellScoped_var (d := d + 3) (k := 2) (by omega))
  have hFix : WellScopedChora (d + 3) 0
      (baseF (var 0)) = true := baseF_wellScoped hV0d3
  have hMemFix : WellScopedChora (d + 3) 0 (.m (var 0) (var 2)) = true :=
    memF_wellScoped hV0d3 (wellScoped_var (d := d + 3) (k := 2) (by omega))
  rw [andF_eval_canon M.toUniverseModel trPred _ _ h hI hR1]
  simp only [andF_eval_canon M.toUniverseModel trPred _ _ hR1 hFC hR2,
    andF_eval_canon M.toUniverseModel trPred _ _ hR2 hMs hEx,
    existsF_eval_canon M.toUniverseModel trPred _ hEx hExBody,
    existsF_eval_canon M.toUniverseModel trPred _ hExBody hEx1,
    andF_eval_canon M.toUniverseModel trPred _ _ hEx1 hUC hR3,
    andF_eval_canon M.toUniverseModel trPred _ _ hR3 hBlk hR4,
    andF_eval_canon M.toUniverseModel trPred _ _ hR4 hLay hR5,
    andF_eval_canon M.toUniverseModel trPred _ _ hR5 hEmpty hFor,
    forallF_eval_canon M.toUniverseModel trPred _ hFor hImp,
    impF_eval_canon M.toUniverseModel trPred _ _ hImp hAnt hCons,
    iffF_eval_canon M.toUniverseModel trPred _ _ hCons hFS hEq,
    choraEvalWith_cd_drop M.toUniverseModel trPred (stdNatF i) hI0 hI _ _ cEnv,
    choraEvalWith_cd_drop M.toUniverseModel trPred (stdNatF fc) hFC0 hFC _ _ cEnv,
    choraEvalWith_cd_drop M.toUniverseModel trPred (stdNatF m) hM0 hMs _ _ cEnv,
    choraEvalWith_cd_drop M.toUniverseModel trPred
      (univCarrierAtF (liftTerm 2 i) (var 1)) hUC0 hUC _ _ cEnv,
    choraEvalWith_cd_drop M.toUniverseModel trPred (isBlock1F (var 0)) hBlk0 hBlk _ _ cEnv,
    choraEvalWith_cd_drop M.toUniverseModel trPred (isLayer12LikeF (var 0)) hLay0 hLay _ _ cEnv,
    choraEvalWith_cd_drop M.toUniverseModel trPred (envEmptyF (var 0)) hEmpty0 hEmpty _ _ cEnv,
    choraEvalWith_cd_drop M.toUniverseModel trPred
      (andF (baseF (var 0)) (.m (var 0) (var 2))) hAnt0 hAnt _ _ cEnv,
    stdNatF_eval M.toUniverseModel trPred i hI0 hi _ _ _,
    stdNatF_eval M.toUniverseModel trPred fc hFC0 hfc _ _ _,
    stdNatF_eval M.toUniverseModel trPred m hM0 hm _ _ _,
    isBlock1F_eval M.toUniverseModel trPred (var 0) hV0d2 hBlk0 _ _ _,
    isLayer12LikeF_eval M.toUniverseModel trPred (var 0) hV0d2 hLay0 _ _ _,
    envEmptyF_eval M.toUniverseModel trPred (var 0) hV0d2 hEmpty0 _ _ _,
    andF_eval_canon M.toUniverseModel trPred _ _ hAnt0 hFix hMemFix,
    baseF_eval M.toUniverseModel trPred (var 0) hFix hV0d3 _ _ _,
    choraEvalTerm_var_zero, choraEvalTerm_var_succ_auto,
    choraEvalTerm_liftTerm_succ, choraEvalTerm_liftTerm_zero_auto,
    choraEvalTerm_proof_irrel M.toUniverseModel d i _ hi,
    choraEvalTerm_proof_irrel M.toUniverseModel d fc _ hfc,
    choraEvalTerm_proof_irrel M.toUniverseModel d m _ hm]
  have hstdI : ∃ k : ℕ, ChoraEvalTerm M.toUniverseModel i hi x env =
      baseObj M.toUniverseModel (M.natEmbed k) := ⟨iv, hiv⟩
  have hstdFC : ∃ k : ℕ, ChoraEvalTerm M.toUniverseModel fc hfc x env =
      baseObj M.toUniverseModel (M.natEmbed k) := ⟨fcV, hfcv⟩
  have hstdM : ∃ k : ℕ, ChoraEvalTerm M.toUniverseModel m hm x env =
      baseObj M.toUniverseModel (M.natEmbed k) := ⟨mV, hmv⟩
  simp only [hstdI, hstdFC, hstdM, true_and]
  constructor
  · rintro ⟨y, y1, hUCE, hy1block, hy1lay, hy1empty, hForall⟩
    have hyEq : y = baseObj M.toUniverseModel (univCarrier M (cnfOfNat iv)) := by
      have hmi2 : ChoraEvalTerm M.toUniverseModel (liftTerm 2 i)
          (wellScoped_liftTerm 2 hi) x
          (choraPushEnv y1 (choraPushEnv y env)) =
          baseObj M.toUniverseModel (M.natEmbed iv) := by
        simpa [choraEvalTerm_liftTerm_succ, choraEvalTerm_liftTerm_zero_auto,
          choraEvalTerm_proof_irrel M.toUniverseModel d i _ hi] using hiv
      have hU := (univCarrierAtF_eval_nat M hM trPred (liftTerm 2 i) (var 1)
        (wellScoped_liftTerm 2 hi) hV1d2 hUC0 x
        (choraPushEnv y1 (choraPushEnv y env)) Fin.elim0 iv hmi2).1 hUCE
      have hyeval : ChoraEvalTerm M.toUniverseModel (var 1) hV1d2 x
          (choraPushEnv y1 (choraPushEnv y env)) = y := by
        simp [choraEvalTerm_var_zero, choraEvalTerm_var_succ_auto]
      rwa [hyeval] at hU
    have henvExact : EnvMatchesExact M.toUniverseModel y1 Fin.elim0 :=
      (envMatchesExact_empty_iff M.toUniverseModel y1).2 hy1empty
    refine ⟨hws0, fun z hzmem => ?_⟩
    let env3 : Fin (d + 3) → HigherObj M.Carrier :=
      choraPushEnv (baseObj M.toUniverseModel z)
        (choraPushEnv y1 (choraPushEnv y env))
    have hmemEval : ChoraEvalWith M.toUniverseModel trPred
        (.m (var 0) (var 2)) hMemFix x env3 Fin.elim0 := by
      change higherMem M.toUniverseModel
        (ChoraEvalTerm M.toUniverseModel (var 0) hV0d3 x env3)
        (ChoraEvalTerm M.toUniverseModel (var 2)
          (wellScoped_var (d := d + 3) (k := 2) (by omega)) x env3)
      simp [env3, hyEq, baseObj, higherMem_base, choraEvalTerm_var_zero,
        choraEvalTerm_var_succ_auto]
      exact hzmem
    have hiff := hForall (baseObj M.toUniverseModel z) ⟨rfl, hmemEval⟩
    have hi3 : ChoraEvalTerm M.toUniverseModel (liftTerm 3 i)
        (wellScoped_liftTerm 3 hi) x env3 =
        baseObj M.toUniverseModel (M.natEmbed iv) := by
      simpa [env3, choraEvalTerm_liftTerm_succ, choraEvalTerm_liftTerm_zero_auto,
        choraEvalTerm_proof_irrel M.toUniverseModel d i _ hi] using hiv
    have hfc3 : ChoraEvalTerm M.toUniverseModel (liftTerm 3 fc)
        (wellScoped_liftTerm 3 hfc) x env3 =
        baseObj M.toUniverseModel (M.natEmbed fcV) := by
      simpa [env3, choraEvalTerm_liftTerm_succ, choraEvalTerm_liftTerm_zero_auto,
        choraEvalTerm_proof_irrel M.toUniverseModel d fc _ hfc] using hfcv
    have hz0 : ChoraEvalTerm M.toUniverseModel (var 0) hV0d3 x env3 =
        baseObj M.toUniverseModel z := by
      simp [env3, choraEvalTerm_var_zero]
    have hy1Eval : ChoraEvalTerm M.toUniverseModel (var 1) hV1d3 x env3 = y1 := by
      simp [env3, choraEvalTerm_var_zero, choraEvalTerm_var_succ_auto]
    have hFormEval := refFormSatF_eval_nat M.toUniverseModel trPred
      (liftTerm 3 i) (liftTerm 3 fc) (var 0) (var 1)
      (wellScoped_liftTerm 3 hi) (wellScoped_liftTerm 3 hfc)
      hV0d3 hV1d3 hFS x env3 cEnv iv fcV z hi3 hfc3 hz0
    rw [hy1Eval, hfcφ] at hFormEval
    have hFormClosed := refSat_form_iff M hclosed iv φ hws0 z
      (E := y1) (env := Fin.elim0) hy1block hy1lay henvExact hzmem
      (fun j => Fin.elim0 j)
    have hFormIff : ChoraEvalWith M.toUniverseModel trPred
        (refFormSatF (liftTerm 3 i) (liftTerm 3 fc) (var 0) (var 1))
        hFS x env3 cEnv ↔ LNGNEvalIn M (cnfOfNat iv) φ hws0 z Fin.elim0 :=
      hFormEval.trans hFormClosed
    have hm3 : ChoraEvalTerm M.toUniverseModel (liftTerm 3 m)
        (wellScoped_liftTerm 3 hm) x env3 =
        baseObj M.toUniverseModel (M.natEmbed mV) := by
      simpa [env3, choraEvalTerm_liftTerm_succ, choraEvalTerm_liftTerm_zero_auto,
        choraEvalTerm_proof_irrel M.toUniverseModel d m _ hm] using hmv
    have hEqIff : ChoraEvalWith M.toUniverseModel trPred
        (.e (var 0) (liftTerm 3 m)) hEq x env3 cEnv ↔
        z = M.natEmbed mV := by
      have h := eqF_eval_canon M.toUniverseModel trPred (var 0) (liftTerm 3 m)
        hV0d3 (wellScoped_liftTerm 3 hm) hEq x env3 cEnv
      rw [hz0, hm3] at h
      refine h.trans ?_
      constructor
      · intro hh
        exact baseObj_injective M.toUniverseModel hh
      · intro hh
        rw [hh]
    exact hFormIff.symm.trans (hiff.trans hEqIff)
  · rintro ⟨hws, hdef⟩
    let y : HigherObj M.Carrier :=
      baseObj M.toUniverseModel (univCarrier M (cnfOfNat iv))
    let y1 : HigherObj M.Carrier := envObj M.toUniverseModel Fin.elim0
    refine ⟨y, y1, ?_, rfl, isLayer12Like_envObj M.toUniverseModel Fin.elim0, ?_, ?_⟩
    · have hmi2 : ChoraEvalTerm M.toUniverseModel (liftTerm 2 i)
          (wellScoped_liftTerm 2 hi) x
          (choraPushEnv y1 (choraPushEnv y env)) =
          baseObj M.toUniverseModel (M.natEmbed iv) := by
        simpa [y, y1, choraEvalTerm_liftTerm_succ, choraEvalTerm_liftTerm_zero_auto,
          choraEvalTerm_proof_irrel M.toUniverseModel d i _ hi] using hiv
      apply (univCarrierAtF_eval_nat M hM trPred (liftTerm 2 i) (var 1)
        (wellScoped_liftTerm 2 hi) hV1d2 hUC0 x
        (choraPushEnv y1 (choraPushEnv y env)) Fin.elim0 iv hmi2).2
      simp [y, y1, choraEvalTerm_var_zero, choraEvalTerm_var_succ_auto]
    · exact (envMatchesExact_empty_iff M.toUniverseModel y1).1
        (envMatchesExact_envObj M.toUniverseModel Fin.elim0)
    · intro y2 hAnte
      rcases hAnte with ⟨hy20, hMemEval⟩
      rcases exists_baseObj_of_zero hy20 with ⟨z, rfl⟩
      let env3 : Fin (d + 3) → HigherObj M.Carrier :=
        choraPushEnv (baseObj M.toUniverseModel z)
          (choraPushEnv y1 (choraPushEnv y env))
      have hmem : M.mem z (univCarrier M (cnfOfNat iv)) := by
        have hm := hMemEval
        change higherMem M.toUniverseModel
          (ChoraEvalTerm M.toUniverseModel (var 0) hV0d3 x env3)
          (ChoraEvalTerm M.toUniverseModel (var 2)
            (wellScoped_var (d := d + 3) (k := 2) (by omega)) x env3) at hm
        simp [env3, y, baseObj, higherMem_base, choraEvalTerm_var_zero,
          choraEvalTerm_var_succ_auto] at hm
        exact hm
      have hi3 : ChoraEvalTerm M.toUniverseModel (liftTerm 3 i)
          (wellScoped_liftTerm 3 hi) x env3 =
          baseObj M.toUniverseModel (M.natEmbed iv) := by
        simpa [env3, y, y1, choraEvalTerm_liftTerm_succ, choraEvalTerm_liftTerm_zero_auto,
          choraEvalTerm_proof_irrel M.toUniverseModel d i _ hi] using hiv
      have hfc3 : ChoraEvalTerm M.toUniverseModel (liftTerm 3 fc)
          (wellScoped_liftTerm 3 hfc) x env3 =
          baseObj M.toUniverseModel (M.natEmbed fcV) := by
        simpa [env3, y, y1, choraEvalTerm_liftTerm_succ, choraEvalTerm_liftTerm_zero_auto,
          choraEvalTerm_proof_irrel M.toUniverseModel d fc _ hfc] using hfcv
      have hz0 : ChoraEvalTerm M.toUniverseModel (var 0) hV0d3 x env3 =
          baseObj M.toUniverseModel z := by
        simp [env3, choraEvalTerm_var_zero]
      have hFormEval := refFormSatF_eval_nat M.toUniverseModel trPred
        (liftTerm 3 i) (liftTerm 3 fc) (var 0) (var 1)
        (wellScoped_liftTerm 3 hi) (wellScoped_liftTerm 3 hfc)
        hV0d3 hV1d3 hFS x env3 cEnv iv fcV z hi3 hfc3 hz0
      have hy1Eval : ChoraEvalTerm M.toUniverseModel (var 1) hV1d3 x env3 = y1 := by
        simp [env3, choraEvalTerm_var_zero, choraEvalTerm_var_succ_auto]
      rw [hy1Eval, hfcφ] at hFormEval
      have hFormClosed := refSat_form_iff M hclosed iv φ hws z
        (E := y1) (env := Fin.elim0) rfl
        (isLayer12Like_envObj M.toUniverseModel Fin.elim0)
        (envMatchesExact_envObj M.toUniverseModel Fin.elim0) hmem
        (fun j => Fin.elim0 j)
      have hFormIff : ChoraEvalWith M.toUniverseModel trPred
          (refFormSatF (liftTerm 3 i) (liftTerm 3 fc) (var 0) (var 1))
          hFS x env3 cEnv ↔ LNGNEvalIn M (cnfOfNat iv) φ hws z Fin.elim0 :=
        hFormEval.trans hFormClosed
      have hm3 : ChoraEvalTerm M.toUniverseModel (liftTerm 3 m)
          (wellScoped_liftTerm 3 hm) x env3 =
          baseObj M.toUniverseModel (M.natEmbed mV) := by
        simpa [env3, y, y1, choraEvalTerm_liftTerm_succ, choraEvalTerm_liftTerm_zero_auto,
          choraEvalTerm_proof_irrel M.toUniverseModel d m _ hm] using hmv
      have hEqIff : ChoraEvalWith M.toUniverseModel trPred
          (.e (var 0) (liftTerm 3 m)) hEq x env3 cEnv ↔
          z = M.natEmbed mV := by
        have h := eqF_eval_canon M.toUniverseModel trPred (var 0) (liftTerm 3 m)
          hV0d3 (wellScoped_liftTerm 3 hm) hEq x env3 cEnv
        rw [hz0, hm3] at h
        refine h.trans ?_
        constructor
        · intro hh
          exact baseObj_injective M.toUniverseModel hh
        · intro hh
          rw [hh]
      exact hFormIff.trans ((hdef z hmem).trans hEqIff.symm)

theorem refCandAtSF_eval_nat (M : LNGNAdmissibleModel.{u})
    (hM : CoherentLNGNModel M)
    (trPred : HigherObj M.Carrier → HigherObj M.Carrier → Prop) {d : ℕ}
    (n k : ChoraTerm) (hn : WellScopedChoraTerm d n = true)
    (hk : WellScopedChoraTerm d k = true)
    (h : WellScopedChora d 1 (refCandAtSF n k) = true)
    (x : HigherObj M.Carrier) (env : Fin d → HigherObj M.Carrier)
    (cEnv : Fin 1 → MetaClass M.Carrier)
    (hclosed : RefSatClosed M (cEnv 0))
    (nV kV : ℕ)
    (hnv : ChoraEvalTerm M.toUniverseModel n hn x env =
      baseObj M.toUniverseModel (M.natEmbed nV))
    (hkv : ChoraEvalTerm M.toUniverseModel k hk x env =
      baseObj M.toUniverseModel (M.natEmbed kV)) :
    ChoraEvalWith M.toUniverseModel trPred (refCandAtSF n k)
        h x env cEnv ↔ kV ∈ LNGNRefCandidates M nV := by
  unfold refCandAtSF at h ⊢
  have hN := wf_andF_left h
  have hR1 := wf_andF_right h
  have hK := wf_andF_left hR1
  have hEx := wf_andF_right hR1
  have hEx1 := wf_existsF_body hEx
  have hEx2 := wf_existsF_body hEx1
  have hStd := wf_andF_left hEx2
  have hR2 := wf_andF_right hEx2
  have hLt := wf_andF_left hR2
  have hR3 := wf_andF_right hR2
  have hLen := wf_andF_left hR3
  have hDef := wf_andF_right hR3
  have hN0 := stdNatF_wellScoped hn
  have hK0 := stdNatF_wellScoped hk
  have hv0d2 : WellScopedChoraTerm (d + 2) (var 0) = true :=
    wellScoped_var (d := d + 2) (by omega)
  have hv1d2 : WellScopedChoraTerm (d + 2) (var 1) = true :=
    wellScoped_var (d := d + 2) (k := 1) (by omega)
  have hn2 : WellScopedChoraTerm (d + 2) (liftTerm 2 n) = true :=
    wellScoped_liftTerm 2 hn
  have hk2 : WellScopedChoraTerm (d + 2) (liftTerm 2 k) = true :=
    wellScoped_liftTerm 2 hk
  have hStd0 : WellScopedChora (d + 2) 0 (stdNatF (var 1)) = true :=
    stdNatF_wellScoped hv1d2
  have hLt0 : WellScopedChora (d + 2) 0
      (natLtF (var 1) (liftTerm 2 n)) = true :=
    natLtF_wellScoped hv1d2 hn2
  have hLen0 : WellScopedChora (d + 2) 0
      (lngnClosedLenLeF (var 0) (liftTerm 2 n)) = true :=
    lngnClosedLenLeF_wellScoped hv0d2 hn2
  rw [andF_eval_canon M.toUniverseModel trPred _ _ h hN hR1]
  simp only [andF_eval_canon M.toUniverseModel trPred _ _ hR1 hK hEx,
    existsF_eval_canon M.toUniverseModel trPred _ hEx hEx1,
    existsF_eval_canon M.toUniverseModel trPred _ hEx1 hEx2,
    andF_eval_canon M.toUniverseModel trPred _ _ hEx2 hStd hR2,
    andF_eval_canon M.toUniverseModel trPred _ _ hR2 hLt hR3,
    andF_eval_canon M.toUniverseModel trPred _ _ hR3 hLen hDef,
    choraEvalWith_cd_drop M.toUniverseModel trPred (stdNatF n) hN0 hN _ _ cEnv,
    choraEvalWith_cd_drop M.toUniverseModel trPred (stdNatF k) hK0 hK _ _ cEnv,
    choraEvalWith_cd_drop M.toUniverseModel trPred
      (lngnClosedLenLeF (var 0) (liftTerm 2 n)) hLen0 hLen _ _ cEnv,
    choraEvalWith_cd_drop M.toUniverseModel trPred
      (stdNatF (var 1)) hStd0 hStd _ _ cEnv,
    choraEvalWith_cd_drop M.toUniverseModel trPred
      (natLtF (var 1) (liftTerm 2 n)) hLt0 hLt _ _ cEnv,
    stdNatF_eval M.toUniverseModel trPred n hN0 hn _ _ _,
    stdNatF_eval M.toUniverseModel trPred k hK0 hk _ _ _,
    stdNatF_eval M.toUniverseModel trPred (var 1) hStd0 hv1d2 _ _ _,
    natLtF_eval_auto M.toUniverseModel trPred (var 1) (liftTerm 2 n)
      hLt0 _ _ _,
    lngnClosedLenLeF_eval M.toUniverseModel trPred (var 0) (liftTerm 2 n)
      hv0d2 hn2 hLen0 _ _ _,
    choraEvalTerm_liftTerm_succ, choraEvalTerm_liftTerm_zero_auto,
    choraEvalTerm_var_zero]
  have hstdN : ∃ m : ℕ, ChoraEvalTerm M.toUniverseModel n hn x env =
      baseObj M.toUniverseModel (M.natEmbed m) := ⟨nV, hnv⟩
  have hstdK : ∃ m : ℕ, ChoraEvalTerm M.toUniverseModel k hk x env =
      baseObj M.toUniverseModel (M.natEmbed m) := ⟨kV, hkv⟩
  simp only [hstdN, hstdK, true_and]
  constructor
  · rintro ⟨y, y1, hStdE, hLtE, hLenE, hDefE⟩
    rcases hStdE with ⟨iVal, hiVal⟩
    have hyVar1 : ChoraEvalTerm M.toUniverseModel (var 1) hv1d2 x
        (choraPushEnv y1 (choraPushEnv y env)) = y := by
      simp [choraEvalTerm_var_zero, choraEvalTerm_var_succ_auto]
    have hyEq : y = baseObj M.toUniverseModel (M.natEmbed iVal) := by
      rw [← hyVar1]
      exact hiVal
    subst y
    rcases hLenE with ⟨cv, nv, hy1Eq, hnvEval, φ, hws0, hcvφ, hlen⟩
    subst y1
    let env2 : Fin (d + 2) → HigherObj M.Carrier :=
      choraPushEnv (baseObj M.toUniverseModel (M.natEmbed cv))
        (choraPushEnv (baseObj M.toUniverseModel (M.natEmbed iVal)) env)
    have hnv' : ChoraEvalTerm M.toUniverseModel n hn x env =
        baseObj M.toUniverseModel (M.natEmbed nv) := by simpa using hnvEval
    have nvEq : nv = nV :=
      M.natEmbed_inj (baseObj_injective M.toUniverseModel (hnv'.symm.trans hnv))
    subst nv
    have hiVal' : ChoraEvalTerm M.toUniverseModel (var 1) hv1d2 x env2 =
        baseObj M.toUniverseModel (M.natEmbed iVal) := by
      simp [env2, choraEvalTerm_var_zero, choraEvalTerm_var_succ_auto]
    have hnv2 : ChoraEvalTerm M.toUniverseModel (liftTerm 2 n) hn2 x env2 =
        baseObj M.toUniverseModel (M.natEmbed nV) := by
      simpa [env2, choraEvalTerm_liftTerm_succ, choraEvalTerm_liftTerm_zero_auto,
        choraEvalTerm_proof_irrel M.toUniverseModel d n _ hn] using hnv
    have hiLt : iVal < nV := by
      have hm := hLtE
      rw [hiVal'] at hm
      have hm2 : higherMem M.toUniverseModel
          (baseObj M.toUniverseModel (M.natEmbed iVal))
          (baseObj M.toUniverseModel (M.natEmbed nV)) := by
        simpa [hnv] using hm
      rw [baseObj, baseObj, higherMem_base] at hm2
      exact (natEmbed_mem_iff M.toUniverseModel iVal nV).1 hm2
    have hkv2 : ChoraEvalTerm M.toUniverseModel (liftTerm 2 k) hk2 x env2 =
        baseObj M.toUniverseModel (M.natEmbed kV) := by
      simpa [env2, choraEvalTerm_liftTerm_succ, choraEvalTerm_liftTerm_zero_auto,
        choraEvalTerm_proof_irrel M.toUniverseModel d k _ hk] using hkv
    have hDefResult : LNGNDefIn M iVal φ kV :=
      (refDefInAtSF_eval_code M hM trPred (var 1) (var 0) (liftTerm 2 k)
        hv1d2 hv0d2 hk2 hDef x env2 cEnv hclosed φ hws0 iVal cv kV
        hiVal' (by simp [env2, choraEvalTerm_var_zero]) hkv2 hcvφ).1 hDefE
    exact ⟨iVal, hiLt, φ, hlen, hDefResult⟩
  · rintro ⟨iVal, hiLt, φ, hlen, hws0, hdefProp⟩
    let y : HigherObj M.Carrier := baseObj M.toUniverseModel (M.natEmbed iVal)
    let y1 : HigherObj M.Carrier :=
      baseObj M.toUniverseModel (M.natEmbed (lngnAst φ))
    let env2 : Fin (d + 2) → HigherObj M.Carrier :=
      choraPushEnv y1 (choraPushEnv y env)
    refine ⟨y, y1, ?_, ?_, ?_, ?_⟩
    · exact ⟨iVal, by simp [env2, y, choraEvalTerm_var_zero, choraEvalTerm_var_succ_auto]⟩
    · have hiVal2 : ChoraEvalTerm M.toUniverseModel (var 1) hv1d2 x env2 =
          baseObj M.toUniverseModel (M.natEmbed iVal) := by
        simp [env2, y, choraEvalTerm_var_zero, choraEvalTerm_var_succ_auto]
      rw [hiVal2]
      simpa [baseObj, higherMem_base, hnv] using
        natEmbed_mem_of_lt M.toUniverseModel hiLt
    · refine ⟨lngnAst φ, nV, ?_, ?_, φ, hws0, rfl, hlen⟩
      · simp [y1, env2, choraEvalTerm_var_zero]
      · simpa [env2, y, y1] using hnv
    · have hiVal2 : ChoraEvalTerm M.toUniverseModel (var 1) hv1d2 x env2 =
          baseObj M.toUniverseModel (M.natEmbed iVal) := by
        simp [env2, y, choraEvalTerm_var_zero, choraEvalTerm_var_succ_auto]
      have hfc2 : ChoraEvalTerm M.toUniverseModel (var 0) hv0d2 x env2 =
          baseObj M.toUniverseModel (M.natEmbed (lngnAst φ)) := by
        simp [y1, env2, choraEvalTerm_var_zero]
      have hkv2 : ChoraEvalTerm M.toUniverseModel (liftTerm 2 k) hk2 x env2 =
          baseObj M.toUniverseModel (M.natEmbed kV) := by
        simpa [env2, y, y1, choraEvalTerm_liftTerm_succ, choraEvalTerm_liftTerm_zero_auto,
          choraEvalTerm_proof_irrel M.toUniverseModel d k _ hk] using hkv
      exact (refDefInAtSF_eval_code M hM trPred (var 1) (var 0) (liftTerm 2 k)
        hv1d2 hv0d2 hk2 hDef x env2 cEnv hclosed φ hws0 iVal (lngnAst φ) kV
        hiVal2 hfc2 hkv2 rfl).2 ⟨hws0, hdefProp⟩

theorem refStepAtSF_eval_nat (M : LNGNAdmissibleModel.{u})
    (hM : CoherentLNGNModel M)
    (trPred : HigherObj M.Carrier → HigherObj M.Carrier → Prop) {d : ℕ}
    (n m : ChoraTerm) (hn : WellScopedChoraTerm d n = true)
    (hm : WellScopedChoraTerm d m = true)
    (h : WellScopedChora d 1 (refStepAtSF n m) = true)
    (x : HigherObj M.Carrier) (env : Fin d → HigherObj M.Carrier)
    (cEnv : Fin 1 → MetaClass M.Carrier)
    (hclosed : RefSatClosed M (cEnv 0))
    (nV mV : ℕ)
    (hnv : ChoraEvalTerm M.toUniverseModel n hn x env =
      baseObj M.toUniverseModel (M.natEmbed nV))
    (hmv : ChoraEvalTerm M.toUniverseModel m hm x env =
      baseObj M.toUniverseModel (M.natEmbed mV)) :
    ChoraEvalWith M.toUniverseModel trPred (refStepAtSF n m)
        h x env cEnv ↔ mV = LNGNRefStep M nV := by
  unfold refStepAtSF at h ⊢
  have hN := wf_andF_left h
  have hR1 := wf_andF_right h
  have hMs := wf_andF_left hR1
  have hEx := wf_andF_right hR1
  have hEx1 := wf_existsF_body hEx
  have hEx2 := wf_existsF_body hEx1
  have hFor := wf_andF_left hEx2
  have hR2 := wf_andF_right hEx2
  have hFin := wf_andF_left hR2
  have hSucc := wf_andF_right hR2
  have hN0 := stdNatF_wellScoped hn
  have hM0 := stdNatF_wellScoped hm
  have hv0d2 : WellScopedChoraTerm (d + 2) (var 0) = true :=
    wellScoped_var (d := d + 2) (by omega)
  have hv1d2 : WellScopedChoraTerm (d + 2) (var 1) = true :=
    wellScoped_var (d := d + 2) (k := 1) (by omega)
  have hn2 : WellScopedChoraTerm (d + 2) (liftTerm 2 n) = true :=
    wellScoped_liftTerm 2 hn
  have hm2 : WellScopedChoraTerm (d + 2) (liftTerm 2 m) = true :=
    wellScoped_liftTerm 2 hm
  have hv0d3 : WellScopedChoraTerm (d + 3) (var 0) = true :=
    wellScoped_var (d := d + 3) (by omega)
  have hv2d3 : WellScopedChoraTerm (d + 3) (var 2) = true :=
    wellScoped_var (d := d + 3) (k := 2) (by omega)
  have hn3 : WellScopedChoraTerm (d + 3) (liftTerm 3 n) = true :=
    wellScoped_liftTerm 3 hn
  have hFin0 : WellScopedChora (d + 2) 0 (finiteSumF (var 1) (var 0)) = true :=
    finiteSumF_wellScoped hv1d2 hv0d2
  have hSucc0 : WellScopedChora (d + 2) 0
      (succF (var 0) (liftTerm 2 m)) = true :=
    succF_wellScoped hv0d2 hm2
  have hImp := wf_forallF_body hFor
  have hAnt := wf_impF_left hImp
  have hCons := wf_impF_right hImp
  have hMemF := wf_iffF_left hCons
  have hCand := wf_iffF_right hCons
  have hStd0 : WellScopedChora (d + 3) 0 (stdNatF (var 0)) = true :=
    stdNatF_wellScoped hv0d3
  rw [andF_eval_canon M.toUniverseModel trPred _ _ h hN hR1]
  simp only [andF_eval_canon M.toUniverseModel trPred _ _ hR1 hMs hEx,
    existsF_eval_canon M.toUniverseModel trPred _ hEx hEx1,
    existsF_eval_canon M.toUniverseModel trPred _ hEx1 hEx2,
    andF_eval_canon M.toUniverseModel trPred _ _ hEx2 hFor hR2,
    andF_eval_canon M.toUniverseModel trPred _ _ hR2 hFin hSucc,
    choraEvalWith_cd_drop M.toUniverseModel trPred (stdNatF n) hN0 hN _ _ cEnv,
    choraEvalWith_cd_drop M.toUniverseModel trPred (stdNatF m) hM0 hMs _ _ cEnv,
    stdNatF_eval M.toUniverseModel trPred n hN0 hn _ _ _,
    stdNatF_eval M.toUniverseModel trPred m hM0 hm _ _ _]
  have hstdN : ∃ k : ℕ, ChoraEvalTerm M.toUniverseModel n hn x env =
      baseObj M.toUniverseModel (M.natEmbed k) := ⟨nV, hnv⟩
  have hstdM : ∃ k : ℕ, ChoraEvalTerm M.toUniverseModel m hm x env =
      baseObj M.toUniverseModel (M.natEmbed k) := ⟨mV, hmv⟩
  simp only [hstdN, hstdM, true_and]
  constructor
  · rintro ⟨y, y1, hForE, hFinE, hSuccE⟩
    let env2 : Fin (d + 2) → HigherObj M.Carrier :=
      choraPushEnv y1 (choraPushEnv y env)
    have hSucc0Eval : ChoraEvalWith M.toUniverseModel trPred
        (succF (var 0) (liftTerm 2 m)) hSucc0 x env2 Fin.elim0 :=
      (choraEvalWith_cd_drop M.toUniverseModel trPred
        (succF (var 0) (liftTerm 2 m)) hSucc0 hSucc x env2 cEnv).1 hSuccE
    have hSuccRaw := (succF_eval M.toUniverseModel trPred (var 0) (liftTerm 2 m)
      hSucc0 hv0d2 hm2 x env2 Fin.elim0).1 hSucc0Eval
    have hy10 : y1.1 = 0 := by
      have h := hSuccRaw.1
      simpa [env2, choraEvalTerm_var_zero] using h
    rcases exists_baseObj_of_zero hy10 with ⟨sC, rfl⟩
    let F := (finite_lngnRefCandidates M nV).toFinset
    have hVar1eval : ChoraEvalTerm M.toUniverseModel (var 1) hv1d2 x env2 = y := by
      simp [env2, choraEvalTerm_var_zero, choraEvalTerm_var_succ_auto]
    have hAF : ∀ k : ℕ,
        higherMem M.toUniverseModel (baseObj M.toUniverseModel (M.natEmbed k))
          (ChoraEvalTerm M.toUniverseModel (var 1) hv1d2 x env2) ↔ k ∈ F := by
      intro k
      rw [hVar1eval]
      let yK : HigherObj M.Carrier := baseObj M.toUniverseModel (M.natEmbed k)
      let env3 : Fin (d + 3) → HigherObj M.Carrier :=
        choraPushEnv yK env2
      have hForAll := (forallF_eval_canon M.toUniverseModel trPred _ hFor hImp
        x env2 cEnv).1 hForE
      have hImpEval := (impF_eval_canon M.toUniverseModel trPred _ _ hImp hAnt hCons
        x env3 cEnv).1 (hForAll yK)
      have hStdK : ChoraEvalWith M.toUniverseModel trPred
          (stdNatF (var 0)) hAnt x env3 cEnv := by
        apply (choraEvalWith_cd_drop M.toUniverseModel trPred
          (stdNatF (var 0)) hStd0 hAnt x env3 cEnv).2
        apply (stdNatF_eval M.toUniverseModel trPred (var 0) hStd0 hv0d3
          x env3 Fin.elim0).2
        exact ⟨k, by simp [env3, yK, env2, choraEvalTerm_var_zero]⟩
      have hIffEval := hImpEval hStdK
      have hIff := (iffF_eval_canon M.toUniverseModel trPred _ _ hCons
        hMemF hCand x env3 cEnv).1 hIffEval
      have hk0 : ChoraEvalTerm M.toUniverseModel (var 0) hv0d3 x env3 =
          baseObj M.toUniverseModel (M.natEmbed k) := by
        simp [env3, yK, choraEvalTerm_var_zero]
      have hnv3 : ChoraEvalTerm M.toUniverseModel (liftTerm 3 n) hn3 x env3 =
          baseObj M.toUniverseModel (M.natEmbed nV) := by
        simpa [env3, yK, env2, choraEvalTerm_liftTerm_succ,
          choraEvalTerm_liftTerm_zero_auto,
          choraEvalTerm_proof_irrel M.toUniverseModel d n _ hn] using hnv
      have hCandIff : ChoraEvalWith M.toUniverseModel trPred
          (refCandAtSF (liftTerm 3 n) (var 0)) hCand x env3 cEnv ↔ k ∈ F :=
        (refCandAtSF_eval_nat M hM trPred (liftTerm 3 n) (var 0)
          hn3 hv0d3 hCand x env3 cEnv hclosed nV k hnv3 hk0).trans
          (Set.Finite.mem_toFinset (finite_lngnRefCandidates M nV)).symm
      have hvar0e : ChoraEvalTerm M.toUniverseModel (var 0) hv0d3 x env3 = yK := by
        simp [env3, choraEvalTerm_var_zero]
      have hvar2e : ChoraEvalTerm M.toUniverseModel (var 2) hv2d3 x env3 = y := by
        simp [env3, env2, choraEvalTerm_var_zero, choraEvalTerm_var_succ_auto]
      constructor
      · intro hm
        apply hCandIff.1
        apply hIff.1
        change higherMem M.toUniverseModel
          (ChoraEvalTerm M.toUniverseModel (var 0) hv0d3 x env3)
          (ChoraEvalTerm M.toUniverseModel (var 2) hv2d3 x env3)
        rw [hvar0e, hvar2e]
        exact hm
      · intro hkF
        have hCandE := hCandIff.2 hkF
        have hMemE := hIff.2 hCandE
        change higherMem M.toUniverseModel
          (ChoraEvalTerm M.toUniverseModel (var 0) hv0d3 x env3)
          (ChoraEvalTerm M.toUniverseModel (var 2) hv2d3 x env3) at hMemE
        rwa [hvar0e, hvar2e] at hMemE
    have hFin0Eval : ChoraEvalWith M.toUniverseModel trPred
        (finiteSumF (var 1) (var 0)) hFin0 x env2 Fin.elim0 :=
      (choraEvalWith_cd_drop M.toUniverseModel trPred
        (finiteSumF (var 1) (var 0)) hFin0 hFin x env2 cEnv).1 hFinE
    have hFinRes := (finiteSumF_eval_finset M.toUniverseModel trPred
      (var 1) (var 0) hv1d2 hv0d2 hFin0 x env2 Fin.elim0 F hAF).1 hFin0Eval
    have hSvar : ChoraEvalTerm M.toUniverseModel (var 0) hv0d2 x env2 =
        baseObj M.toUniverseModel sC := by
      simp [env2, choraEvalTerm_var_zero]
    have hsC : sC = M.natEmbed (LNGNRefStepSum M nV) := by
      have hEq : baseObj M.toUniverseModel sC =
          baseObj M.toUniverseModel (M.natEmbed (F.sum id)) :=
        hSvar.symm.trans hFinRes
      have hEq2 := baseObj_injective M.toUniverseModel hEq
      simpa [F, LNGNRefStepSum] using hEq2
    have hLeftEval : ChoraEvalTerm M.toUniverseModel (var 0) hv0d2 x env2 =
        baseObj M.toUniverseModel (M.natEmbed (LNGNRefStepSum M nV)) := by
      rw [hSvar, hsC]
    have hm2eval : ChoraEvalTerm M.toUniverseModel (liftTerm 2 m) hm2 x env2 =
        baseObj M.toUniverseModel (M.natEmbed mV) := by
      simpa [env2, choraEvalTerm_liftTerm_succ, choraEvalTerm_liftTerm_zero_auto,
        choraEvalTerm_proof_irrel M.toUniverseModel d m _ hm] using hmv
    have hSuccNat := (succF_eval_nat_left M.toUniverseModel trPred
      (var 0) (liftTerm 2 m) hSucc0 hv0d2 hm2 x env2 Fin.elim0
      (LNGNRefStepSum M nV) hLeftEval).1 hSucc0Eval
    have hmVeq : mV = LNGNRefStepSum M nV + 1 :=
      M.natEmbed_inj (baseObj_injective M.toUniverseModel (hm2eval.symm.trans hSuccNat))
    unfold LNGNRefStep
    omega
  · intro hmEq
    let A : HigherObj M.Carrier :=
      ⟨1, ⟨0, fun x : M.Carrier =>
        ∃ k : ℕ, x = M.natEmbed k ∧ k ∈ LNGNRefCandidates M nV⟩⟩
    let s : HigherObj M.Carrier :=
      baseObj M.toUniverseModel (M.natEmbed (LNGNRefStepSum M nV))
    let env2 : Fin (d + 2) → HigherObj M.Carrier :=
      choraPushEnv s (choraPushEnv A env)
    let F := (finite_lngnRefCandidates M nV).toFinset
    have hAF : ∀ k : ℕ,
        higherMem M.toUniverseModel (baseObj M.toUniverseModel (M.natEmbed k))
          (ChoraEvalTerm M.toUniverseModel (var 1) hv1d2 x env2) ↔ k ∈ F := by
      intro k
      have hvar1e : ChoraEvalTerm M.toUniverseModel (var 1) hv1d2 x env2 = A := by
        simp [env2, A, choraEvalTerm_var_zero, choraEvalTerm_var_succ_auto]
      rw [hvar1e]
      have hm1 : higherMem M.toUniverseModel (baseObj M.toUniverseModel (M.natEmbed k)) A ↔
          ∃ k' : ℕ, M.natEmbed k = M.natEmbed k' ∧
            k' ∈ LNGNRefCandidates M nV := by
        change higherMem M.toUniverseModel
          (baseObj M.toUniverseModel (M.natEmbed k))
          ⟨0 + 1, ⟨0, fun x : M.Carrier =>
            ∃ k' : ℕ, x = M.natEmbed k' ∧ k' ∈ LNGNRefCandidates M nV⟩⟩ ↔ _
        simp only [baseObj]
        rw [higherMem_lift]
      rw [hm1]
      constructor
      · rintro ⟨k', hkk', hmem⟩
        have hk' : k' = k := M.natEmbed_inj hkk'.symm
        subst k'
        exact (Set.Finite.mem_toFinset (finite_lngnRefCandidates M nV)).2 hmem
      · intro hkF
        refine ⟨k, rfl, ?_⟩
        exact (Set.Finite.mem_toFinset (finite_lngnRefCandidates M nV)).1 hkF
    have hFinEval : ChoraEvalWith M.toUniverseModel trPred
        (finiteSumF (var 1) (var 0)) hFin x env2 cEnv := by
      have h0 : ChoraEvalWith M.toUniverseModel trPred
          (finiteSumF (var 1) (var 0)) hFin0 x env2 Fin.elim0 :=
        (finiteSumF_eval_finset M.toUniverseModel trPred
          (var 1) (var 0) hv1d2 hv0d2 hFin0 x env2 Fin.elim0 F hAF).2
          (by simp [env2, s, F, LNGNRefStepSum, choraEvalTerm_var_zero])
      exact (choraEvalWith_cd_drop M.toUniverseModel trPred
        (finiteSumF (var 1) (var 0)) hFin0 hFin x env2 cEnv).2 h0
    have hSuccEval : ChoraEvalWith M.toUniverseModel trPred
        (succF (var 0) (liftTerm 2 m)) hSucc x env2 cEnv := by
      have h0 : ChoraEvalWith M.toUniverseModel trPred
          (succF (var 0) (liftTerm 2 m)) hSucc0 x env2 Fin.elim0 := by
        apply (succF_eval_nat_left M.toUniverseModel trPred
          (var 0) (liftTerm 2 m) hSucc0 hv0d2 hm2 x env2 Fin.elim0
          (LNGNRefStepSum M nV) (by simp [env2, s, choraEvalTerm_var_zero])).2
        have hm2eval : ChoraEvalTerm M.toUniverseModel (liftTerm 2 m) hm2 x env2 =
            baseObj M.toUniverseModel (M.natEmbed mV) := by
          simpa [env2, A, s, choraEvalTerm_liftTerm_succ,
            choraEvalTerm_liftTerm_zero_auto,
            choraEvalTerm_proof_irrel M.toUniverseModel d m _ hm] using hmv
        rw [hm2eval, hmEq]
        apply congrArg (baseObj M.toUniverseModel)
        apply congrArg (M.natEmbed)
        unfold LNGNRefStep
        omega
      exact (choraEvalWith_cd_drop M.toUniverseModel trPred
        (succF (var 0) (liftTerm 2 m)) hSucc0 hSucc x env2 cEnv).2 h0
    have hForEval : ChoraEvalWith M.toUniverseModel trPred
        (forallF (impF (stdNatF (var 0))
          (iffF (.m (var 0) (var 2)) (refCandAtSF (liftTerm 3 n) (var 0)))))
        hFor x env2 cEnv := by
      apply (forallF_eval_canon M.toUniverseModel trPred _ hFor hImp
        x env2 cEnv).2
      intro yK
      apply (impF_eval_canon M.toUniverseModel trPred _ _ hImp hAnt hCons
        x (choraPushEnv yK env2) cEnv).2
      intro hStd
      let env3 : Fin (d + 3) → HigherObj M.Carrier :=
        choraPushEnv yK env2
      have hStd0E := (choraEvalWith_cd_drop M.toUniverseModel trPred
        (stdNatF (var 0)) hStd0 hAnt x env3 cEnv).1 hStd
      rcases (stdNatF_eval M.toUniverseModel trPred (var 0) hStd0 hv0d3
        x env3 Fin.elim0).1 hStd0E with ⟨k, hk⟩
      have hCandIff : ChoraEvalWith M.toUniverseModel trPred
          (refCandAtSF (liftTerm 3 n) (var 0)) hCand x env3 cEnv ↔ k ∈ F := by
        have hnv3 : ChoraEvalTerm M.toUniverseModel (liftTerm 3 n) hn3 x env3 =
            baseObj M.toUniverseModel (M.natEmbed nV) := by
          simpa [env3, env2, A, s, choraEvalTerm_liftTerm_succ,
            choraEvalTerm_liftTerm_zero_auto,
            choraEvalTerm_proof_irrel M.toUniverseModel d n _ hn] using hnv
        exact (refCandAtSF_eval_nat M hM trPred (liftTerm 3 n) (var 0)
          hn3 hv0d3 hCand x env3 cEnv hclosed nV k hnv3 hk).trans
          (Set.Finite.mem_toFinset (finite_lngnRefCandidates M nV)).symm
      have hMemIff : ChoraEvalWith M.toUniverseModel trPred
          (.m (var 0) (var 2)) hMemF x env3 cEnv ↔ k ∈ F := by
        change higherMem M.toUniverseModel
          (ChoraEvalTerm M.toUniverseModel (var 0) hv0d3 x env3)
          (ChoraEvalTerm M.toUniverseModel (var 2) hv2d3 x env3) ↔ k ∈ F
        have hvar2e : ChoraEvalTerm M.toUniverseModel (var 2) hv2d3 x env3 = A := by
          simp [env3, env2, A, choraEvalTerm_var_zero, choraEvalTerm_var_succ_auto]
        rw [hk, hvar2e]
        exact hAF k
      apply (iffF_eval_canon M.toUniverseModel trPred _ _ hCons
        hMemF hCand x env3 cEnv).2
      exact Iff.intro (fun hm => hCandIff.2 (hMemIff.1 hm))
        (fun hc => hMemIff.2 (hCandIff.1 hc))
    refine ⟨A, s, hForEval, hFinEval, hSuccEval⟩

theorem refIterBaseRuleF_eval_iff (M : UniverseModel.{u})
    (trPred : HigherObj M.Carrier → HigherObj M.Carrier → Prop) {d : ℕ}
    (T : ChoraTerm) (hT : WellScopedChoraTerm d T = true)
    (h : WellScopedChora d 0 (refIterBaseRuleF T) = true)
    (x : HigherObj M.Carrier) (env : Fin d → HigherObj M.Carrier) :
    ChoraEvalWith M trPred (refIterBaseRuleF T) h x env Fin.elim0 ↔
      higherMem M (baseObj M (M.natEmbed (Nat.pair 0 hyper10)))
        (ChoraEvalTerm M T hT x env) := by
  unfold refIterBaseRuleF at h ⊢
  have h1 := wf_forallF_body h
  have h2 := wf_forallF_body h1
  have hAnt := wf_impF_left h2
  have hCons := wf_impF_right h2
  have hA := wf_andF_left hAnt
  have hB := wf_andF_right hAnt
  have hAx1 := wf_existsF_body hA
  have hAx2 := wf_existsF_body hAx1
  have hAx3 := wf_existsF_body hAx2
  have hK10 := wf_andF_left hAx3
  have hR1 := wf_andF_right hAx3
  have hK10' := wf_andF_left hR1
  have hR2 := wf_andF_right hR1
  have hK10'' := wf_andF_left hR2
  have hHG := wf_andF_right hR2
  have hBx := wf_existsF_body hB
  have hZ := wf_andF_left hBx
  have hNP := wf_andF_right hBx
  have v0_2 : WellScopedChoraTerm (d + 2) (var 0) = true :=
    wellScoped_var (d := d + 2) (by omega)
  have v0_3 : WellScopedChoraTerm (d + 3) (var 0) = true :=
    wellScoped_var (d := d + 3) (by omega)
  have v1_3 : WellScopedChoraTerm (d + 3) (var 1) = true :=
    wellScoped_var (d := d + 3) (k := 1) (by omega)
  have v2_3 : WellScopedChoraTerm (d + 3) (var 2) = true :=
    wellScoped_var (d := d + 3) (k := 2) (by omega)
  have v0_5 : WellScopedChoraTerm (d + 5) (var 0) = true :=
    wellScoped_var (d := d + 5) (by omega)
  have v1_5 : WellScopedChoraTerm (d + 5) (var 1) = true :=
    wellScoped_var (d := d + 5) (k := 1) (by omega)
  have v2_5 : WellScopedChoraTerm (d + 5) (var 2) = true :=
    wellScoped_var (d := d + 5) (k := 2) (by omega)
  have v4_5 : WellScopedChoraTerm (d + 5) (var 4) = true :=
    wellScoped_var (d := d + 5) (k := 4) (by omega)
  rw [forallF_eval_canon M trPred _ h h1]
  simp only [forallF_eval_canon M trPred _ h1 h2,
    impF_eval_canon M trPred _ _ h2 hAnt hCons,
    andF_eval_canon M trPred _ _ hAnt hA hB,
    existsF_eval_canon M trPred _ hA hAx1,
    existsF_eval_canon M trPred _ hAx1 hAx2,
    existsF_eval_canon M trPred _ hAx2 hAx3,
    andF_eval_canon M trPred _ _ hAx3 hK10 hR1,
    andF_eval_canon M trPred _ _ hR1 hK10' hR2,
    andF_eval_canon M trPred _ _ hR2 hK10'' hHG,
    existsF_eval_canon M trPred _ hB hBx,
    andF_eval_canon M trPred _ _ hBx hZ hNP,
    constNatF_eval M trPred 10 (var 2) hK10 v2_5 _ _ _,
    constNatF_eval M trPred 10 (var 1) hK10' v1_5 _ _ _,
    constNatF_eval M trPred 10 (var 0) hK10'' v0_5 _ _ _,
    hyperGraphF_eval M trPred (var 2) (var 1) (var 0) (var 4) v2_5 v1_5 v0_5 v4_5 hHG _ _ _,
    zeroF_eval M trPred (var 0) hZ v0_3 _ _ _,
    natPairF_eval M trPred (var 0) (var 2) (var 1) v0_3 v2_3 v1_3 hNP _ _ _,
    memF_eval_canon M trPred (var 0) (liftTerm 2 T) v0_2 (wellScoped_liftTerm 2 hT) hCons _ _ _,
    choraEvalTerm_var_zero, choraEvalTerm_var_succ_auto,
    choraEvalTerm_liftTerm_succ, choraEvalTerm_liftTerm_zero_auto,
    choraEvalTerm_proof_irrel M d T _ hT]
  constructor
  · intro H
    let y0 := baseObj M (M.natEmbed hyper10)
    let p0 := baseObj M (M.natEmbed (Nat.pair 0 hyper10))
    let o := baseObj M (M.natEmbed 10)
    have hA0 : ∃ y2 y3 y4 : HigherObj M.Carrier,
        y2 = baseObj M (M.natEmbed 10) ∧
        y3 = baseObj M (M.natEmbed 10) ∧
        y4 = baseObj M (M.natEmbed 10) ∧
        ∃ kv av bv rv : ℕ,
          y2 = baseObj M (M.natEmbed kv) ∧
          y3 = baseObj M (M.natEmbed av) ∧
          y4 = baseObj M (M.natEmbed bv) ∧
          y0 = baseObj M (M.natEmbed rv) ∧ knuthUp kv av bv = rv := by
      refine ⟨o, o, o, rfl, rfl, rfl, ?_⟩
      exact ⟨10, 10, 10, hyper10, rfl, rfl, rfl, rfl, rfl⟩
    have hB0 : ∃ z : HigherObj M.Carrier, z = baseObj M (M.natEmbed 0) ∧
        ∃ m n q : ℕ, z = baseObj M (M.natEmbed m) ∧
          y0 = baseObj M (M.natEmbed n) ∧ p0 = baseObj M (M.natEmbed q) ∧
          Nat.pair m n = q := by
      refine ⟨baseObj M (M.natEmbed 0), rfl, ?_⟩
      exact ⟨0, hyper10, Nat.pair 0 hyper10, rfl, rfl, rfl, rfl⟩
    exact H y0 p0 ⟨hA0, hB0⟩
  · intro hmem y p hant
    rcases hant with ⟨hA, hB⟩
    rcases hA with ⟨a1, a2, a3, ha1, ha2, ha3, kv, av, bv, rv,
      hk, ha, hb, hy, hhyp⟩
    have hkv : kv = 10 :=
      (M.natEmbed_inj (baseObj_injective M (ha1.symm.trans hk))).symm
    have hav : av = 10 :=
      (M.natEmbed_inj (baseObj_injective M (ha2.symm.trans ha))).symm
    have hbv : bv = 10 :=
      (M.natEmbed_inj (baseObj_injective M (ha3.symm.trans hb))).symm
    have hrv : rv = hyper10 := by
      rw [← hhyp, hkv, hav, hbv]
      rfl
    have hy0 : y = baseObj M (M.natEmbed hyper10) := by
      rw [hy, hrv]
    rcases hB with ⟨z0, hz0, m, n, q, hzm, hyn, hpq, hpair⟩
    have hm0 : m = 0 :=
      (M.natEmbed_inj (baseObj_injective M (hz0.symm.trans hzm))).symm
    have hnH : n = hyper10 :=
      M.natEmbed_inj (baseObj_injective M (hyn.symm.trans hy0))
    have hp0 : p = baseObj M (M.natEmbed (Nat.pair 0 hyper10)) := by
      rw [hpq, ← hpair, hm0, hnH]
    simpa [hp0] using hmem


theorem refIterStepRuleF_eval_iff (M : LNGNAdmissibleModel.{u})
    (hM : CoherentLNGNModel M)
    (trPred : HigherObj M.Carrier → HigherObj M.Carrier → Prop) {d : ℕ}
    (T : ChoraTerm) (hT : WellScopedChoraTerm d T = true)
    (h : WellScopedChora d 1 (refIterStepRuleF T) = true)
    (x : HigherObj M.Carrier) (env : Fin d → HigherObj M.Carrier)
    (cEnv : Fin 1 → MetaClass M.Carrier)
    (hclosed : RefSatClosed M (cEnv 0)) :
    ChoraEvalWith M.toUniverseModel trPred (refIterStepRuleF T) h x env cEnv ↔
      ∀ (j v : ℕ), j < 10 →
        higherMem M.toUniverseModel (baseObj M.toUniverseModel
          (M.natEmbed (Nat.pair j v)))
          (ChoraEvalTerm M.toUniverseModel T hT x env) →
        higherMem M.toUniverseModel (baseObj M.toUniverseModel
          (M.natEmbed (Nat.pair (j + 1) (LNGNRefStep M v))))
          (ChoraEvalTerm M.toUniverseModel T hT x env) := by
  unfold refIterStepRuleF at h ⊢
  have h1 := wf_forallF_body h
  have h2 := wf_forallF_body h1
  have h3 := wf_forallF_body h2
  have h4 := wf_forallF_body h3
  have h5 := wf_forallF_body h4
  have h6 := wf_forallF_body h5
  have h7 := wf_forallF_body h6
  have hAnt := wf_impF_left h7
  have hCons := wf_impF_right h7
  have hTen := wf_andF_left hAnt
  have r1 := wf_andF_right hAnt
  have hJ := wf_andF_left r1
  have r2 := wf_andF_right r1
  have hLt := wf_andF_left r2
  have r3 := wf_andF_right r2
  have hSucc := wf_andF_left r3
  have r4 := wf_andF_right r3
  have hPair1 := wf_andF_left r4
  have r5 := wf_andF_right r4
  have hMemP := wf_andF_left r5
  have r6 := wf_andF_right r5
  have hStep := wf_andF_left r6
  have hPair2 := wf_andF_right r6
  have v0 : WellScopedChoraTerm (d + 7) (var 0) = true := wellScoped_var (d := d + 7) (by omega)
  have v1 : WellScopedChoraTerm (d + 7) (var 1) = true := wellScoped_var (d := d + 7) (k := 1) (by omega)
  have v2 : WellScopedChoraTerm (d + 7) (var 2) = true := wellScoped_var (d := d + 7) (k := 2) (by omega)
  have v3 : WellScopedChoraTerm (d + 7) (var 3) = true := wellScoped_var (d := d + 7) (k := 3) (by omega)
  have v4 : WellScopedChoraTerm (d + 7) (var 4) = true := wellScoped_var (d := d + 7) (k := 4) (by omega)
  have v5 : WellScopedChoraTerm (d + 7) (var 5) = true := wellScoped_var (d := d + 7) (k := 5) (by omega)
  have v6 : WellScopedChoraTerm (d + 7) (var 6) = true := wellScoped_var (d := d + 7) (k := 6) (by omega)
  have hTen0 : WellScopedChora (d + 7) 0 (constNatF 10 (var 6)) = true :=
    constNatF_wellScoped 10 v6
  have hJ0 : WellScopedChora (d + 7) 0 (stdNatF (var 5)) = true := stdNatF_wellScoped v5
  have hLt0 : WellScopedChora (d + 7) 0 (natLtF (var 5) (var 6)) = true :=
    natLtF_wellScoped v5 v6
  have hSucc0 : WellScopedChora (d + 7) 0 (succF (var 5) (var 4)) = true :=
    succF_wellScoped v5 v4
  have hPair10 : WellScopedChora (d + 7) 0 (natPairF (var 5) (var 3) (var 1)) = true :=
    natPairF_wellScoped v5 v3 v1
  have hPair20 : WellScopedChora (d + 7) 0 (natPairF (var 4) (var 2) (var 0)) = true :=
    natPairF_wellScoped v4 v2 v0
  have hMemP0 : WellScopedChora (d + 7) 0 (.m (var 1) (liftTerm 7 T)) = true :=
    memF_wellScoped v1 (wellScoped_liftTerm 7 hT)
  have hCons0 : WellScopedChora (d + 7) 0 (.m (var 0) (liftTerm 7 T)) = true :=
    memF_wellScoped v0 (wellScoped_liftTerm 7 hT)
  rw [forallF_eval_canon M.toUniverseModel trPred _ h h1]
  simp only [forallF_eval_canon M.toUniverseModel trPred _ h1 h2]
  simp only [forallF_eval_canon M.toUniverseModel trPred _ h2 h3]
  simp only [forallF_eval_canon M.toUniverseModel trPred _ h3 h4]
  simp only [forallF_eval_canon M.toUniverseModel trPred _ h4 h5]
  simp only [forallF_eval_canon M.toUniverseModel trPred _ h5 h6]
  simp only [forallF_eval_canon M.toUniverseModel trPred _ h6 h7]
  simp only [impF_eval_canon M.toUniverseModel trPred _ _ h7 hAnt hCons,
    andF_eval_canon M.toUniverseModel trPred _ _ hAnt hTen r1,
    andF_eval_canon M.toUniverseModel trPred _ _ r1 hJ r2,
    andF_eval_canon M.toUniverseModel trPred _ _ r2 hLt r3,
    andF_eval_canon M.toUniverseModel trPred _ _ r3 hSucc r4,
    andF_eval_canon M.toUniverseModel trPred _ _ r4 hPair1 r5,
    andF_eval_canon M.toUniverseModel trPred _ _ r5 hMemP r6,
    andF_eval_canon M.toUniverseModel trPred _ _ r6 hStep hPair2,
    choraEvalWith_cd_drop M.toUniverseModel trPred (constNatF 10 (var 6)) hTen0 hTen _ _ cEnv,
    choraEvalWith_cd_drop M.toUniverseModel trPred (stdNatF (var 5)) hJ0 hJ _ _ cEnv,
    choraEvalWith_cd_drop M.toUniverseModel trPred (natLtF (var 5) (var 6)) hLt0 hLt _ _ cEnv,
    choraEvalWith_cd_drop M.toUniverseModel trPred (succF (var 5) (var 4)) hSucc0 hSucc _ _ cEnv,
    choraEvalWith_cd_drop M.toUniverseModel trPred (natPairF (var 5) (var 3) (var 1)) hPair10 hPair1 _ _ cEnv,
    choraEvalWith_cd_drop M.toUniverseModel trPred (natPairF (var 4) (var 2) (var 0)) hPair20 hPair2 _ _ cEnv,
    choraEvalWith_cd_drop M.toUniverseModel trPred (.m (var 1) (liftTerm 7 T)) hMemP0 hMemP _ _ cEnv,
    choraEvalWith_cd_drop M.toUniverseModel trPred (.m (var 0) (liftTerm 7 T)) hCons0 hCons _ _ cEnv,
    constNatF_eval M.toUniverseModel trPred 10 (var 6) hTen0 v6 _ _ _,
    stdNatF_eval M.toUniverseModel trPred (var 5) hJ0 v5 _ _ _,
    natLtF_eval_auto M.toUniverseModel trPred (var 5) (var 6) hLt0 _ _ _,
    succF_eval_auto M.toUniverseModel trPred (var 5) (var 4) hSucc0 _ _ _,
    natPairF_eval M.toUniverseModel trPred (var 5) (var 3) (var 1) v5 v3 v1 hPair10 _ _ _,
    natPairF_eval M.toUniverseModel trPred (var 4) (var 2) (var 0) v4 v2 v0 hPair20 _ _ _,
    memF_eval_canon M.toUniverseModel trPred (var 1) (liftTerm 7 T) v1 (wellScoped_liftTerm 7 hT) hMemP0 _ _ _,
    memF_eval_canon M.toUniverseModel trPred (var 0) (liftTerm 7 T) v0 (wellScoped_liftTerm 7 hT) hCons0 _ _ _,
    choraEvalTerm_var_zero, choraEvalTerm_var_succ_auto,
    choraEvalTerm_liftTerm_succ, choraEvalTerm_liftTerm_zero_auto,
    choraEvalTerm_proof_irrel M.toUniverseModel d T _ hT]
  constructor
  · intro H j v hj hmem
    let ten := baseObj M.toUniverseModel (M.toUniverseModel.natEmbed 10)
    let j1 := baseObj M.toUniverseModel (M.toUniverseModel.natEmbed j)
    let j2 := baseObj M.toUniverseModel (M.toUniverseModel.natEmbed (j + 1))
    let w1 := baseObj M.toUniverseModel (M.toUniverseModel.natEmbed v)
    let w2 := baseObj M.toUniverseModel (M.toUniverseModel.natEmbed (LNGNRefStep M v))
    let p1 := baseObj M.toUniverseModel (M.toUniverseModel.natEmbed (Nat.pair j v))
    let p2 := baseObj M.toUniverseModel (M.toUniverseModel.natEmbed (Nat.pair (j + 1) (LNGNRefStep M v)))
    let env7 : Fin (d + 7) → HigherObj M.toUniverseModel.Carrier :=
      choraPushEnv p2 (choraPushEnv p1 (choraPushEnv w2
        (choraPushEnv w1 (choraPushEnv j2 (choraPushEnv j1
          (choraPushEnv ten env))))))
    have hltEval : higherMem M.toUniverseModel j1 ten := by
      simpa [j1, ten, baseObj, higherMem_base, natEmbed_mem_iff M.toUniverseModel j 10] using hj
    have hsuccCond : j1.1 = 0 ∧ j2.1 = 0 ∧
        ∀ z : HigherObj M.toUniverseModel.Carrier, higherMem M.toUniverseModel z j2 ↔
          higherMem M.toUniverseModel z j1 ∨ z = j1 := by
      refine ⟨rfl, rfl, ?_⟩
      intro z
      exact succObj_iff_base M.toUniverseModel j z
    have hp1Eval : ∃ m n q : ℕ,
        j1 = baseObj M.toUniverseModel (M.toUniverseModel.natEmbed m) ∧
        w1 = baseObj M.toUniverseModel (M.toUniverseModel.natEmbed n) ∧
        p1 = baseObj M.toUniverseModel (M.toUniverseModel.natEmbed q) ∧ Nat.pair m n = q :=
      ⟨j, v, Nat.pair j v, rfl, rfl, rfl, rfl⟩
    have hp2Eval : ∃ m n q : ℕ,
        j2 = baseObj M.toUniverseModel (M.toUniverseModel.natEmbed m) ∧
        w2 = baseObj M.toUniverseModel (M.toUniverseModel.natEmbed n) ∧
        p2 = baseObj M.toUniverseModel (M.toUniverseModel.natEmbed q) ∧ Nat.pair m n = q :=
      ⟨j + 1, LNGNRefStep M v, Nat.pair (j + 1) (LNGNRefStep M v),
        rfl, rfl, rfl, rfl⟩
    have hvEval : ChoraEvalTerm M.toUniverseModel (var 3) v3 x env7 =
        baseObj M.toUniverseModel (M.toUniverseModel.natEmbed v) := by
      simp [env7, w1, choraEvalTerm_var_succ_auto, choraEvalTerm_var_zero]
    have hv'Eval : ChoraEvalTerm M.toUniverseModel (var 2) v2 x env7 =
        baseObj M.toUniverseModel (M.toUniverseModel.natEmbed (LNGNRefStep M v)) := by
      simp [env7, w2, choraEvalTerm_var_succ_auto, choraEvalTerm_var_zero]
    have hStepEval : ChoraEvalWith M.toUniverseModel trPred (refStepAtSF (var 3) (var 2))
        hStep x env7 cEnv :=
      (refStepAtSF_eval_nat M hM trPred (var 3) (var 2) v3 v2 hStep
        x env7 cEnv hclosed v (LNGNRefStep M v) hvEval hv'Eval).2 rfl
    exact H ten j1 j2 w1 w2 p1 p2
      ⟨rfl, ⟨j, rfl⟩, hltEval, hsuccCond, hp1Eval, hmem, hStepEval, hp2Eval⟩
  · intro H y y1 y2 y3 y4 y5 y6 hAnte
    rcases hAnte with ⟨hyTen, hJnat, hJlt, hSuccCond,
      hPair1, hMemP, hStepVal, hPair2⟩
    rcases hJnat with ⟨jV, hy1⟩
    rcases hPair1 with ⟨m1, n1, q1, hy1m, hy3n, hy5q, hpair1⟩
    rcases hPair2 with ⟨m2, n2, q2, hy2m, hy4n, hy6q, hpair2⟩
    subst y1
    subst y
    have hm1j : m1 = jV :=
      (M.toUniverseModel.natEmbed_inj (baseObj_injective M.toUniverseModel hy1m)).symm
    subst m1
    have hy2 : y2 = baseObj M.toUniverseModel (M.toUniverseModel.natEmbed (jV + 1)) :=
      succObj_eq_of_base_left M.toUniverseModel rfl hSuccCond
    have hm2j : m2 = jV + 1 :=
      M.toUniverseModel.natEmbed_inj (baseObj_injective M.toUniverseModel (hy2m.symm.trans hy2))
    subst m2
    let env7h : Fin (d + 7) → HigherObj M.toUniverseModel.Carrier :=
      choraPushEnv y6 (choraPushEnv y5 (choraPushEnv y4
        (choraPushEnv y3 (choraPushEnv y2
          (choraPushEnv (baseObj M.toUniverseModel (M.toUniverseModel.natEmbed jV))
            (choraPushEnv (baseObj M.toUniverseModel (M.toUniverseModel.natEmbed 10)) env))))))
    have hStepVal' : ChoraEvalWith M.toUniverseModel trPred (refStepAtSF (var 3) (var 2))
        hStep x env7h cEnv := by
      simpa [env7h] using hStepVal
    have hy3eval : ChoraEvalTerm M.toUniverseModel (var 3) v3 x env7h =
        baseObj M.toUniverseModel (M.toUniverseModel.natEmbed n1) := by
      simp [env7h, choraEvalTerm_var_succ_auto, choraEvalTerm_var_zero, hy3n]
    have hy4eval : ChoraEvalTerm M.toUniverseModel (var 2) v2 x env7h =
        baseObj M.toUniverseModel (M.toUniverseModel.natEmbed n2) := by
      simp [env7h, choraEvalTerm_var_succ_auto, choraEvalTerm_var_zero, hy4n]
    have hstepEq : n2 = LNGNRefStep M n1 :=
      (refStepAtSF_eval_nat M hM trPred (var 3) (var 2) v3 v2 hStep
        x env7h cEnv hclosed n1 n2 hy3eval hy4eval).1 hStepVal'
    have hjlt : jV < 10 := by
      simpa [baseObj, higherMem_base, natEmbed_mem_iff M.toUniverseModel jV 10] using hJlt
    have hmem : higherMem M.toUniverseModel (baseObj M.toUniverseModel (M.toUniverseModel.natEmbed (Nat.pair jV n1)))
        (ChoraEvalTerm M.toUniverseModel T hT x env) := by
      simpa [hy5q, ← hpair1] using hMemP
    have hnext := H jV n1 hjlt hmem
    have hy6eq : y6 = baseObj M.toUniverseModel
        (M.toUniverseModel.natEmbed (Nat.pair (jV + 1) (LNGNRefStep M n1))) := by
      rw [hy6q, ← hpair2, hstepEq]
    simpa [hy6eq] using hnext


theorem refIter10AtSF_eval_x (M : LNGNAdmissibleModel.{u})
    (hM : CoherentLNGNModel M)
    (trPred : HigherObj M.Carrier → HigherObj M.Carrier → Prop)
    (h : WellScopedChora 0 1 (refIter10AtSF .x) = true)
    (x : HigherObj M.Carrier) (cEnv : Fin 1 → MetaClass M.Carrier)
    (hclosed : RefSatClosed M (cEnv 0)) :
    ChoraEvalWith M.toUniverseModel trPred (refIter10AtSF .x) h x Fin.elim0 cEnv ↔
      x = baseObj M.toUniverseModel (M.natEmbed (ReferenceLNGN M)) := by

  unfold refIter10AtSF at h ⊢
  have hStd := wf_andF_left h
  have hFor := wf_andF_right h
  have hForBody := wf_forallF_body hFor
  have hAnt := wf_impF_left hForBody
  have hCons := wf_impF_right hForBody
  have hBase := wf_andF_left hAnt
  have hStep := wf_andF_right hAnt
  have hEx1 := wf_existsF_body hCons
  have hEx2 := wf_existsF_body hEx1
  have hK10 := wf_andF_left hEx2
  have hR1 := wf_andF_right hEx2
  have hNP := wf_andF_left hR1
  have hMem := wf_andF_right hR1
  have hv0 : WellScopedChoraTerm 1 (var 0) = true :=
    wellScoped_var (d := 1) (by omega)
  have hStd0 : WellScopedChora 0 0 (stdNatF .x) = true := stdNatF_wellScoped rfl
  have hBase0 : WellScopedChora 1 0 (refIterBaseRuleF (var 0)) = true :=
    refIterBaseRuleF_wellScoped hv0
  have hv0_3 : WellScopedChoraTerm 3 (var 0) = true :=
    wellScoped_var (d := 3) (by omega)
  have hv1_3 : WellScopedChoraTerm 3 (var 1) = true :=
    wellScoped_var (d := 3) (k := 1) (by omega)
  have hv2_3 : WellScopedChoraTerm 3 (var 2) = true :=
    wellScoped_var (d := 3) (k := 2) (by omega)
  have hx3 : WellScopedChoraTerm 3 (liftTerm 3 ChoraTerm.x) = true := by
    rfl
  have hK10_0 : WellScopedChora 3 0 (constNatF 10 (var 1)) = true :=
    constNatF_wellScoped 10 hv1_3
  have hNP0 : WellScopedChora 3 0 (natPairF (var 1) (liftTerm 3 ChoraTerm.x) (var 0)) = true :=
    natPairF_wellScoped hv1_3 hx3 hv0_3
  have hMem0 : WellScopedChora 3 0 (.m (var 0) (var 2)) = true :=
    memF_wellScoped hv0_3 hv2_3
  rw [andF_eval_canon M.toUniverseModel trPred _ _ h hStd hFor]
  simp only [forallF_eval_canon M.toUniverseModel trPred _ hFor hForBody,
    impF_eval_canon M.toUniverseModel trPred _ _ hForBody hAnt hCons,
    andF_eval_canon M.toUniverseModel trPred _ _ hAnt hBase hStep,
    existsF_eval_canon M.toUniverseModel trPred _ hCons hEx1,
    existsF_eval_canon M.toUniverseModel trPred _ hEx1 hEx2,
    andF_eval_canon M.toUniverseModel trPred _ _ hEx2 hK10 hR1,
    andF_eval_canon M.toUniverseModel trPred _ _ hR1 hNP hMem,
    choraEvalWith_cd_drop M.toUniverseModel trPred (stdNatF .x) hStd0 hStd _ _ cEnv,
    choraEvalWith_cd_drop M.toUniverseModel trPred (refIterBaseRuleF (var 0)) hBase0 hBase _ _ cEnv,
    choraEvalWith_cd_drop M.toUniverseModel trPred (constNatF 10 (var 1)) hK10_0 hK10 _ _ cEnv,
    choraEvalWith_cd_drop M.toUniverseModel trPred
      (natPairF (var 1) (liftTerm 3 ChoraTerm.x) (var 0)) hNP0 hNP _ _ cEnv,
    choraEvalWith_cd_drop M.toUniverseModel trPred (.m (var 0) (var 2)) hMem0 hMem _ _ cEnv,
    stdNatF_eval M.toUniverseModel trPred .x hStd0 rfl _ _ _,
    constNatF_eval M.toUniverseModel trPred 10 (var 1) hK10_0 hv1_3 _ _ _,
    natPairF_eval M.toUniverseModel trPred (var 1) (liftTerm 3 ChoraTerm.x) (var 0) hv1_3 hx3 hv0_3 hNP0 _ _ _,
    memF_eval_canon M.toUniverseModel trPred (var 0) (var 2) hv0_3 hv2_3 hMem0 _ _ _,
    choraEvalTerm_var_zero, choraEvalTerm_var_succ_auto,
    choraEvalTerm_liftTerm_succ, choraEvalTerm_liftTerm_zero_auto]
  simp only [ChoraEvalTerm]
  have hBaseChar : ∀ y : HigherObj M.toUniverseModel.Carrier,
      ChoraEvalWith M.toUniverseModel trPred (refIterBaseRuleF (var 0)) hBase0 x
          (choraPushEnv y Fin.elim0) Fin.elim0 ↔
        higherMem M.toUniverseModel (baseObj M.toUniverseModel (M.toUniverseModel.natEmbed (Nat.pair 0 hyper10))) y := by
    intro y
    rw [refIterBaseRuleF_eval_iff M.toUniverseModel trPred (var 0) hv0 hBase0 x
      (choraPushEnv y Fin.elim0)]
    simp [choraEvalTerm_var_zero]
  have hStepChar : ∀ y : HigherObj M.toUniverseModel.Carrier,
      ChoraEvalWith M.toUniverseModel trPred (refIterStepRuleF (var 0)) hStep x
          (choraPushEnv y Fin.elim0) cEnv ↔
        ∀ (j v : ℕ), j < 10 →
          higherMem M.toUniverseModel (baseObj M.toUniverseModel (M.toUniverseModel.natEmbed (Nat.pair j v))) y →
          higherMem M.toUniverseModel (baseObj M.toUniverseModel (M.toUniverseModel.natEmbed (Nat.pair (j + 1) (LNGNRefStep M v)))) y := by
    intro y
    rw [refIterStepRuleF_eval_iff M hM trPred (var 0) hv0 hStep x
      (choraPushEnv y Fin.elim0) cEnv hclosed]
    simp [choraEvalTerm_var_zero]
  constructor
  · rintro ⟨hstd, hAll⟩
    let Tgood : HigherObj M.toUniverseModel.Carrier :=
      ⟨1, ⟨0, fun u : M.toUniverseModel.Carrier =>
        ∃ j : ℕ, j ≤ 10 ∧ u = M.toUniverseModel.natEmbed (Nat.pair j ((LNGNRefStep M)^[j] hyper10))⟩⟩
    have hbaseGood : higherMem M.toUniverseModel (baseObj M.toUniverseModel (M.toUniverseModel.natEmbed (Nat.pair 0 hyper10))) Tgood := by
      have hlift := higherMem_lift (M := M.toUniverseModel) (m := 0)
        (x := M.toUniverseModel.natEmbed (Nat.pair 0 hyper10))
        (Y := fun u : M.toUniverseModel.Carrier =>
          ∃ j : ℕ, j ≤ 10 ∧ u = M.toUniverseModel.natEmbed (Nat.pair j ((LNGNRefStep M)^[j] hyper10)))
      refine hlift.mpr ?_
      refine ⟨0, by omega, ?_⟩
      rw [Function.iterate_zero_apply]
    have hstepGood : ∀ (j v : ℕ), j < 10 →
        higherMem M.toUniverseModel (baseObj M.toUniverseModel (M.toUniverseModel.natEmbed (Nat.pair j v))) Tgood →
        higherMem M.toUniverseModel (baseObj M.toUniverseModel (M.toUniverseModel.natEmbed (Nat.pair (j + 1) (LNGNRefStep M v)))) Tgood := by
      intro j v hj hmem
      simp only [Tgood, baseObj, higherMem_lift] at hmem ⊢
      rcases hmem with ⟨k, hk, hpairEq⟩
      rcases Nat.pair_eq_pair.mp (M.toUniverseModel.natEmbed_inj hpairEq) with ⟨hjk, hvk⟩
      subst k
      refine ⟨j + 1, by omega, ?_⟩
      rw [Function.iterate_succ_apply', ← hvk]
    have hpre : ChoraEvalWith M.toUniverseModel trPred (refIterBaseRuleF (var 0)) hBase0 x
          (choraPushEnv Tgood Fin.elim0) Fin.elim0 ∧
        ChoraEvalWith M.toUniverseModel trPred (refIterStepRuleF (var 0)) hStep x
          (choraPushEnv Tgood Fin.elim0) cEnv :=
      ⟨(hBaseChar Tgood).2 hbaseGood, (hStepChar Tgood).2 hstepGood⟩
    rcases hAll Tgood hpre with ⟨c10, p, hc10, hpair, hmem⟩
    rcases hpair with ⟨m, n, q, hc10m, hx, hpbase, hpairEq⟩
    have hm10 : m = 10 :=
      M.toUniverseModel.natEmbed_inj (baseObj_injective M.toUniverseModel (hc10m.symm.trans hc10))
    rw [hpbase] at hmem
    simp only [Tgood, baseObj, higherMem_lift] at hmem
    rcases hmem with ⟨k, hk, hkmem⟩
    have hqk : q = Nat.pair k ((LNGNRefStep M)^[k] hyper10) :=
      M.toUniverseModel.natEmbed_inj hkmem
    have hmn : Nat.pair m n = Nat.pair k ((LNGNRefStep M)^[k] hyper10) := by
      rw [hpairEq, hqk]
    rcases Nat.pair_eq_pair.mp hmn with ⟨hmk, hnk⟩
    have hk10 : k = 10 := by omega
    rw [hk10] at hnk
    rw [hnk] at hx
    simpa [ReferenceLNGN] using hx
  · intro hx
    refine ⟨⟨ReferenceLNGN M, hx⟩, ?_⟩
    intro T hpre
    rcases hpre with ⟨hbaseEval, hstepEval⟩
    have hbaseSem := (hBaseChar T).1 hbaseEval
    have hstepSem := (hStepChar T).1 hstepEval
    have hreach : ∀ j : ℕ, j ≤ 10 →
        higherMem M.toUniverseModel (baseObj M.toUniverseModel
          (M.toUniverseModel.natEmbed (Nat.pair j ((LNGNRefStep M)^[j] hyper10)))) T := by
      intro j hj
      induction j with
      | zero =>
          rw [Function.iterate_zero_apply]
          exact hbaseSem
      | succ j ih =>
          have hjlt : j < 10 := by omega
          have hprev := ih (by omega)
          have hnext := hstepSem j ((LNGNRefStep M)^[j] hyper10) hjlt hprev
          rw [Function.iterate_succ_apply']
          exact hnext
    refine ⟨baseObj M.toUniverseModel (M.toUniverseModel.natEmbed 10),
      baseObj M.toUniverseModel (M.toUniverseModel.natEmbed (Nat.pair 10 (ReferenceLNGN M))), rfl, ?_, ?_⟩
    · exact ⟨10, ReferenceLNGN M, Nat.pair 10 (ReferenceLNGN M), rfl, hx, rfl, rfl⟩
    · exact hreach 10 le_rfl


end
