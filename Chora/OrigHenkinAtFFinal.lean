/-
Copyright (c) 2026 Project Chora. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Project Chora
-/
module
public import Chora.OrigHenkinAtFEval
/-!
# Final evaluation of the object-language Henkin value formula
-/
set_option linter.style.longLine false
set_option linter.unusedSimpArgs false
set_option linter.style.multiGoal false
set_option linter.style.numericProjections false
set_option linter.longDeclaration false
set_option linter.constructorNameAsVariable false
set_option linter.unusedVariables false
@[expose] public section

/-- Semantic unary theta-free formula code property. -/
def OrigUnaryNoThetaSem (nc ni : ℕ) : Prop :=
  ∃ φ : OrigFormula, hasTheta φ = false ∧ nc = origMetaCode φ ∧
    ∀ k : ℕ, k ∈ freeVars φ ↔ k = ni

theorem s_z_lt_two' : (ChoraIndex.s ChoraIndex.z).toNat < 2 := by
  decide

theorem origUnaryNoThetaF_eval_cd.{u} (M : UniverseModel.{u})
    (trPred : HigherObj M.Carrier → HigherObj M.Carrier → Prop) {d cd : ℕ}
    (c i : ChoraTerm) (hc : WellScopedChoraTerm d c = true)
    (hi : WellScopedChoraTerm d i = true)
    (h : WellScopedChora d cd (origUnaryNoThetaF.{u} c i) = true)
    (a : HigherObj M.Carrier) (env : Fin d → HigherObj M.Carrier)
    (cEnv : Fin cd → MetaClass M.Carrier) (nc ni : ℕ)
    (hce : ChoraEvalTerm M c hc a env = baseObj M (M.natEmbed nc))
    (hie : ChoraEvalTerm M i hi a env = baseObj M (M.natEmbed ni)) :
    ChoraEvalWith M trPred (origUnaryNoThetaF.{u} c i) h a env cEnv ↔
      ∃ φ : OrigFormula, hasTheta φ = false ∧ nc = origMetaCode φ ∧
        ∀ k : ℕ, k ∈ freeVars φ ↔ k = ni := by
  have h0 : WellScopedChora d 0 (origUnaryNoThetaF.{u} c i) = true :=
    origUnaryNoThetaF_wellScoped hc hi
  rw [choraEvalWith_cd_drop M trPred (origUnaryNoThetaF.{u} c i) h0 h a env cEnv]
  exact origUnaryNoThetaF_eval M trPred c i hc hi h0 a env Fin.elim0 nc ni hce hie

theorem origUnaryNoThetaExistsF_eval.{u} (M : UniverseModel.{u})
    (trPred : HigherObj M.Carrier → HigherObj M.Carrier → Prop) {d cd : ℕ}
    (fc : ChoraTerm) (hfc : WellScopedChoraTerm d fc = true)
    (h : WellScopedChora d cd (origUnaryNoThetaExistsF.{u} fc) = true)
    (a : HigherObj M.Carrier) (env : Fin d → HigherObj M.Carrier)
    (cEnv : Fin cd → MetaClass M.Carrier) (fcv : M.Carrier)
    (hfcv : ChoraEvalTerm M fc hfc a env = baseObj M fcv) :
    ChoraEvalWith M trPred (origUnaryNoThetaExistsF.{u} fc) h a env cEnv ↔
      ∃ nc : ℕ, fcv = M.natEmbed nc ∧ ∃ i : ℕ, OrigUnaryNoThetaSem nc i := by
  have h0 : WellScopedChora d 0 (origUnaryNoThetaExistsF.{u} fc) = true :=
    origUnaryNoThetaExistsF_wellScoped hfc
  rw [choraEvalWith_cd_drop M trPred (origUnaryNoThetaExistsF.{u} fc) h0 h a env cEnv]
  unfold origUnaryNoThetaExistsF at h0 ⊢
  have hbody := wf_existsF_body h0
  have hbodyC : (WellScopedChora (d + 1) 0 (stdNatF (var 0)) &&
      WellScopedChora (d + 1) 0 (andF (stdNatF (liftTerm 1 fc))
        (origUnaryNoThetaF.{u} (liftTerm 1 fc) (var 0)))) = true := hbody
  have hStd0 : WellScopedChora (d + 1) 0 (stdNatF (var 0)) = true :=
    ((Bool.and_eq_true _ _).mp hbodyC).1
  have hRest : WellScopedChora (d + 1) 0 (andF (stdNatF (liftTerm 1 fc))
      (origUnaryNoThetaF.{u} (liftTerm 1 fc) (var 0))) = true :=
    ((Bool.and_eq_true _ _).mp hbodyC).2
  have hRestC : (WellScopedChora (d + 1) 0 (stdNatF (liftTerm 1 fc)) &&
      WellScopedChora (d + 1) 0 (origUnaryNoThetaF.{u} (liftTerm 1 fc) (var 0))) = true :=
    hRest
  have hStdC : WellScopedChora (d + 1) 0 (stdNatF (liftTerm 1 fc)) = true :=
    ((Bool.and_eq_true _ _).mp hRestC).1
  have hUn : WellScopedChora (d + 1) 0
      (origUnaryNoThetaF.{u} (liftTerm 1 fc) (var 0)) = true :=
    ((Bool.and_eq_true _ _).mp hRestC).2
  have hv0 : WellScopedChoraTerm (d + 1) (var 0) = true :=
    wellScoped_var (d := d + 1) (k := 0) (by omega)
  have hlc : WellScopedChoraTerm (d + 1) (liftTerm 1 fc) = true :=
    wellScoped_liftTerm 1 hfc
  rw [existsF_eval_canon M trPred
    (andF (stdNatF (var 0)) (andF (stdNatF (liftTerm 1 fc))
      (origUnaryNoThetaF.{u} (liftTerm 1 fc) (var 0)))) h0 hbody a env Fin.elim0]
  constructor
  · rintro ⟨y, hy⟩
    rw [andF_eval_canon M trPred (stdNatF (var 0))
      (andF (stdNatF (liftTerm 1 fc))
        (origUnaryNoThetaF.{u} (liftTerm 1 fc) (var 0)))
      hbody hStd0 hRest a (choraPushEnv y env) Fin.elim0] at hy
    rcases hy with ⟨hStd0E, hRestE⟩
    rw [andF_eval_canon M trPred (stdNatF (liftTerm 1 fc))
      (origUnaryNoThetaF.{u} (liftTerm 1 fc) (var 0))
      hRest hStdC hUn a (choraPushEnv y env) Fin.elim0] at hRestE
    rcases hRestE with ⟨hStdCE, hUnE⟩
    rcases (stdNatF_eval M trPred (var 0) hStd0 hv0 a (choraPushEnv y env) Fin.elim0).1
      hStd0E with ⟨ni, hni⟩
    have hyv : y = baseObj M (M.natEmbed ni) := by
      rw [← choraEvalTerm_var_zero M y a env hv0]
      exact hni
    rcases (stdNatF_eval M trPred (liftTerm 1 fc) hStdC hlc a
      (choraPushEnv y env) Fin.elim0).1 hStdCE with ⟨nc, hnc⟩
    have hce : ChoraEvalTerm M (liftTerm 1 fc) hlc a (choraPushEnv y env) =
        baseObj M (M.natEmbed nc) := hnc
    have hcv : fcv = M.natEmbed nc := by
      rw [eval_lift1 M fc hlc y a env hfc, hfcv] at hce
      exact baseObj_injective M hce
    have hie : ChoraEvalTerm M (var 0) hv0 a (choraPushEnv y env) =
        baseObj M (M.natEmbed ni) := by
      rw [choraEvalTerm_var_zero M y a env hv0]; exact hyv
    rcases (origUnaryNoThetaF_eval_cd M trPred (liftTerm 1 fc) (var 0) hlc hv0 hUn
      a (choraPushEnv y env) Fin.elim0 nc ni hce hie).1 hUnE with ⟨φ, hθ, hcode, hfree⟩
    exact ⟨nc, hcv, ni, φ, hθ, hcode, hfree⟩
  · rintro ⟨nc, hcv, ni, φ, hθ, hcode, hfree⟩
    let y : HigherObj M.Carrier := baseObj M (M.natEmbed ni)
    refine ⟨y, ?_⟩
    rw [andF_eval_canon M trPred (stdNatF (var 0))
      (andF (stdNatF (liftTerm 1 fc))
        (origUnaryNoThetaF.{u} (liftTerm 1 fc) (var 0)))
      hbody hStd0 hRest a (choraPushEnv y env) Fin.elim0]
    constructor
    · exact (stdNatF_eval M trPred (var 0) hStd0 hv0 a _ Fin.elim0).2
        ⟨ni, choraEvalTerm_var_zero M y a env hv0⟩
    rw [andF_eval_canon M trPred (stdNatF (liftTerm 1 fc))
      (origUnaryNoThetaF.{u} (liftTerm 1 fc) (var 0))
      hRest hStdC hUn a (choraPushEnv y env) Fin.elim0]
    constructor
    · have hce : ChoraEvalTerm M (liftTerm 1 fc) hlc a (choraPushEnv y env) =
          baseObj M (M.natEmbed nc) := by
        rw [eval_lift1 M fc hlc y a env hfc, hfcv, hcv]
      exact (stdNatF_eval M trPred (liftTerm 1 fc) hStdC hlc a _ Fin.elim0).2 ⟨nc, hce⟩
    · have hce : ChoraEvalTerm M (liftTerm 1 fc) hlc a (choraPushEnv y env) =
          baseObj M (M.natEmbed nc) := by
        rw [eval_lift1 M fc hlc y a env hfc, hfcv, hcv]
      have hie : ChoraEvalTerm M (var 0) hv0 a (choraPushEnv y env) =
          baseObj M (M.natEmbed ni) := choraEvalTerm_var_zero M y a env hv0
      exact (origUnaryNoThetaF_eval_cd M trPred (liftTerm 1 fc) (var 0) hlc hv0 hUn
        a (choraPushEnv y env) Fin.elim0 nc ni hce hie).2 ⟨φ, hθ, hcode, hfree⟩

theorem origHenkinAtInvalidF_eval.{u} (M : UniverseModel.{u})
    (trPred : HigherObj M.Carrier → HigherObj M.Carrier → Prop) {d : ℕ}
    (kArg u fc w : ChoraTerm) (hfc : WellScopedChoraTerm d fc = true)
    (hw : WellScopedChoraTerm d w = true)
    (h : WellScopedChora d 2 (origHenkinAtInvalidF.{u} kArg u fc w) = true)
    (a : HigherObj M.Carrier) (env : Fin d → HigherObj M.Carrier)
    (cEnv : Fin 2 → MetaClass M.Carrier) (fcv wv : M.Carrier)
    (hfcv : ChoraEvalTerm M fc hfc a env = baseObj M fcv)
    (hwv : ChoraEvalTerm M w hw a env = baseObj M wv) :
    ChoraEvalWith M trPred (origHenkinAtInvalidF.{u} kArg u fc w) h a env cEnv ↔
      ¬ (∃ nc : ℕ, fcv = M.natEmbed nc ∧ ∃ i : ℕ, OrigUnaryNoThetaSem nc i) ∧
        wv = M.natEmbed 0 := by
  unfold origHenkinAtInvalidF at h ⊢
  have hC : (WellScopedChora d 2 (notF (origUnaryNoThetaExistsF.{u} fc)) &&
      WellScopedChora d 2 (zeroF w)) = true := h
  have hNot : WellScopedChora d 2 (notF (origUnaryNoThetaExistsF.{u} fc)) = true :=
    ((Bool.and_eq_true _ _).mp hC).1
  have hZero : WellScopedChora d 2 (zeroF w) = true :=
    ((Bool.and_eq_true _ _).mp hC).2
  have hEx : WellScopedChora d 2 (origUnaryNoThetaExistsF.{u} fc) = true := hNot
  have hZero0 : WellScopedChora d 0 (zeroF w) = true := zeroF_wellScoped hw
  rw [andF_eval_canon M trPred (notF (origUnaryNoThetaExistsF.{u} fc)) (zeroF w)
    h hNot hZero a env cEnv]
  rw [notF_eval_canon M trPred (origUnaryNoThetaExistsF.{u} fc) hNot hEx a env cEnv]
  rw [origUnaryNoThetaExistsF_eval M trPred (d := d) (cd := 2) fc hfc hEx a env cEnv fcv hfcv]
  rw [choraEvalWith_cd_drop M trPred (zeroF w) hZero0 hZero a env cEnv]
  rw [zeroF_eval M trPred w hZero0 hw a env Fin.elim0]
  rw [hwv, (baseObj_injective M).eq_iff]
