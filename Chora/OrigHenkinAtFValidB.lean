/-
Copyright (c) 2026 Project Chora. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Project Chora
-/
module
public import Chora.OrigHenkinAtFValidA
/-!
# Valid-branch evaluation of the object-language Henkin value formula
-/
set_option linter.style.longLine false
set_option linter.unusedSimpArgs false
set_option linter.style.multiGoal false
set_option linter.style.numericProjections false
set_option linter.longDeclaration false
set_option linter.constructorNameAsVariable false
set_option linter.unusedVariables false
@[expose] public section


private theorem wf_andF_pair {d cd : ℕ} {φ ψ : ChoraFormula}
    (h : WellScopedChora d cd (andF φ ψ) = true) :
    WellScopedChora d cd φ = true ∧ WellScopedChora d cd ψ = true := by
  have h' : (WellScopedChora d cd φ && WellScopedChora d cd ψ) = true := h
  exact (Bool.and_eq_true _ _).mp h'

theorem origHenkinAtValidF_eval {h : ∃ κ : Ordinal.{0}, TI κ}
    {M : LNGNAdmissibleModel.{1}} (hDom : OrigDomModel h M)
    (trPred : HigherObj M.Carrier → HigherObj M.Carrier → Prop) {d : ℕ}
    (kArg u fc w : ChoraTerm) (hk : WellScopedChoraTerm d kArg = true)
    (hu : WellScopedChoraTerm d u = true) (hfc : WellScopedChoraTerm d fc = true)
    (hw : WellScopedChoraTerm d w = true)
    (hws : WellScopedChora d 2 (origHenkinAtValidF.{1} kArg u fc w) = true)
    (a : HigherObj M.Carrier) (env : Fin d → HigherObj M.Carrier)
    (cEnv : Fin 2 → MetaClass M.Carrier)
    (hSm : OrigSatClosedInU hDom false (cEnv 1) (cEnv 1))
    (kv fcv : ℕ) (wv : M.Carrier)
    (hkv : ChoraEvalTerm M.toUniverseModel kArg hk a env =
      baseObj M.toUniverseModel (M.toUniverseModel.natEmbed kv))
    (huv : ChoraEvalTerm M.toUniverseModel u hu a env =
      baseObj M.toUniverseModel (univCarrier M (origCnf kv)))
    (hfcv : ChoraEvalTerm M.toUniverseModel fc hfc a env =
      baseObj M.toUniverseModel (M.toUniverseModel.natEmbed fcv))
    (hwv : ChoraEvalTerm M.toUniverseModel w hw a env = baseObj M.toUniverseModel wv) :
    ChoraEvalWith M.toUniverseModel trPred (origHenkinAtValidF.{1} kArg u fc w) hws a env cEnv ↔
      (∃ i : ℕ, OrigUnaryNoThetaSem fcv i) ∧
        wv = origThetaM hDom kv (M.natEmbed fcv) := by
  unfold origHenkinAtValidF at hws ⊢
  have hbody1 := wf_existsF_body' hws
  have hbody2 := wf_existsF_body' hbody1
  have hA := (wf_andF_pair hbody2).1
  have hR1 := (wf_andF_pair hbody2).2
  have hB := (wf_andF_pair hR1).1
  have hR2 := (wf_andF_pair hR1).2
  have hC := (wf_andF_pair hR2).1
  have hR3 := (wf_andF_pair hR2).2
  have hD := (wf_andF_pair hR3).1
  have hR4 := (wf_andF_pair hR3).2
  have hE := (wf_andF_pair hR4).1
  have hF := (wf_andF_pair hR4).2
  have hv0 : WellScopedChoraTerm (d + 2) (var 0) = true :=
    wellScoped_var (d := d + 2) (k := 0) (by omega)
  have hv1 : WellScopedChoraTerm (d + 2) (var 1) = true :=
    wellScoped_var (d := d + 2) (k := 1) (by omega)
  have hL2k : WellScopedChoraTerm (d + 2) (liftTerm 2 kArg) = true := wellScoped_liftTerm 2 hk
  have hL2u : WellScopedChoraTerm (d + 2) (liftTerm 2 u) = true := wellScoped_liftTerm 2 hu
  have hL2fc : WellScopedChoraTerm (d + 2) (liftTerm 2 fc) = true := wellScoped_liftTerm 2 hfc
  have hL2w : WellScopedChoraTerm (d + 2) (liftTerm 2 w) = true := wellScoped_liftTerm 2 hw
  rw [existsF_eval_canon M.toUniverseModel trPred
    (existsF (andF (origValidA)
      (andF (origValidB fc)
        (andF (origValidC.{1} fc)
          (andF (origValidD)
            (andF (origValidE kArg u fc)
              (origValidH w)))))))
    hws hbody1 a env cEnv]
  constructor
  · rintro ⟨y1, hy1⟩
    rw [existsF_eval_canon M.toUniverseModel trPred
      (andF (origValidA)
        (andF (origValidB fc)
          (andF (origValidC.{1} fc)
            (andF (origValidD)
              (andF (origValidE kArg u fc)
                (origValidH w))))))
      hbody1 hbody2 a (choraPushEnv y1 env) cEnv] at hy1
    rcases hy1 with ⟨y2, hy2⟩
    rw [andF_eval_canon M.toUniverseModel trPred (origValidA)
      (andF (origValidB fc)
        (andF (origValidC.{1} fc)
          (andF (origValidD)
            (andF (origValidE kArg u fc)
              (origValidH w)))))
      hbody2 hA hR1 a (choraPushEnv y2 (choraPushEnv y1 env)) cEnv] at hy2
    rcases hy2 with ⟨hAE, hy2⟩
    rw [andF_eval_canon M.toUniverseModel trPred (origValidB fc)
      (andF (origValidC.{1} fc)
        (andF (origValidD)
          (andF (origValidE kArg u fc)
            (origValidH w))))
      hR1 hB hR2 a (choraPushEnv y2 (choraPushEnv y1 env)) cEnv] at hy2
    rcases hy2 with ⟨hBE, hy2⟩
    rw [andF_eval_canon M.toUniverseModel trPred (origValidC.{1} fc)
      (andF (origValidD)
        (andF (origValidE kArg u fc)
          (origValidH w)))
      hR2 hC hR3 a (choraPushEnv y2 (choraPushEnv y1 env)) cEnv] at hy2
    rcases hy2 with ⟨hCE, hy2⟩
    rw [andF_eval_canon M.toUniverseModel trPred (origValidD)
      (andF (origValidE kArg u fc)
        (origValidH w))
      hR3 hD hR4 a (choraPushEnv y2 (choraPushEnv y1 env)) cEnv] at hy2
    rcases hy2 with ⟨hDE, hy2⟩
    rw [andF_eval_canon M.toUniverseModel trPred
      (origValidE kArg u fc)
      (origValidH w) hR4 hE hF a (choraPushEnv y2 (choraPushEnv y1 env)) cEnv] at hy2
    rcases hy2 with ⟨hEE, hFE⟩
    have hvar1 : ChoraEvalTerm M.toUniverseModel (var 1) hv1 a (choraPushEnv y2 (choraPushEnv y1 env)) = y1 := by
      rw [choraEvalTerm_var_succ_auto M.toUniverseModel y2 a (choraPushEnv y1 env) hv1]
      exact choraEvalTerm_var_zero M.toUniverseModel y1 a env
        (wellScoped_var (d := d + 1) (k := 0) (by omega))
    have hvar0 : ChoraEvalTerm M.toUniverseModel (var 0) hv0 a (choraPushEnv y2 (choraPushEnv y1 env)) = y2 :=
      choraEvalTerm_var_zero M.toUniverseModel y2 a (choraPushEnv y1 env) hv0
    rcases (stdNatF_eval_cd M.toUniverseModel trPred (var 1) hv1 hA a (choraPushEnv y2 (choraPushEnv y1 env)) cEnv).1 hAE with
      ⟨n1, hn1⟩
    have hy1v : y1 = baseObj M.toUniverseModel (M.toUniverseModel.natEmbed n1) := by
      rw [← hvar1]; exact hn1
    rcases (stdNatF_eval_cd M.toUniverseModel trPred (liftTerm 2 fc) hL2fc hB a (choraPushEnv y2 (choraPushEnv y1 env)) cEnv).1
      hBE with ⟨n2, hn2⟩
    have hfcvE : ChoraEvalTerm M.toUniverseModel (liftTerm 2 fc) hL2fc a (choraPushEnv y2 (choraPushEnv y1 env)) =
        baseObj M.toUniverseModel (M.toUniverseModel.natEmbed fcv) := by
      rw [eval_lift2 M.toUniverseModel fc hL2fc y2 y1 a env hfc]; exact hfcv
    have hfcvEq : fcv = n2 := by
      have := hn2.symm.trans hfcvE
      exact M.natEmbed_inj (baseObj_injective M.toUniverseModel this).symm
    have hCE' : ChoraEvalTerm M.toUniverseModel (liftTerm 2 fc) hL2fc a (choraPushEnv y2 (choraPushEnv y1 env)) =
        baseObj M.toUniverseModel (M.toUniverseModel.natEmbed n2) := hn2
    have hCEi : ChoraEvalTerm M.toUniverseModel (var 1) hv1 a (choraPushEnv y2 (choraPushEnv y1 env)) =
        baseObj M.toUniverseModel (M.toUniverseModel.natEmbed n1) := by
      rw [hvar1]; exact hy1v
    rcases (unary_eval_at (M := M) trPred (d := d + 2) (cd := 2) (liftTerm 2 fc) (var 1) hL2fc hv1 hC a
      (choraPushEnv y2 (choraPushEnv y1 env)) cEnv n2 n1 hCE' hCEi).1 hCE with ⟨φ, hθ, hcode, hfree⟩
    have hunary : OrigUnaryNoThetaSem fcv n1 :=
      ⟨φ, hθ, by rw [hfcvEq]; exact hcode, hfree⟩
    have hfreeSet : freeVars φ = {n1} := by
      ext k; simpa using hfree k
    have hDval := (baseF_eval_cd M.toUniverseModel trPred (var 0) hv0 hD a (choraPushEnv y2 (choraPushEnv y1 env)) cEnv).1 hDE
    have hy2v : y2.1 = 0 := by
      rw [← hvar0]; exact hDval
    rcases exists_baseObj_of_zero hy2v with ⟨Wv, hWvEq⟩
    have hWvEval : ChoraEvalTerm M.toUniverseModel (var 0) hv0 a (choraPushEnv y2 (choraPushEnv y1 env)) =
        baseObj M.toUniverseModel Wv := by
      rw [hvar0, hWvEq]
    have hkvE : ChoraEvalTerm M.toUniverseModel (liftTerm 2 kArg) hL2k a (choraPushEnv y2 (choraPushEnv y1 env)) =
        baseObj M.toUniverseModel (M.toUniverseModel.natEmbed kv) := by
      rw [eval_lift2 M.toUniverseModel kArg hL2k y2 y1 a env hk]; exact hkv
    have huvE : ChoraEvalTerm M.toUniverseModel (liftTerm 2 u) hL2u a (choraPushEnv y2 (choraPushEnv y1 env)) =
        baseObj M.toUniverseModel (univCarrier M (origCnf kv)) := by
      rw [eval_lift2 M.toUniverseModel u hL2u y2 y1 a env hu]; exact huv
    have hhE := (origHenkinAtWitnessF_eval M.toUniverseModel trPred
      (liftTerm 2 kArg) (liftTerm 2 u) (liftTerm 2 fc) (var 0)
      hL2k hL2u hL2fc hv0 hE a (choraPushEnv y2 (choraPushEnv y1 env)) cEnv kv n2
      (univCarrier M (origCnf kv)) Wv hkvE huvE hCE' hWvEval).1 hEE
    have hWmem : ∀ xv : M.Carrier, M.mem xv Wv ↔
        M.mem xv (univCarrier M (origCnf kv)) ∧
          ∃ E : HigherObj M.Carrier,
            HenkinAtEnvSem M.toUniverseModel (univCarrier M (origCnf kv)) xv E ∧
              OrigFormSatSem M.toUniverseModel (cEnv 1) kv φ E := by
      intro xv
      constructor
      · intro hm
        rcases (hhE xv).1 hm with ⟨h1, E, h2, r⟩
        exact ⟨h1, E, h2, (origFormSatAtSem_iff_formSatSem M.toUniverseModel (cEnv 1) kv φ
          (M.toUniverseModel.natEmbed n2) (by rw [hcode]) E).1 r⟩
      · rintro ⟨h1, E, h2, r⟩
        exact (hhE xv).2 ⟨h1, E, h2,
          (origFormSatAtSem_iff_formSatSem M.toUniverseModel (cEnv 1) kv φ
            (M.toUniverseModel.natEmbed n2) (by rw [hcode]) E).2 r⟩
    have hWval : hDom.val Wv = witnessSet h (origLevel kv) φ n1 :=
      val_eq_witnessSet_of_witnessF hDom hSm hθ hfreeSet hWmem
    have hThetaE : wv = M.thetaFn Wv := by
      have hcan := hFE
      change higherTheta M.toUniverseModel
        (ChoraEvalTerm M.toUniverseModel (var 0) hv0 a (choraPushEnv y2 (choraPushEnv y1 env)))
        (ChoraEvalTerm M.toUniverseModel (liftTerm 2 w) hL2w a (choraPushEnv y2 (choraPushEnv y1 env))) at hcan
      rw [hWvEval] at hcan
      have hwE : ChoraEvalTerm M.toUniverseModel (liftTerm 2 w) hL2w a (choraPushEnv y2 (choraPushEnv y1 env)) =
          baseObj M.toUniverseModel wv := by
        rw [eval_lift2 M.toUniverseModel w hL2w y2 y1 a env hw]; exact hwv
      rw [hwE] at hcan
      simpa [higherTheta, baseObj] using hcan
    have hValTheta : hDom.val wv = hDom.val (origThetaM hDom kv (M.natEmbed fcv)) := by
      rw [hThetaE, hDom.val_thetaFn, hWval, val_origThetaM, hDom.val_natEmbed, hfcvEq, hcode]
      exact (origHenkinAt_spec h (origLevel kv) hθ hfreeSet).symm
    exact ⟨⟨n1, hunary⟩, hDom.val_injective hValTheta⟩
  · rintro ⟨⟨i, φ, hθ, hcode, hfree⟩, hwEq⟩
    have hfcvEq : fcv = origMetaCode φ := hcode
    have hfreeSet : freeVars φ = {i} := by
      ext k; simpa using hfree k
    rcases hDom.witnessSet_val (origCnf kv) φ i with ⟨Wv, hWval0⟩
    have hWval : hDom.val Wv = witnessSet h (origLevel kv) φ i := by
      simpa [origLevel] using hWval0
    have hWmem : ∀ xv : M.Carrier, M.mem xv Wv ↔
        M.mem xv (univCarrier M (origCnf kv)) ∧
          ∃ E : HigherObj M.Carrier,
            HenkinAtEnvSem M.toUniverseModel (univCarrier M (origCnf kv)) xv E ∧
              OrigFormSatSem M.toUniverseModel (cEnv 1) kv φ E := by
      intro xv
      constructor
      · intro hm
        have hm' : hDom.val xv ∈ witnessSet h (origLevel kv) φ i := by
          rw [hDom.val_mem_iff] at hm
          rwa [hWval] at hm
        exact (mem_witnessSet_iff_inU hDom hSm hθ hfreeSet xv).1 hm'
      · intro hpart
        have hm' := (mem_witnessSet_iff_inU hDom hSm hθ hfreeSet xv).2 hpart
        rw [← hWval, ← hDom.val_mem_iff] at hm'
        exact hm'
    let y1 : HigherObj M.Carrier := baseObj M.toUniverseModel (M.toUniverseModel.natEmbed i)
    let y2 : HigherObj M.Carrier := baseObj M.toUniverseModel Wv
    have hvar1 : ChoraEvalTerm M.toUniverseModel (var 1) hv1 a (choraPushEnv y2 (choraPushEnv y1 env)) = y1 := by
      rw [choraEvalTerm_var_succ_auto M.toUniverseModel y2 a (choraPushEnv y1 env) hv1]
      exact choraEvalTerm_var_zero M.toUniverseModel y1 a env
        (wellScoped_var (d := d + 1) (k := 0) (by omega))
    have hvar0 : ChoraEvalTerm M.toUniverseModel (var 0) hv0 a (choraPushEnv y2 (choraPushEnv y1 env)) = y2 :=
      choraEvalTerm_var_zero M.toUniverseModel y2 a (choraPushEnv y1 env) hv0
    have hAE : ChoraEvalWith M.toUniverseModel trPred (origValidA) hA a (choraPushEnv y2 (choraPushEnv y1 env)) cEnv :=
      (stdNatF_eval_cd M.toUniverseModel trPred (var 1) hv1 hA a (choraPushEnv y2 (choraPushEnv y1 env)) cEnv).2
        ⟨i, by rw [hvar1]⟩
    have hfcvE : ChoraEvalTerm M.toUniverseModel (liftTerm 2 fc) hL2fc a (choraPushEnv y2 (choraPushEnv y1 env)) =
        baseObj M.toUniverseModel (M.toUniverseModel.natEmbed fcv) := by
      rw [eval_lift2 M.toUniverseModel fc hL2fc y2 y1 a env hfc]; exact hfcv
    have hBE : ChoraEvalWith M.toUniverseModel trPred (origValidB fc) hB a (choraPushEnv y2 (choraPushEnv y1 env)) cEnv :=
      (stdNatF_eval_cd M.toUniverseModel trPred (liftTerm 2 fc) hL2fc hB a (choraPushEnv y2 (choraPushEnv y1 env)) cEnv).2
        ⟨fcv, hfcvE⟩
    have hCE : ChoraEvalWith M.toUniverseModel trPred
        (origValidC.{1} fc) hC a
        (choraPushEnv y2 (choraPushEnv y1 env)) cEnv :=
      (unary_eval_at (M := M) trPred (d := d + 2) (cd := 2) (liftTerm 2 fc) (var 1) hL2fc hv1 hC a
        (choraPushEnv y2 (choraPushEnv y1 env)) cEnv fcv i hfcvE
        (by rw [hvar1])).2 ⟨φ, hθ, hfcvEq, hfree⟩
    have hDE : ChoraEvalWith M.toUniverseModel trPred (origValidD) hD a (choraPushEnv y2 (choraPushEnv y1 env)) cEnv :=
      (baseF_eval_cd M.toUniverseModel trPred (var 0) hv0 hD a (choraPushEnv y2 (choraPushEnv y1 env)) cEnv).2
        (by rw [hvar0]; rfl)
    have hkvE : ChoraEvalTerm M.toUniverseModel (liftTerm 2 kArg) hL2k a (choraPushEnv y2 (choraPushEnv y1 env)) =
        baseObj M.toUniverseModel (M.toUniverseModel.natEmbed kv) := by
      rw [eval_lift2 M.toUniverseModel kArg hL2k y2 y1 a env hk]; exact hkv
    have huvE : ChoraEvalTerm M.toUniverseModel (liftTerm 2 u) hL2u a (choraPushEnv y2 (choraPushEnv y1 env)) =
        baseObj M.toUniverseModel (univCarrier M (origCnf kv)) := by
      rw [eval_lift2 M.toUniverseModel u hL2u y2 y1 a env hu]; exact huv
    have hwE : ChoraEvalTerm M.toUniverseModel (liftTerm 2 w) hL2w a (choraPushEnv y2 (choraPushEnv y1 env)) =
        baseObj M.toUniverseModel wv := by
      rw [eval_lift2 M.toUniverseModel w hL2w y2 y1 a env hw]; exact hwv
    have hEE : ChoraEvalWith M.toUniverseModel trPred
        (origValidE kArg u fc)
        hE a (choraPushEnv y2 (choraPushEnv y1 env)) cEnv :=
      (origHenkinAtWitnessF_eval M.toUniverseModel trPred
        (liftTerm 2 kArg) (liftTerm 2 u) (liftTerm 2 fc) (var 0)
        hL2k hL2u hL2fc hv0 hE a (choraPushEnv y2 (choraPushEnv y1 env)) cEnv kv fcv
        (univCarrier M (origCnf kv)) Wv hkvE huvE hfcvE (by rw [hvar0])).2
        (fun xv => by
          constructor
          · intro hm
            rcases (hWmem xv).1 hm with ⟨h1, E, h2, r⟩
            exact ⟨h1, E, h2,
              (origFormSatAtSem_iff_formSatSem M.toUniverseModel (cEnv 1) kv φ
                (M.toUniverseModel.natEmbed fcv) (by rw [hfcvEq]) E).2 r⟩
          · rintro ⟨h1, E, h2, r⟩
            exact (hWmem xv).2 ⟨h1, E, h2,
              (origFormSatAtSem_iff_formSatSem M.toUniverseModel (cEnv 1) kv φ
                (M.toUniverseModel.natEmbed fcv) (by rw [hfcvEq]) E).1 r⟩)
    have hValTheta : hDom.val wv = hDom.val (M.thetaFn Wv) := by
      have h1 : hDom.val wv = hDom.val (origThetaM hDom kv (M.natEmbed fcv)) := by
        rw [hwEq]
      rw [h1, val_origThetaM, hDom.val_thetaFn, hWval, hDom.val_natEmbed, hfcvEq]
      exact origHenkinAt_spec h (origLevel kv) hθ hfreeSet
    have hwTheta : wv = M.thetaFn Wv := hDom.val_injective hValTheta
    have hFE : ChoraEvalWith M.toUniverseModel trPred (origValidH w) hF a (choraPushEnv y2 (choraPushEnv y1 env)) cEnv := by
      change higherTheta M.toUniverseModel
        (ChoraEvalTerm M.toUniverseModel (var 0) hv0 a (choraPushEnv y2 (choraPushEnv y1 env)))
        (ChoraEvalTerm M.toUniverseModel (liftTerm 2 w) hL2w a (choraPushEnv y2 (choraPushEnv y1 env)))
      rw [hvar0, hwE]
      dsimp only [y2]
      simpa [higherTheta, baseObj] using hwTheta
    have hEchain : ChoraEvalWith M.toUniverseModel trPred
        (andF (origValidA)
          (andF (origValidB fc)
            (andF (origValidC.{1} fc)
              (andF (origValidD)
                (andF (origValidE kArg u fc)
                  (origValidH w))))))
        hbody2 a (choraPushEnv y2 (choraPushEnv y1 env)) cEnv := by
      rw [andF_eval_canon M.toUniverseModel trPred (origValidA) _ hbody2 hA hR1 a (choraPushEnv y2 (choraPushEnv y1 env)) cEnv]
      refine ⟨hAE, ?_⟩
      rw [andF_eval_canon M.toUniverseModel trPred (origValidB fc) _ hR1 hB hR2 a (choraPushEnv y2 (choraPushEnv y1 env)) cEnv]
      refine ⟨hBE, ?_⟩
      rw [andF_eval_canon M.toUniverseModel trPred (origValidC.{1} fc) _ hR2 hC hR3 a (choraPushEnv y2 (choraPushEnv y1 env)) cEnv]
      refine ⟨hCE, ?_⟩
      rw [andF_eval_canon M.toUniverseModel trPred (origValidD) _ hR3 hD hR4 a (choraPushEnv y2 (choraPushEnv y1 env)) cEnv]
      refine ⟨hDE, ?_⟩
      exact (andF_eval_canon M.toUniverseModel trPred
        (origValidE kArg u fc)
        (origValidH w) hR4 hE hF a (choraPushEnv y2 (choraPushEnv y1 env)) cEnv).2 ⟨hEE, hFE⟩
    refine ⟨y1, ?_⟩
    rw [existsF_eval_canon M.toUniverseModel trPred _ hbody1 hbody2 a (choraPushEnv y1 env) cEnv]
    exact ⟨y2, hEchain⟩
