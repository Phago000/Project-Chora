/-
Copyright (c) 2026 Project Chora. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Project Chora
-/
module

public import Chora.LNGNRefSatRecords

/-!
# Evaluation of the relative satisfaction records

The five-slot records are evaluated through the canonical `cd`-polymorphic
evaluation lemmas.  The second field holds the CNF index, so the numeric
versions of the lemmas below match `RefTermSatSem` and `RefFormSatSem`.
-/

set_option linter.style.longLine false
set_option linter.unusedSimpArgs false
set_option linter.style.multiGoal false
@[expose] public section

universe u

/-- Canonical evaluation of the relative term-satisfaction record. -/
theorem refTermSatF_eval (M : UniverseModel.{u})
    (trPred : HigherObj M.Carrier → HigherObj M.Carrier → Prop) {d : ℕ}
    (i tc a val E : ChoraTerm)
    (hi : WellScopedChoraTerm d i = true)
    (htc : WellScopedChoraTerm d tc = true)
    (ha : WellScopedChoraTerm d a = true)
    (hval : WellScopedChoraTerm d val = true)
    (hE : WellScopedChoraTerm d E = true)
    (h : WellScopedChora d 1 (refTermSatF i tc a val E) = true)
    (x : HigherObj M.Carrier) (env : Fin d → HigherObj M.Carrier)
    (cEnv : Fin 1 → MetaClass M.Carrier) :
    ChoraEvalWith M trPred (refTermSatF i tc a val E) h x env cEnv ↔
      ∃ iv tcv av vv : M.Carrier,
        ChoraEvalTerm M i hi x env = baseObj M iv ∧
        ChoraEvalTerm M tc htc x env = baseObj M tcv ∧
        ChoraEvalTerm M a ha x env = baseObj M av ∧
        ChoraEvalTerm M val hval x env = baseObj M vv ∧
        ∃ r : HigherObj M.Carrier,
          Rec5Sem M r (M.natEmbed 0) iv tcv av vv
            (ChoraEvalTerm M E hE x env) ∧ cEnv 0 r := by
  unfold refTermSatF at h ⊢
  have hC1 : WellScopedChora (d + 1) 1
      (existsF (andF (zeroF (var 0))
        (andF (rec5F (var 1) (var 0) (liftTerm 2 i) (liftTerm 2 tc) (liftTerm 2 a)
            (liftTerm 2 val) (liftTerm 2 E)) (cMemF .z (var 1))))) = true :=
    wf_existsF_body h
  have hC2 : WellScopedChora (d + 2) 1
      (andF (zeroF (var 0))
        (andF (rec5F (var 1) (var 0) (liftTerm 2 i) (liftTerm 2 tc) (liftTerm 2 a)
            (liftTerm 2 val) (liftTerm 2 E)) (cMemF .z (var 1)))) = true :=
    wf_existsF_body hC1
  have hZero : WellScopedChora (d + 2) 1 (zeroF (var 0)) = true :=
    wf_andF_left hC2
  have hAnd2 : WellScopedChora (d + 2) 1
      (andF (rec5F (var 1) (var 0) (liftTerm 2 i) (liftTerm 2 tc) (liftTerm 2 a)
          (liftTerm 2 val) (liftTerm 2 E)) (cMemF .z (var 1))) = true :=
    wf_andF_right hC2
  have hRec : WellScopedChora (d + 2) 1
      (rec5F (var 1) (var 0) (liftTerm 2 i) (liftTerm 2 tc) (liftTerm 2 a)
        (liftTerm 2 val) (liftTerm 2 E)) = true :=
    wf_andF_left hAnd2
  have hMem : WellScopedChora (d + 2) 1 (cMemF .z (var 1)) = true :=
    wf_andF_right hAnd2
  have hVar0 : WellScopedChoraTerm (d + 2) (var 0) = true :=
    wellScoped_var (d := d + 2) (by omega)
  have hVar1 : WellScopedChoraTerm (d + 2) (var 1) = true :=
    wellScoped_var (d := d + 2) (k := 1) (by omega)
  have hZero0 : WellScopedChora (d + 2) 0 (zeroF (var 0)) = true :=
    zeroF_wellScoped hVar0
  have hRec0 : WellScopedChora (d + 2) 0
      (rec5F (var 1) (var 0) (liftTerm 2 i) (liftTerm 2 tc) (liftTerm 2 a)
        (liftTerm 2 val) (liftTerm 2 E)) = true :=
    rec5F_wellScoped hVar1 hVar0
      (wellScoped_liftTerm 2 hi) (wellScoped_liftTerm 2 htc)
      (wellScoped_liftTerm 2 ha) (wellScoped_liftTerm 2 hval)
      (wellScoped_liftTerm 2 hE)
  rw [existsF_eval_canon M trPred _ h hC1]
  simp only [ChoraIndex.toNat,
    existsF_eval_canon M trPred _ hC1 hC2,
    andF_eval_canon M trPred _ _ hC2 hZero hAnd2,
    andF_eval_canon M trPred _ _ hAnd2 hRec hMem,
    choraEvalWith_cd_drop M trPred (zeroF (var 0)) hZero0 hZero _ _ cEnv,
    choraEvalWith_cd_drop M trPred
      (rec5F (var 1) (var 0) (liftTerm 2 i) (liftTerm 2 tc) (liftTerm 2 a)
        (liftTerm 2 val) (liftTerm 2 E)) hRec0 hRec _ _ cEnv,
    zeroF_eval M trPred (var 0) hZero0 hVar0 _ _ _,
    rec5F_eval M trPred (var 1) (var 0) (liftTerm 2 i) (liftTerm 2 tc) (liftTerm 2 a)
      (liftTerm 2 val) (liftTerm 2 E) hVar1 hVar0
      (wellScoped_liftTerm 2 hi) (wellScoped_liftTerm 2 htc)
      (wellScoped_liftTerm 2 ha) (wellScoped_liftTerm 2 hval)
      (wellScoped_liftTerm 2 hE) hRec0 _ _ _,
    cMemF_eval_canon M trPred .z (var 1) hVar1 hMem _ _ _,
    choraEvalTerm_var_zero, choraEvalTerm_var_succ_auto,
    choraEvalTerm_liftTerm_succ, choraEvalTerm_liftTerm_zero_auto,
    choraEvalTerm_proof_irrel M d i _ hi,
    choraEvalTerm_proof_irrel M d tc _ htc,
    choraEvalTerm_proof_irrel M d a _ ha,
    choraEvalTerm_proof_irrel M d val _ hval,
    choraEvalTerm_proof_irrel M d E _ hE]
  constructor
  · rintro ⟨r, z, hz, ⟨a0, a1, a2, a3, a4, h0, h1, h2, h3, h4, hrec⟩, hmem⟩
    have hz0 : z = baseObj M (M.natEmbed 0) := by
      simpa [choraEvalTerm_var_zero] using hz
    have ha0 : a0 = M.natEmbed 0 := by
      have h : z = baseObj M a0 := by
        simpa [choraEvalTerm_var_zero] using h0
      exact baseObj_injective M (h.symm.trans hz0)
    have hiv : ChoraEvalTerm M i hi x env = baseObj M a1 := by
      simpa [choraEvalTerm_liftTerm_succ, choraEvalTerm_liftTerm_zero_auto,
        choraEvalTerm_proof_irrel M d i _ hi] using h1
    have htc' : ChoraEvalTerm M tc htc x env = baseObj M a2 := by
      simpa [choraEvalTerm_liftTerm_succ, choraEvalTerm_liftTerm_zero_auto,
        choraEvalTerm_proof_irrel M d tc _ htc] using h2
    have ha' : ChoraEvalTerm M a ha x env = baseObj M a3 := by
      simpa [choraEvalTerm_liftTerm_succ, choraEvalTerm_liftTerm_zero_auto,
        choraEvalTerm_proof_irrel M d a _ ha] using h3
    have hval' : ChoraEvalTerm M val hval x env = baseObj M a4 := by
      simpa [choraEvalTerm_liftTerm_succ, choraEvalTerm_liftTerm_zero_auto,
        choraEvalTerm_proof_irrel M d val _ hval] using h4
    have hmem' : cEnv 0 r := by
      have hh := (cMemF_eval_canon M trPred .z (var 1) hVar1 hMem
        x (choraPushEnv z (choraPushEnv r env)) cEnv).1 hmem
      simpa [cMemF, ChoraIndex.toNat, choraEvalTerm_var_succ_auto,
        choraEvalTerm_var_zero] using hh
    refine ⟨a1, a2, a3, a4, hiv, htc', ha', hval', r, ?_, hmem'⟩
    simpa [ha0] using hrec
  · rintro ⟨iv, tcv, av, vv, hiv, htcval, haval, hvalval, r, hrec, hmem⟩
    refine ⟨r, baseObj M (M.natEmbed 0), ?_, ?_, ?_⟩
    · simp [choraEvalTerm_var_zero]
    · refine ⟨M.natEmbed 0, iv, tcv, av, vv, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · simp [choraEvalTerm_var_zero]
      · simpa [choraEvalTerm_liftTerm_succ, choraEvalTerm_liftTerm_zero_auto,
          choraEvalTerm_proof_irrel M d i _ hi] using hiv
      · simpa [choraEvalTerm_liftTerm_succ, choraEvalTerm_liftTerm_zero_auto,
          choraEvalTerm_proof_irrel M d tc _ htc] using htcval
      · simpa [choraEvalTerm_liftTerm_succ, choraEvalTerm_liftTerm_zero_auto,
          choraEvalTerm_proof_irrel M d a _ ha] using haval
      · simpa [choraEvalTerm_liftTerm_succ, choraEvalTerm_liftTerm_zero_auto,
          choraEvalTerm_proof_irrel M d val _ hval] using hvalval
      · exact hrec
    · change ChoraEvalWith M trPred (cMemF ChoraIndex.z (var 1)) hMem x
        (choraPushEnv (baseObj M (M.natEmbed 0)) (choraPushEnv r env)) cEnv
      apply (cMemF_eval_canon M trPred .z (var 1) hVar1 hMem x _ cEnv).2
      simpa [ChoraIndex.toNat, choraEvalTerm_var_succ_auto,
        choraEvalTerm_var_zero] using hmem

/-- Numeric evaluation of the relative term-satisfaction record. -/
theorem refTermSatF_eval_nat (M : UniverseModel.{u})
    (trPred : HigherObj M.Carrier → HigherObj M.Carrier → Prop) {d : ℕ}
    (i tc a val E : ChoraTerm)
    (hi : WellScopedChoraTerm d i = true)
    (htc : WellScopedChoraTerm d tc = true)
    (ha : WellScopedChoraTerm d a = true)
    (hval : WellScopedChoraTerm d val = true)
    (hE : WellScopedChoraTerm d E = true)
    (h : WellScopedChora d 1 (refTermSatF i tc a val E) = true)
    (x : HigherObj M.Carrier) (env : Fin d → HigherObj M.Carrier)
    (cEnv : Fin 1 → MetaClass M.Carrier)
    (iv tcV : ℕ) (av vv : M.Carrier)
    (hiv : ChoraEvalTerm M i hi x env = baseObj M (M.natEmbed iv))
    (htcv : ChoraEvalTerm M tc htc x env = baseObj M (M.natEmbed tcV))
    (hav : ChoraEvalTerm M a ha x env = baseObj M av)
    (hvv : ChoraEvalTerm M val hval x env = baseObj M vv) :
    ChoraEvalWith M trPred (refTermSatF i tc a val E) h x env cEnv ↔
      RefTermSatSem M (cEnv 0) iv tcV av vv (ChoraEvalTerm M E hE x env) := by
  rw [refTermSatF_eval M trPred i tc a val E hi htc ha hval hE h x env cEnv]
  constructor
  · rintro ⟨ivC, tcC, aC, vC, hiE, htcE, haE, hvE, r, hrec, hS⟩
    have eiv : ivC = M.natEmbed iv :=
      baseObj_injective M (hiE.symm.trans hiv)
    have etc : tcC = M.natEmbed tcV :=
      baseObj_injective M (htcE.symm.trans htcv)
    have ea : aC = av := baseObj_injective M (haE.symm.trans hav)
    have ev : vC = vv := baseObj_injective M (hvE.symm.trans hvv)
    exact ⟨r, by simpa [eiv, etc, ea, ev] using hrec, hS⟩
  · rintro ⟨r, hrec, hS⟩
    exact ⟨M.natEmbed iv, M.natEmbed tcV, av, vv, hiv, htcv, hav, hvv,
      r, hrec, hS⟩

/-- Canonical evaluation of the relative formula-satisfaction record. -/
theorem refFormSatF_eval (M : UniverseModel.{u})
    (trPred : HigherObj M.Carrier → HigherObj M.Carrier → Prop) {d : ℕ}
    (i fc a E : ChoraTerm)
    (hi : WellScopedChoraTerm d i = true)
    (hfc : WellScopedChoraTerm d fc = true)
    (ha : WellScopedChoraTerm d a = true)
    (hE : WellScopedChoraTerm d E = true)
    (h : WellScopedChora d 1 (refFormSatF i fc a E) = true)
    (x : HigherObj M.Carrier) (env : Fin d → HigherObj M.Carrier)
    (cEnv : Fin 1 → MetaClass M.Carrier) :
    ChoraEvalWith M trPred (refFormSatF i fc a E) h x env cEnv ↔
      ∃ iv fcv av : M.Carrier,
        ChoraEvalTerm M i hi x env = baseObj M iv ∧
        ChoraEvalTerm M fc hfc x env = baseObj M fcv ∧
        ChoraEvalTerm M a ha x env = baseObj M av ∧
        ∃ r : HigherObj M.Carrier,
          Rec5Sem M r (M.natEmbed 1) iv fcv av (M.natEmbed 0)
            (ChoraEvalTerm M E hE x env) ∧ cEnv 0 r := by
  unfold refFormSatF at h ⊢
  have hC1 : WellScopedChora (d + 1) 1
      (existsF (existsF (andF (zeroF (var 1))
        (andF (constNatF 1 (var 0))
          (andF (rec5F (var 2) (var 0) (liftTerm 3 i) (liftTerm 3 fc)
              (liftTerm 3 a) (var 1) (liftTerm 3 E))
            (cMemF .z (var 2))))))) = true := wf_existsF_body h
  have hC2 : WellScopedChora (d + 2) 1
      (existsF (andF (zeroF (var 1))
        (andF (constNatF 1 (var 0))
          (andF (rec5F (var 2) (var 0) (liftTerm 3 i) (liftTerm 3 fc)
              (liftTerm 3 a) (var 1) (liftTerm 3 E))
            (cMemF .z (var 2)))))) = true := wf_existsF_body hC1
  have hC3 : WellScopedChora (d + 3) 1
      (andF (zeroF (var 1))
        (andF (constNatF 1 (var 0))
          (andF (rec5F (var 2) (var 0) (liftTerm 3 i) (liftTerm 3 fc)
              (liftTerm 3 a) (var 1) (liftTerm 3 E))
            (cMemF .z (var 2))))) = true := wf_existsF_body hC2
  have hZero : WellScopedChora (d + 3) 1 (zeroF (var 1)) = true := wf_andF_left hC3
  have hAnd2 : WellScopedChora (d + 3) 1
      (andF (constNatF 1 (var 0))
        (andF (rec5F (var 2) (var 0) (liftTerm 3 i) (liftTerm 3 fc)
            (liftTerm 3 a) (var 1) (liftTerm 3 E))
          (cMemF .z (var 2)))) = true := wf_andF_right hC3
  have hConst : WellScopedChora (d + 3) 1 (constNatF 1 (var 0)) = true :=
    wf_andF_left hAnd2
  have hAnd3 : WellScopedChora (d + 3) 1
      (andF (rec5F (var 2) (var 0) (liftTerm 3 i) (liftTerm 3 fc)
          (liftTerm 3 a) (var 1) (liftTerm 3 E))
        (cMemF .z (var 2))) = true := wf_andF_right hAnd2
  have hRec : WellScopedChora (d + 3) 1
      (rec5F (var 2) (var 0) (liftTerm 3 i) (liftTerm 3 fc)
        (liftTerm 3 a) (var 1) (liftTerm 3 E)) = true := wf_andF_left hAnd3
  have hMem : WellScopedChora (d + 3) 1 (cMemF .z (var 2)) = true :=
    wf_andF_right hAnd3
  have hVar0 : WellScopedChoraTerm (d + 3) (var 0) = true :=
    wellScoped_var (d := d + 3) (by omega)
  have hVar1 : WellScopedChoraTerm (d + 3) (var 1) = true :=
    wellScoped_var (d := d + 3) (k := 1) (by omega)
  have hVar2 : WellScopedChoraTerm (d + 3) (var 2) = true :=
    wellScoped_var (d := d + 3) (k := 2) (by omega)
  have hZero0 : WellScopedChora (d + 3) 0 (zeroF (var 1)) = true :=
    zeroF_wellScoped hVar1
  have hConst0 : WellScopedChora (d + 3) 0 (constNatF 1 (var 0)) = true :=
    constNatF_wellScoped 1 hVar0
  have hRec0 : WellScopedChora (d + 3) 0
      (rec5F (var 2) (var 0) (liftTerm 3 i) (liftTerm 3 fc)
        (liftTerm 3 a) (var 1) (liftTerm 3 E)) = true :=
    rec5F_wellScoped hVar2 hVar0 (wellScoped_liftTerm 3 hi)
      (wellScoped_liftTerm 3 hfc) (wellScoped_liftTerm 3 ha)
      hVar1 (wellScoped_liftTerm 3 hE)
  rw [existsF_eval_canon M trPred _ h hC1]
  simp only [ChoraIndex.toNat,
    existsF_eval_canon M trPred _ hC1 hC2,
    existsF_eval_canon M trPred _ hC2 hC3,
    andF_eval_canon M trPred _ _ hC3 hZero hAnd2,
    andF_eval_canon M trPred _ _ hAnd2 hConst hAnd3,
    andF_eval_canon M trPred _ _ hAnd3 hRec hMem,
    choraEvalWith_cd_drop M trPred (zeroF (var 1)) hZero0 hZero _ _ cEnv,
    choraEvalWith_cd_drop M trPred (constNatF 1 (var 0)) hConst0 hConst _ _ cEnv,
    choraEvalWith_cd_drop M trPred
      (rec5F (var 2) (var 0) (liftTerm 3 i) (liftTerm 3 fc)
        (liftTerm 3 a) (var 1) (liftTerm 3 E)) hRec0 hRec _ _ cEnv,
    zeroF_eval M trPred (var 1) hZero0 hVar1 _ _ _,
    constNatF_eval M trPred 1 (var 0) hConst0 hVar0 _ _ _,
    rec5F_eval M trPred (var 2) (var 0) (liftTerm 3 i) (liftTerm 3 fc)
      (liftTerm 3 a) (var 1) (liftTerm 3 E) hVar2 hVar0
      (wellScoped_liftTerm 3 hi) (wellScoped_liftTerm 3 hfc)
      (wellScoped_liftTerm 3 ha) hVar1 (wellScoped_liftTerm 3 hE)
      hRec0 _ _ _,
    cMemF_eval_canon M trPred .z (var 2) hVar2 hMem _ _ _,
    choraEvalTerm_var_zero, choraEvalTerm_var_succ_auto,
    choraEvalTerm_liftTerm_succ, choraEvalTerm_liftTerm_zero_auto,
    choraEvalTerm_proof_irrel M d i _ hi,
    choraEvalTerm_proof_irrel M d fc _ hfc,
    choraEvalTerm_proof_irrel M d a _ ha,
    choraEvalTerm_proof_irrel M d E _ hE]
  constructor
  · rintro ⟨r, z0, z1, hz0, hz1, ⟨a0, a1, a2, a3, a4, h0, h1, h2, h3, h4, hrec⟩, hmem⟩
    have hz0' : z0 = baseObj M (M.natEmbed 0) := by
      simpa [choraEvalTerm_var_succ_auto, choraEvalTerm_var_zero] using hz0
    have hz1' : z1 = baseObj M (M.natEmbed 1) := by
      simpa [choraEvalTerm_var_zero] using hz1
    have ha0 : a0 = M.natEmbed 1 := by
      have h : z1 = baseObj M a0 := by
        simpa [choraEvalTerm_var_zero] using h0
      exact baseObj_injective M (h.symm.trans hz1')
    have ha4 : a4 = M.natEmbed 0 := by
      have h : z0 = baseObj M a4 := by
        simpa [choraEvalTerm_var_succ_auto, choraEvalTerm_var_zero] using h4
      exact baseObj_injective M (h.symm.trans hz0')
    have hiv : ChoraEvalTerm M i hi x env = baseObj M a1 := by
      simpa [choraEvalTerm_liftTerm_succ, choraEvalTerm_liftTerm_zero_auto,
        choraEvalTerm_proof_irrel M d i _ hi] using h1
    have hfc' : ChoraEvalTerm M fc hfc x env = baseObj M a2 := by
      simpa [choraEvalTerm_liftTerm_succ, choraEvalTerm_liftTerm_zero_auto,
        choraEvalTerm_proof_irrel M d fc _ hfc] using h2
    have ha' : ChoraEvalTerm M a ha x env = baseObj M a3 := by
      simpa [choraEvalTerm_liftTerm_succ, choraEvalTerm_liftTerm_zero_auto,
        choraEvalTerm_proof_irrel M d a _ ha] using h3
    have hmem' : cEnv 0 r := by
      have hh := (cMemF_eval_canon M trPred .z (var 2) hVar2 hMem
        x (choraPushEnv z1 (choraPushEnv z0 (choraPushEnv r env))) cEnv).1 hmem
      simpa [cMemF, ChoraIndex.toNat, choraEvalTerm_var_succ_auto,
        choraEvalTerm_var_zero] using hh
    refine ⟨a1, a2, a3, hiv, hfc', ha', r, ?_, hmem'⟩
    simpa [ha0, ha4] using hrec
  · rintro ⟨iv, fcv, av, hiv, hfcval, haval, r, hrec, hmem⟩
    refine ⟨r, baseObj M (M.natEmbed 0), baseObj M (M.natEmbed 1),
      ?_, ?_, ?_, ?_⟩
    · simp [choraEvalTerm_var_succ_auto, choraEvalTerm_var_zero]
    · simp [choraEvalTerm_var_zero]
    · refine ⟨M.natEmbed 1, iv, fcv, av, M.natEmbed 0, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · simp [choraEvalTerm_var_zero]
      · simpa [choraEvalTerm_liftTerm_succ, choraEvalTerm_liftTerm_zero_auto,
          choraEvalTerm_proof_irrel M d i _ hi] using hiv
      · simpa [choraEvalTerm_liftTerm_succ, choraEvalTerm_liftTerm_zero_auto,
          choraEvalTerm_proof_irrel M d fc _ hfc] using hfcval
      · simpa [choraEvalTerm_liftTerm_succ, choraEvalTerm_liftTerm_zero_auto,
          choraEvalTerm_proof_irrel M d a _ ha] using haval
      · simp [choraEvalTerm_var_succ_auto, choraEvalTerm_var_zero]
      · exact hrec
    · change ChoraEvalWith M trPred (cMemF ChoraIndex.z (var 2)) hMem x
        (choraPushEnv (baseObj M (M.natEmbed 1))
          (choraPushEnv (baseObj M (M.natEmbed 0))
            (choraPushEnv r env))) cEnv
      apply (cMemF_eval_canon M trPred .z (var 2) hVar2 hMem x _ cEnv).2
      simpa [ChoraIndex.toNat, choraEvalTerm_var_succ_auto,
        choraEvalTerm_var_zero] using hmem

/-- Numeric evaluation of the relative formula-satisfaction record. -/
theorem refFormSatF_eval_nat (M : UniverseModel.{u})
    (trPred : HigherObj M.Carrier → HigherObj M.Carrier → Prop) {d : ℕ}
    (i fc a E : ChoraTerm)
    (hi : WellScopedChoraTerm d i = true)
    (hfc : WellScopedChoraTerm d fc = true)
    (ha : WellScopedChoraTerm d a = true)
    (hE : WellScopedChoraTerm d E = true)
    (h : WellScopedChora d 1 (refFormSatF i fc a E) = true)
    (x : HigherObj M.Carrier) (env : Fin d → HigherObj M.Carrier)
    (cEnv : Fin 1 → MetaClass M.Carrier)
    (iv fcV : ℕ) (av : M.Carrier)
    (hiv : ChoraEvalTerm M i hi x env = baseObj M (M.natEmbed iv))
    (hfcv : ChoraEvalTerm M fc hfc x env = baseObj M (M.natEmbed fcV))
    (hav : ChoraEvalTerm M a ha x env = baseObj M av) :
    ChoraEvalWith M trPred (refFormSatF i fc a E) h x env cEnv ↔
      RefFormSatSem M (cEnv 0) iv fcV av (ChoraEvalTerm M E hE x env) := by
  rw [refFormSatF_eval M trPred i fc a E hi hfc ha hE h x env cEnv]
  constructor
  · rintro ⟨ivC, fcC, aC, hiE, hfcE, haE, r, hrec, hS⟩
    have eiv : ivC = M.natEmbed iv :=
      baseObj_injective M (hiE.symm.trans hiv)
    have efc : fcC = M.natEmbed fcV :=
      baseObj_injective M (hfcE.symm.trans hfcv)
    have ea : aC = av := baseObj_injective M (haE.symm.trans hav)
    exact ⟨r, by simpa [eiv, efc, ea] using hrec, hS⟩
  · rintro ⟨r, hrec, hS⟩
    exact ⟨M.natEmbed iv, M.natEmbed fcV, av, hiv, hfcv, hav,
      r, hrec, hS⟩

end
