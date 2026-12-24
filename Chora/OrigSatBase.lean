/-
Copyright (c) 2026 Project Chora. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Project Chora
-/
module
public import Chora.OrigEnvF2
public import Chora.OrigDomModel
/-!
# Satisfaction records for the original language

The five-slot records of `rec5F` encode term and formula satisfaction of the
original syntax at a CNF level `cnfCode`, with the class variable `cIdx` naming
the satisfaction class.  The layout is locked: for terms the fields are
`0, cnfCode, tc, val, 0`; for formulas `1, cnfCode, fc, 0, 0`, always with the
environment object in the last slot.
-/
set_option linter.style.longLine false
set_option linter.unusedSimpArgs false
set_option linter.style.multiGoal false
set_option linter.style.numericProjections false
set_option linter.longDeclaration false
@[expose] public section

/-- Term satisfaction record at CNF level `cnfCode` in class `cIdx`. -/
def origTermSatAtF (cIdx : ChoraIndex) (cnfCode tc val E : ChoraTerm) : ChoraFormula :=
  existsF (existsF (andF (zeroF (var 0))
    (andF (rec5F (var 1) (var 0) (liftTerm 2 cnfCode) (liftTerm 2 tc) (liftTerm 2 val)
        (var 0) (liftTerm 2 E))
      (cMemF cIdx (var 1)))))

/-- The inner two existential quantifiers of the formula satisfaction record. -/
def origFormSatAtInnerF (cIdx : ChoraIndex) (cnfCode fc E : ChoraTerm) : ChoraFormula :=
  existsF (existsF (andF (zeroF (var 1))
    (andF (constNatF 1 (var 0))
      (andF (rec5F (var 2) (var 0) (liftTerm 3 cnfCode) (liftTerm 3 fc)
          (var 1) (var 1) (liftTerm 3 E))
        (cMemF cIdx (var 2))))))

/-- Formula satisfaction record at CNF level `cnfCode` in class `cIdx`. -/
def origFormSatAtF (cIdx : ChoraIndex) (cnfCode fc E : ChoraTerm) : ChoraFormula :=
  existsF (origFormSatAtInnerF cIdx cnfCode fc E)

theorem origTermSatAtF_wellScoped {d cd : ℕ} {cIdx : ChoraIndex} {cnfCode tc val E : ChoraTerm}
    (hcd : cIdx.toNat < cd) (hcnf : WellScopedChoraTerm d cnfCode = true)
    (htc : WellScopedChoraTerm d tc = true) (hval : WellScopedChoraTerm d val = true)
    (hE : WellScopedChoraTerm d E = true) :
    WellScopedChora d cd (origTermSatAtF cIdx cnfCode tc val E) = true := by
  unfold origTermSatAtF
  apply existsF_wellScoped
  apply existsF_wellScoped
  apply andF_wellScoped
  · exact zeroF_wellScoped (wellScoped_var (d := d + 2) (by omega))
  apply andF_wellScoped
  · exact rec5F_wellScoped (wellScoped_var (d := d + 2) (k := 1) (by omega))
      (wellScoped_var (d := d + 2) (by omega))
      (wellScoped_liftTerm 2 hcnf) (wellScoped_liftTerm 2 htc)
      (wellScoped_liftTerm 2 hval) (wellScoped_var (d := d + 2) (by omega))
      (wellScoped_liftTerm 2 hE)
  · change WellScopedChora (d + 2) cd (.cMem cIdx (var 1)) = true
    simp [cMemF, WellScopedChora, wellScoped_var (d := d + 2) (k := 1) (by omega), hcd]

theorem origFormSatAtInnerF_wellScoped {d cd : ℕ} {cIdx : ChoraIndex}
    {cnfCode fc E : ChoraTerm} (hcd : cIdx.toNat < cd)
    (hcnf : WellScopedChoraTerm d cnfCode = true) (hfc : WellScopedChoraTerm d fc = true)
    (hE : WellScopedChoraTerm d E = true) :
    WellScopedChora (d + 1) cd (origFormSatAtInnerF cIdx cnfCode fc E) = true := by
  unfold origFormSatAtInnerF
  apply existsF_wellScoped
  apply existsF_wellScoped
  apply andF_wellScoped
  · exact zeroF_wellScoped (wellScoped_var (d := d + 3) (k := 1) (by omega))
  apply andF_wellScoped
  · exact constNatF_wellScoped 1 (wellScoped_var (d := d + 3) (by omega))
  apply andF_wellScoped
  · exact rec5F_wellScoped (wellScoped_var (d := d + 3) (k := 2) (by omega))
      (wellScoped_var (d := d + 3) (by omega))
      (wellScoped_liftTerm 3 hcnf) (wellScoped_liftTerm 3 hfc)
      (wellScoped_var (d := d + 3) (k := 1) (by omega))
      (wellScoped_var (d := d + 3) (k := 1) (by omega))
      (wellScoped_liftTerm 3 hE)
  · change WellScopedChora (d + 3) cd (.cMem cIdx (var 2)) = true
    simp [cMemF, WellScopedChora, wellScoped_var (d := d + 3) (k := 2) (by omega), hcd]

theorem origFormSatAtF_wellScoped {d cd : ℕ} {cIdx : ChoraIndex} {cnfCode fc E : ChoraTerm}
    (hcd : cIdx.toNat < cd) (hcnf : WellScopedChoraTerm d cnfCode = true)
    (hfc : WellScopedChoraTerm d fc = true) (hE : WellScopedChoraTerm d E = true) :
    WellScopedChora d cd (origFormSatAtF cIdx cnfCode fc E) = true := by
  unfold origFormSatAtF
  apply existsF_wellScoped
  exact origFormSatAtInnerF_wellScoped hcd hcnf hfc hE

theorem origTermSatAtF_noTr (cIdx : ChoraIndex) (cnfCode tc val E : ChoraTerm) :
    noTr (origTermSatAtF cIdx cnfCode tc val E) = true := by
  simp [origTermSatAtF, existsF, andF, noTr, zeroF_noTr, rec5F_noTr, cMemF]

theorem origFormSatAtInnerF_noTr (cIdx : ChoraIndex) (cnfCode fc E : ChoraTerm) :
    noTr (origFormSatAtInnerF cIdx cnfCode fc E) = true := by
  simp [origFormSatAtInnerF, existsF, andF, noTr, zeroF_noTr, constNatF_noTr,
    rec5F_noTr, cMemF]

theorem origFormSatAtF_noTr (cIdx : ChoraIndex) (cnfCode fc E : ChoraTerm) :
    noTr (origFormSatAtF cIdx cnfCode fc E) = true := by
  simp [origFormSatAtF, existsF, noTr, origFormSatAtInnerF_noTr]

theorem cMemF_len_le (i : ChoraIndex) (t : ChoraTerm) :
    (cMemF i t).len ≤ i.toNat + (encodeChoraTerm t).length + 2 := by
  unfold cMemF ChoraFormula.len ChoraFormula.encode
  simp only [List.length_cons, List.length_append, encodeChoraIdx_len]
  omega

theorem origTermSatAtF_len_le (cIdx : ChoraIndex) (cnfCode tc val E : ChoraTerm) :
    (origTermSatAtF cIdx cnfCode tc val E).len ≤ 1000000000000 *
      ((encodeChoraTerm cnfCode).length + (encodeChoraTerm tc).length +
        (encodeChoraTerm val).length + (encodeChoraTerm E).length) + cIdx.toNat +
        10000000000000 := by
  have hrec := rec5F_len_le (var 1) (var 0) (liftTerm 2 cnfCode) (liftTerm 2 tc)
    (liftTerm 2 val) (var 0) (liftTerm 2 E)
  have hcnf := liftTerm_len_le 2 cnfCode
  have htc := liftTerm_len_le 2 tc
  have hval := liftTerm_len_le 2 val
  have hE := liftTerm_len_le 2 E
  have hz := zeroF_len_le (var 0)
  have hcm := cMemF_len_le cIdx (var 1)
  have h0 := var_len 0
  have h1 := var_len 1
  simp only [origTermSatAtF, existsF_len, andF_len]
  omega

theorem origFormSatAtInnerF_len_le (cIdx : ChoraIndex) (cnfCode fc E : ChoraTerm) :
    (origFormSatAtInnerF cIdx cnfCode fc E).len ≤ 1000000000000 *
      ((encodeChoraTerm cnfCode).length + (encodeChoraTerm fc).length +
        (encodeChoraTerm E).length) + cIdx.toNat + 10000000000000 := by
  have hrec := rec5F_len_le (var 2) (var 0) (liftTerm 3 cnfCode) (liftTerm 3 fc)
    (var 1) (var 1) (liftTerm 3 E)
  have hcnf := liftTerm_len_le 3 cnfCode
  have hfc := liftTerm_len_le 3 fc
  have hE := liftTerm_len_le 3 E
  have hz := zeroF_len_le (var 1)
  have hc1 := constNatF_len_le 1 (var 0)
  have hcm := cMemF_len_le cIdx (var 2)
  have h0 := var_len 0
  have h1 := var_len 1
  have h2 := var_len 2
  simp only [origFormSatAtInnerF, existsF_len, andF_len]
  omega

theorem origFormSatAtF_len_le (cIdx : ChoraIndex) (cnfCode fc E : ChoraTerm) :
    (origFormSatAtF cIdx cnfCode fc E).len ≤ 1000000000000 *
      ((encodeChoraTerm cnfCode).length + (encodeChoraTerm fc).length +
        (encodeChoraTerm E).length) + cIdx.toNat + 10000000000001 := by
  have hi := origFormSatAtInnerF_len_le cIdx cnfCode fc E
  simp only [origFormSatAtF, existsF_len]
  omega

theorem origTermSatAtF_eval.{u} (M : UniverseModel.{u})
    (trPred : HigherObj M.Carrier → HigherObj M.Carrier → Prop) {d cd : ℕ}
    (cIdx : ChoraIndex) (cnfCode tc val E : ChoraTerm)
    (hcnf : WellScopedChoraTerm d cnfCode = true) (htc : WellScopedChoraTerm d tc = true)
    (hval : WellScopedChoraTerm d val = true) (hE : WellScopedChoraTerm d E = true)
    (hcd : cIdx.toNat < cd)
    (h : WellScopedChora d cd (origTermSatAtF cIdx cnfCode tc val E) = true)
    (x : HigherObj M.Carrier) (env : Fin d → HigherObj M.Carrier)
    (cEnv : Fin cd → MetaClass M.Carrier) :
    ChoraEvalWith M trPred (origTermSatAtF cIdx cnfCode tc val E) h x env cEnv ↔
      ∃ (cf tcv vv : M.Carrier),
        ChoraEvalTerm M cnfCode hcnf x env = baseObj M cf ∧
        ChoraEvalTerm M tc htc x env = baseObj M tcv ∧
        ChoraEvalTerm M val hval x env = baseObj M vv ∧
        ∃ r : HigherObj M.Carrier,
          Rec5Sem M r (M.natEmbed 0) cf tcv vv (M.natEmbed 0)
            (ChoraEvalTerm M E hE x env) ∧
            cEnv ⟨cIdx.toNat, hcd⟩ r := by
  unfold origTermSatAtF at h ⊢
  have hC1 := wf_existsF_body h
  have hC2 := wf_existsF_body hC1
  have hZero := wf_andF_left hC2
  have hAnd2 := wf_andF_right hC2
  have hRec := wf_andF_left hAnd2
  have hMem := wf_andF_right hAnd2
  have hVar0 := wellScoped_var (d := d + 2) (k := 0) (by omega)
  have hVar1 := wellScoped_var (d := d + 2) (k := 1) (by omega)
  have hZero0 := zeroF_wellScoped hVar0
  have hRec0 := rec5F_wellScoped hVar1 hVar0
    (wellScoped_liftTerm 2 hcnf) (wellScoped_liftTerm 2 htc)
    (wellScoped_liftTerm 2 hval) hVar0 (wellScoped_liftTerm 2 hE)
  rw [existsF_eval_canon M trPred _ h hC1]
  simp only [existsF_eval_canon M trPred _ hC1 hC2,
    andF_eval_canon M trPred _ _ hC2 hZero hAnd2,
    andF_eval_canon M trPred _ _ hAnd2 hRec hMem,
    choraEvalWith_cd_drop M trPred (zeroF (var 0)) hZero0 hZero _ _ cEnv,
    choraEvalWith_cd_drop M trPred
      (rec5F (var 1) (var 0) (liftTerm 2 cnfCode) (liftTerm 2 tc) (liftTerm 2 val)
        (var 0) (liftTerm 2 E)) hRec0 hRec _ _ cEnv,
    zeroF_eval M trPred (var 0) hZero0 hVar0 _ _ _,
    rec5F_eval M trPred (var 1) (var 0) (liftTerm 2 cnfCode) (liftTerm 2 tc)
      (liftTerm 2 val) (var 0) (liftTerm 2 E) hVar1 hVar0
      (wellScoped_liftTerm 2 hcnf) (wellScoped_liftTerm 2 htc)
      (wellScoped_liftTerm 2 hval) hVar0 (wellScoped_liftTerm 2 hE) hRec0 _ _ _,
    cMemF_eval_canon M trPred cIdx (var 1) hVar1 hMem _ _ _,
    choraEvalTerm_var_zero, choraEvalTerm_var_succ_auto,
    choraEvalTerm_liftTerm_succ, choraEvalTerm_liftTerm_zero_auto,
    choraEvalTerm_proof_irrel M d cnfCode _ hcnf,
    choraEvalTerm_proof_irrel M d tc _ htc,
    choraEvalTerm_proof_irrel M d val _ hval,
    choraEvalTerm_proof_irrel M d E _ hE]
  constructor
  · rintro ⟨r, z, hz, ⟨a0, a1, a2, a3, a4, h0, h1, h2, h3, h4, hrec⟩, hmem⟩
    have hz0 : z = baseObj M (M.natEmbed 0) := by
      simpa [choraEvalTerm_var_zero] using hz
    have ha0 : a0 = M.natEmbed 0 := by
      have h : z = baseObj M a0 := by simpa [choraEvalTerm_var_zero] using h0
      exact baseObj_injective M (h.symm.trans hz0)
    have ha4 : a4 = M.natEmbed 0 := by
      have h : z = baseObj M a4 := by simpa [choraEvalTerm_var_zero] using h4
      exact baseObj_injective M (h.symm.trans hz0)
    have hcv : ChoraEvalTerm M cnfCode hcnf x env = baseObj M a1 := by
      simpa [choraEvalTerm_liftTerm_succ, choraEvalTerm_liftTerm_zero_auto,
        choraEvalTerm_proof_irrel M d cnfCode _ hcnf] using h1
    have htc' : ChoraEvalTerm M tc htc x env = baseObj M a2 := by
      simpa [choraEvalTerm_liftTerm_succ, choraEvalTerm_liftTerm_zero_auto,
        choraEvalTerm_proof_irrel M d tc _ htc] using h2
    have hval' : ChoraEvalTerm M val hval x env = baseObj M a3 := by
      simpa [choraEvalTerm_liftTerm_succ, choraEvalTerm_liftTerm_zero_auto,
        choraEvalTerm_proof_irrel M d val _ hval] using h3
    refine ⟨a1, a2, a3, hcv, htc', hval', r, ?_, by simpa using hmem⟩
    simpa [ha0, ha4] using hrec
  · rintro ⟨cf, tcv, vv, hcvE, htcE, hvalE, r, hrec, hmem⟩
    refine ⟨r, baseObj M (M.natEmbed 0), ?_, ?_, ?_⟩
    · simp [choraEvalTerm_var_zero]
    · refine ⟨M.natEmbed 0, cf, tcv, vv, M.natEmbed 0, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · simp [choraEvalTerm_var_zero]
      · simpa [choraEvalTerm_liftTerm_succ, choraEvalTerm_liftTerm_zero_auto,
          choraEvalTerm_proof_irrel M d cnfCode _ hcnf] using hcvE
      · simpa [choraEvalTerm_liftTerm_succ, choraEvalTerm_liftTerm_zero_auto,
          choraEvalTerm_proof_irrel M d tc _ htc] using htcE
      · simpa [choraEvalTerm_liftTerm_succ, choraEvalTerm_liftTerm_zero_auto,
          choraEvalTerm_proof_irrel M d val _ hval] using hvalE
      · simp [choraEvalTerm_var_zero]
      · exact hrec
    · change ChoraEvalWith M trPred (cMemF cIdx (var 1)) hMem x
          (choraPushEnv (baseObj M (M.natEmbed 0)) (choraPushEnv r env)) cEnv
      apply (cMemF_eval_canon M trPred cIdx (var 1) hVar1 hMem x _ cEnv).2
      simpa [choraEvalTerm_var_succ_auto, choraEvalTerm_var_zero] using hmem

theorem origFormSatAtF_eval.{u} (M : UniverseModel.{u})
    (trPred : HigherObj M.Carrier → HigherObj M.Carrier → Prop) {d cd : ℕ}
    (cIdx : ChoraIndex) (cnfCode fc E : ChoraTerm)
    (hcnf : WellScopedChoraTerm d cnfCode = true) (hfc : WellScopedChoraTerm d fc = true)
    (hE : WellScopedChoraTerm d E = true) (hcd : cIdx.toNat < cd)
    (h : WellScopedChora d cd (origFormSatAtF cIdx cnfCode fc E) = true)
    (x : HigherObj M.Carrier) (env : Fin d → HigherObj M.Carrier)
    (cEnv : Fin cd → MetaClass M.Carrier) :
    ChoraEvalWith M trPred (origFormSatAtF cIdx cnfCode fc E) h x env cEnv ↔
      ∃ (cf fcv : M.Carrier),
        ChoraEvalTerm M cnfCode hcnf x env = baseObj M cf ∧
        ChoraEvalTerm M fc hfc x env = baseObj M fcv ∧
        ∃ r : HigherObj M.Carrier,
          Rec5Sem M r (M.natEmbed 1) cf fcv (M.natEmbed 0) (M.natEmbed 0)
            (ChoraEvalTerm M E hE x env) ∧
            cEnv ⟨cIdx.toNat, hcd⟩ r := by
  unfold origFormSatAtF origFormSatAtInnerF at h ⊢
  have hC1 := wf_existsF_body h
  have hC2 := wf_existsF_body hC1
  have hC3 := wf_existsF_body hC2
  have hZero := wf_andF_left hC3
  have hAnd2 := wf_andF_right hC3
  have hConst := wf_andF_left hAnd2
  have hAnd3 := wf_andF_right hAnd2
  have hRec := wf_andF_left hAnd3
  have hMem := wf_andF_right hAnd3
  have hVar0 := wellScoped_var (d := d + 3) (k := 0) (by omega)
  have hVar1 := wellScoped_var (d := d + 3) (k := 1) (by omega)
  have hVar2 := wellScoped_var (d := d + 3) (k := 2) (by omega)
  have hZero0 := zeroF_wellScoped hVar1
  have hConst0 := constNatF_wellScoped 1 hVar0
  have hRec0 := rec5F_wellScoped hVar2 hVar0
    (wellScoped_liftTerm 3 hcnf) (wellScoped_liftTerm 3 hfc)
    hVar1 hVar1 (wellScoped_liftTerm 3 hE)
  rw [existsF_eval_canon M trPred _ h hC1]
  simp only [existsF_eval_canon M trPred _ hC1 hC2,
    existsF_eval_canon M trPred _ hC2 hC3,
    andF_eval_canon M trPred _ _ hC3 hZero hAnd2,
    andF_eval_canon M trPred _ _ hAnd2 hConst hAnd3,
    andF_eval_canon M trPred _ _ hAnd3 hRec hMem,
    choraEvalWith_cd_drop M trPred (zeroF (var 1)) hZero0 hZero _ _ cEnv,
    choraEvalWith_cd_drop M trPred (constNatF 1 (var 0)) hConst0 hConst _ _ cEnv,
    choraEvalWith_cd_drop M trPred
      (rec5F (var 2) (var 0) (liftTerm 3 cnfCode) (liftTerm 3 fc)
        (var 1) (var 1) (liftTerm 3 E)) hRec0 hRec _ _ cEnv,
    zeroF_eval M trPred (var 1) hZero0 hVar1 _ _ _,
    constNatF_eval M trPred 1 (var 0) hConst0 hVar0 _ _ _,
    rec5F_eval M trPred (var 2) (var 0) (liftTerm 3 cnfCode) (liftTerm 3 fc)
      (var 1) (var 1) (liftTerm 3 E) hVar2 hVar0
      (wellScoped_liftTerm 3 hcnf) (wellScoped_liftTerm 3 hfc)
      hVar1 hVar1 (wellScoped_liftTerm 3 hE) hRec0 _ _ _,
    cMemF_eval_canon M trPred cIdx (var 2) hVar2 hMem _ _ _,
    choraEvalTerm_var_zero, choraEvalTerm_var_succ_auto,
    choraEvalTerm_liftTerm_succ, choraEvalTerm_liftTerm_zero_auto,
    choraEvalTerm_proof_irrel M d cnfCode _ hcnf,
    choraEvalTerm_proof_irrel M d fc _ hfc,
    choraEvalTerm_proof_irrel M d E _ hE]
  constructor
  · rintro ⟨r, z0, z1, hz0, hz1, ⟨a0, a1, a2, a3, a4, h0, h1, h2, h3, h4, hrec⟩, hmem⟩
    have hz0' : z0 = baseObj M (M.natEmbed 0) := by
      simpa [choraEvalTerm_var_succ_auto, choraEvalTerm_var_zero] using hz0
    have hz1' : z1 = baseObj M (M.natEmbed 1) := by
      simpa [choraEvalTerm_var_zero] using hz1
    have ha0 : a0 = M.natEmbed 1 := by
      have h : z1 = baseObj M a0 := by simpa [choraEvalTerm_var_zero] using h0
      exact baseObj_injective M (h.symm.trans hz1')
    have ha3 : a3 = M.natEmbed 0 := by
      have h : z0 = baseObj M a3 := by
        simpa [choraEvalTerm_var_succ_auto, choraEvalTerm_var_zero] using h3
      exact baseObj_injective M (h.symm.trans hz0')
    have ha4 : a4 = M.natEmbed 0 := by
      have h : z0 = baseObj M a4 := by
        simpa [choraEvalTerm_var_succ_auto, choraEvalTerm_var_zero] using h4
      exact baseObj_injective M (h.symm.trans hz0')
    have hcf : ChoraEvalTerm M cnfCode hcnf x env = baseObj M a1 := by
      simpa [choraEvalTerm_liftTerm_succ, choraEvalTerm_liftTerm_zero_auto,
        choraEvalTerm_proof_irrel M d cnfCode _ hcnf] using h1
    have hfcv : ChoraEvalTerm M fc hfc x env = baseObj M a2 := by
      simpa [choraEvalTerm_liftTerm_succ, choraEvalTerm_liftTerm_zero_auto,
        choraEvalTerm_proof_irrel M d fc _ hfc] using h2
    refine ⟨a1, a2, hcf, hfcv, r, ?_, by simpa using hmem⟩
    simpa [ha0, ha3, ha4] using hrec
  · rintro ⟨cf, fcv, hcf, hfcv, r, hrec, hmem⟩
    refine ⟨r, baseObj M (M.natEmbed 0), baseObj M (M.natEmbed 1), ?_, ?_, ?_, ?_⟩
    · simp [choraEvalTerm_var_succ_auto, choraEvalTerm_var_zero]
    · simp [choraEvalTerm_var_zero]
    · refine ⟨M.natEmbed 1, cf, fcv, M.natEmbed 0, M.natEmbed 0, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · simp [choraEvalTerm_var_zero]
      · simpa [choraEvalTerm_liftTerm_succ, choraEvalTerm_liftTerm_zero_auto,
          choraEvalTerm_proof_irrel M d cnfCode _ hcnf] using hcf
      · simpa [choraEvalTerm_liftTerm_succ, choraEvalTerm_liftTerm_zero_auto,
          choraEvalTerm_proof_irrel M d fc _ hfc] using hfcv
      · simp [choraEvalTerm_var_succ_auto, choraEvalTerm_var_zero]
      · simp [choraEvalTerm_var_succ_auto, choraEvalTerm_var_zero]
      · exact hrec
    · change ChoraEvalWith M trPred (cMemF cIdx (var 2)) hMem x
          (choraPushEnv (baseObj M (M.natEmbed 1))
            (choraPushEnv (baseObj M (M.natEmbed 0)) (choraPushEnv r env))) cEnv
      apply (cMemF_eval_canon M trPred cIdx (var 2) hVar2 hMem x _ cEnv).2
      simpa [choraEvalTerm_var_succ_auto, choraEvalTerm_var_zero] using hmem
theorem origFormSatAtInnerF_eval.{u} (M : UniverseModel.{u})
    (trPred : HigherObj M.Carrier → HigherObj M.Carrier → Prop) {d cd : ℕ}
    (cIdx : ChoraIndex) (cnfCode fc E : ChoraTerm)
    (hcnf : WellScopedChoraTerm d cnfCode = true) (hfc : WellScopedChoraTerm d fc = true)
    (hE : WellScopedChoraTerm d E = true) (hcd : cIdx.toNat < cd)
    (h : WellScopedChora (d + 1) cd (origFormSatAtInnerF cIdx cnfCode fc E) = true)
    (x : HigherObj M.Carrier) (env : Fin d → HigherObj M.Carrier)
    (cEnv : Fin cd → MetaClass M.Carrier) (y1 : HigherObj M.Carrier) :
    ChoraEvalWith M trPred (origFormSatAtInnerF cIdx cnfCode fc E) h x
        (choraPushEnv y1 env) cEnv ↔
      ∃ (z0 z1 : HigherObj M.Carrier),
        z0 = baseObj M (M.natEmbed 0) ∧ z1 = baseObj M (M.natEmbed 1) ∧
        ∃ (a0 a1 a2 a3 a4 : M.Carrier),
          z1 = baseObj M a0 ∧
          ChoraEvalTerm M cnfCode hcnf x env = baseObj M a1 ∧
          ChoraEvalTerm M fc hfc x env = baseObj M a2 ∧
          z0 = baseObj M a3 ∧ z0 = baseObj M a4 ∧
          Rec5Sem M y1 a0 a1 a2 a3 a4 (ChoraEvalTerm M E hE x env) ∧
          cEnv ⟨cIdx.toNat, hcd⟩ y1 := by
  unfold origFormSatAtInnerF at h ⊢
  have hC1 := wf_existsF_body h
  have hC2 := wf_existsF_body hC1
  have hZero := wf_andF_left hC2
  have hAnd2 := wf_andF_right hC2
  have hConst := wf_andF_left hAnd2
  have hAnd3 := wf_andF_right hAnd2
  have hRec := wf_andF_left hAnd3
  have hMem := wf_andF_right hAnd3
  have hVar0 := wellScoped_var (d := d + 3) (k := 0) (by omega)
  have hVar1 := wellScoped_var (d := d + 3) (k := 1) (by omega)
  have hVar2 := wellScoped_var (d := d + 3) (k := 2) (by omega)
  have hZero0 := zeroF_wellScoped hVar1
  have hConst0 := constNatF_wellScoped 1 hVar0
  have hRec0 := rec5F_wellScoped hVar2 hVar0
    (wellScoped_liftTerm 3 hcnf) (wellScoped_liftTerm 3 hfc)
    hVar1 hVar1 (wellScoped_liftTerm 3 hE)
  simp only [existsF_eval_canon M trPred _ h hC1,
    existsF_eval_canon M trPred _ hC1 hC2,
    andF_eval_canon M trPred _ _ hC2 hZero hAnd2,
    andF_eval_canon M trPred _ _ hAnd2 hConst hAnd3,
    andF_eval_canon M trPred _ _ hAnd3 hRec hMem,
    choraEvalWith_cd_drop M trPred (zeroF (var 1)) hZero0 hZero _ _ cEnv,
    choraEvalWith_cd_drop M trPred (constNatF 1 (var 0)) hConst0 hConst _ _ cEnv,
    choraEvalWith_cd_drop M trPred
      (rec5F (var 2) (var 0) (liftTerm 3 cnfCode) (liftTerm 3 fc)
        (var 1) (var 1) (liftTerm 3 E)) hRec0 hRec _ _ cEnv,
    zeroF_eval M trPred (var 1) hZero0 hVar1 _ _ _,
    constNatF_eval M trPred 1 (var 0) hConst0 hVar0 _ _ _,
    rec5F_eval M trPred (var 2) (var 0) (liftTerm 3 cnfCode) (liftTerm 3 fc)
      (var 1) (var 1) (liftTerm 3 E) hVar2 hVar0
      (wellScoped_liftTerm 3 hcnf) (wellScoped_liftTerm 3 hfc)
      hVar1 hVar1 (wellScoped_liftTerm 3 hE) hRec0 _ _ _,
    cMemF_eval_canon M trPred cIdx (var 2) hVar2 hMem _ _ _,
    choraEvalTerm_var_zero, choraEvalTerm_var_succ_auto,
    choraEvalTerm_liftTerm_succ, choraEvalTerm_liftTerm_zero_auto,
    choraEvalTerm_proof_irrel M d cnfCode _ hcnf,
    choraEvalTerm_proof_irrel M d fc _ hfc,
    choraEvalTerm_proof_irrel M d E _ hE]
  constructor
  · rintro ⟨z0, z1, hz0, hz1, ⟨a0, a1, a2, a3, a4, h0, h1, h2, h3, h4, hrec⟩, hmem⟩
    have hz0' : z0 = baseObj M (M.natEmbed 0) := by
      simpa [choraEvalTerm_var_succ_auto, choraEvalTerm_var_zero] using hz0
    have hz1' : z1 = baseObj M (M.natEmbed 1) := by
      simpa [choraEvalTerm_var_zero] using hz1
    have ha0 : z1 = baseObj M a0 := by
      simpa [choraEvalTerm_var_zero] using h0
    have ha3 : z0 = baseObj M a3 := by
      simpa [choraEvalTerm_var_succ_auto, choraEvalTerm_var_zero] using h3
    have ha4 : z0 = baseObj M a4 := by
      simpa [choraEvalTerm_var_succ_auto, choraEvalTerm_var_zero] using h4
    have hcf : ChoraEvalTerm M cnfCode hcnf x env = baseObj M a1 := by
      simpa [choraEvalTerm_liftTerm_succ, choraEvalTerm_liftTerm_zero_auto,
        choraEvalTerm_proof_irrel M d cnfCode _ hcnf] using h1
    have hfcv : ChoraEvalTerm M fc hfc x env = baseObj M a2 := by
      simpa [choraEvalTerm_liftTerm_succ, choraEvalTerm_liftTerm_zero_auto,
        choraEvalTerm_proof_irrel M d fc _ hfc] using h2
    exact ⟨z0, z1, hz0', hz1', a0, a1, a2, a3, a4, ha0, hcf, hfcv, ha3, ha4,
      hrec, by simpa using hmem⟩
  · rintro ⟨z0, z1, hz0, hz1, a0, a1, a2, a3, a4, ha0, hcf, hfcv, ha3, ha4, hrec, hmem⟩
    refine ⟨z0, z1, ?_, ?_, ⟨a0, a1, a2, a3, a4, ?_, ?_, ?_, ?_, ?_, hrec⟩, by simpa using hmem⟩
    · simpa [choraEvalTerm_var_succ_auto, choraEvalTerm_var_zero] using hz0
    · simpa [choraEvalTerm_var_zero] using hz1
    · simpa [choraEvalTerm_var_zero] using ha0
    · simpa [choraEvalTerm_liftTerm_succ, choraEvalTerm_liftTerm_zero_auto,
        choraEvalTerm_proof_irrel M d cnfCode _ hcnf] using hcf
    · simpa [choraEvalTerm_liftTerm_succ, choraEvalTerm_liftTerm_zero_auto,
        choraEvalTerm_proof_irrel M d fc _ hfc] using hfcv
    · simpa [choraEvalTerm_var_succ_auto, choraEvalTerm_var_zero] using ha3
    · simpa [choraEvalTerm_var_succ_auto, choraEvalTerm_var_zero] using ha4
