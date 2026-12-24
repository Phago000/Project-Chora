/-
Copyright (c) 2026 Project Chora. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Project Chora
-/
module

public import Chora.ChoraCDLift
public import Chora.FOUBenchmark

/-!
# Tarski satisfaction for the universal-domain first-order benchmark

The satisfaction records live in a single `MetaClass` (class variable `0`).
This module defines the term and formula satisfaction predicates, the nine
Tarski closure clauses, the canonical truth metaclass, and uniqueness of the
satisfaction relation on well-scoped syntax.
-/

set_option linter.style.longLine false
set_option linter.unusedSimpArgs false
set_option linter.style.multiGoal false
@[expose] public section

universe u

/-- Formula-level term satisfaction record for a code, argument, value and environment. -/
def termSatF (tc a val E : ChoraTerm) : ChoraFormula :=
  existsF (existsF (andF (zeroF (var 0))
    (andF (rec5F (var 1) (var 0) (var 0) (liftTerm 2 tc) (liftTerm 2 a)
        (liftTerm 2 val) (liftTerm 2 E))
      (.cMem .z (var 1)))))

/-- Formula-level formula satisfaction record. -/
def formSatF (fc a E : ChoraTerm) : ChoraFormula :=
  existsF (existsF (existsF (andF (zeroF (var 1))
    (andF (constNatF 1 (var 0))
      (andF (rec5F (var 2) (var 0) (var 1) (liftTerm 3 fc) (liftTerm 3 a)
          (var 1) (liftTerm 3 E))
        (.cMem .z (var 2)))))))

/-- Semantic term satisfaction in a metaclass. -/
def TermSatSem (M : UniverseModel.{u}) (S : MetaClass M.Carrier)
    (tc : ℕ) (a val : M.Carrier) (E : HigherObj M.Carrier) : Prop :=
  ∃ r : HigherObj M.Carrier,
    Rec5Sem M r (M.natEmbed 0) (M.natEmbed 0) (M.natEmbed tc) a val E ∧ S r

/-- Semantic formula satisfaction in a metaclass. -/
def FormSatSem (M : UniverseModel.{u}) (S : MetaClass M.Carrier)
    (fc : ℕ) (a : M.Carrier) (E : HigherObj M.Carrier) : Prop :=
  ∃ r : HigherObj M.Carrier,
    Rec5Sem M r (M.natEmbed 1) (M.natEmbed 0) (M.natEmbed fc) a (M.natEmbed 0) E ∧ S r

private theorem cMem_z_len_le (t : ChoraTerm) :
    (ChoraFormula.cMem ChoraIndex.z t).len ≤ (encodeChoraTerm t).length + 4 := by
  unfold ChoraFormula.len ChoraFormula.encode
  simp only [List.length_cons, List.length_append, encodeChoraIdx_len, ChoraIndex.toNat]
  omega

theorem termSatF_wellScoped {d : ℕ} {tc a val E : ChoraTerm}
    (htc : WellScopedChoraTerm d tc = true) (ha : WellScopedChoraTerm d a = true)
    (hval : WellScopedChoraTerm d val = true) (hE : WellScopedChoraTerm d E = true) :
    WellScopedChora d 1 (termSatF tc a val E) = true := by
  unfold termSatF
  apply existsF_wellScoped
  apply existsF_wellScoped
  apply andF_wellScoped
  · exact zeroF_wellScoped (wellScoped_var (d := d + 2) (by omega))
  apply andF_wellScoped
  · exact rec5F_wellScoped (wellScoped_var (d := d + 2) (k := 1) (by omega))
      (wellScoped_var (d := d + 2) (by omega))
      (wellScoped_var (d := d + 2) (by omega))
      (wellScoped_liftTerm 2 htc) (wellScoped_liftTerm 2 ha)
      (wellScoped_liftTerm 2 hval) (wellScoped_liftTerm 2 hE)
  · simp only [WellScopedChora, WellScopedChoraTerm, ChoraIndex.toNat,
      wellScoped_var (d := d + 2) (k := 1) (by omega)]
    rfl

theorem formSatF_wellScoped {d : ℕ} {fc a E : ChoraTerm}
    (hfc : WellScopedChoraTerm d fc = true) (ha : WellScopedChoraTerm d a = true)
    (hE : WellScopedChoraTerm d E = true) :
    WellScopedChora d 1 (formSatF fc a E) = true := by
  unfold formSatF
  apply existsF_wellScoped
  apply existsF_wellScoped
  apply existsF_wellScoped
  apply andF_wellScoped
  · exact zeroF_wellScoped (wellScoped_var (d := d + 3) (k := 1) (by omega))
  apply andF_wellScoped
  · exact constNatF_wellScoped 1 (wellScoped_var (d := d + 3) (by omega))
  apply andF_wellScoped
  · exact rec5F_wellScoped (wellScoped_var (d := d + 3) (k := 2) (by omega))
      (wellScoped_var (d := d + 3) (by omega))
      (wellScoped_var (d := d + 3) (k := 1) (by omega))
      (wellScoped_liftTerm 3 hfc) (wellScoped_liftTerm 3 ha)
      (wellScoped_var (d := d + 3) (k := 1) (by omega))
      (wellScoped_liftTerm 3 hE)
  · simp only [WellScopedChora, WellScopedChoraTerm, ChoraIndex.toNat,
      wellScoped_var (d := d + 3) (k := 2) (by omega)]
    rfl

theorem termSatF_noTr (tc a val E : ChoraTerm) : noTr (termSatF tc a val E) = true := by
  simp [termSatF, existsF, andF, noTr, zeroF_noTr, rec5F_noTr]

theorem formSatF_noTr (fc a E : ChoraTerm) : noTr (formSatF fc a E) = true := by
  simp [formSatF, existsF, andF, noTr, zeroF_noTr, constNatF_noTr, rec5F_noTr]

theorem termSatF_len_le (tc a val E : ChoraTerm) :
    (termSatF tc a val E).len ≤ 1000000000 *
      ((encodeChoraTerm tc).length + (encodeChoraTerm a).length +
        (encodeChoraTerm val).length + (encodeChoraTerm E).length) + 10000000000 := by
  have hrec := rec5F_len_le (var 1) (var 0) (var 0) (liftTerm 2 tc)
    (liftTerm 2 a) (liftTerm 2 val) (liftTerm 2 E)
  have htc := liftTerm_len_le 2 tc
  have ha := liftTerm_len_le 2 a
  have hval := liftTerm_len_le 2 val
  have hE := liftTerm_len_le 2 E
  have hz := zeroF_len_le (var 0)
  have h0 := var_len 0
  have h1 := var_len 1
  have hc := cMem_z_len_le (var 1)
  simp only [termSatF, existsF_len, andF_len]
  omega

theorem formSatF_len_le (fc a E : ChoraTerm) :
    (formSatF fc a E).len ≤ 1000000000 *
      ((encodeChoraTerm fc).length + (encodeChoraTerm a).length +
        (encodeChoraTerm E).length) + 10000000000 := by
  have hrec := rec5F_len_le (var 2) (var 0) (var 1) (liftTerm 3 fc)
    (liftTerm 3 a) (var 1) (liftTerm 3 E)
  have hfc := liftTerm_len_le 3 fc
  have ha := liftTerm_len_le 3 a
  have hE := liftTerm_len_le 3 E
  have hz := zeroF_len_le (var 1)
  have hc1 := constNatF_len_le 1 (var 0)
  have h0 := var_len 0
  have h1 := var_len 1
  have h2 := var_len 2
  have hcc := cMem_z_len_le (var 2)
  simp only [formSatF, existsF_len, andF_len]
  omega

theorem termSatF_eval (M : UniverseModel.{u})
    (trPred : HigherObj M.Carrier → HigherObj M.Carrier → Prop) {d : ℕ}
    (tc a val E : ChoraTerm)
    (htc : WellScopedChoraTerm d tc = true) (ha : WellScopedChoraTerm d a = true)
    (hval : WellScopedChoraTerm d val = true) (hE : WellScopedChoraTerm d E = true)
    (h : WellScopedChora d 1 (termSatF tc a val E) = true)
    (x : HigherObj M.Carrier) (env : Fin d → HigherObj M.Carrier)
    (cEnv : Fin 1 → MetaClass M.Carrier) :
    ChoraEvalWith M trPred (termSatF tc a val E) h x env cEnv ↔
      ∃ tcv av vv : M.Carrier,
        ChoraEvalTerm M tc htc x env = baseObj M tcv ∧
        ChoraEvalTerm M a ha x env = baseObj M av ∧
        ChoraEvalTerm M val hval x env = baseObj M vv ∧
        ∃ r : HigherObj M.Carrier,
          Rec5Sem M r (M.natEmbed 0) (M.natEmbed 0) tcv av vv
            (ChoraEvalTerm M E hE x env) ∧ cEnv 0 r := by
  unfold termSatF at h ⊢
  have hC1 : WellScopedChora (d + 1) 1
      (existsF (andF (zeroF (var 0))
        (andF (rec5F (var 1) (var 0) (var 0) (liftTerm 2 tc) (liftTerm 2 a)
            (liftTerm 2 val) (liftTerm 2 E)) (.cMem .z (var 1))))) = true :=
    wf_existsF_body h
  have hC2 : WellScopedChora (d + 2) 1
      (andF (zeroF (var 0))
        (andF (rec5F (var 1) (var 0) (var 0) (liftTerm 2 tc) (liftTerm 2 a)
            (liftTerm 2 val) (liftTerm 2 E)) (.cMem .z (var 1)))) = true :=
    wf_existsF_body hC1
  have hZero : WellScopedChora (d + 2) 1 (zeroF (var 0)) = true :=
    wf_andF_left hC2
  have hAnd2 : WellScopedChora (d + 2) 1
      (andF (rec5F (var 1) (var 0) (var 0) (liftTerm 2 tc) (liftTerm 2 a)
          (liftTerm 2 val) (liftTerm 2 E)) (.cMem .z (var 1))) = true :=
    wf_andF_right hC2
  have hRec : WellScopedChora (d + 2) 1
      (rec5F (var 1) (var 0) (var 0) (liftTerm 2 tc) (liftTerm 2 a)
        (liftTerm 2 val) (liftTerm 2 E)) = true :=
    wf_andF_left hAnd2
  have hMem : WellScopedChora (d + 2) 1 (.cMem .z (var 1)) = true :=
    wf_andF_right hAnd2
  have hVar0 : WellScopedChoraTerm (d + 2) (var 0) = true :=
    wellScoped_var (d := d + 2) (by omega)
  have hVar1 : WellScopedChoraTerm (d + 2) (var 1) = true :=
    wellScoped_var (d := d + 2) (k := 1) (by omega)
  have hZero0 : WellScopedChora (d + 2) 0 (zeroF (var 0)) = true :=
    zeroF_wellScoped hVar0
  have hRec0 : WellScopedChora (d + 2) 0
      (rec5F (var 1) (var 0) (var 0) (liftTerm 2 tc) (liftTerm 2 a)
        (liftTerm 2 val) (liftTerm 2 E)) = true :=
    rec5F_wellScoped hVar1 hVar0 hVar0
      (wellScoped_liftTerm 2 htc) (wellScoped_liftTerm 2 ha)
      (wellScoped_liftTerm 2 hval) (wellScoped_liftTerm 2 hE)
  rw [existsF_eval_canon M trPred _ h hC1]
  simp only [cMemF, ChoraIndex.toNat,
    existsF_eval_canon M trPred _ hC1 hC2,
    andF_eval_canon M trPred _ _ hC2 hZero hAnd2,
    andF_eval_canon M trPred _ _ hAnd2 hRec hMem,
    choraEvalWith_cd_drop M trPred (zeroF (var 0)) hZero0 hZero _ _ cEnv,
    choraEvalWith_cd_drop M trPred
      (rec5F (var 1) (var 0) (var 0) (liftTerm 2 tc) (liftTerm 2 a)
        (liftTerm 2 val) (liftTerm 2 E)) hRec0 hRec _ _ cEnv,
    zeroF_eval M trPred (var 0) hZero0 hVar0 _ _ _,
    rec5F_eval M trPred (var 1) (var 0) (var 0) (liftTerm 2 tc) (liftTerm 2 a)
      (liftTerm 2 val) (liftTerm 2 E) hVar1 hVar0 hVar0
      (wellScoped_liftTerm 2 htc) (wellScoped_liftTerm 2 ha)
      (wellScoped_liftTerm 2 hval) (wellScoped_liftTerm 2 hE) hRec0 _ _ _,
    cMemF_eval_canon M trPred .z (var 1) hVar1 hMem _ _ _,
    choraEvalTerm_var_zero, choraEvalTerm_var_succ_auto,
    choraEvalTerm_liftTerm_succ, choraEvalTerm_liftTerm_zero_auto,
    choraEvalTerm_proof_irrel M d tc _ htc,
    choraEvalTerm_proof_irrel M d a _ ha,
    choraEvalTerm_proof_irrel M d val _ hval,
    choraEvalTerm_proof_irrel M d E _ hE]
  constructor
  · rintro ⟨r, z, hz, ⟨a0, a1, a2, a3, a4, h0, h1, h2, h3, h4, hrec⟩, hmem⟩
    have hz0 : ChoraEvalTerm M (var 0) hVar0 x (choraPushEnv z (choraPushEnv r env)) =
        baseObj M (M.natEmbed 0) := by
      simpa [choraEvalTerm_var_zero] using hz
    have hz00 : z = baseObj M (M.natEmbed 0) := by
      have htmp := hz0
      rw [choraEvalTerm_var_zero] at htmp
      exact htmp
    have hz0a : (z = baseObj M a0) := by
      simpa [choraEvalTerm_var_zero] using h0
    have hz0b : (z = baseObj M a1) := by
      simpa [choraEvalTerm_var_zero] using h1
    have ha0 : a0 = M.natEmbed 0 := baseObj_injective M (hz0a.symm.trans hz00)
    have ha1 : a1 = M.natEmbed 0 := baseObj_injective M (hz0b.symm.trans hz00)
    have hmem' : cEnv 0 r := by
      have hh := (cMemF_eval_canon M trPred .z (var 1) hVar1 hMem
        x (choraPushEnv z (choraPushEnv r env)) cEnv).1 hmem
      simpa [cMemF, ChoraIndex.toNat, choraEvalTerm_var_succ_auto,
        choraEvalTerm_var_zero] using hh
    refine ⟨a2, a3, a4, ?_, ?_, ?_, ?_⟩
    · simpa [choraEvalTerm_liftTerm_succ] using h2
    · simpa [choraEvalTerm_liftTerm_succ] using h3
    · simpa [choraEvalTerm_liftTerm_succ] using h4
    · refine ⟨r, ?_, ?_⟩
      · simpa [ha0, ha1] using hrec
      · exact hmem'
  · rintro ⟨tcv, av, vv, htcval, haval, hvalval, r, hrec, hmem⟩
    refine ⟨r, baseObj M (M.natEmbed 0), ?_, ?_, ?_⟩
    · simp [choraEvalTerm_var_zero]
    · refine ⟨M.natEmbed 0, M.natEmbed 0, tcv, av, vv, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · simp [choraEvalTerm_var_zero]
      · simp [choraEvalTerm_var_zero]
      · simpa [choraEvalTerm_liftTerm_succ] using htcval
      · simpa [choraEvalTerm_liftTerm_succ] using haval
      · simpa [choraEvalTerm_liftTerm_succ] using hvalval
      · exact hrec
    · change ChoraEvalWith M trPred (cMemF ChoraIndex.z (var 1)) hMem x
        (choraPushEnv (baseObj M (M.natEmbed 0)) (choraPushEnv r env)) cEnv
      apply (cMemF_eval_canon M trPred .z (var 1) hVar1 hMem x
        (choraPushEnv (baseObj M (M.natEmbed 0)) (choraPushEnv r env)) cEnv).2
      simpa [ChoraIndex.toNat, choraEvalTerm_var_succ_auto, choraEvalTerm_var_zero] using hmem

theorem formSatF_eval (M : UniverseModel.{u})
    (trPred : HigherObj M.Carrier → HigherObj M.Carrier → Prop) {d : ℕ}
    (fc a E : ChoraTerm)
    (hfc : WellScopedChoraTerm d fc = true) (ha : WellScopedChoraTerm d a = true)
    (hE : WellScopedChoraTerm d E = true)
    (h : WellScopedChora d 1 (formSatF fc a E) = true)
    (x : HigherObj M.Carrier) (env : Fin d → HigherObj M.Carrier)
    (cEnv : Fin 1 → MetaClass M.Carrier) :
    ChoraEvalWith M trPred (formSatF fc a E) h x env cEnv ↔
      ∃ fcv av : M.Carrier,
        ChoraEvalTerm M fc hfc x env = baseObj M fcv ∧
        ChoraEvalTerm M a ha x env = baseObj M av ∧
        ∃ r : HigherObj M.Carrier,
          Rec5Sem M r (M.natEmbed 1) (M.natEmbed 0) fcv av (M.natEmbed 0)
            (ChoraEvalTerm M E hE x env) ∧ cEnv 0 r := by
  unfold formSatF at h ⊢
  have hC1 : WellScopedChora (d + 1) 1
      (existsF (existsF (andF (zeroF (var 1))
        (andF (constNatF 1 (var 0))
          (andF (rec5F (var 2) (var 0) (var 1) (liftTerm 3 fc) (liftTerm 3 a)
              (var 1) (liftTerm 3 E)) (.cMem .z (var 2))))))) = true :=
    wf_existsF_body h
  have hC2 : WellScopedChora (d + 2) 1
      (existsF (andF (zeroF (var 1))
        (andF (constNatF 1 (var 0))
          (andF (rec5F (var 2) (var 0) (var 1) (liftTerm 3 fc) (liftTerm 3 a)
              (var 1) (liftTerm 3 E)) (.cMem .z (var 2)))))) = true :=
    wf_existsF_body hC1
  have hC3 : WellScopedChora (d + 3) 1
      (andF (zeroF (var 1))
        (andF (constNatF 1 (var 0))
          (andF (rec5F (var 2) (var 0) (var 1) (liftTerm 3 fc) (liftTerm 3 a)
              (var 1) (liftTerm 3 E)) (.cMem .z (var 2))))) = true :=
    wf_existsF_body hC2
  have hZero : WellScopedChora (d + 3) 1 (zeroF (var 1)) = true := wf_andF_left hC3
  have hAnd2 : WellScopedChora (d + 3) 1
      (andF (constNatF 1 (var 0))
        (andF (rec5F (var 2) (var 0) (var 1) (liftTerm 3 fc) (liftTerm 3 a)
            (var 1) (liftTerm 3 E)) (.cMem .z (var 2)))) = true := wf_andF_right hC3
  have hConst : WellScopedChora (d + 3) 1 (constNatF 1 (var 0)) = true :=
    wf_andF_left hAnd2
  have hAnd3 : WellScopedChora (d + 3) 1
      (andF (rec5F (var 2) (var 0) (var 1) (liftTerm 3 fc) (liftTerm 3 a)
          (var 1) (liftTerm 3 E)) (.cMem .z (var 2))) = true := wf_andF_right hAnd2
  have hRec : WellScopedChora (d + 3) 1
      (rec5F (var 2) (var 0) (var 1) (liftTerm 3 fc) (liftTerm 3 a)
        (var 1) (liftTerm 3 E)) = true := wf_andF_left hAnd3
  have hMem : WellScopedChora (d + 3) 1 (.cMem .z (var 2)) = true :=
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
      (rec5F (var 2) (var 0) (var 1) (liftTerm 3 fc) (liftTerm 3 a)
        (var 1) (liftTerm 3 E)) = true :=
    rec5F_wellScoped hVar2 hVar0 hVar1
      (wellScoped_liftTerm 3 hfc) (wellScoped_liftTerm 3 ha)
      hVar1 (wellScoped_liftTerm 3 hE)
  rw [existsF_eval_canon M trPred _ h hC1]
  simp only [cMemF, ChoraIndex.toNat,
    existsF_eval_canon M trPred _ hC1 hC2,
    existsF_eval_canon M trPred _ hC2 hC3,
    andF_eval_canon M trPred _ _ hC3 hZero hAnd2,
    andF_eval_canon M trPred _ _ hAnd2 hConst hAnd3,
    andF_eval_canon M trPred _ _ hAnd3 hRec hMem,
    choraEvalWith_cd_drop M trPred (zeroF (var 1)) hZero0 hZero _ _ cEnv,
    choraEvalWith_cd_drop M trPred (constNatF 1 (var 0)) hConst0 hConst _ _ cEnv,
    choraEvalWith_cd_drop M trPred
      (rec5F (var 2) (var 0) (var 1) (liftTerm 3 fc) (liftTerm 3 a)
        (var 1) (liftTerm 3 E)) hRec0 hRec _ _ cEnv,
    zeroF_eval M trPred (var 1) hZero0 hVar1 _ _ _,
    constNatF_eval M trPred 1 (var 0) hConst0 hVar0 _ _ _,
    rec5F_eval M trPred (var 2) (var 0) (var 1) (liftTerm 3 fc) (liftTerm 3 a)
      (var 1) (liftTerm 3 E) hVar2 hVar0 hVar1
      (wellScoped_liftTerm 3 hfc) (wellScoped_liftTerm 3 ha)
      hVar1 (wellScoped_liftTerm 3 hE) hRec0 _ _ _,
    choraEvalTerm_var_zero, choraEvalTerm_var_succ_auto,
    choraEvalTerm_liftTerm_succ, choraEvalTerm_liftTerm_zero_auto,
    choraEvalTerm_proof_irrel M d fc _ hfc,
    choraEvalTerm_proof_irrel M d a _ ha,
    choraEvalTerm_proof_irrel M d E _ hE]
  constructor
  · rintro ⟨r, z0, z1, hz0, hz1, ⟨a0, a1, a2, a3, a4, h0, h1, h2, h3, h4, hrec⟩, hmem⟩
    have hz0' : z0 = baseObj M (M.natEmbed 0) := by
      have h := hz0
      simpa [choraEvalTerm_var_succ_auto, choraEvalTerm_var_zero] using h
    have hz1' : z1 = baseObj M (M.natEmbed 1) := by
      have h := hz1
      simpa [choraEvalTerm_var_zero] using h
    have ha0 : a0 = M.natEmbed 1 := by
      have h : z1 = baseObj M a0 := by
        simpa [choraEvalTerm_var_zero] using h0
      exact baseObj_injective M (h.symm.trans hz1')
    have ha1 : a1 = M.natEmbed 0 := by
      have h : z0 = baseObj M a1 := by
        simpa [choraEvalTerm_var_succ_auto, choraEvalTerm_var_zero] using h1
      exact baseObj_injective M (h.symm.trans hz0')
    have ha4 : a4 = M.natEmbed 0 := by
      have h : z0 = baseObj M a4 := by
        simpa [choraEvalTerm_var_succ_auto, choraEvalTerm_var_zero] using h4
      exact baseObj_injective M (h.symm.trans hz0')
    have hmem' : cEnv 0 r := by
      have hh := (cMemF_eval_canon M trPred .z (var 2) hVar2 hMem
        x (choraPushEnv z1 (choraPushEnv z0 (choraPushEnv r env))) cEnv).1 hmem
      simpa [cMemF, ChoraIndex.toNat, choraEvalTerm_var_succ_auto,
        choraEvalTerm_var_zero] using hh
    refine ⟨a2, a3, ?_, ?_, ?_⟩
    · simpa [choraEvalTerm_liftTerm_succ] using h2
    · simpa [choraEvalTerm_liftTerm_succ] using h3
    · refine ⟨r, ?_, ?_⟩
      · simpa [ha0, ha1, ha4] using hrec
      · exact hmem'
  · rintro ⟨fcv, av, hfcval, haval, r, hrec, hmem⟩
    refine ⟨r, baseObj M (M.natEmbed 0), baseObj M (M.natEmbed 1), ?_, ?_, ?_, ?_⟩
    · simp [choraEvalTerm_var_succ_auto, choraEvalTerm_var_zero]
    · simp [choraEvalTerm_var_zero]
    · refine ⟨M.natEmbed 1, M.natEmbed 0, fcv, av, M.natEmbed 0, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · simp [choraEvalTerm_var_zero]
      · simp [choraEvalTerm_var_succ_auto, choraEvalTerm_var_zero]
      · simpa [choraEvalTerm_liftTerm_succ] using hfcval
      · simpa [choraEvalTerm_liftTerm_succ] using haval
      · simp [choraEvalTerm_var_succ_auto, choraEvalTerm_var_zero]
      · exact hrec
    · change ChoraEvalWith M trPred (cMemF ChoraIndex.z (var 2)) hMem x
        (choraPushEnv (baseObj M (M.natEmbed 1))
          (choraPushEnv (baseObj M (M.natEmbed 0))
            (choraPushEnv r env))) cEnv
      apply (cMemF_eval_canon M trPred .z (var 2) hVar2 hMem x _ cEnv).2
      simpa [ChoraIndex.toNat, choraEvalTerm_var_succ_auto,
        choraEvalTerm_var_zero] using hmem

private theorem termSatF_eval_sem (M : UniverseModel.{u})
    (trPred : HigherObj M.Carrier → HigherObj M.Carrier → Prop) {d : ℕ}
    (tc a val E : ChoraTerm)
    (htc : WellScopedChoraTerm d tc = true) (ha : WellScopedChoraTerm d a = true)
    (hval : WellScopedChoraTerm d val = true) (hE : WellScopedChoraTerm d E = true)
    (h : WellScopedChora d 1 (termSatF tc a val E) = true)
    (x : HigherObj M.Carrier) (env : Fin d → HigherObj M.Carrier)
    (cEnv : Fin 1 → MetaClass M.Carrier) (tcV : ℕ)
    (htcv : ChoraEvalTerm M tc htc x env = baseObj M (M.natEmbed tcV)) :
    ChoraEvalWith M trPred (termSatF tc a val E) h x env cEnv ↔
      ∃ av vv : M.Carrier,
        ChoraEvalTerm M a ha x env = baseObj M av ∧
        ChoraEvalTerm M val hval x env = baseObj M vv ∧
        TermSatSem M (cEnv 0) tcV av vv (ChoraEvalTerm M E hE x env) := by
  rw [termSatF_eval M trPred tc a val E htc ha hval hE h x env cEnv]
  constructor
  · rintro ⟨tcv, av, vv, htv, hav, hvv, r, hr, hS⟩
    have htc' : tcv = M.natEmbed tcV :=
      baseObj_injective M (htv.symm.trans htcv)
    exact ⟨av, vv, hav, hvv, r, by simpa [htc'] using hr, hS⟩
  · rintro ⟨av, vv, hav, hvv, r, hr, hS⟩
    exact ⟨M.natEmbed tcV, av, vv, htcv, hav, hvv, r, hr, hS⟩

private theorem formSatF_eval_sem (M : UniverseModel.{u})
    (trPred : HigherObj M.Carrier → HigherObj M.Carrier → Prop) {d : ℕ}
    (fc a E : ChoraTerm)
    (hfc : WellScopedChoraTerm d fc = true) (ha : WellScopedChoraTerm d a = true)
    (hE : WellScopedChoraTerm d E = true)
    (h : WellScopedChora d 1 (formSatF fc a E) = true)
    (x : HigherObj M.Carrier) (env : Fin d → HigherObj M.Carrier)
    (cEnv : Fin 1 → MetaClass M.Carrier) (fcV : ℕ)
    (hfcv : ChoraEvalTerm M fc hfc x env = baseObj M (M.natEmbed fcV)) :
    ChoraEvalWith M trPred (formSatF fc a E) h x env cEnv ↔
      ∃ av : M.Carrier,
        ChoraEvalTerm M a ha x env = baseObj M av ∧
        FormSatSem M (cEnv 0) fcV av (ChoraEvalTerm M E hE x env) := by
  rw [formSatF_eval M trPred fc a E hfc ha hE h x env cEnv]
  constructor
  · rintro ⟨fcv, av, hfv, hav, r, hr, hS⟩
    have hfc' : fcv = M.natEmbed fcV :=
      baseObj_injective M (hfv.symm.trans hfcv)
    exact ⟨av, hav, r, by simpa [hfc'] using hr, hS⟩
  · rintro ⟨av, hav, r, hr, hS⟩
    exact ⟨M.natEmbed fcV, av, hfcv, hav, r, hr, hS⟩

/-- Tarski truth of an `LNGNTerm` relative to an environment object. -/
def FOUTermTruth (M : UniverseModel.{u}) (E : HigherObj M.Carrier) :
    LNGNTerm → M.Carrier → M.Carrier → Prop
  | .x, a, val => val = a
  | .b i, _, val => EnvLookupSem M E i.toNat val
  | .u t, a, val => ∃ w : M.Carrier, FOUTermTruth M E t a w ∧ val = M.univFn w
  | .theta t, a, val => ∃ w : M.Carrier, FOUTermTruth M E t a w ∧ val = M.thetaFn w

/-- Tarski truth of an `LNGNFormula` relative to an environment object. -/
def FOUFormTruth (M : UniverseModel.{u}) (E : HigherObj M.Carrier) :
    LNGNFormula → M.Carrier → Prop
  | .e t₁ t₂, a =>
      ∃ v₁ v₂ : M.Carrier, FOUTermTruth M E t₁ a v₁ ∧
        FOUTermTruth M E t₂ a v₂ ∧ v₁ = v₂
  | .m t₁ t₂, a =>
      ∃ v₁ v₂ : M.Carrier, FOUTermTruth M E t₁ a v₁ ∧
        FOUTermTruth M E t₂ a v₂ ∧ M.mem v₁ v₂
  | .n φ, a => ¬ FOUFormTruth M E φ a
  | .c φ ψ, a => FOUFormTruth M E φ a ∧ FOUFormTruth M E ψ a
  | .q φ, a =>
      ∃ y : M.Carrier, ∃ E' : HigherObj M.Carrier,
        E'.1 = 1 ∧ IsLayer12Like M E' ∧ EnvPushSem M E y E' ∧
          FOUFormTruth M E' φ a

private theorem higherUniv_base_iff (M : UniverseModel.{u}) (x : M.Carrier)
    (val : HigherObj M.Carrier) :
    higherUniv M (baseObj M x) val ↔ val = baseObj M (M.univFn x) := by
  rcases val with ⟨m, v⟩
  cases m with
  | zero => simp [higherUniv, baseObj]
  | succ m => simp [higherUniv, baseObj]

private theorem higherTheta_base_iff (M : UniverseModel.{u}) (x : M.Carrier)
    (val : HigherObj M.Carrier) :
    higherTheta M (baseObj M x) val ↔ val = baseObj M (M.thetaFn x) := by
  rcases val with ⟨m, v⟩
  cases m with
  | zero => simp [higherTheta, baseObj]
  | succ m => simp [higherTheta, baseObj]

private theorem higherUniv_base_base_iff (M : UniverseModel.{u}) (x y : M.Carrier) :
    higherUniv M (baseObj M x) (baseObj M y) ↔ y = M.univFn x := by
  simp [higherUniv, baseObj]

private theorem higherTheta_base_base_iff (M : UniverseModel.{u}) (x y : M.Carrier) :
    higherTheta M (baseObj M x) (baseObj M y) ↔ y = M.thetaFn x := by
  simp [higherTheta, baseObj]

private theorem univTermExpanded_iff (M : UniverseModel.{u}) (S : MetaClass M.Carrier)
    (tc : ℕ) (a val : M.Carrier) (E : HigherObj M.Carrier) :
    (∃ y5 : HigherObj M.Carrier, y5.1 = 0 ∧
        (∃ tcv av vv : M.Carrier,
          baseObj M (M.natEmbed tc) = baseObj M tcv ∧
          baseObj M a = baseObj M av ∧ y5 = baseObj M vv ∧
          ∃ r : HigherObj M.Carrier,
            Rec5Sem M r (M.natEmbed 0) (M.natEmbed 0) tcv av vv E ∧ S r) ∧
        higherUniv M y5 (baseObj M val)) ↔
      ∃ w : M.Carrier, TermSatSem M S tc a w E ∧ val = M.univFn w := by
  constructor
  · rintro ⟨y5, hy5, ⟨tcv, av, vv, hY, hA, hY5, r, hr, hS⟩, hUniv⟩
    rcases exists_baseObj_of_zero hy5 with ⟨w, rfl⟩
    have htc' : tcv = M.natEmbed tc := (baseObj_injective M hY).symm
    have ha' : av = a := (baseObj_injective M hA).symm
    have hvv' : vv = w := (baseObj_injective M hY5).symm
    refine ⟨w, ?_, ?_⟩
    · refine ⟨r, ?_, hS⟩
      simpa [htc', ha', hvv'] using hr
    · exact (higherUniv_base_base_iff M w val).1 hUniv
  · rintro ⟨w, hsem, hval⟩
    refine ⟨baseObj M w, rfl, ?_, ?_⟩
    · rcases hsem with ⟨r, hr, hS⟩
      exact ⟨M.natEmbed tc, a, w, rfl, rfl, rfl, r, hr, hS⟩
    · exact (higherUniv_base_base_iff M w val).2 hval

private theorem thetaTermExpanded_iff (M : UniverseModel.{u}) (S : MetaClass M.Carrier)
    (tc : ℕ) (a val : M.Carrier) (E : HigherObj M.Carrier) :
    (∃ y5 : HigherObj M.Carrier, y5.1 = 0 ∧
        (∃ tcv av vv : M.Carrier,
          baseObj M (M.natEmbed tc) = baseObj M tcv ∧
          baseObj M a = baseObj M av ∧ y5 = baseObj M vv ∧
          ∃ r : HigherObj M.Carrier,
            Rec5Sem M r (M.natEmbed 0) (M.natEmbed 0) tcv av vv E ∧ S r) ∧
        higherTheta M y5 (baseObj M val)) ↔
      ∃ w : M.Carrier, TermSatSem M S tc a w E ∧ val = M.thetaFn w := by
  constructor
  · rintro ⟨y5, hy5, ⟨tcv, av, vv, hY, hA, hY5, r, hr, hS⟩, hRel⟩
    rcases exists_baseObj_of_zero hy5 with ⟨w, rfl⟩
    have htc' : tcv = M.natEmbed tc := (baseObj_injective M hY).symm
    have ha' : av = a := (baseObj_injective M hA).symm
    have hvv' : vv = w := (baseObj_injective M hY5).symm
    refine ⟨w, ?_, ?_⟩
    · refine ⟨r, ?_, hS⟩
      simpa [htc', ha', hvv'] using hr
    · exact (higherTheta_base_base_iff M w val).1 hRel
  · rintro ⟨w, hsem, hval⟩
    refine ⟨baseObj M w, rfl, ?_, ?_⟩
    · rcases hsem with ⟨r, hr, hS⟩
      exact ⟨M.natEmbed tc, a, w, rfl, rfl, rfl, r, hr, hS⟩
    · exact (higherTheta_base_base_iff M w val).2 hval

private theorem expandedTermSat_iff (M : UniverseModel.{u}) (S : MetaClass M.Carrier)
    (code : ℕ) (a val : M.Carrier) (E : HigherObj M.Carrier) :
    (∃ tcv av vv : M.Carrier,
      baseObj M (M.natEmbed code) = baseObj M tcv ∧
      baseObj M a = baseObj M av ∧
      baseObj M val = baseObj M vv ∧
      ∃ r : HigherObj M.Carrier,
        Rec5Sem M r (M.natEmbed 0) (M.natEmbed 0) tcv av vv E ∧ S r) ↔
      TermSatSem M S code a val E := by
  constructor
  · rintro ⟨tcv, av, vv, h1, h2, h3, r, hr, hS⟩
    have h1' : tcv = M.natEmbed code := (baseObj_injective M h1).symm
    have h2' : av = a := (baseObj_injective M h2).symm
    have h3' : vv = val := (baseObj_injective M h3).symm
    refine ⟨r, ?_, hS⟩
    simpa [h1', h2', h3'] using hr
  · rintro ⟨r, hr, hS⟩
    exact ⟨M.natEmbed code, a, val, rfl, rfl, rfl, r, hr, hS⟩

private theorem expandedFormSat_iff (M : UniverseModel.{u}) (S : MetaClass M.Carrier)
    (code : ℕ) (a : M.Carrier) (E : HigherObj M.Carrier) :
    (∃ fcv av : M.Carrier,
      baseObj M (M.natEmbed code) = baseObj M fcv ∧
      baseObj M a = baseObj M av ∧
      ∃ r : HigherObj M.Carrier,
        Rec5Sem M r (M.natEmbed 1) (M.natEmbed 0) fcv av (M.natEmbed 0) E ∧ S r) ↔
      FormSatSem M S code a E := by
  constructor
  · rintro ⟨fcv, av, h1, h2, r, hr, hS⟩
    have h1' : fcv = M.natEmbed code := (baseObj_injective M h1).symm
    have h2' : av = a := (baseObj_injective M h2).symm
    refine ⟨r, ?_, hS⟩
    simpa [h1', h2'] using hr
  · rintro ⟨r, hr, hS⟩
    exact ⟨M.natEmbed code, a, rfl, rfl, r, hr, hS⟩

private theorem expandedTermPairExists_iff (M : UniverseModel.{u})
    (S : MetaClass M.Carrier) (c₁ c₂ : ℕ) (a : M.Carrier) (E : HigherObj M.Carrier) :
    (∃ y8 y9 : HigherObj M.Carrier, y8.1 = 0 ∧ y9.1 = 0 ∧
      (∃ tcv av vv : M.Carrier,
        baseObj M (M.natEmbed c₁) = baseObj M tcv ∧
        baseObj M a = baseObj M av ∧ y8 = baseObj M vv ∧
        ∃ r : HigherObj M.Carrier,
          Rec5Sem M r (M.natEmbed 0) (M.natEmbed 0) tcv av vv E ∧ S r) ∧
      (∃ tcv av vv : M.Carrier,
        baseObj M (M.natEmbed c₂) = baseObj M tcv ∧
        baseObj M a = baseObj M av ∧ y9 = baseObj M vv ∧
        ∃ r : HigherObj M.Carrier,
          Rec5Sem M r (M.natEmbed 0) (M.natEmbed 0) tcv av vv E ∧ S r) ∧
      y8 = y9) ↔
      ∃ v₁ v₂ : M.Carrier,
        TermSatSem M S c₁ a v₁ E ∧ TermSatSem M S c₂ a v₂ E ∧ v₁ = v₂ := by
  constructor
  · rintro ⟨y8, y9, h8, h9, hT1, hT2, heq⟩
    rcases exists_baseObj_of_zero h8 with ⟨v1, rfl⟩
    rcases exists_baseObj_of_zero h9 with ⟨v2, rfl⟩
    have ht1 : TermSatSem M S c₁ a v1 E :=
      (expandedTermSat_iff M S c₁ a v1 E).1 hT1
    have ht2 : TermSatSem M S c₂ a v2 E :=
      (expandedTermSat_iff M S c₂ a v2 E).1 hT2
    have hv : v1 = v2 := baseObj_injective M heq
    exact ⟨v1, v2, ht1, ht2, hv⟩
  · rintro ⟨v1, v2, ht1, ht2, heq⟩
    refine ⟨baseObj M v1, baseObj M v2, rfl, rfl, ?_, ?_, ?_⟩
    · exact (expandedTermSat_iff M S c₁ a v1 E).2 ht1
    · exact (expandedTermSat_iff M S c₂ a v2 E).2 ht2
    · rw [heq]

private theorem expandedTermPairMem_iff (M : UniverseModel.{u})
    (S : MetaClass M.Carrier) (c₁ c₂ : ℕ) (a : M.Carrier) (E : HigherObj M.Carrier) :
    (∃ y8 y9 : HigherObj M.Carrier, y8.1 = 0 ∧ y9.1 = 0 ∧
      (∃ tcv av vv : M.Carrier,
        baseObj M (M.natEmbed c₁) = baseObj M tcv ∧
        baseObj M a = baseObj M av ∧ y8 = baseObj M vv ∧
        ∃ r : HigherObj M.Carrier,
          Rec5Sem M r (M.natEmbed 0) (M.natEmbed 0) tcv av vv E ∧ S r) ∧
      (∃ tcv av vv : M.Carrier,
        baseObj M (M.natEmbed c₂) = baseObj M tcv ∧
        baseObj M a = baseObj M av ∧ y9 = baseObj M vv ∧
        ∃ r : HigherObj M.Carrier,
          Rec5Sem M r (M.natEmbed 0) (M.natEmbed 0) tcv av vv E ∧ S r) ∧
      higherMem M y8 y9) ↔
      ∃ v₁ v₂ : M.Carrier,
        TermSatSem M S c₁ a v₁ E ∧ TermSatSem M S c₂ a v₂ E ∧ M.mem v₁ v₂ := by
  constructor
  · rintro ⟨y8, y9, h8, h9, hT1, hT2, hmem⟩
    rcases exists_baseObj_of_zero h8 with ⟨v1, rfl⟩
    rcases exists_baseObj_of_zero h9 with ⟨v2, rfl⟩
    have ht1 : TermSatSem M S c₁ a v1 E :=
      (expandedTermSat_iff M S c₁ a v1 E).1 hT1
    have ht2 : TermSatSem M S c₂ a v2 E :=
      (expandedTermSat_iff M S c₂ a v2 E).1 hT2
    have hv : M.mem v1 v2 := (higherMem_base M v1 v2).1 hmem
    exact ⟨v1, v2, ht1, ht2, hv⟩
  · rintro ⟨v1, v2, ht1, ht2, hmem⟩
    refine ⟨baseObj M v1, baseObj M v2, rfl, rfl, ?_, ?_, ?_⟩
    · exact (expandedTermSat_iff M S c₁ a v1 E).2 ht1
    · exact (expandedTermSat_iff M S c₂ a v2 E).2 ht2
    · exact (higherMem_base M v1 v2).2 hmem

private theorem expandedQuantifierRHS_iff (M : UniverseModel.{u})
    (S : MetaClass M.Carrier) (code : ℕ) (a : M.Carrier) (E : HigherObj M.Carrier) :
    (∃ y7 y8 : HigherObj M.Carrier, y7.1 = 0 ∧ y8.1 = 1 ∧
      IsLayer12Like M y8 ∧
      (∃ y : M.Carrier, y7 = baseObj M y ∧ EnvPushSem M E y y8) ∧
      (∃ fcv av : M.Carrier,
        baseObj M (M.natEmbed code) = baseObj M fcv ∧
        baseObj M a = baseObj M av ∧
        ∃ r : HigherObj M.Carrier,
          Rec5Sem M r (M.natEmbed 1) (M.natEmbed 0) fcv av (M.natEmbed 0) y8 ∧ S r)) ↔
      ∃ y : M.Carrier, ∃ E' : HigherObj M.Carrier,
        E'.1 = 1 ∧ IsLayer12Like M E' ∧ EnvPushSem M E y E' ∧
          FormSatSem M S code a E' := by
  constructor
  · rintro ⟨y7, y8, h70, h81, hL, hp, hform⟩
    rcases exists_baseObj_of_zero h70 with ⟨y, rfl⟩
    rcases hp with ⟨yv, hyv, hpush⟩
    have hy : y = yv := baseObj_injective M hyv
    refine ⟨y, y8, h81, hL, ?_, ?_⟩
    · simpa [hy] using hpush
    · exact (expandedFormSat_iff M S code a y8).1 hform
  · rintro ⟨y, E', hE1, hL, hpush, hform⟩
    refine ⟨baseObj M y, E', rfl, hE1, hL, ⟨y, rfl, hpush⟩, ?_⟩
    exact (expandedFormSat_iff M S code a E').2 hform

theorem fouTermTruth_iff_eval (M : UniverseModel.{u}) (t : LNGNTerm) :
    ∀ {d : ℕ} (hws : WellScopedTerm d t = true) (a val : M.Carrier)
      {E : HigherObj M.Carrier} {env : Fin d → M.Carrier},
      EnvMatchesExact M E env →
      (FOUTermTruth M E t a val ↔ val = FOUEvalTerm M t hws a env) := by
  induction t with
  | x =>
      intro d hws a val E env henv
      simp [FOUTermTruth, FOUEvalTerm]
  | b i =>
      intro d hws a val E env henv
      simp only [FOUTermTruth, FOUEvalTerm]
      constructor
      · intro hlook
        rcases (henv i.toNat val).1 hlook with ⟨hk, hval⟩
        rw [hval]
      · intro hval
        apply (henv i.toNat val).2
        refine ⟨of_decide_eq_true hws, ?_⟩
        exact hval
  | u t ih =>
      intro d hws a val E env henv
      simp only [FOUTermTruth]
      constructor
      · rintro ⟨w, hw, hrel⟩
        have hw' := (ih hws a w henv).1 hw
        rw [hw'] at hrel
        simpa [FOUEvalTerm] using hrel
      · intro hval
        refine ⟨FOUEvalTerm M t hws a env, ?_, ?_⟩
        · exact (ih hws a _ henv).2 rfl
        · simpa [FOUEvalTerm] using hval
  | theta t ih =>
      intro d hws a val E env henv
      simp only [FOUTermTruth]
      constructor
      · rintro ⟨w, hw, hrel⟩
        have hw' := (ih hws a w henv).1 hw
        rw [hw'] at hrel
        simpa [FOUEvalTerm] using hrel
      · intro hval
        refine ⟨FOUEvalTerm M t hws a env, ?_, ?_⟩
        · exact (ih hws a _ henv).2 rfl
        · simpa [FOUEvalTerm] using hval

theorem fouFormTruth_iff_eval (M : UniverseModel.{u}) (φ : LNGNFormula) :
    ∀ {d : ℕ} (hws : WellScoped d φ = true) (a : M.Carrier)
      {E : HigherObj M.Carrier} {env : Fin d → M.Carrier},
      EnvMatchesExact M E env →
      (FOUFormTruth M E φ a ↔ FOUEval M φ hws a env) := by
  induction φ with
  | e t₁ t₂ =>
      intro d hws a E env henv
      have hh := (Bool.and_eq_true _ _).mp hws
      simp only [FOUFormTruth, FOUEval]
      constructor
      · rintro ⟨v₁, v₂, h₁, h₂, hv⟩
        have e₁ := (fouTermTruth_iff_eval M t₁ hh.1 a v₁ henv).1 h₁
        have e₂ := (fouTermTruth_iff_eval M t₂ hh.2 a v₂ henv).1 h₂
        rw [← e₁, hv, e₂]
      · intro heq
        refine ⟨FOUEvalTerm M t₁ hh.1 a env, FOUEvalTerm M t₂ hh.2 a env,
          (fouTermTruth_iff_eval M t₁ hh.1 a _ henv).2 rfl,
          (fouTermTruth_iff_eval M t₂ hh.2 a _ henv).2 rfl, heq⟩
  | m t₁ t₂ =>
      intro d hws a E env henv
      have hh := (Bool.and_eq_true _ _).mp hws
      simp only [FOUFormTruth, FOUEval]
      constructor
      · rintro ⟨v₁, v₂, h₁, h₂, hmem⟩
        have e₁ := (fouTermTruth_iff_eval M t₁ hh.1 a v₁ henv).1 h₁
        have e₂ := (fouTermTruth_iff_eval M t₂ hh.2 a v₂ henv).1 h₂
        rw [← e₁, ← e₂]
        exact hmem
      · intro hmem
        refine ⟨FOUEvalTerm M t₁ hh.1 a env, FOUEvalTerm M t₂ hh.2 a env,
          (fouTermTruth_iff_eval M t₁ hh.1 a _ henv).2 rfl,
          (fouTermTruth_iff_eval M t₂ hh.2 a _ henv).2 rfl, hmem⟩
  | n φ ih =>
      intro d hws a E env henv
      simp only [FOUFormTruth, FOUEval]
      exact not_congr (ih hws a henv)
  | c φ ψ ihφ ihψ =>
      intro d hws a E env henv
      have hh := (Bool.and_eq_true _ _).mp hws
      simp only [FOUFormTruth, FOUEval]
      exact and_congr (ihφ hh.1 a henv) (ihψ hh.2 a henv)
  | q φ ih =>
      intro d hws a E env henv
      simp only [FOUFormTruth, FOUEval]
      constructor
      · rintro ⟨y, E', hE1, hL, hpush, htruth⟩
        refine ⟨y, ?_⟩
        have hpushEnv_eq : pushEnv y env = Fin.cases y env := rfl
        have hexact : EnvMatchesExact M E' (Fin.cases y env) :=
          envMatchesExact_push_of_sem M henv hpush
        rw [hpushEnv_eq]
        exact (ih hws a hexact).1 htruth
      · rintro ⟨y, hy⟩
        let E' := envObj M (Fin.cases y env)
        refine ⟨y, E', rfl, isLayer12Like_envObj M (Fin.cases y env), ?_, ?_⟩
        · exact envPushSem_envObj_of_matches M henv y
        · have hpushEnv_eq : pushEnv y env = Fin.cases y env := rfl
          rw [hpushEnv_eq] at hy
          exact (ih hws a (envMatchesExact_envObj M (Fin.cases y env))).2 hy

/-! ## The nine Tarski closure clauses -/

/-- Tarski clause for the variable term. -/
def FOUSatTermX (M : UniverseModel.{u}) (S : MetaClass M.Carrier) : Prop :=
  ∀ (a val : M.Carrier) (E : HigherObj M.Carrier),
    E.1 = 1 → IsLayer12Like M E →
      (TermSatSem M S (lngnAstTerm .x) a val E ↔ val = a)

/-- Tarski clause for a bound-variable term. -/
def FOUSatTermB (M : UniverseModel.{u}) (S : MetaClass M.Carrier) : Prop :=
  ∀ (i : ℕ) (a val : M.Carrier) (E : HigherObj M.Carrier),
    E.1 = 1 → IsLayer12Like M E →
      (TermSatSem M S (1 + Nat.pair 1 i) a val E ↔
        EnvLookupSem M E i val)

/-- Tarski clause for the unary `u` term constructor. -/
def FOUSatTermU (M : UniverseModel.{u}) (S : MetaClass M.Carrier) : Prop :=
  ∀ (tc : ℕ) (a val : M.Carrier) (E : HigherObj M.Carrier),
    E.1 = 1 → IsLayer12Like M E →
      (TermSatSem M S (1 + Nat.pair 2 tc) a val E ↔
        ∃ w : M.Carrier, TermSatSem M S tc a w E ∧ val = M.univFn w)

/-- Tarski clause for the unary `theta` term constructor. -/
def FOUSatTermTheta (M : UniverseModel.{u}) (S : MetaClass M.Carrier) : Prop :=
  ∀ (tc : ℕ) (a val : M.Carrier) (E : HigherObj M.Carrier),
    E.1 = 1 → IsLayer12Like M E →
      (TermSatSem M S (1 + Nat.pair 3 tc) a val E ↔
        ∃ w : M.Carrier, TermSatSem M S tc a w E ∧ val = M.thetaFn w)

/-- Tarski clause for equality formulas. -/
def FOUSatFormE (M : UniverseModel.{u}) (S : MetaClass M.Carrier) : Prop :=
  ∀ (t₁ t₂ : LNGNTerm) (d : ℕ) (a : M.Carrier) (E : HigherObj M.Carrier),
    WellScopedTerm d t₁ = true → WellScopedTerm d t₂ = true →
    IsEnvOfDepthSem M E d →
      (FormSatSem M S (lngnAst (.e t₁ t₂)) a E ↔
        ∃ v₁ v₂ : M.Carrier,
          TermSatSem M S (lngnAstTerm t₁) a v₁ E ∧
          TermSatSem M S (lngnAstTerm t₂) a v₂ E ∧ v₁ = v₂)

/-- Tarski clause for membership formulas. -/
def FOUSatFormM (M : UniverseModel.{u}) (S : MetaClass M.Carrier) : Prop :=
  ∀ (t₁ t₂ : LNGNTerm) (d : ℕ) (a : M.Carrier) (E : HigherObj M.Carrier),
    WellScopedTerm d t₁ = true → WellScopedTerm d t₂ = true →
    IsEnvOfDepthSem M E d →
      (FormSatSem M S (lngnAst (.m t₁ t₂)) a E ↔
        ∃ v₁ v₂ : M.Carrier,
          TermSatSem M S (lngnAstTerm t₁) a v₁ E ∧
          TermSatSem M S (lngnAstTerm t₂) a v₂ E ∧ M.mem v₁ v₂)

/-- Tarski clause for negation. -/
def FOUSatFormN (M : UniverseModel.{u}) (S : MetaClass M.Carrier) : Prop :=
  ∀ (φ : LNGNFormula) (d : ℕ) (a : M.Carrier) (E : HigherObj M.Carrier),
    WellScoped d φ = true → IsEnvOfDepthSem M E d →
      (FormSatSem M S (lngnAst (.n φ)) a E ↔
        ¬ FormSatSem M S (lngnAst φ) a E)

/-- Tarski clause for conjunction. -/
def FOUSatFormC (M : UniverseModel.{u}) (S : MetaClass M.Carrier) : Prop :=
  ∀ (φ ψ : LNGNFormula) (d : ℕ) (a : M.Carrier) (E : HigherObj M.Carrier),
    WellScoped d φ = true → WellScoped d ψ = true →
    IsEnvOfDepthSem M E d →
      (FormSatSem M S (lngnAst (.c φ ψ)) a E ↔
        FormSatSem M S (lngnAst φ) a E ∧ FormSatSem M S (lngnAst ψ) a E)

/-- Tarski clause for universal quantification. -/
def FOUSatFormQ (M : UniverseModel.{u}) (S : MetaClass M.Carrier) : Prop :=
  ∀ (φ : LNGNFormula) (d : ℕ) (a : M.Carrier) (E : HigherObj M.Carrier),
    WellScoped (d + 1) φ = true → IsEnvOfDepthSem M E d →
      (FormSatSem M S (lngnAst (.q φ)) a E ↔
        ∃ y : M.Carrier, ∃ E' : HigherObj M.Carrier,
          E'.1 = 1 ∧ IsLayer12Like M E' ∧ EnvPushSem M E y E' ∧
            FormSatSem M S (lngnAst φ) a E')

/-- The nine Tarski closure clauses for one metaclass. -/
def FOUSatClosed (M : UniverseModel.{u}) (S : MetaClass M.Carrier) : Prop :=
  FOUSatTermX M S ∧ FOUSatTermB M S ∧ FOUSatTermU M S ∧ FOUSatTermTheta M S ∧
    FOUSatFormE M S ∧ FOUSatFormM M S ∧ FOUSatFormN M S ∧ FOUSatFormC M S ∧
      FOUSatFormQ M S

/-- The truth-metaclass characterization equivalent to the nine closure clauses. -/
def FOUSatTruthClosed (M : UniverseModel.{u}) (S : MetaClass M.Carrier) : Prop :=
  (∀ (t : LNGNTerm) (a val : M.Carrier) (E : HigherObj M.Carrier),
      E.1 = 1 → IsLayer12Like M E →
        (TermSatSem M S (lngnAstTerm t) a val E ↔ FOUTermTruth M E t a val)) ∧
    (∀ (φ : LNGNFormula) (d : ℕ) (a : M.Carrier) (E : HigherObj M.Carrier),
      WellScoped d φ = true → IsEnvOfDepthSem M E d →
        (FormSatSem M S (lngnAst φ) a E ↔ FOUFormTruth M E φ a))

theorem fouSatClosed_truthClosed (M : UniverseModel.{u}) (S : MetaClass M.Carrier)
    (hclosed : FOUSatClosed M S) : FOUSatTruthClosed M S := by
  rcases hclosed with ⟨hX, hB, hU, hH, hE, hM, hN, hC, hQ⟩
  have hT : ∀ (t : LNGNTerm) (a val : M.Carrier) (E : HigherObj M.Carrier),
      E.1 = 1 → IsLayer12Like M E →
        (TermSatSem M S (lngnAstTerm t) a val E ↔ FOUTermTruth M E t a val) := by
    intro t
    induction t with
    | x =>
        intro a val E hE1 hL
        exact hX a val E hE1 hL
    | b i =>
        intro a val E hE1 hL
        simpa [lngnAstTerm, FOUTermTruth] using hB i.toNat a val E hE1 hL
    | u t ih =>
        intro a val E hE1 hL
        have hr := hU (lngnAstTerm t) a val E hE1 hL
        constructor
        · intro hts
          rcases hr.1 hts with ⟨w, hw, hval⟩
          exact ⟨w, (ih a w E hE1 hL).1 hw, hval⟩
        · rintro ⟨w, hw, hval⟩
          exact hr.2 ⟨w, (ih a w E hE1 hL).2 hw, hval⟩
    | theta t ih =>
        intro a val E hE1 hL
        have hr := hH (lngnAstTerm t) a val E hE1 hL
        constructor
        · intro hts
          rcases hr.1 hts with ⟨w, hw, hval⟩
          exact ⟨w, (ih a w E hE1 hL).1 hw, hval⟩
        · rintro ⟨w, hw, hval⟩
          exact hr.2 ⟨w, (ih a w E hE1 hL).2 hw, hval⟩
  have hF : ∀ (φ : LNGNFormula) (d : ℕ) (a : M.Carrier) (E : HigherObj M.Carrier),
      WellScoped d φ = true → IsEnvOfDepthSem M E d →
        (FormSatSem M S (lngnAst φ) a E ↔ FOUFormTruth M E φ a) := by
    intro φ
    induction φ with
    | e t₁ t₂ =>
        intro d a E hws henv
        have hh := (Bool.and_eq_true _ _).mp hws
        have hE1 := henv.1
        have hL := henv.2.1
        have hr := hE t₁ t₂ d a E hh.1 hh.2 henv
        constructor
        · intro hform
          rcases hr.1 hform with ⟨v₁, v₂, h₁, h₂, hv⟩
          exact ⟨v₁, v₂, (hT t₁ a v₁ E hE1 hL).1 h₁,
            (hT t₂ a v₂ E hE1 hL).1 h₂, hv⟩
        · intro htruth
          rcases htruth with ⟨v₁, v₂, h₁, h₂, hv⟩
          exact hr.2 ⟨v₁, v₂, (hT t₁ a v₁ E hE1 hL).2 h₁,
            (hT t₂ a v₂ E hE1 hL).2 h₂, hv⟩
    | m t₁ t₂ =>
        intro d a E hws henv
        have hh := (Bool.and_eq_true _ _).mp hws
        have hE1 := henv.1
        have hL := henv.2.1
        have hr := hM t₁ t₂ d a E hh.1 hh.2 henv
        constructor
        · intro hform
          rcases hr.1 hform with ⟨v₁, v₂, h₁, h₂, hv⟩
          exact ⟨v₁, v₂, (hT t₁ a v₁ E hE1 hL).1 h₁,
            (hT t₂ a v₂ E hE1 hL).1 h₂, hv⟩
        · intro htruth
          rcases htruth with ⟨v₁, v₂, h₁, h₂, hv⟩
          exact hr.2 ⟨v₁, v₂, (hT t₁ a v₁ E hE1 hL).2 h₁,
            (hT t₂ a v₂ E hE1 hL).2 h₂, hv⟩
    | n φ ih =>
        intro d a E hws henv
        have hr := hN φ d a E hws henv
        constructor
        · intro hform htruth
          exact hr.1 hform ((ih d a E hws henv).2 htruth)
        · intro hnot
          exact hr.2 (fun hform => hnot ((ih d a E hws henv).1 hform))
    | c φ ψ ihφ ihψ =>
        intro d a E hws henv
        have hh := (Bool.and_eq_true _ _).mp hws
        have hr := hC φ ψ d a E hh.1 hh.2 henv
        constructor
        · intro hform
          rcases hr.1 hform with ⟨h1, h2⟩
          exact ⟨(ihφ d a E hh.1 henv).1 h1, (ihψ d a E hh.2 henv).1 h2⟩
        · rintro ⟨h1, h2⟩
          exact hr.2 ⟨(ihφ d a E hh.1 henv).2 h1, (ihψ d a E hh.2 henv).2 h2⟩
    | q φ ih =>
        intro d a E hws henv
        have hr := hQ φ d a E hws henv
        constructor
        · intro hform
          rcases hr.1 hform with ⟨y, E', hE'1, hL', hpush, hsub⟩
          rcases (isEnvOfDepthSem_iff M E d).1 henv with ⟨_, _, env, hexact⟩
          have hexact' : EnvMatchesExact M E' (Fin.cases y env) :=
            envMatchesExact_push_of_sem M hexact hpush
          have henv' : IsEnvOfDepthSem M E' (d + 1) :=
            (isEnvOfDepthSem_iff M E' (d + 1)).2
              ⟨hE'1, hL', Fin.cases y env, hexact'⟩
          exact ⟨y, E', hE'1, hL', hpush, (ih (d + 1) a E' hws henv').1 hsub⟩
        · rintro ⟨y, E', hE'1, hL', hpush, hsub⟩
          rcases (isEnvOfDepthSem_iff M E d).1 henv with ⟨_, _, env, hexact⟩
          have hexact' : EnvMatchesExact M E' (Fin.cases y env) :=
            envMatchesExact_push_of_sem M hexact hpush
          have henv' : IsEnvOfDepthSem M E' (d + 1) :=
            (isEnvOfDepthSem_iff M E' (d + 1)).2
              ⟨hE'1, hL', Fin.cases y env, hexact'⟩
          exact hr.2 ⟨y, E', hE'1, hL', hpush, (ih (d + 1) a E' hws henv').2 hsub⟩
  exact ⟨hT, hF⟩

/-- Truth of the five record fields and the environment slot for the canonical
satisfaction metaclass. -/
def FOUFieldTruth (M : UniverseModel.{u})
    (f0 f1 f2 f3 f4 : M.Carrier) (E : HigherObj M.Carrier) : Prop :=
  (f0 = M.natEmbed 0 ∧ f1 = M.natEmbed 0 ∧
    ∃ (t : LNGNTerm) (a val : M.Carrier),
      f2 = M.natEmbed (lngnAstTerm t) ∧ f3 = a ∧ f4 = val ∧
        FOUTermTruth M E t a val) ∨
  (f0 = M.natEmbed 1 ∧ f1 = M.natEmbed 0 ∧ f4 = M.natEmbed 0 ∧
    ∃ (φ : LNGNFormula) (a : M.Carrier),
      f2 = M.natEmbed (lngnAst φ) ∧ f3 = a ∧ FOUFormTruth M E φ a)

/-- The canonical truth metaclass for the universal-domain benchmark. -/
def fouSatMetaClass (M : UniverseModel.{u}) : MetaClass M.Carrier :=
  mkSatMetaClass M (fun f0 f1 f2 f3 f4 E => FOUFieldTruth M f0 f1 f2 f3 f4 E)

private theorem termSatSem_fouSatMetaClass_iff_old (M : UniverseModel.{u})
    (t : LNGNTerm) (a val : M.Carrier) (E : HigherObj M.Carrier)
    (hE : E.1 = 1) (hL : IsLayer12Like M E) :
    TermSatSem M (fouSatMetaClass M) (lngnAstTerm t) a val E ↔
      FOUTermTruth M E t a val := by
  unfold TermSatSem fouSatMetaClass
  rw [exists_rec5_mkSatMetaClass_iff M (fun f0 f1 f2 f3 f4 E =>
    FOUFieldTruth M f0 f1 f2 f3 f4 E)
    (M.natEmbed 0) (M.natEmbed 0) (M.natEmbed (lngnAstTerm t)) a val E hE hL]
  unfold FOUFieldTruth
  constructor
  · rintro (⟨_, _, t', a', val', hcode, ha, hval, ht⟩ |
      ⟨h01, _, _, _, _, _⟩)
    · have ht' : t' = t := (lngnAstTerm_injective (M.natEmbed_inj hcode)).symm
      subst ht'
      subst ha
      subst hval
      exact ht
    · have hzeroone : (0 : ℕ) = 1 := M.natEmbed_inj h01
      omega
  · intro ht
    left
    refine ⟨rfl, rfl, t, a, val, rfl, rfl, rfl, ht⟩

private theorem termSatSem_fouSatMetaClass_code_iff (M : UniverseModel.{u})
    (code : ℕ) (a val : M.Carrier) (E : HigherObj M.Carrier)
    (hE : E.1 = 1) (hL : IsLayer12Like M E) :
    TermSatSem M (fouSatMetaClass M) code a val E ↔
      ∃ t : LNGNTerm, lngnAstTerm t = code ∧ FOUTermTruth M E t a val := by
  unfold TermSatSem fouSatMetaClass
  rw [exists_rec5_mkSatMetaClass_iff M (fun f0 f1 f2 f3 f4 E =>
    FOUFieldTruth M f0 f1 f2 f3 f4 E)
    (M.natEmbed 0) (M.natEmbed 0) (M.natEmbed code) a val E hE hL]
  unfold FOUFieldTruth
  constructor
  · rintro (⟨_, _, t, a', val', hcode, ha, hval, ht⟩ |
      ⟨h01, _, _, _, _, _⟩)
    · have htc : lngnAstTerm t = code := (M.natEmbed_inj hcode).symm
      subst ha
      subst hval
      exact ⟨t, htc, ht⟩
    · have hzeroone : (0 : ℕ) = 1 := M.natEmbed_inj h01
      omega
  · rintro ⟨t, hcode, ht⟩
    left
    refine ⟨rfl, rfl, t, a, val, ?_, rfl, rfl, ht⟩
    rw [hcode]

private theorem termSatSem_fouSatMetaClass_iff (M : UniverseModel.{u})
    (t : LNGNTerm) (a val : M.Carrier) (E : HigherObj M.Carrier)
    (hE : E.1 = 1) (hL : IsLayer12Like M E) :
    TermSatSem M (fouSatMetaClass M) (lngnAstTerm t) a val E ↔
      FOUTermTruth M E t a val := by
  rw [termSatSem_fouSatMetaClass_code_iff M (lngnAstTerm t) a val E hE hL]
  constructor
  · rintro ⟨t', hcode, ht⟩
    have ht' : t' = t := lngnAstTerm_injective hcode
    subst ht'
    exact ht
  · intro ht
    exact ⟨t, rfl, ht⟩

private theorem formSatSem_fouSatMetaClass_iff (M : UniverseModel.{u})
    (φ : LNGNFormula) (a : M.Carrier) (E : HigherObj M.Carrier)
    (hE : E.1 = 1) (hL : IsLayer12Like M E) :
    FormSatSem M (fouSatMetaClass M) (lngnAst φ) a E ↔
      FOUFormTruth M E φ a := by
  unfold FormSatSem fouSatMetaClass
  rw [exists_rec5_mkSatMetaClass_iff M (fun f0 f1 f2 f3 f4 E =>
    FOUFieldTruth M f0 f1 f2 f3 f4 E)
    (M.natEmbed 1) (M.natEmbed 0) (M.natEmbed (lngnAst φ)) a (M.natEmbed 0) E hE hL]
  unfold FOUFieldTruth
  constructor
  · rintro (⟨h10, _, _, _, _, _⟩ |
      ⟨_, _, _, φ', a', hcode, ha, ht⟩)
    · have hzeroone : (1 : ℕ) = 0 := M.natEmbed_inj h10
      omega
    · have hφ' : φ' = φ := (lngnAst_injective (M.natEmbed_inj hcode)).symm
      subst hφ'
      subst ha
      exact ht
  · intro ht
    right
    refine ⟨rfl, rfl, rfl, φ, a, rfl, rfl, ht⟩

private theorem lngnAstTerm_u_code_iff {tc : ℕ} {P : LNGNTerm → Prop} :
    (∃ t : LNGNTerm, lngnAstTerm t = 1 + Nat.pair 2 tc ∧ P t) ↔
      ∃ s : LNGNTerm, lngnAstTerm s = tc ∧ P (.u s) := by
  constructor
  · rintro ⟨t, hcode, ht⟩
    cases t with
    | x =>
        simp only [lngnAstTerm] at hcode
        have hp : Nat.pair 0 0 = Nat.pair 2 tc := by omega
        have h01 := (Nat.pair_eq_pair.mp hp).1
        omega
    | b i =>
        simp only [lngnAstTerm] at hcode
        have hp : Nat.pair 1 i.toNat = Nat.pair 2 tc := by omega
        have h12 := (Nat.pair_eq_pair.mp hp).1
        omega
    | u s =>
        simp only [lngnAstTerm] at hcode
        have hp : Nat.pair 2 (lngnAstTerm s) = Nat.pair 2 tc := by omega
        have hs : lngnAstTerm s = tc := (Nat.pair_eq_pair.mp hp).2
        exact ⟨s, hs, ht⟩
    | theta s =>
        simp only [lngnAstTerm] at hcode
        have hp : Nat.pair 3 (lngnAstTerm s) = Nat.pair 2 tc := by omega
        have h32 := (Nat.pair_eq_pair.mp hp).1
        omega
  · rintro ⟨s, hs, ht⟩
    refine ⟨.u s, ?_, ht⟩
    simp only [lngnAstTerm]
    rw [hs]

private theorem lngnAstTerm_theta_code_iff {tc : ℕ} {P : LNGNTerm → Prop} :
    (∃ t : LNGNTerm, lngnAstTerm t = 1 + Nat.pair 3 tc ∧ P t) ↔
      ∃ s : LNGNTerm, lngnAstTerm s = tc ∧ P (.theta s) := by
  constructor
  · rintro ⟨t, hcode, ht⟩
    cases t with
    | x =>
        simp only [lngnAstTerm] at hcode
        have hp : Nat.pair 0 0 = Nat.pair 3 tc := by omega
        have h03 := (Nat.pair_eq_pair.mp hp).1
        omega
    | b i =>
        simp only [lngnAstTerm] at hcode
        have hp : Nat.pair 1 i.toNat = Nat.pair 3 tc := by omega
        have h13 := (Nat.pair_eq_pair.mp hp).1
        omega
    | u s =>
        simp only [lngnAstTerm] at hcode
        have hp : Nat.pair 2 (lngnAstTerm s) = Nat.pair 3 tc := by omega
        have h23 := (Nat.pair_eq_pair.mp hp).1
        omega
    | theta s =>
        simp only [lngnAstTerm] at hcode
        have hp : Nat.pair 3 (lngnAstTerm s) = Nat.pair 3 tc := by omega
        have hs : lngnAstTerm s = tc := (Nat.pair_eq_pair.mp hp).2
        exact ⟨s, hs, ht⟩
  · rintro ⟨s, hs, ht⟩
    refine ⟨.theta s, ?_, ht⟩
    simp only [lngnAstTerm]
    rw [hs]

theorem fouSatClosed_fouSatMetaClass (M : UniverseModel.{u}) :
    FOUSatClosed M (fouSatMetaClass M) := by
  have hT := termSatSem_fouSatMetaClass_iff M
  have hTc := termSatSem_fouSatMetaClass_code_iff M
  have hF := formSatSem_fouSatMetaClass_iff M
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro a val E hE hL
    exact hT .x a val E hE hL
  · intro i a val E hE hL
    have hcodeB : lngnAstTerm (.b (lngnIdxOfNat i)) = 1 + Nat.pair 1 i := by
      simp [lngnAstTerm, lngnIdxOfNat_toNat]
    rw [hTc (1 + Nat.pair 1 i) a val E hE hL]
    constructor
    · rintro ⟨t, hcode, ht⟩
      have ht' : t = .b (lngnIdxOfNat i) :=
        lngnAstTerm_injective (hcode.trans hcodeB.symm)
      subst ht'
      simpa [FOUTermTruth, lngnIdxOfNat_toNat] using ht
    · intro hlook
      refine ⟨.b (lngnIdxOfNat i), hcodeB, ?_⟩
      simpa [FOUTermTruth, lngnIdxOfNat_toNat] using hlook
  · intro tc a val E hE hL
    have hR : (∃ w : M.Carrier,
        TermSatSem M (fouSatMetaClass M) tc a w E ∧ val = M.univFn w) ↔
        ∃ w : M.Carrier,
          (∃ s : LNGNTerm, lngnAstTerm s = tc ∧ FOUTermTruth M E s a w) ∧
            val = M.univFn w := by
      apply exists_congr
      intro w
      rw [hTc tc a w E hE hL]
    rw [hTc (1 + Nat.pair 2 tc) a val E hE hL, hR, lngnAstTerm_u_code_iff]
    simp only [FOUTermTruth]
    constructor
    · rintro ⟨s, hs, w, hw, hval⟩
      exact ⟨w, ⟨s, hs, hw⟩, hval⟩
    · rintro ⟨w, ⟨s, hs, hw⟩, hval⟩
      exact ⟨s, hs, w, hw, hval⟩
  · intro tc a val E hE hL
    have hR : (∃ w : M.Carrier,
        TermSatSem M (fouSatMetaClass M) tc a w E ∧ val = M.thetaFn w) ↔
        ∃ w : M.Carrier,
          (∃ s : LNGNTerm, lngnAstTerm s = tc ∧ FOUTermTruth M E s a w) ∧
            val = M.thetaFn w := by
      apply exists_congr
      intro w
      rw [hTc tc a w E hE hL]
    rw [hTc (1 + Nat.pair 3 tc) a val E hE hL, hR, lngnAstTerm_theta_code_iff]
    simp only [FOUTermTruth]
    constructor
    · rintro ⟨s, hs, w, hw, hval⟩
      exact ⟨w, ⟨s, hs, hw⟩, hval⟩
    · rintro ⟨w, ⟨s, hs, hw⟩, hval⟩
      exact ⟨s, hs, w, hw, hval⟩
  · intro t₁ t₂ d a E hws₁ hws₂ henv
    have hE1 := henv.1
    have hL := henv.2.1
    rw [hF (.e t₁ t₂) a E hE1 hL]
    simp only [FOUFormTruth]
    constructor
    · rintro ⟨v₁, v₂, h₁, h₂, hv⟩
      exact ⟨v₁, v₂, (hT t₁ a v₁ E hE1 hL).2 h₁,
        (hT t₂ a v₂ E hE1 hL).2 h₂, hv⟩
    · rintro ⟨v₁, v₂, h₁, h₂, hv⟩
      exact ⟨v₁, v₂, (hT t₁ a v₁ E hE1 hL).1 h₁,
        (hT t₂ a v₂ E hE1 hL).1 h₂, hv⟩
  · intro t₁ t₂ d a E hws₁ hws₂ henv
    have hE1 := henv.1
    have hL := henv.2.1
    rw [hF (.m t₁ t₂) a E hE1 hL]
    simp only [FOUFormTruth]
    constructor
    · rintro ⟨v₁, v₂, h₁, h₂, hv⟩
      exact ⟨v₁, v₂, (hT t₁ a v₁ E hE1 hL).2 h₁,
        (hT t₂ a v₂ E hE1 hL).2 h₂, hv⟩
    · rintro ⟨v₁, v₂, h₁, h₂, hv⟩
      exact ⟨v₁, v₂, (hT t₁ a v₁ E hE1 hL).1 h₁,
        (hT t₂ a v₂ E hE1 hL).1 h₂, hv⟩
  · intro φ d a E hws henv
    have hE1 := henv.1
    have hL := henv.2.1
    rw [hF (.n φ) a E hE1 hL]
    simp only [FOUFormTruth]
    constructor
    · intro hnf hfs
      exact hnf ((hF φ a E hE1 hL).1 hfs)
    · intro hnot htruth
      exact hnot ((hF φ a E hE1 hL).2 htruth)
  · intro φ ψ d a E hwsφ hwsψ henv
    have hE1 := henv.1
    have hL := henv.2.1
    rw [hF (.c φ ψ) a E hE1 hL]
    simp only [FOUFormTruth]
    constructor
    · intro hc
      exact ⟨(hF φ a E hE1 hL).2 hc.1, (hF ψ a E hE1 hL).2 hc.2⟩
    · rintro ⟨h₁, h₂⟩
      exact ⟨(hF φ a E hE1 hL).1 h₁, (hF ψ a E hE1 hL).1 h₂⟩
  · intro φ d a E hws henv
    have hE1 := henv.1
    have hL := henv.2.1
    rw [hF (.q φ) a E hE1 hL]
    simp only [FOUFormTruth]
    constructor
    · rintro ⟨y, E', hE'1, hL', hpush, hsub⟩
      exact ⟨y, E', hE'1, hL', hpush, (hF φ a E' hE'1 hL').2 hsub⟩
    · rintro ⟨y, E', hE'1, hL', hpush, hsub⟩
      exact ⟨y, E', hE'1, hL', hpush, (hF φ a E' hE'1 hL').1 hsub⟩

/-- Every term satisfaction relation closed under the nine rules agrees with
`FOUEvalTerm` on every well-scoped term and exact finite environment. -/
theorem fouSat_term_iff (M : UniverseModel.{u}) {S : MetaClass M.Carrier}
    (hclosed : FOUSatClosed M S) :
    ∀ {d : ℕ} (t : LNGNTerm) (hws : WellScopedTerm d t = true)
      (a val : M.Carrier) {E : HigherObj M.Carrier}
      {env : Fin d → M.Carrier},
      E.1 = 1 → IsLayer12Like M E → EnvMatchesExact M E env →
      (TermSatSem M S (lngnAstTerm t) a val E ↔
        val = FOUEvalTerm M t hws a env) := by
  have hT := (fouSatClosed_truthClosed M S hclosed).1
  intro d t hws a val E env hE hL henv
  exact (hT t a val E hE hL).trans (fouTermTruth_iff_eval M t hws a val henv)

/-- Every formula satisfaction relation closed under the nine rules agrees with
`FOUEval` on every well-scoped formula and exact finite environment. -/
theorem fouSat_form_iff (M : UniverseModel.{u}) {S : MetaClass M.Carrier}
    (hclosed : FOUSatClosed M S) :
    ∀ {d : ℕ} (φ : LNGNFormula) (hws : WellScoped d φ = true)
      (a : M.Carrier) {E : HigherObj M.Carrier}
      {env : Fin d → M.Carrier},
      E.1 = 1 → IsLayer12Like M E → EnvMatchesExact M E env →
      (FormSatSem M S (lngnAst φ) a E ↔ FOUEval M φ hws a env) := by
  have hF := (fouSatClosed_truthClosed M S hclosed).2
  intro d φ hws a E env hE hL henv
  have henvSem : IsEnvOfDepthSem M E d :=
    (isEnvOfDepthSem_iff M E d).2 ⟨hE, hL, env, henv⟩
  exact (hF φ d a E hws henvSem).trans (fouFormTruth_iff_eval M φ hws a henv)

/-! ## The single object-language formula for the nine closure clauses -/

def envRecordGuardF (a val E : ChoraTerm) : ChoraFormula :=
  andF (baseF a) (andF (baseF val) (andF (isBlock1F E) (isLayer12LikeF E)))

/-- Object-language closure clause for the variable term. -/
def fouSatTermXClauseF : ChoraFormula :=
  forallF (forallF (forallF (forallF
    (impF (andF (envRecordGuardF (var 2) (var 1) (var 0))
        (constNatF 1 (var 3)))
      (iffF (termSatF (var 3) (var 2) (var 1) (var 0))
        (.e (var 1) (var 2)))))))

/-- Object-language closure clause for bound-variable terms. -/
def fouSatTermBClauseF : ChoraFormula :=
  forallF (forallF (forallF (forallF (forallF
    (impF (andF (envRecordGuardF (var 2) (var 1) (var 0))
        (taggedCodeF 1 (var 4) (var 3)))
      (iffF (termSatF (var 3) (var 2) (var 1) (var 0))
        (envLookupF (var 0) (var 4) (var 1))))))))

/-- Object-language closure clause shared by the two unary term constructors. -/
def fouSatTermUnaryClauseF (tag : ℕ)
    (rel : ChoraTerm → ChoraTerm → ChoraFormula) : ChoraFormula :=
  forallF (forallF (forallF (forallF (forallF
    (impF (andF (envRecordGuardF (var 2) (var 1) (var 0))
        (taggedCodeF tag (var 4) (var 3)))
      (iffF (termSatF (var 3) (var 2) (var 1) (var 0))
        (existsF (andF (baseF (var 0))
          (andF (termSatF (var 5) (var 3) (var 0) (var 1))
            (rel (var 0) (var 2)))))))))))

/-- Object-language closure clause shared by equality and membership formulas. -/
def fouSatFormAtomClauseF (tag : ℕ)
    (rel : ChoraTerm → ChoraTerm → ChoraFormula) : ChoraFormula :=
  forallF (forallF (forallF (forallF (forallF (forallF (forallF (forallF
    (impF (andF (isEnvOfDepthF (var 3) (var 2))
        (andF (baseF (var 4))
          (andF (wLngnTermF (var 7) (var 2) (var 1))
            (andF (wLngnTermF (var 6) (var 2) (var 0))
              (lngnPairCodeF tag (var 7) (var 6) (var 5))))))
      (iffF (formSatF (var 5) (var 4) (var 3))
        (existsF (existsF (andF (baseF (var 1))
          (andF (baseF (var 0))
            (andF (termSatF (var 9) (var 6) (var 1) (var 5))
              (andF (termSatF (var 8) (var 6) (var 0) (var 5))
                (rel (var 1) (var 0)))))))))))))))))

/-- Object-language closure clause for negation. -/
def fouSatFormNClauseF : ChoraFormula :=
  forallF (forallF (forallF (forallF (forallF (forallF
    (impF (andF (isEnvOfDepthF (var 2) (var 1))
        (andF (baseF (var 3))
          (andF (wLngnFormF (var 5) (var 1) (var 0))
            (taggedCodeF 2 (var 5) (var 4)))))
      (iffF (formSatF (var 4) (var 3) (var 2))
        (notF (formSatF (var 5) (var 3) (var 2))))))))))

/-- Object-language closure clause for conjunction. -/
def fouSatFormCClauseF : ChoraFormula :=
  forallF (forallF (forallF (forallF (forallF (forallF (forallF (forallF
    (impF (andF (isEnvOfDepthF (var 3) (var 2))
        (andF (baseF (var 4))
          (andF (wLngnFormF (var 7) (var 2) (var 1))
            (andF (wLngnFormF (var 6) (var 2) (var 0))
              (lngnPairCodeF 3 (var 7) (var 6) (var 5))))))
      (iffF (formSatF (var 5) (var 4) (var 3))
        (andF (formSatF (var 7) (var 4) (var 3))
          (formSatF (var 6) (var 4) (var 3))))))))))))

/-- Object-language closure clause for universal quantification. -/
def fouSatFormQClauseF : ChoraFormula :=
  forallF (forallF (forallF (forallF (forallF (forallF (forallF
    (impF (andF (isEnvOfDepthF (var 3) (var 2))
        (andF (baseF (var 4))
          (andF (succF (var 2) (var 1))
            (andF (wLngnFormF (var 6) (var 1) (var 0))
              (taggedCodeF 4 (var 6) (var 5))))))
      (iffF (formSatF (var 5) (var 4) (var 3))
        (existsF (existsF (andF (baseF (var 1))
          (andF (isBlock1F (var 0))
            (andF (isLayer12LikeF (var 0))
              (andF (envPushF (var 5) (var 1) (var 0))
                (formSatF (var 8) (var 6) (var 0))))))))))))))))

/-- The single closed formula expressing all nine Tarski closure clauses. -/
def fouSatClosedF : ChoraFormula :=
  andF fouSatTermXClauseF
    (andF fouSatTermBClauseF
      (andF (fouSatTermUnaryClauseF 2 (fun v val => .u v val))
        (andF (fouSatTermUnaryClauseF 3 (fun v val => .h v val))
          (andF (fouSatFormAtomClauseF 0 (fun v₁ v₂ => .e v₁ v₂))
            (andF (fouSatFormAtomClauseF 1 (fun v₁ v₂ => .m v₁ v₂))
              (andF fouSatFormNClauseF
                (andF fouSatFormCClauseF fouSatFormQClauseF)))))))

private theorem envRecordGuardF_wellScoped {d : ℕ} {a val E : ChoraTerm}
    (ha : WellScopedChoraTerm d a = true) (hval : WellScopedChoraTerm d val = true)
    (hE : WellScopedChoraTerm d E = true) :
    WellScopedChora d 0 (envRecordGuardF a val E) = true := by
  unfold envRecordGuardF
  apply andF_wellScoped
  · exact baseF_wellScoped ha
  apply andF_wellScoped
  · exact baseF_wellScoped hval
  apply andF_wellScoped
  · exact isBlock1F_wellScoped hE
  · exact isLayer12LikeF_wellScoped hE

private theorem lngnPairCodeF_wellScoped' {d : ℕ} (tag : ℕ) {a b res : ChoraTerm}
    (ha : WellScopedChoraTerm d a = true) (hb : WellScopedChoraTerm d b = true)
    (hr : WellScopedChoraTerm d res = true) :
    WellScopedChora d 0 (lngnPairCodeF tag a b res) = true := by
  unfold lngnPairCodeF
  apply existsF_wellScoped
  apply andF_wellScoped
  · exact natPairF_wellScoped (wellScoped_liftTerm 1 ha) (wellScoped_liftTerm 1 hb)
      (wellScoped_var (d := d + 1) (by omega))
  · exact taggedCodeF_wellScoped (wellScoped_var (d := d + 1) (by omega))
      (wellScoped_liftTerm 1 hr)

private theorem lngnPairCodeF_eval' (M : UniverseModel.{u})
    (trPred : HigherObj M.Carrier → HigherObj M.Carrier → Prop) {d : ℕ}
    (tag : ℕ) (a b res : ChoraTerm)
    (ha : WellScopedChoraTerm d a = true) (hb : WellScopedChoraTerm d b = true)
    (hr : WellScopedChoraTerm d res = true)
    (h : WellScopedChora d 0 (lngnPairCodeF tag a b res) = true)
    (x : HigherObj M.Carrier) (env : Fin d → HigherObj M.Carrier)
    (cEnv : Fin 0 → MetaClass M.Carrier) :
    ChoraEvalWith M trPred (lngnPairCodeF tag a b res) h x env cEnv ↔
      ∃ av bv rv : ℕ,
        ChoraEvalTerm M a ha x env = baseObj M (M.natEmbed av) ∧
        ChoraEvalTerm M b hb x env = baseObj M (M.natEmbed bv) ∧
        ChoraEvalTerm M res hr x env = baseObj M (M.natEmbed rv) ∧
        rv = 1 + Nat.pair tag (Nat.pair av bv) := by
  unfold lngnPairCodeF at h ⊢
  have hBody := wf_existsF_body h
  have hNat := wf_andF_left hBody
  have hTag := wf_andF_right hBody
  rw [existsF_eval_canon M trPred _ h hBody]
  simp only [andF_eval_canon M trPred _ _ hBody hNat hTag,
    natPairF_eval M trPred (liftTerm 1 a) (liftTerm 1 b) (var 0)
      (wellScoped_liftTerm 1 ha) (wellScoped_liftTerm 1 hb)
      (wellScoped_var (d := d + 1) (by omega)) hNat _ _ _,
    taggedCodeF_eval M trPred tag (var 0) (liftTerm 1 res)
      (wellScoped_var (d := d + 1) (by omega)) (wellScoped_liftTerm 1 hr) hTag _ _ _,
    choraEvalTerm_liftTerm_succ, choraEvalTerm_var_zero,
    choraEvalTerm_liftTerm_zero_auto]
  constructor
  · rintro ⟨pObj, ⟨m, n, q, hae, hbe, hpe, hpq⟩, ⟨pv, rv, hpv, hre, hrv⟩⟩
    have hpq' : pv = q :=
      M.natEmbed_inj (baseObj_injective M (hpv.symm.trans hpe))
    refine ⟨m, n, rv, hae, hbe, hre, ?_⟩
    rw [hrv, hpq', hpq]
  · rintro ⟨av, bv, rv, hae, hbe, hre, hrv⟩
    refine ⟨baseObj M (M.natEmbed (Nat.pair av bv)),
      ⟨av, bv, Nat.pair av bv, hae, hbe, rfl, rfl⟩,
      ⟨Nat.pair av bv, rv, rfl, hre, ?_⟩⟩
    simpa using hrv

private theorem fouSatTermXClauseF_wellScoped :
    WellScopedChora 0 1 fouSatTermXClauseF = true := by
  unfold fouSatTermXClauseF
  apply forallF_wellScoped
  apply forallF_wellScoped
  apply forallF_wellScoped
  apply forallF_wellScoped
  apply impF_wellScoped
  · apply andF_wellScoped
    · exact wellScopedChora_mono_cd (Nat.zero_le 1)
        (envRecordGuardF_wellScoped (wellScoped_var (d := 4) (k := 2) (by omega))
          (wellScoped_var (d := 4) (k := 1) (by omega))
          (wellScoped_var (d := 4) (by omega)))
    · exact wellScopedChora_mono_cd (Nat.zero_le 1)
        (constNatF_wellScoped (1 + Nat.pair 0 0)
          (wellScoped_var (d := 4) (k := 3) (by omega)))
  · apply iffF_wellScoped
    · exact termSatF_wellScoped (wellScoped_var (d := 4) (k := 3) (by omega))
        (wellScoped_var (d := 4) (k := 2) (by omega))
        (wellScoped_var (d := 4) (k := 1) (by omega))
        (wellScoped_var (d := 4) (by omega))
    · exact eqF_wellScoped (wellScoped_var (d := 4) (k := 1) (by omega))
        (wellScoped_var (d := 4) (k := 2) (by omega))

private theorem fouSatTermBClauseF_wellScoped :
    WellScopedChora 0 1 fouSatTermBClauseF = true := by
  unfold fouSatTermBClauseF
  apply forallF_wellScoped
  apply forallF_wellScoped
  apply forallF_wellScoped
  apply forallF_wellScoped
  apply forallF_wellScoped
  apply impF_wellScoped
  · apply andF_wellScoped
    · exact wellScopedChora_mono_cd (Nat.zero_le 1)
        (envRecordGuardF_wellScoped (wellScoped_var (d := 5) (k := 2) (by omega))
          (wellScoped_var (d := 5) (k := 1) (by omega))
          (wellScoped_var (d := 5) (by omega)))
    · exact wellScopedChora_mono_cd (Nat.zero_le 1)
        (taggedCodeF_wellScoped (wellScoped_var (d := 5) (k := 4) (by omega))
          (wellScoped_var (d := 5) (k := 3) (by omega)))
  · apply iffF_wellScoped
    · exact termSatF_wellScoped (wellScoped_var (d := 5) (k := 3) (by omega))
        (wellScoped_var (d := 5) (k := 2) (by omega))
        (wellScoped_var (d := 5) (k := 1) (by omega))
        (wellScoped_var (d := 5) (by omega))
    · exact wellScopedChora_mono_cd (Nat.zero_le 1)
        (envLookupF_wellScoped (wellScoped_var (d := 5) (by omega))
          (wellScoped_var (d := 5) (k := 4) (by omega))
          (wellScoped_var (d := 5) (k := 1) (by omega)))

private theorem fouSatTermUnaryClauseF_wellScoped (tag : ℕ)
    (rel : ChoraTerm → ChoraTerm → ChoraFormula)
    (hrel : ∀ {d cd : ℕ} {u v : ChoraTerm},
      WellScopedChoraTerm d u = true → WellScopedChoraTerm d v = true →
      WellScopedChora d cd (rel u v) = true) :
    WellScopedChora 0 1 (fouSatTermUnaryClauseF tag rel) = true := by
  unfold fouSatTermUnaryClauseF
  apply forallF_wellScoped
  apply forallF_wellScoped
  apply forallF_wellScoped
  apply forallF_wellScoped
  apply forallF_wellScoped
  apply impF_wellScoped
  · apply andF_wellScoped
    · exact wellScopedChora_mono_cd (Nat.zero_le 1)
        (envRecordGuardF_wellScoped (wellScoped_var (d := 5) (k := 2) (by omega))
          (wellScoped_var (d := 5) (k := 1) (by omega))
          (wellScoped_var (d := 5) (by omega)))
    · exact wellScopedChora_mono_cd (Nat.zero_le 1)
        (taggedCodeF_wellScoped (wellScoped_var (d := 5) (k := 4) (by omega))
          (wellScoped_var (d := 5) (k := 3) (by omega)))
  · apply iffF_wellScoped
    · exact termSatF_wellScoped (wellScoped_var (d := 5) (k := 3) (by omega))
        (wellScoped_var (d := 5) (k := 2) (by omega))
        (wellScoped_var (d := 5) (k := 1) (by omega))
        (wellScoped_var (d := 5) (by omega))
    · apply existsF_wellScoped
      apply andF_wellScoped
      · exact baseF_wellScoped (wellScoped_var (d := 6) (by omega))
      apply andF_wellScoped
      · exact termSatF_wellScoped (wellScoped_var (d := 6) (k := 5) (by omega))
          (wellScoped_var (d := 6) (k := 3) (by omega))
          (wellScoped_var (d := 6) (by omega))
          (wellScoped_var (d := 6) (k := 1) (by omega))
      · exact hrel (wellScoped_var (d := 6) (by omega))
          (wellScoped_var (d := 6) (k := 2) (by omega))

private theorem fouSatFormAtomClauseF_wellScoped (tag : ℕ)
    (rel : ChoraTerm → ChoraTerm → ChoraFormula)
    (hrel : ∀ {d cd : ℕ} {u v : ChoraTerm},
      WellScopedChoraTerm d u = true → WellScopedChoraTerm d v = true →
      WellScopedChora d cd (rel u v) = true) :
    WellScopedChora 0 1 (fouSatFormAtomClauseF tag rel) = true := by
  unfold fouSatFormAtomClauseF
  apply forallF_wellScoped
  apply forallF_wellScoped
  apply forallF_wellScoped
  apply forallF_wellScoped
  apply forallF_wellScoped
  apply forallF_wellScoped
  apply forallF_wellScoped
  apply forallF_wellScoped
  apply impF_wellScoped
  · apply andF_wellScoped
    · exact wellScopedChora_mono_cd (Nat.zero_le 1)
        (isEnvOfDepthF_wellScoped (wellScoped_var (d := 8) (k := 3) (by omega))
          (wellScoped_var (d := 8) (k := 2) (by omega)))
    apply andF_wellScoped
    · exact wellScopedChora_mono_cd (Nat.zero_le 1)
        (baseF_wellScoped (wellScoped_var (d := 8) (k := 4) (by omega)))
    apply andF_wellScoped
    · exact wellScopedChora_mono_cd (Nat.zero_le 1)
        (wLngnTermF_wellScoped (wellScoped_var (d := 8) (k := 7) (by omega))
          (wellScoped_var (d := 8) (k := 2) (by omega))
          (wellScoped_var (d := 8) (k := 1) (by omega)))
    apply andF_wellScoped
    · exact wellScopedChora_mono_cd (Nat.zero_le 1)
        (wLngnTermF_wellScoped (wellScoped_var (d := 8) (k := 6) (by omega))
          (wellScoped_var (d := 8) (k := 2) (by omega))
          (wellScoped_var (d := 8) (by omega)))
    · exact wellScopedChora_mono_cd (Nat.zero_le 1)
        (lngnPairCodeF_wellScoped' tag (wellScoped_var (d := 8) (k := 7) (by omega))
          (wellScoped_var (d := 8) (k := 6) (by omega))
          (wellScoped_var (d := 8) (k := 5) (by omega)))
  · apply iffF_wellScoped
    · exact formSatF_wellScoped (wellScoped_var (d := 8) (k := 5) (by omega))
        (wellScoped_var (d := 8) (k := 4) (by omega))
        (wellScoped_var (d := 8) (k := 3) (by omega))
    · apply existsF_wellScoped
      apply existsF_wellScoped
      apply andF_wellScoped
      · exact baseF_wellScoped (wellScoped_var (d := 10) (k := 1) (by omega))
      apply andF_wellScoped
      · exact baseF_wellScoped (wellScoped_var (d := 10) (by omega))
      apply andF_wellScoped
      · exact termSatF_wellScoped (wellScoped_var (d := 10) (k := 9) (by omega))
          (wellScoped_var (d := 10) (k := 6) (by omega))
          (wellScoped_var (d := 10) (k := 1) (by omega))
          (wellScoped_var (d := 10) (k := 5) (by omega))
      apply andF_wellScoped
      · exact termSatF_wellScoped (wellScoped_var (d := 10) (k := 8) (by omega))
          (wellScoped_var (d := 10) (k := 6) (by omega))
          (wellScoped_var (d := 10) (by omega))
          (wellScoped_var (d := 10) (k := 5) (by omega))
      · exact hrel (wellScoped_var (d := 10) (k := 1) (by omega))
          (wellScoped_var (d := 10) (by omega))

private theorem fouSatFormNClauseF_wellScoped :
    WellScopedChora 0 1 fouSatFormNClauseF = true := by
  unfold fouSatFormNClauseF
  apply forallF_wellScoped
  apply forallF_wellScoped
  apply forallF_wellScoped
  apply forallF_wellScoped
  apply forallF_wellScoped
  apply forallF_wellScoped
  apply impF_wellScoped
  · apply andF_wellScoped
    · exact wellScopedChora_mono_cd (Nat.zero_le 1)
        (isEnvOfDepthF_wellScoped (wellScoped_var (d := 6) (k := 2) (by omega))
          (wellScoped_var (d := 6) (k := 1) (by omega)))
    apply andF_wellScoped
    · exact wellScopedChora_mono_cd (Nat.zero_le 1)
        (baseF_wellScoped (wellScoped_var (d := 6) (k := 3) (by omega)))
    apply andF_wellScoped
    · exact wellScopedChora_mono_cd (Nat.zero_le 1)
        (wLngnFormF_wellScoped (wellScoped_var (d := 6) (k := 5) (by omega))
          (wellScoped_var (d := 6) (k := 1) (by omega))
          (wellScoped_var (d := 6) (by omega)))
    · exact wellScopedChora_mono_cd (Nat.zero_le 1)
        (taggedCodeF_wellScoped (wellScoped_var (d := 6) (k := 5) (by omega))
          (wellScoped_var (d := 6) (k := 4) (by omega)))
  · apply iffF_wellScoped
    · exact formSatF_wellScoped (wellScoped_var (d := 6) (k := 4) (by omega))
        (wellScoped_var (d := 6) (k := 3) (by omega))
        (wellScoped_var (d := 6) (k := 2) (by omega))
    · exact notF_wellScoped
        (formSatF_wellScoped (wellScoped_var (d := 6) (k := 5) (by omega))
          (wellScoped_var (d := 6) (k := 3) (by omega))
          (wellScoped_var (d := 6) (k := 2) (by omega)))

private theorem fouSatFormCClauseF_wellScoped :
    WellScopedChora 0 1 fouSatFormCClauseF = true := by
  unfold fouSatFormCClauseF
  apply forallF_wellScoped
  apply forallF_wellScoped
  apply forallF_wellScoped
  apply forallF_wellScoped
  apply forallF_wellScoped
  apply forallF_wellScoped
  apply forallF_wellScoped
  apply forallF_wellScoped
  apply impF_wellScoped
  · apply andF_wellScoped
    · exact wellScopedChora_mono_cd (Nat.zero_le 1)
        (isEnvOfDepthF_wellScoped (wellScoped_var (d := 8) (k := 3) (by omega))
          (wellScoped_var (d := 8) (k := 2) (by omega)))
    apply andF_wellScoped
    · exact wellScopedChora_mono_cd (Nat.zero_le 1)
        (baseF_wellScoped (wellScoped_var (d := 8) (k := 4) (by omega)))
    apply andF_wellScoped
    · exact wellScopedChora_mono_cd (Nat.zero_le 1)
        (wLngnFormF_wellScoped (wellScoped_var (d := 8) (k := 7) (by omega))
          (wellScoped_var (d := 8) (k := 2) (by omega))
          (wellScoped_var (d := 8) (k := 1) (by omega)))
    apply andF_wellScoped
    · exact wellScopedChora_mono_cd (Nat.zero_le 1)
        (wLngnFormF_wellScoped (wellScoped_var (d := 8) (k := 6) (by omega))
          (wellScoped_var (d := 8) (k := 2) (by omega))
          (wellScoped_var (d := 8) (by omega)))
    · exact wellScopedChora_mono_cd (Nat.zero_le 1)
        (lngnPairCodeF_wellScoped' 3 (wellScoped_var (d := 8) (k := 7) (by omega))
          (wellScoped_var (d := 8) (k := 6) (by omega))
          (wellScoped_var (d := 8) (k := 5) (by omega)))
  · apply iffF_wellScoped
    · exact formSatF_wellScoped (wellScoped_var (d := 8) (k := 5) (by omega))
        (wellScoped_var (d := 8) (k := 4) (by omega))
        (wellScoped_var (d := 8) (k := 3) (by omega))
    apply andF_wellScoped
    · exact formSatF_wellScoped (wellScoped_var (d := 8) (k := 7) (by omega))
        (wellScoped_var (d := 8) (k := 4) (by omega))
        (wellScoped_var (d := 8) (k := 3) (by omega))
    · exact formSatF_wellScoped (wellScoped_var (d := 8) (k := 6) (by omega))
        (wellScoped_var (d := 8) (k := 4) (by omega))
        (wellScoped_var (d := 8) (k := 3) (by omega))

private theorem fouSatFormQClauseF_wellScoped :
    WellScopedChora 0 1 fouSatFormQClauseF = true := by
  unfold fouSatFormQClauseF
  apply forallF_wellScoped
  apply forallF_wellScoped
  apply forallF_wellScoped
  apply forallF_wellScoped
  apply forallF_wellScoped
  apply forallF_wellScoped
  apply forallF_wellScoped
  apply impF_wellScoped
  · apply andF_wellScoped
    · exact wellScopedChora_mono_cd (Nat.zero_le 1)
        (isEnvOfDepthF_wellScoped (wellScoped_var (d := 7) (k := 3) (by omega))
          (wellScoped_var (d := 7) (k := 2) (by omega)))
    apply andF_wellScoped
    · exact wellScopedChora_mono_cd (Nat.zero_le 1)
        (baseF_wellScoped (wellScoped_var (d := 7) (k := 4) (by omega)))
    apply andF_wellScoped
    · exact wellScopedChora_mono_cd (Nat.zero_le 1)
        (succF_wellScoped (wellScoped_var (d := 7) (k := 2) (by omega))
          (wellScoped_var (d := 7) (k := 1) (by omega))
          )
    apply andF_wellScoped
    · exact wellScopedChora_mono_cd (Nat.zero_le 1)
        (wLngnFormF_wellScoped (wellScoped_var (d := 7) (k := 6) (by omega))
          (wellScoped_var (d := 7) (k := 1) (by omega))
          (wellScoped_var (d := 7) (by omega)))
    · exact wellScopedChora_mono_cd (Nat.zero_le 1)
        (taggedCodeF_wellScoped (wellScoped_var (d := 7) (k := 6) (by omega))
          (wellScoped_var (d := 7) (k := 5) (by omega)))
  · apply iffF_wellScoped
    · exact formSatF_wellScoped (wellScoped_var (d := 7) (k := 5) (by omega))
        (wellScoped_var (d := 7) (k := 4) (by omega))
        (wellScoped_var (d := 7) (k := 3) (by omega))
    · apply existsF_wellScoped
      apply existsF_wellScoped
      apply andF_wellScoped
      · exact baseF_wellScoped (wellScoped_var (d := 9) (k := 1) (by omega))
      apply andF_wellScoped
      · exact isBlock1F_wellScoped (wellScoped_var (d := 9) (by omega))
      apply andF_wellScoped
      · exact isLayer12LikeF_wellScoped (wellScoped_var (d := 9) (by omega))
      apply andF_wellScoped
      · exact envPushF_wellScoped (wellScoped_var (d := 9) (k := 5) (by omega))
          (wellScoped_var (d := 9) (k := 1) (by omega))
          (wellScoped_var (d := 9) (by omega))
      · exact formSatF_wellScoped (wellScoped_var (d := 9) (k := 8) (by omega))
          (wellScoped_var (d := 9) (k := 6) (by omega))
          (wellScoped_var (d := 9) (by omega))

/-- The single closure formula is well-scoped with one class variable. -/
theorem fouSatClosedF_wellScoped : WellScopedChora 0 1 fouSatClosedF = true := by
  unfold fouSatClosedF
  apply andF_wellScoped
  · exact fouSatTermXClauseF_wellScoped
  apply andF_wellScoped
  · exact fouSatTermBClauseF_wellScoped
  apply andF_wellScoped
  · exact fouSatTermUnaryClauseF_wellScoped 2 (fun v val => .u v val)
      (fun hu hv => by simp [WellScopedChora, hu, hv])
  apply andF_wellScoped
  · exact fouSatTermUnaryClauseF_wellScoped 3 (fun v val => .h v val)
      (fun hu hv => by simp [WellScopedChora, hu, hv])
  apply andF_wellScoped
  · exact fouSatFormAtomClauseF_wellScoped 0 (fun v₁ v₂ => .e v₁ v₂)
      (fun hu hv => by simp [WellScopedChora, hu, hv])
  apply andF_wellScoped
  · exact fouSatFormAtomClauseF_wellScoped 1 (fun v₁ v₂ => .m v₁ v₂)
      (fun hu hv => by simp [WellScopedChora, hu, hv])
  apply andF_wellScoped
  · exact fouSatFormNClauseF_wellScoped
  apply andF_wellScoped
  · exact fouSatFormCClauseF_wellScoped
  · exact fouSatFormQClauseF_wellScoped

/-- The single closure formula contains no external truth atom. -/
theorem fouSatClosedF_noTr : noTr fouSatClosedF = true := by
  simp [fouSatClosedF, fouSatTermXClauseF, fouSatTermBClauseF,
    fouSatTermUnaryClauseF, fouSatFormAtomClauseF, fouSatFormNClauseF,
    fouSatFormCClauseF, fouSatFormQClauseF, envRecordGuardF,
    termSatF, formSatF, existsF, forallF, impF, iffF, andF, notF, noTr,
    zeroF_noTr, constNatF_noTr, rec5F_noTr, baseF_noTr, isBlock1F_noTr,
    isLayer12LikeF_noTr, stdNatF_noTr, natLtF_noTr, envLookupF_noTr,
    wLngnTermF_noTr, wLngnFormF_noTr, lngnPairCodeF, natPairF_noTr,
    taggedCodeF_noTr, isEnvOfDepthF_noTr, succF_noTr, envPushF_noTr]

private theorem fouSatTermXClauseF_len_le : fouSatTermXClauseF.len ≤ 100000000000 := by
  have hts := termSatF_len_le (var 3) (var 2) (var 1) (var 0)
  have hc := constNatF_len_le 1 (var 3)
  have hb2 := baseF_len_le (var 2)
  have hb1 := baseF_len_le (var 1)
  have hblk := isBlock1F_len_le (var 0)
  have hlay := isLayer12LikeF_len_le (var 0)
  have hv0 := var_len 0
  have hv1 := var_len 1
  have hv2 := var_len 2
  have hv3 := var_len 3
  simp only [fouSatTermXClauseF, envRecordGuardF, forallF_len, impF_len, andF_len,
    iffF_len, eqF_len]
  omega

private theorem lngnPairCodeF_len_le' (tag : ℕ) (a b res : ChoraTerm) :
    (lngnPairCodeF tag a b res).len ≤ 1000000 *
      ((encodeChoraTerm a).length + (encodeChoraTerm b).length +
        (encodeChoraTerm res).length) + 1000 * tag + 20000000 := by
  unfold lngnPairCodeF
  have hn := natPairF_len_le (liftTerm 1 a) (liftTerm 1 b) (var 0)
  have ht := taggedCodeF_len_le tag (var 0) (liftTerm 1 res)
  have ha := liftTerm_len_le 1 a
  have hb := liftTerm_len_le 1 b
  have hr := liftTerm_len_le 1 res
  have h0 := var_len 0
  simp only [existsF_len, andF_len]
  omega

private theorem fouSatTermBClauseF_len_le : fouSatTermBClauseF.len ≤ 100000000000000 := by
  have hts := termSatF_len_le (var 3) (var 2) (var 1) (var 0)
  have htag := taggedCodeF_len_le 1 (var 4) (var 3)
  have hb2 := baseF_len_le (var 2)
  have hb1 := baseF_len_le (var 1)
  have hblk := isBlock1F_len_le (var 0)
  have hlay := isLayer12LikeF_len_le (var 0)
  have hel := envLookupF_len_le (var 0) (var 4) (var 1)
  have hv0 := var_len 0
  have hv1 := var_len 1
  have hv2 := var_len 2
  have hv3 := var_len 3
  have hv4 := var_len 4
  simp only [fouSatTermBClauseF, envRecordGuardF, forallF_len, impF_len, andF_len,
    iffF_len]
  omega

private theorem fouSatTermUnaryClauseF_len_le (tag : ℕ)
    (rel : ChoraTerm → ChoraTerm → ChoraFormula)
    (hrel : (rel (var 0) (var 2)).len ≤ 100) :
    (fouSatTermUnaryClauseF tag rel).len ≤ 100000000000000 + 1000 * tag := by
  have hts := termSatF_len_le (var 3) (var 2) (var 1) (var 0)
  have hts' := termSatF_len_le (var 5) (var 3) (var 0) (var 1)
  have htag := taggedCodeF_len_le tag (var 4) (var 3)
  have hb2 := baseF_len_le (var 2)
  have hb1 := baseF_len_le (var 1)
  have hblk := isBlock1F_len_le (var 0)
  have hlay := isLayer12LikeF_len_le (var 0)
  have hb0 := baseF_len_le (var 0)
  have hv0 := var_len 0
  have hv1 := var_len 1
  have hv2 := var_len 2
  have hv3 := var_len 3
  have hv4 := var_len 4
  have hv5 := var_len 5
  simp only [fouSatTermUnaryClauseF, envRecordGuardF, forallF_len, impF_len, andF_len,
    iffF_len, existsF_len]
  omega

private theorem fouSatFormAtomClauseF_len_le (tag : ℕ)
    (rel : ChoraTerm → ChoraTerm → ChoraFormula)
    (hrel : (rel (var 1) (var 0)).len ≤ 100) :
    (fouSatFormAtomClauseF tag rel).len ≤ 100000000000000 + 1000 * tag := by
  have hform := formSatF_len_le (var 5) (var 4) (var 3)
  have htl1 := termSatF_len_le (var 9) (var 6) (var 1) (var 5)
  have htl2 := termSatF_len_le (var 8) (var 6) (var 0) (var 5)
  have henv := isEnvOfDepthF_len_le (var 3) (var 2)
  have hw1 := wLngnTermF_len_le (var 7) (var 2) (var 1)
  have hw2 := wLngnTermF_len_le (var 6) (var 2) (var 0)
  have hpair := lngnPairCodeF_len_le' tag (var 7) (var 6) (var 5)
  have hba := baseF_len_le (var 4)
  have hb1 := baseF_len_le (var 1)
  have hb0 := baseF_len_le (var 0)
  have hv0 := var_len 0
  have hv1 := var_len 1
  have hv2 := var_len 2
  have hv3 := var_len 3
  have hv4 := var_len 4
  have hv5 := var_len 5
  have hv6 := var_len 6
  have hv7 := var_len 7
  have hv8 := var_len 8
  have hv9 := var_len 9
  simp only [fouSatFormAtomClauseF, forallF_len, impF_len, andF_len, iffF_len,
    existsF_len]
  omega

private theorem fouSatFormNClauseF_len_le : fouSatFormNClauseF.len ≤ 100000000000000 := by
  have hform := formSatF_len_le (var 4) (var 3) (var 2)
  have hform' := formSatF_len_le (var 5) (var 3) (var 2)
  have hnot := notF_len (formSatF (var 5) (var 3) (var 2))
  have henv := isEnvOfDepthF_len_le (var 2) (var 1)
  have hw := wLngnFormF_len_le (var 5) (var 1) (var 0)
  have htag := taggedCodeF_len_le 2 (var 5) (var 4)
  have hba := baseF_len_le (var 3)
  have hv0 := var_len 0
  have hv1 := var_len 1
  have hv2 := var_len 2
  have hv3 := var_len 3
  have hv4 := var_len 4
  have hv5 := var_len 5
  simp only [fouSatFormNClauseF, forallF_len, impF_len, andF_len, iffF_len]
  omega

private theorem fouSatFormCClauseF_len_le : fouSatFormCClauseF.len ≤ 100000000000000 := by
  have hform := formSatF_len_le (var 5) (var 4) (var 3)
  have hform1 := formSatF_len_le (var 7) (var 4) (var 3)
  have hform2 := formSatF_len_le (var 6) (var 4) (var 3)
  have henv := isEnvOfDepthF_len_le (var 3) (var 2)
  have hw1 := wLngnFormF_len_le (var 7) (var 2) (var 1)
  have hw2 := wLngnFormF_len_le (var 6) (var 2) (var 0)
  have hpair := lngnPairCodeF_len_le' 3 (var 7) (var 6) (var 5)
  have hba := baseF_len_le (var 4)
  have hv0 := var_len 0
  have hv1 := var_len 1
  have hv2 := var_len 2
  have hv3 := var_len 3
  have hv4 := var_len 4
  have hv5 := var_len 5
  have hv6 := var_len 6
  have hv7 := var_len 7
  simp only [fouSatFormCClauseF, forallF_len, impF_len, andF_len, iffF_len]
  omega

private theorem fouSatFormQClauseF_len_le : fouSatFormQClauseF.len ≤ 100000000000000 := by
  have hform := formSatF_len_le (var 5) (var 4) (var 3)
  have hform' := formSatF_len_le (var 8) (var 6) (var 0)
  have henv := isEnvOfDepthF_len_le (var 3) (var 2)
  have hsucc := succF_len_le (var 2) (var 1)
  have hw := wLngnFormF_len_le (var 6) (var 1) (var 0)
  have htag := taggedCodeF_len_le 4 (var 6) (var 5)
  have hba := baseF_len_le (var 4)
  have hb1 := baseF_len_le (var 1)
  have hblk := isBlock1F_len_le (var 0)
  have hlay := isLayer12LikeF_len_le (var 0)
  have hpush := envPushF_len_le (var 5) (var 1) (var 0)
  have hv0 := var_len 0
  have hv1 := var_len 1
  have hv2 := var_len 2
  have hv3 := var_len 3
  have hv4 := var_len 4
  have hv5 := var_len 5
  have hv6 := var_len 6
  have hv8 := var_len 8
  simp only [fouSatFormQClauseF, forallF_len, impF_len, andF_len, iffF_len,
    existsF_len]
  omega

private theorem fouSatTermUnaryUClauseF_len_le :
    (fouSatTermUnaryClauseF 2 (fun v val => .u v val)).len ≤ 100000000010000 := by
  have h := fouSatTermUnaryClauseF_len_le 2 (fun v val => .u v val) (by
    simp [ChoraFormula.len, ChoraFormula.encode, var_len])
  omega

private theorem fouSatTermUnaryTClauseF_len_le :
    (fouSatTermUnaryClauseF 3 (fun v val => .h v val)).len ≤ 100000000010000 := by
  have h := fouSatTermUnaryClauseF_len_le 3 (fun v val => .h v val) (by
    simp [ChoraFormula.len, ChoraFormula.encode, var_len])
  omega

private theorem fouSatFormAtomEClauseF_len_le :
    (fouSatFormAtomClauseF 0 (fun v₁ v₂ => .e v₁ v₂)).len ≤ 100000000010000 := by
  have h := fouSatFormAtomClauseF_len_le 0 (fun v₁ v₂ => .e v₁ v₂) (by
    simp [ChoraFormula.len, ChoraFormula.encode, var_len])
  omega

private theorem fouSatFormAtomMClauseF_len_le :
    (fouSatFormAtomClauseF 1 (fun v₁ v₂ => .m v₁ v₂)).len ≤ 100000000010000 := by
  have h := fouSatFormAtomClauseF_len_le 1 (fun v₁ v₂ => .m v₁ v₂) (by
    simp [ChoraFormula.len, ChoraFormula.encode, var_len])
  omega

/-- The single closure formula has a modest code length (far below `10 ^ 100`). -/
theorem fouSatClosedF_len_le : fouSatClosedF.len ≤ 1000000000000000 := by
  have hx := fouSatTermXClauseF_len_le
  have hb := fouSatTermBClauseF_len_le
  have hu := fouSatTermUnaryUClauseF_len_le
  have ht := fouSatTermUnaryTClauseF_len_le
  have he := fouSatFormAtomEClauseF_len_le
  have hm := fouSatFormAtomMClauseF_len_le
  have hn := fouSatFormNClauseF_len_le
  have hc := fouSatFormCClauseF_len_le
  have hq := fouSatFormQClauseF_len_le
  simp only [fouSatClosedF, andF_len]
  omega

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

private theorem univF_eval_canon (M : UniverseModel.{u})
    (trPred : HigherObj M.Carrier → HigherObj M.Carrier → Prop) {d cd : ℕ}
    (u v : ChoraTerm) (hu : WellScopedChoraTerm d u = true)
    (hv : WellScopedChoraTerm d v = true)
    (h : WellScopedChora d cd (.u u v) = true)
    (a : HigherObj M.Carrier) (env : Fin d → HigherObj M.Carrier)
    (cEnv : Fin cd → MetaClass M.Carrier) :
    ChoraEvalWith M trPred (.u u v) h a env cEnv ↔
      higherUniv M (ChoraEvalTerm M u hu a env) (ChoraEvalTerm M v hv a env) := by
  change higherUniv M (ChoraEvalTerm M u ((Bool.and_eq_true _ _).mp h).1 a env)
    (ChoraEvalTerm M v ((Bool.and_eq_true _ _).mp h).2 a env) ↔ _
  rw [choraEvalTerm_proof_irrel M d u _ hu,
    choraEvalTerm_proof_irrel M d v _ hv]

private theorem thetaF_eval_canon (M : UniverseModel.{u})
    (trPred : HigherObj M.Carrier → HigherObj M.Carrier → Prop) {d cd : ℕ}
    (u v : ChoraTerm) (hu : WellScopedChoraTerm d u = true)
    (hv : WellScopedChoraTerm d v = true)
    (h : WellScopedChora d cd (.h u v) = true)
    (a : HigherObj M.Carrier) (env : Fin d → HigherObj M.Carrier)
    (cEnv : Fin cd → MetaClass M.Carrier) :
    ChoraEvalWith M trPred (.h u v) h a env cEnv ↔
      higherTheta M (ChoraEvalTerm M u hu a env) (ChoraEvalTerm M v hv a env) := by
  change higherTheta M (ChoraEvalTerm M u ((Bool.and_eq_true _ _).mp h).1 a env)
    (ChoraEvalTerm M v ((Bool.and_eq_true _ _).mp h).2 a env) ↔ _
  rw [choraEvalTerm_proof_irrel M d u _ hu,
    choraEvalTerm_proof_irrel M d v _ hv]

private theorem fouSatTermXClauseF_eval (M : UniverseModel.{u})
    (trPred : HigherObj M.Carrier → HigherObj M.Carrier → Prop)
    (h : WellScopedChora 0 1 fouSatTermXClauseF = true)
    (x : HigherObj M.Carrier) (cEnv : Fin 1 → MetaClass M.Carrier) :
    ChoraEvalWith M trPred fouSatTermXClauseF h x Fin.elim0 cEnv ↔
      FOUSatTermX M (cEnv 0) := by
  unfold fouSatTermXClauseF envRecordGuardF at h ⊢
  have h1 := wf_forallF_body h
  have h2 := wf_forallF_body h1
  have h3 := wf_forallF_body h2
  have h4 := wf_forallF_body h3
  have hAnt := wf_impF_left h4
  have hCons := wf_impF_right h4
  have hGuard := wf_andF_left hAnt
  have hConst := wf_andF_right hAnt
  have hB2 := wf_andF_left hGuard
  have hGuard1 := wf_andF_right hGuard
  have hB1 := wf_andF_left hGuard1
  have hGuard2 := wf_andF_right hGuard1
  have hBlk := wf_andF_left hGuard2
  have hLay := wf_andF_right hGuard2
  have hTL := wf_iffF_left hCons
  have hTR := wf_iffF_right hCons
  have hv0 : WellScopedChoraTerm 4 (var 0) = true := wellScoped_var (d := 4) (by omega)
  have hv1 : WellScopedChoraTerm 4 (var 1) = true := wellScoped_var (d := 4) (k := 1) (by omega)
  have hv2 : WellScopedChoraTerm 4 (var 2) = true := wellScoped_var (d := 4) (k := 2) (by omega)
  have hv3 : WellScopedChoraTerm 4 (var 3) = true := wellScoped_var (d := 4) (k := 3) (by omega)
  have hB2_0 : WellScopedChora 4 0 (baseF (var 2)) = true := baseF_wellScoped hv2
  have hB1_0 : WellScopedChora 4 0 (baseF (var 1)) = true := baseF_wellScoped hv1
  have hBlk_0 : WellScopedChora 4 0 (isBlock1F (var 0)) = true := isBlock1F_wellScoped hv0
  have hLay_0 : WellScopedChora 4 0 (isLayer12LikeF (var 0)) = true :=
    isLayer12LikeF_wellScoped hv0
  have hConst_0 : WellScopedChora 4 0 (constNatF 1 (var 3)) = true :=
    constNatF_wellScoped 1 hv3
  rw [forallF_eval_canon M trPred _ h h1]
  simp only [forallF_eval_canon M trPred _ h1 h2]
  simp only [forallF_eval_canon M trPred _ h2 h3]
  simp only [forallF_eval_canon M trPred _ h3 h4]
  simp only [impF_eval_canon M trPred _ _ h4 hAnt hCons,
    andF_eval_canon M trPred _ _ hAnt hGuard hConst,
    andF_eval_canon M trPred _ _ hGuard hB2 hGuard1,
    andF_eval_canon M trPred _ _ hGuard1 hB1 hGuard2,
    andF_eval_canon M trPred _ _ hGuard2 hBlk hLay,
    iffF_eval_canon M trPred _ _ hCons hTL hTR,
    choraEvalWith_cd_drop M trPred (baseF (var 2)) hB2_0 hB2 _ _ cEnv,
    choraEvalWith_cd_drop M trPred (baseF (var 1)) hB1_0 hB1 _ _ cEnv,
    choraEvalWith_cd_drop M trPred (isBlock1F (var 0)) hBlk_0 hBlk _ _ cEnv,
    choraEvalWith_cd_drop M trPred (isLayer12LikeF (var 0)) hLay_0 hLay _ _ cEnv,
    choraEvalWith_cd_drop M trPred (constNatF 1 (var 3)) hConst_0 hConst _ _ cEnv,
    baseF_eval M trPred (var 2) hB2_0 hv2 _ _ _,
    baseF_eval M trPred (var 1) hB1_0 hv1 _ _ _,
    isBlock1F_eval M trPred (var 0) hv0 hBlk_0 _ _ _,
    isLayer12LikeF_eval M trPred (var 0) hv0 hLay_0 _ _ _,
    constNatF_eval M trPred 1 (var 3) hConst_0 hv3 _ _ _,
    termSatF_eval M trPred (var 3) (var 2) (var 1) (var 0) hv3 hv2 hv1 hv0 hTL _ _ _,
    eqF_eval_canon M trPred (var 1) (var 2) hv1 hv2 hTR _ _ _,
    choraEvalTerm_var_zero, choraEvalTerm_var_succ_auto]
  have hxcode : lngnAstTerm .x = 1 := by decide
  constructor
  · intro H a val E hE hL
    have hspec := H (baseObj M (M.natEmbed 1)) (baseObj M a) (baseObj M val) E
      ⟨⟨rfl, rfl, hE, hL⟩, rfl⟩
    constructor
    · intro hts
      have hts1 : TermSatSem M (cEnv 0) 1 a val E := by
        simpa [hxcode] using hts
      rcases hts1 with ⟨r, hr, hS⟩
      have hleft : ∃ tcv av vv : M.Carrier,
          baseObj M (M.natEmbed 1) = baseObj M tcv ∧
          baseObj M a = baseObj M av ∧
          baseObj M val = baseObj M vv ∧
          ∃ r : HigherObj M.Carrier,
            Rec5Sem M r (M.natEmbed 0) (M.natEmbed 0) tcv av vv E ∧ cEnv 0 r :=
        ⟨M.natEmbed 1, a, val, rfl, rfl, rfl, r, hr, hS⟩
      exact baseObj_injective M (hspec.1 hleft)
    · intro hva
      have hleft := hspec.2 (by rw [hva])
      rcases hleft with ⟨tcv, av, vv, h1, h2, h3, r, hr, hS⟩
      have h1' : tcv = M.natEmbed 1 := (baseObj_injective M h1).symm
      have h2' : av = a := (baseObj_injective M h2).symm
      have h3' : vv = val := (baseObj_injective M h3).symm
      have hres : TermSatSem M (cEnv 0) 1 a val E := by
        refine ⟨r, ?_, hS⟩
        simpa [h1', h2', h3'] using hr
      simpa [hxcode] using hres
  · intro H tc a val E hant
    rcases hant with ⟨⟨ha0, hv0, hE1, hL⟩, htc⟩
    rcases exists_baseObj_of_zero ha0 with ⟨aC, rfl⟩
    rcases exists_baseObj_of_zero hv0 with ⟨vC, rfl⟩
    subst htc
    have hrule := H aC vC E hE1 hL
    rw [hxcode] at hrule
    have hconv : (∃ tcv av vv : M.Carrier,
        baseObj M (M.natEmbed 1) = baseObj M tcv ∧
        baseObj M aC = baseObj M av ∧
        baseObj M vC = baseObj M vv ∧
        ∃ r : HigherObj M.Carrier,
          Rec5Sem M r (M.natEmbed 0) (M.natEmbed 0) tcv av vv E ∧ cEnv 0 r) ↔
        TermSatSem M (cEnv 0) 1 aC vC E := by
      constructor
      · rintro ⟨tcv, av, vv, h1, h2, h3, r, hr, hS⟩
        have h1' : tcv = M.natEmbed 1 := (baseObj_injective M h1).symm
        have h2' : av = aC := (baseObj_injective M h2).symm
        have h3' : vv = vC := (baseObj_injective M h3).symm
        refine ⟨r, ?_, hS⟩
        simpa [h1', h2', h3'] using hr
      · rintro ⟨r, hr, hS⟩
        exact ⟨M.natEmbed 1, aC, vC, rfl, rfl, rfl, r, hr, hS⟩
    rw [hconv, hrule]
    constructor
    · intro h
      exact congrArg (baseObj M) h
    · intro h
      exact baseObj_injective M h

private theorem fouSatTermBClauseF_eval (M : UniverseModel.{u})
    (trPred : HigherObj M.Carrier → HigherObj M.Carrier → Prop)
    (h : WellScopedChora 0 1 fouSatTermBClauseF = true)
    (x : HigherObj M.Carrier) (cEnv : Fin 1 → MetaClass M.Carrier) :
    ChoraEvalWith M trPred fouSatTermBClauseF h x Fin.elim0 cEnv ↔
      FOUSatTermB M (cEnv 0) := by
  unfold fouSatTermBClauseF envRecordGuardF at h ⊢
  have h1 := wf_forallF_body h
  have h2 := wf_forallF_body h1
  have h3 := wf_forallF_body h2
  have h4 := wf_forallF_body h3
  have h5 := wf_forallF_body h4
  have hAnt := wf_impF_left h5
  have hCons := wf_impF_right h5
  have hGuard := wf_andF_left hAnt
  have hTag := wf_andF_right hAnt
  have hB2 := wf_andF_left hGuard
  have hGuard1 := wf_andF_right hGuard
  have hB1 := wf_andF_left hGuard1
  have hGuard2 := wf_andF_right hGuard1
  have hBlk := wf_andF_left hGuard2
  have hLay := wf_andF_right hGuard2
  have hTL := wf_iffF_left hCons
  have hTR := wf_iffF_right hCons
  have hv0 : WellScopedChoraTerm 5 (var 0) = true := wellScoped_var (d := 5) (by omega)
  have hv1 : WellScopedChoraTerm 5 (var 1) = true := wellScoped_var (d := 5) (k := 1) (by omega)
  have hv2 : WellScopedChoraTerm 5 (var 2) = true := wellScoped_var (d := 5) (k := 2) (by omega)
  have hv3 : WellScopedChoraTerm 5 (var 3) = true := wellScoped_var (d := 5) (k := 3) (by omega)
  have hv4 : WellScopedChoraTerm 5 (var 4) = true := wellScoped_var (d := 5) (k := 4) (by omega)
  have hB2_0 : WellScopedChora 5 0 (baseF (var 2)) = true := baseF_wellScoped hv2
  have hB1_0 : WellScopedChora 5 0 (baseF (var 1)) = true := baseF_wellScoped hv1
  have hBlk_0 : WellScopedChora 5 0 (isBlock1F (var 0)) = true := isBlock1F_wellScoped hv0
  have hLay_0 : WellScopedChora 5 0 (isLayer12LikeF (var 0)) = true :=
    isLayer12LikeF_wellScoped hv0
  have hTag_0 : WellScopedChora 5 0 (taggedCodeF 1 (var 4) (var 3)) = true :=
    taggedCodeF_wellScoped hv4 hv3
  have hLook_0 : WellScopedChora 5 0 (envLookupF (var 0) (var 4) (var 1)) = true :=
    envLookupF_wellScoped hv0 hv4 hv1
  rw [forallF_eval_canon M trPred _ h h1]
  simp only [forallF_eval_canon M trPred _ h1 h2]
  simp only [forallF_eval_canon M trPred _ h2 h3]
  simp only [forallF_eval_canon M trPred _ h3 h4]
  simp only [forallF_eval_canon M trPred _ h4 h5]
  simp only [impF_eval_canon M trPred _ _ h5 hAnt hCons,
    andF_eval_canon M trPred _ _ hAnt hGuard hTag,
    andF_eval_canon M trPred _ _ hGuard hB2 hGuard1,
    andF_eval_canon M trPred _ _ hGuard1 hB1 hGuard2,
    andF_eval_canon M trPred _ _ hGuard2 hBlk hLay,
    iffF_eval_canon M trPred _ _ hCons hTL hTR,
    choraEvalWith_cd_drop M trPred (baseF (var 2)) hB2_0 hB2 _ _ cEnv,
    choraEvalWith_cd_drop M trPred (baseF (var 1)) hB1_0 hB1 _ _ cEnv,
    choraEvalWith_cd_drop M trPred (isBlock1F (var 0)) hBlk_0 hBlk _ _ cEnv,
    choraEvalWith_cd_drop M trPred (isLayer12LikeF (var 0)) hLay_0 hLay _ _ cEnv,
    choraEvalWith_cd_drop M trPred (taggedCodeF 1 (var 4) (var 3)) hTag_0 hTag _ _ cEnv,
    choraEvalWith_cd_drop M trPred (envLookupF (var 0) (var 4) (var 1)) hLook_0 hTR _ _ cEnv,
    baseF_eval M trPred (var 2) hB2_0 hv2 _ _ _,
    baseF_eval M trPred (var 1) hB1_0 hv1 _ _ _,
    isBlock1F_eval M trPred (var 0) hv0 hBlk_0 _ _ _,
    isLayer12LikeF_eval M trPred (var 0) hv0 hLay_0 _ _ _,
    taggedCodeF_eval M trPred 1 (var 4) (var 3) hv4 hv3 hTag_0 _ _ _,
    envLookupF_eval M trPred (var 0) (var 4) (var 1) hv0 hv4 hv1 hLook_0 _ _ _,
    termSatF_eval M trPred (var 3) (var 2) (var 1) (var 0) hv3 hv2 hv1 hv0 hTL _ _ _,
    choraEvalTerm_var_zero, choraEvalTerm_var_succ_auto]
  constructor
  · intro H i a val E hE hL
    have hspec := H (baseObj M (M.natEmbed i))
      (baseObj M (M.natEmbed (1 + Nat.pair 1 i))) (baseObj M a) (baseObj M val) E
      ⟨⟨rfl, rfl, hE, hL⟩, ⟨i, 1 + Nat.pair 1 i, rfl, rfl, rfl⟩⟩
    have hconvL : (∃ tcv av vv : M.Carrier,
        baseObj M (M.natEmbed (1 + Nat.pair 1 i)) = baseObj M tcv ∧
        baseObj M a = baseObj M av ∧
        baseObj M val = baseObj M vv ∧
        ∃ r : HigherObj M.Carrier,
          Rec5Sem M r (M.natEmbed 0) (M.natEmbed 0) tcv av vv E ∧ cEnv 0 r) ↔
        TermSatSem M (cEnv 0) (1 + Nat.pair 1 i) a val E := by
      constructor
      · rintro ⟨tcv, av, vv, h1, h2, h3, r, hr, hS⟩
        have h1' : tcv = M.natEmbed (1 + Nat.pair 1 i) := (baseObj_injective M h1).symm
        have h2' : av = a := (baseObj_injective M h2).symm
        have h3' : vv = val := (baseObj_injective M h3).symm
        refine ⟨r, ?_, hS⟩
        simpa [h1', h2', h3'] using hr
      · rintro ⟨r, hr, hS⟩
        exact ⟨M.natEmbed (1 + Nat.pair 1 i), a, val, rfl, rfl, rfl, r, hr, hS⟩
    have hconvR : (∃ (kv : ℕ) (yv : M.Carrier),
        baseObj M (M.natEmbed i) = baseObj M (M.natEmbed kv) ∧
        baseObj M val = baseObj M yv ∧ EnvLookupSem M E kv yv) ↔
        EnvLookupSem M E i val := by
      constructor
      · rintro ⟨kv, yv, hk, hv, hsem⟩
        have hki : i = kv := M.natEmbed_inj (baseObj_injective M hk)
        have hvi : val = yv := baseObj_injective M hv
        simpa [hki, hvi] using hsem
      · intro hsem
        exact ⟨i, val, rfl, rfl, hsem⟩
    rw [hconvL, hconvR] at hspec
    exact hspec
  · intro H iO tcO aO vO EO hant
    rcases hant with ⟨⟨ha0, hv0, hE1, hL⟩, pv, rv, hY, hY1, hrv⟩
    rcases exists_baseObj_of_zero ha0 with ⟨aC, rfl⟩
    rcases exists_baseObj_of_zero hv0 with ⟨vC, rfl⟩
    subst iO
    subst tcO
    have hconvL : (∃ tcv av vv : M.Carrier,
        baseObj M (M.natEmbed rv) = baseObj M tcv ∧
        baseObj M aC = baseObj M av ∧
        baseObj M vC = baseObj M vv ∧
        ∃ r : HigherObj M.Carrier,
          Rec5Sem M r (M.natEmbed 0) (M.natEmbed 0) tcv av vv EO ∧ cEnv 0 r) ↔
        TermSatSem M (cEnv 0) rv aC vC EO := by
      constructor
      · rintro ⟨tcv, av, vv, h1, h2, h3, r, hr, hS⟩
        have h1' : tcv = M.natEmbed rv := (baseObj_injective M h1).symm
        have h2' : av = aC := (baseObj_injective M h2).symm
        have h3' : vv = vC := (baseObj_injective M h3).symm
        refine ⟨r, ?_, hS⟩
        simpa [h1', h2', h3'] using hr
      · rintro ⟨r, hr, hS⟩
        exact ⟨M.natEmbed rv, aC, vC, rfl, rfl, rfl, r, hr, hS⟩
    have hconvR : (∃ (kv : ℕ) (yv : M.Carrier),
        baseObj M (M.natEmbed pv) = baseObj M (M.natEmbed kv) ∧
        baseObj M vC = baseObj M yv ∧ EnvLookupSem M EO kv yv) ↔
        EnvLookupSem M EO pv vC := by
      constructor
      · rintro ⟨kv, yv, hk, hv, hsem⟩
        have hkp : pv = kv := M.natEmbed_inj (baseObj_injective M hk)
        have hvc : vC = yv := baseObj_injective M hv
        simpa [hkp, hvc] using hsem
      · intro hsem
        exact ⟨pv, vC, rfl, rfl, hsem⟩
    rw [hconvL, hconvR, hrv]
    exact H pv aC vC EO hE1 hL

private theorem fouSatTermUnaryUClauseF_eval (M : UniverseModel.{u})
    (trPred : HigherObj M.Carrier → HigherObj M.Carrier → Prop)
    (h : WellScopedChora 0 1
      (fouSatTermUnaryClauseF 2 (fun v val => .u v val)) = true)
    (x : HigherObj M.Carrier) (cEnv : Fin 1 → MetaClass M.Carrier) :
    ChoraEvalWith M trPred (fouSatTermUnaryClauseF 2 (fun v val => .u v val))
        h x Fin.elim0 cEnv ↔ FOUSatTermU M (cEnv 0) := by
  unfold fouSatTermUnaryClauseF envRecordGuardF at h ⊢
  have h1 := wf_forallF_body h
  have h2 := wf_forallF_body h1
  have h3 := wf_forallF_body h2
  have h4 := wf_forallF_body h3
  have h5 := wf_forallF_body h4
  have hAnt := wf_impF_left h5
  have hCons := wf_impF_right h5
  have hGuard := wf_andF_left hAnt
  have hTag := wf_andF_right hAnt
  have hB2 := wf_andF_left hGuard
  have hGuard1 := wf_andF_right hGuard
  have hB1 := wf_andF_left hGuard1
  have hGuard2 := wf_andF_right hGuard1
  have hBlk := wf_andF_left hGuard2
  have hLay := wf_andF_right hGuard2
  have hTL := wf_iffF_left hCons
  have hTR := wf_iffF_right hCons
  have hTRbody := wf_existsF_body hTR
  have hRBase := wf_andF_left hTRbody
  have hRRest := wf_andF_right hTRbody
  have hRTerm := wf_andF_left hRRest
  have hRRel := wf_andF_right hRRest
  have hv0 : WellScopedChoraTerm 5 (var 0) = true := wellScoped_var (d := 5) (by omega)
  have hv1 : WellScopedChoraTerm 5 (var 1) = true := wellScoped_var (d := 5) (k := 1) (by omega)
  have hv2 : WellScopedChoraTerm 5 (var 2) = true := wellScoped_var (d := 5) (k := 2) (by omega)
  have hv3 : WellScopedChoraTerm 5 (var 3) = true := wellScoped_var (d := 5) (k := 3) (by omega)
  have hv4 : WellScopedChoraTerm 5 (var 4) = true := wellScoped_var (d := 5) (k := 4) (by omega)
  have hv60 : WellScopedChoraTerm 6 (var 0) = true := wellScoped_var (d := 6) (by omega)
  have hv61 : WellScopedChoraTerm 6 (var 1) = true := wellScoped_var (d := 6) (k := 1) (by omega)
  have hv62 : WellScopedChoraTerm 6 (var 2) = true := wellScoped_var (d := 6) (k := 2) (by omega)
  have hv63 : WellScopedChoraTerm 6 (var 3) = true := wellScoped_var (d := 6) (k := 3) (by omega)
  have hv65 : WellScopedChoraTerm 6 (var 5) = true := wellScoped_var (d := 6) (k := 5) (by omega)
  have hB2_0 : WellScopedChora 5 0 (baseF (var 2)) = true := baseF_wellScoped hv2
  have hB1_0 : WellScopedChora 5 0 (baseF (var 1)) = true := baseF_wellScoped hv1
  have hBlk_0 : WellScopedChora 5 0 (isBlock1F (var 0)) = true := isBlock1F_wellScoped hv0
  have hLay_0 : WellScopedChora 5 0 (isLayer12LikeF (var 0)) = true :=
    isLayer12LikeF_wellScoped hv0
  have hTag_0 : WellScopedChora 5 0 (taggedCodeF 2 (var 4) (var 3)) = true :=
    taggedCodeF_wellScoped hv4 hv3
  have hRBase_0 : WellScopedChora 6 0 (baseF (var 0)) = true := baseF_wellScoped hv60
  rw [forallF_eval_canon M trPred _ h h1]
  simp only [forallF_eval_canon M trPred _ h1 h2]
  simp only [forallF_eval_canon M trPred _ h2 h3]
  simp only [forallF_eval_canon M trPred _ h3 h4]
  simp only [forallF_eval_canon M trPred _ h4 h5]
  simp only [impF_eval_canon M trPred _ _ h5 hAnt hCons,
    andF_eval_canon M trPred _ _ hAnt hGuard hTag,
    andF_eval_canon M trPred _ _ hGuard hB2 hGuard1,
    andF_eval_canon M trPred _ _ hGuard1 hB1 hGuard2,
    andF_eval_canon M trPred _ _ hGuard2 hBlk hLay,
    iffF_eval_canon M trPred _ _ hCons hTL hTR,
    existsF_eval_canon M trPred _ hTR hTRbody,
    andF_eval_canon M trPred _ _ hTRbody hRBase hRRest,
    andF_eval_canon M trPred _ _ hRRest hRTerm hRRel,
    choraEvalWith_cd_drop M trPred (baseF (var 2)) hB2_0 hB2 _ _ cEnv,
    choraEvalWith_cd_drop M trPred (baseF (var 1)) hB1_0 hB1 _ _ cEnv,
    choraEvalWith_cd_drop M trPred (isBlock1F (var 0)) hBlk_0 hBlk _ _ cEnv,
    choraEvalWith_cd_drop M trPred (isLayer12LikeF (var 0)) hLay_0 hLay _ _ cEnv,
    choraEvalWith_cd_drop M trPred (taggedCodeF 2 (var 4) (var 3)) hTag_0 hTag _ _ cEnv,
    choraEvalWith_cd_drop M trPred (baseF (var 0)) hRBase_0 hRBase _ _ cEnv,
    baseF_eval M trPred (var 2) hB2_0 hv2 _ _ _,
    baseF_eval M trPred (var 1) hB1_0 hv1 _ _ _,
    isBlock1F_eval M trPred (var 0) hv0 hBlk_0 _ _ _,
    isLayer12LikeF_eval M trPred (var 0) hv0 hLay_0 _ _ _,
    taggedCodeF_eval M trPred 2 (var 4) (var 3) hv4 hv3 hTag_0 _ _ _,
    baseF_eval M trPred (var 0) hRBase_0 hv60 _ _ _,
    termSatF_eval M trPred (var 3) (var 2) (var 1) (var 0) hv3 hv2 hv1 hv0 hTL _ _ _,
    termSatF_eval M trPred (var 5) (var 3) (var 0) (var 1) hv65 hv63 hv60 hv61 hRTerm _ _ _,
    univF_eval_canon M trPred (var 0) (var 2) hv60 hv62 hRRel _ _ _,
    choraEvalTerm_var_zero, choraEvalTerm_var_succ_auto]
  constructor
  · intro H tc a val E hE hL
    have hspec := H (baseObj M (M.natEmbed tc))
      (baseObj M (M.natEmbed (1 + Nat.pair 2 tc))) (baseObj M a) (baseObj M val) E
      ⟨⟨rfl, rfl, hE, hL⟩, ⟨tc, 1 + Nat.pair 2 tc, rfl, rfl, rfl⟩⟩
    have hconvL : (∃ tcv av vv : M.Carrier,
        baseObj M (M.natEmbed (1 + Nat.pair 2 tc)) = baseObj M tcv ∧
        baseObj M a = baseObj M av ∧
        baseObj M val = baseObj M vv ∧
        ∃ r : HigherObj M.Carrier,
          Rec5Sem M r (M.natEmbed 0) (M.natEmbed 0) tcv av vv E ∧ cEnv 0 r) ↔
        TermSatSem M (cEnv 0) (1 + Nat.pair 2 tc) a val E := by
      constructor
      · rintro ⟨tcv, av, vv, h1, h2, h3, r, hr, hS⟩
        have h1' : tcv = M.natEmbed (1 + Nat.pair 2 tc) := (baseObj_injective M h1).symm
        have h2' : av = a := (baseObj_injective M h2).symm
        have h3' : vv = val := (baseObj_injective M h3).symm
        refine ⟨r, ?_, hS⟩
        simpa [h1', h2', h3'] using hr
      · rintro ⟨r, hr, hS⟩
        exact ⟨M.natEmbed (1 + Nat.pair 2 tc), a, val, rfl, rfl, rfl, r, hr, hS⟩
    rw [hconvL, univTermExpanded_iff M (cEnv 0) tc a val E] at hspec
    exact hspec
  · intro H tO tcO aO vO EO hant
    rcases hant with ⟨⟨ha0, hv0, hE1, hL⟩, pv, rv, hY, hY1, hrv⟩
    rcases exists_baseObj_of_zero ha0 with ⟨aC, rfl⟩
    rcases exists_baseObj_of_zero hv0 with ⟨vC, rfl⟩
    subst tO
    subst tcO
    have hconvL : (∃ tcv av vv : M.Carrier,
        baseObj M (M.natEmbed rv) = baseObj M tcv ∧
        baseObj M aC = baseObj M av ∧
        baseObj M vC = baseObj M vv ∧
        ∃ r : HigherObj M.Carrier,
          Rec5Sem M r (M.natEmbed 0) (M.natEmbed 0) tcv av vv EO ∧ cEnv 0 r) ↔
        TermSatSem M (cEnv 0) rv aC vC EO := by
      constructor
      · rintro ⟨tcv, av, vv, h1, h2, h3, r, hr, hS⟩
        have h1' : tcv = M.natEmbed rv := (baseObj_injective M h1).symm
        have h2' : av = aC := (baseObj_injective M h2).symm
        have h3' : vv = vC := (baseObj_injective M h3).symm
        refine ⟨r, ?_, hS⟩
        simpa [h1', h2', h3'] using hr
      · rintro ⟨r, hr, hS⟩
        exact ⟨M.natEmbed rv, aC, vC, rfl, rfl, rfl, r, hr, hS⟩
    rw [hconvL, univTermExpanded_iff M (cEnv 0) pv aC vC EO, hrv]
    exact H pv aC vC EO hE1 hL

private theorem fouSatTermUnaryThetaClauseF_eval (M : UniverseModel.{u})
    (trPred : HigherObj M.Carrier → HigherObj M.Carrier → Prop)
    (h : WellScopedChora 0 1
      (fouSatTermUnaryClauseF 3 (fun v val => .h v val)) = true)
    (x : HigherObj M.Carrier) (cEnv : Fin 1 → MetaClass M.Carrier) :
    ChoraEvalWith M trPred (fouSatTermUnaryClauseF 3 (fun v val => .h v val))
        h x Fin.elim0 cEnv ↔ FOUSatTermTheta M (cEnv 0) := by
  unfold fouSatTermUnaryClauseF envRecordGuardF at h ⊢
  have h1 := wf_forallF_body h
  have h2 := wf_forallF_body h1
  have h3 := wf_forallF_body h2
  have h4 := wf_forallF_body h3
  have h5 := wf_forallF_body h4
  have hAnt := wf_impF_left h5
  have hCons := wf_impF_right h5
  have hGuard := wf_andF_left hAnt
  have hTag := wf_andF_right hAnt
  have hB2 := wf_andF_left hGuard
  have hGuard1 := wf_andF_right hGuard
  have hB1 := wf_andF_left hGuard1
  have hGuard2 := wf_andF_right hGuard1
  have hBlk := wf_andF_left hGuard2
  have hLay := wf_andF_right hGuard2
  have hTL := wf_iffF_left hCons
  have hTR := wf_iffF_right hCons
  have hTRbody := wf_existsF_body hTR
  have hRBase := wf_andF_left hTRbody
  have hRRest := wf_andF_right hTRbody
  have hRTerm := wf_andF_left hRRest
  have hRRel := wf_andF_right hRRest
  have hv0 : WellScopedChoraTerm 5 (var 0) = true := wellScoped_var (d := 5) (by omega)
  have hv1 : WellScopedChoraTerm 5 (var 1) = true := wellScoped_var (d := 5) (k := 1) (by omega)
  have hv2 : WellScopedChoraTerm 5 (var 2) = true := wellScoped_var (d := 5) (k := 2) (by omega)
  have hv3 : WellScopedChoraTerm 5 (var 3) = true := wellScoped_var (d := 5) (k := 3) (by omega)
  have hv4 : WellScopedChoraTerm 5 (var 4) = true := wellScoped_var (d := 5) (k := 4) (by omega)
  have hv60 : WellScopedChoraTerm 6 (var 0) = true := wellScoped_var (d := 6) (by omega)
  have hv61 : WellScopedChoraTerm 6 (var 1) = true := wellScoped_var (d := 6) (k := 1) (by omega)
  have hv62 : WellScopedChoraTerm 6 (var 2) = true := wellScoped_var (d := 6) (k := 2) (by omega)
  have hv63 : WellScopedChoraTerm 6 (var 3) = true := wellScoped_var (d := 6) (k := 3) (by omega)
  have hv65 : WellScopedChoraTerm 6 (var 5) = true := wellScoped_var (d := 6) (k := 5) (by omega)
  have hB2_0 : WellScopedChora 5 0 (baseF (var 2)) = true := baseF_wellScoped hv2
  have hB1_0 : WellScopedChora 5 0 (baseF (var 1)) = true := baseF_wellScoped hv1
  have hBlk_0 : WellScopedChora 5 0 (isBlock1F (var 0)) = true := isBlock1F_wellScoped hv0
  have hLay_0 : WellScopedChora 5 0 (isLayer12LikeF (var 0)) = true :=
    isLayer12LikeF_wellScoped hv0
  have hTag_0 : WellScopedChora 5 0 (taggedCodeF 3 (var 4) (var 3)) = true :=
    taggedCodeF_wellScoped hv4 hv3
  have hRBase_0 : WellScopedChora 6 0 (baseF (var 0)) = true := baseF_wellScoped hv60
  rw [forallF_eval_canon M trPred _ h h1]
  simp only [forallF_eval_canon M trPred _ h1 h2]
  simp only [forallF_eval_canon M trPred _ h2 h3]
  simp only [forallF_eval_canon M trPred _ h3 h4]
  simp only [forallF_eval_canon M trPred _ h4 h5]
  simp only [impF_eval_canon M trPred _ _ h5 hAnt hCons,
    andF_eval_canon M trPred _ _ hAnt hGuard hTag,
    andF_eval_canon M trPred _ _ hGuard hB2 hGuard1,
    andF_eval_canon M trPred _ _ hGuard1 hB1 hGuard2,
    andF_eval_canon M trPred _ _ hGuard2 hBlk hLay,
    iffF_eval_canon M trPred _ _ hCons hTL hTR,
    existsF_eval_canon M trPred _ hTR hTRbody,
    andF_eval_canon M trPred _ _ hTRbody hRBase hRRest,
    andF_eval_canon M trPred _ _ hRRest hRTerm hRRel,
    choraEvalWith_cd_drop M trPred (baseF (var 2)) hB2_0 hB2 _ _ cEnv,
    choraEvalWith_cd_drop M trPred (baseF (var 1)) hB1_0 hB1 _ _ cEnv,
    choraEvalWith_cd_drop M trPred (isBlock1F (var 0)) hBlk_0 hBlk _ _ cEnv,
    choraEvalWith_cd_drop M trPred (isLayer12LikeF (var 0)) hLay_0 hLay _ _ cEnv,
    choraEvalWith_cd_drop M trPred (taggedCodeF 3 (var 4) (var 3)) hTag_0 hTag _ _ cEnv,
    choraEvalWith_cd_drop M trPred (baseF (var 0)) hRBase_0 hRBase _ _ cEnv,
    baseF_eval M trPred (var 2) hB2_0 hv2 _ _ _,
    baseF_eval M trPred (var 1) hB1_0 hv1 _ _ _,
    isBlock1F_eval M trPred (var 0) hv0 hBlk_0 _ _ _,
    isLayer12LikeF_eval M trPred (var 0) hv0 hLay_0 _ _ _,
    taggedCodeF_eval M trPred 3 (var 4) (var 3) hv4 hv3 hTag_0 _ _ _,
    baseF_eval M trPred (var 0) hRBase_0 hv60 _ _ _,
    termSatF_eval M trPred (var 3) (var 2) (var 1) (var 0) hv3 hv2 hv1 hv0 hTL _ _ _,
    termSatF_eval M trPred (var 5) (var 3) (var 0) (var 1) hv65 hv63 hv60 hv61 hRTerm _ _ _,
    thetaF_eval_canon M trPred (var 0) (var 2) hv60 hv62 hRRel _ _ _,
    choraEvalTerm_var_zero, choraEvalTerm_var_succ_auto]
  constructor
  · intro H tc a val E hE hL
    have hspec := H (baseObj M (M.natEmbed tc))
      (baseObj M (M.natEmbed (1 + Nat.pair 3 tc))) (baseObj M a) (baseObj M val) E
      ⟨⟨rfl, rfl, hE, hL⟩, ⟨tc, 1 + Nat.pair 3 tc, rfl, rfl, rfl⟩⟩
    have hconvL : (∃ tcv av vv : M.Carrier,
        baseObj M (M.natEmbed (1 + Nat.pair 3 tc)) = baseObj M tcv ∧
        baseObj M a = baseObj M av ∧
        baseObj M val = baseObj M vv ∧
        ∃ r : HigherObj M.Carrier,
          Rec5Sem M r (M.natEmbed 0) (M.natEmbed 0) tcv av vv E ∧ cEnv 0 r) ↔
        TermSatSem M (cEnv 0) (1 + Nat.pair 3 tc) a val E := by
      constructor
      · rintro ⟨tcv, av, vv, h1, h2, h3, r, hr, hS⟩
        have h1' : tcv = M.natEmbed (1 + Nat.pair 3 tc) := (baseObj_injective M h1).symm
        have h2' : av = a := (baseObj_injective M h2).symm
        have h3' : vv = val := (baseObj_injective M h3).symm
        refine ⟨r, ?_, hS⟩
        simpa [h1', h2', h3'] using hr
      · rintro ⟨r, hr, hS⟩
        exact ⟨M.natEmbed (1 + Nat.pair 3 tc), a, val, rfl, rfl, rfl, r, hr, hS⟩
    rw [hconvL, thetaTermExpanded_iff M (cEnv 0) tc a val E] at hspec
    exact hspec
  · intro H tO tcO aO vO EO hant
    rcases hant with ⟨⟨ha0, hv0, hE1, hL⟩, pv, rv, hY, hY1, hrv⟩
    rcases exists_baseObj_of_zero ha0 with ⟨aC, rfl⟩
    rcases exists_baseObj_of_zero hv0 with ⟨vC, rfl⟩
    subst tO
    subst tcO
    have hconvL : (∃ tcv av vv : M.Carrier,
        baseObj M (M.natEmbed rv) = baseObj M tcv ∧
        baseObj M aC = baseObj M av ∧
        baseObj M vC = baseObj M vv ∧
        ∃ r : HigherObj M.Carrier,
          Rec5Sem M r (M.natEmbed 0) (M.natEmbed 0) tcv av vv EO ∧ cEnv 0 r) ↔
        TermSatSem M (cEnv 0) rv aC vC EO := by
      constructor
      · rintro ⟨tcv, av, vv, h1, h2, h3, r, hr, hS⟩
        have h1' : tcv = M.natEmbed rv := (baseObj_injective M h1).symm
        have h2' : av = aC := (baseObj_injective M h2).symm
        have h3' : vv = vC := (baseObj_injective M h3).symm
        refine ⟨r, ?_, hS⟩
        simpa [h1', h2', h3'] using hr
      · rintro ⟨r, hr, hS⟩
        exact ⟨M.natEmbed rv, aC, vC, rfl, rfl, rfl, r, hr, hS⟩
    rw [hconvL, thetaTermExpanded_iff M (cEnv 0) pv aC vC EO, hrv]
    exact H pv aC vC EO hE1 hL

private theorem fouSatFormNClauseF_eval (M : UniverseModel.{u})
    (trPred : HigherObj M.Carrier → HigherObj M.Carrier → Prop)
    (h : WellScopedChora 0 1 fouSatFormNClauseF = true)
    (x : HigherObj M.Carrier) (cEnv : Fin 1 → MetaClass M.Carrier) :
    ChoraEvalWith M trPred fouSatFormNClauseF h x Fin.elim0 cEnv ↔
      FOUSatFormN M (cEnv 0) := by
  unfold fouSatFormNClauseF at h ⊢
  have h1 := wf_forallF_body h
  have h2 := wf_forallF_body h1
  have h3 := wf_forallF_body h2
  have h4 := wf_forallF_body h3
  have h5 := wf_forallF_body h4
  have h6 := wf_forallF_body h5
  have hAnt := wf_impF_left h6
  have hCons := wf_impF_right h6
  have hEnv := wf_andF_left hAnt
  have hAnt2 := wf_andF_right hAnt
  have hBaseA := wf_andF_left hAnt2
  have hAnt3 := wf_andF_right hAnt2
  have hW := wf_andF_left hAnt3
  have hTag := wf_andF_right hAnt3
  have hTL := wf_iffF_left hCons
  have hTR := wf_iffF_right hCons
  have hv0 : WellScopedChoraTerm 6 (var 0) = true := wellScoped_var (d := 6) (by omega)
  have hv1 : WellScopedChoraTerm 6 (var 1) = true := wellScoped_var (d := 6) (k := 1) (by omega)
  have hv2 : WellScopedChoraTerm 6 (var 2) = true := wellScoped_var (d := 6) (k := 2) (by omega)
  have hv3 : WellScopedChoraTerm 6 (var 3) = true := wellScoped_var (d := 6) (k := 3) (by omega)
  have hv4 : WellScopedChoraTerm 6 (var 4) = true := wellScoped_var (d := 6) (k := 4) (by omega)
  have hv5 : WellScopedChoraTerm 6 (var 5) = true := wellScoped_var (d := 6) (k := 5) (by omega)
  have hEnv0 : WellScopedChora 6 0 (isEnvOfDepthF (var 2) (var 1)) = true :=
    isEnvOfDepthF_wellScoped hv2 hv1
  have hBaseA0 : WellScopedChora 6 0 (baseF (var 3)) = true := baseF_wellScoped hv3
  have hW0 : WellScopedChora 6 0 (wLngnFormF (var 5) (var 1) (var 0)) = true :=
    wLngnFormF_wellScoped hv5 hv1 hv0
  have hTag0 : WellScopedChora 6 0 (taggedCodeF 2 (var 5) (var 4)) = true :=
    taggedCodeF_wellScoped hv5 hv4
  rw [forallF_eval_canon M trPred _ h h1]
  simp only [forallF_eval_canon M trPred _ h1 h2]
  simp only [forallF_eval_canon M trPred _ h2 h3]
  simp only [forallF_eval_canon M trPred _ h3 h4]
  simp only [forallF_eval_canon M trPred _ h4 h5]
  simp only [forallF_eval_canon M trPred _ h5 h6]
  simp only [impF_eval_canon M trPred _ _ h6 hAnt hCons,
    andF_eval_canon M trPred _ _ hAnt hEnv hAnt2,
    andF_eval_canon M trPred _ _ hAnt2 hBaseA hAnt3,
    andF_eval_canon M trPred _ _ hAnt3 hW hTag,
    iffF_eval_canon M trPred _ _ hCons hTL hTR,
    notF_eval_canon M trPred _ hTR hTR,
    choraEvalWith_cd_drop M trPred (isEnvOfDepthF (var 2) (var 1)) hEnv0 hEnv _ _ cEnv,
    choraEvalWith_cd_drop M trPred (baseF (var 3)) hBaseA0 hBaseA _ _ cEnv,
    choraEvalWith_cd_drop M trPred (wLngnFormF (var 5) (var 1) (var 0)) hW0 hW _ _ cEnv,
    choraEvalWith_cd_drop M trPred (taggedCodeF 2 (var 5) (var 4)) hTag0 hTag _ _ cEnv,
    isEnvOfDepthF_eval M trPred (var 2) (var 1) hv2 hv1 hEnv0 _ _ _,
    baseF_eval M trPred (var 3) hBaseA0 hv3 _ _ _,
    wLngnFormF_eval M trPred (var 5) (var 1) (var 0) hv5 hv1 hv0 hW0 _ _ _,
    taggedCodeF_eval M trPred 2 (var 5) (var 4) hv5 hv4 hTag0 _ _ _,
    formSatF_eval M trPred (var 4) (var 3) (var 2) hv4 hv3 hv2 hTL _ _ _,
    formSatF_eval M trPred (var 5) (var 3) (var 2) hv5 hv3 hv2 hTR _ _ _,
    choraEvalTerm_var_zero, choraEvalTerm_var_succ_auto]
  constructor
  · intro H φ d a E hws henv
    have hspec := H (baseObj M (M.natEmbed (lngnAst φ)))
      (baseObj M (M.natEmbed (1 + Nat.pair 2 (lngnAst φ))))
      (baseObj M a) E (baseObj M (M.natEmbed d)) (baseObj M (M.natEmbed φ.len))
      ⟨⟨d, rfl, henv⟩, rfl,
        ⟨lngnAst φ, d, φ.len, rfl, rfl, rfl, φ, hws, rfl, rfl⟩,
        ⟨lngnAst φ, 1 + Nat.pair 2 (lngnAst φ), rfl, rfl, rfl⟩⟩
    have hconvL : (∃ fcv av : M.Carrier,
        baseObj M (M.natEmbed (1 + Nat.pair 2 (lngnAst φ))) = baseObj M fcv ∧
        baseObj M a = baseObj M av ∧
        ∃ r : HigherObj M.Carrier,
          Rec5Sem M r (M.natEmbed 1) (M.natEmbed 0) fcv av (M.natEmbed 0) E ∧ cEnv 0 r) ↔
        FormSatSem M (cEnv 0) (1 + Nat.pair 2 (lngnAst φ)) a E := by
      constructor
      · rintro ⟨fcv, av, hf, ha, r, hr, hS⟩
        have hf' : fcv = M.natEmbed (1 + Nat.pair 2 (lngnAst φ)) :=
          (baseObj_injective M hf).symm
        have ha' : av = a := (baseObj_injective M ha).symm
        refine ⟨r, ?_, hS⟩
        simpa [hf', ha'] using hr
      · rintro ⟨r, hr, hS⟩
        exact ⟨M.natEmbed (1 + Nat.pair 2 (lngnAst φ)), a, rfl, rfl, r, hr, hS⟩
    have hconvR : (∃ fcv av : M.Carrier,
        baseObj M (M.natEmbed (lngnAst φ)) = baseObj M fcv ∧
        baseObj M a = baseObj M av ∧
        ∃ r : HigherObj M.Carrier,
          Rec5Sem M r (M.natEmbed 1) (M.natEmbed 0) fcv av (M.natEmbed 0) E ∧ cEnv 0 r) ↔
        FormSatSem M (cEnv 0) (lngnAst φ) a E := by
      constructor
      · rintro ⟨fcv, av, hf, ha, r, hr, hS⟩
        have hf' : fcv = M.natEmbed (lngnAst φ) := (baseObj_injective M hf).symm
        have ha' : av = a := (baseObj_injective M ha).symm
        refine ⟨r, ?_, hS⟩
        simpa [hf', ha'] using hr
      · rintro ⟨r, hr, hS⟩
        exact ⟨M.natEmbed (lngnAst φ), a, rfl, rfl, r, hr, hS⟩
    rw [hconvL, hconvR] at hspec
    exact hspec
  · intro H φO fcO aO EO dO lO hant
    rcases hant with ⟨⟨dv, hdO, henv⟩, haBase,
      ⟨cv, dw, lv, hφO, hdO2, hlO, φ, hws, hcode, hlen⟩,
      ⟨pv, rv, hpv, hfcO, hrv⟩⟩
    rcases exists_baseObj_of_zero haBase with ⟨aC, rfl⟩
    have hpvc : pv = cv :=
      M.natEmbed_inj (baseObj_injective M (hpv.symm.trans hφO))
    have hdvw : dv = dw :=
      M.natEmbed_inj (baseObj_injective M (hdO.symm.trans hdO2))
    have henv' : IsEnvOfDepthSem M EO dw := by
      simpa [hdvw] using henv
    have hspec := H φ dw aC EO hws henv'
    have hconvL : (∃ fcv av : M.Carrier,
        baseObj M (M.natEmbed rv) = baseObj M fcv ∧
        baseObj M aC = baseObj M av ∧
        ∃ r : HigherObj M.Carrier,
          Rec5Sem M r (M.natEmbed 1) (M.natEmbed 0) fcv av (M.natEmbed 0) EO ∧ cEnv 0 r) ↔
        FormSatSem M (cEnv 0) rv aC EO := by
      constructor
      · rintro ⟨fcv, av, hf, ha, r, hr, hS⟩
        have hf' : fcv = M.natEmbed rv := (baseObj_injective M hf).symm
        have ha' : av = aC := (baseObj_injective M ha).symm
        refine ⟨r, ?_, hS⟩
        simpa [hf', ha'] using hr
      · rintro ⟨r, hr, hS⟩
        exact ⟨M.natEmbed rv, aC, rfl, rfl, r, hr, hS⟩
    have hconvR : (∃ fcv av : M.Carrier,
        baseObj M (M.natEmbed cv) = baseObj M fcv ∧
        baseObj M aC = baseObj M av ∧
        ∃ r : HigherObj M.Carrier,
          Rec5Sem M r (M.natEmbed 1) (M.natEmbed 0) fcv av (M.natEmbed 0) EO ∧ cEnv 0 r) ↔
        FormSatSem M (cEnv 0) cv aC EO := by
      constructor
      · rintro ⟨fcv, av, hf, ha, r, hr, hS⟩
        have hf' : fcv = M.natEmbed cv := (baseObj_injective M hf).symm
        have ha' : av = aC := (baseObj_injective M ha).symm
        refine ⟨r, ?_, hS⟩
        simpa [hf', ha'] using hr
      · rintro ⟨r, hr, hS⟩
        exact ⟨M.natEmbed cv, aC, rfl, rfl, r, hr, hS⟩
    rw [hφO, hfcO]
    rw [hconvL, hconvR]
    simpa [hpvc, hcode, hrv, lngnAst] using hspec

private theorem fouSatFormAtomEClauseF_eval (M : UniverseModel.{u})
    (trPred : HigherObj M.Carrier → HigherObj M.Carrier → Prop)
    (h : WellScopedChora 0 1
      (fouSatFormAtomClauseF 0 (fun v₁ v₂ => .e v₁ v₂)) = true)
    (x : HigherObj M.Carrier) (cEnv : Fin 1 → MetaClass M.Carrier) :
    ChoraEvalWith M trPred
        (fouSatFormAtomClauseF 0 (fun v₁ v₂ => .e v₁ v₂))
        h x Fin.elim0 cEnv ↔ FOUSatFormE M (cEnv 0) := by
  unfold fouSatFormAtomClauseF at h ⊢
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
  have hEnv := wf_andF_left hAnt
  have hRest1 := wf_andF_right hAnt
  have hBA := wf_andF_left hRest1
  have hRest2 := wf_andF_right hRest1
  have hW1 := wf_andF_left hRest2
  have hRest3 := wf_andF_right hRest2
  have hW2 := wf_andF_left hRest3
  have hPair := wf_andF_right hRest3
  have hTL := wf_iffF_left hCons
  have hTR := wf_iffF_right hCons
  have hTRb1 := wf_existsF_body hTR
  have hTRb2 := wf_existsF_body hTRb1
  have hRBase1 := wf_andF_left hTRb2
  have hRRest1 := wf_andF_right hTRb2
  have hRBase0 := wf_andF_left hRRest1
  have hRRest2 := wf_andF_right hRRest1
  have hRT1 := wf_andF_left hRRest2
  have hRRest3 := wf_andF_right hRRest2
  have hRT2 := wf_andF_left hRRest3
  have hRRel := wf_andF_right hRRest3
  have hv0 : WellScopedChoraTerm 8 (var 0) = true := wellScoped_var (d := 8) (by omega)
  have hv1 : WellScopedChoraTerm 8 (var 1) = true := wellScoped_var (d := 8) (k := 1) (by omega)
  have hv2 : WellScopedChoraTerm 8 (var 2) = true := wellScoped_var (d := 8) (k := 2) (by omega)
  have hv3 : WellScopedChoraTerm 8 (var 3) = true := wellScoped_var (d := 8) (k := 3) (by omega)
  have hv4 : WellScopedChoraTerm 8 (var 4) = true := wellScoped_var (d := 8) (k := 4) (by omega)
  have hv5 : WellScopedChoraTerm 8 (var 5) = true := wellScoped_var (d := 8) (k := 5) (by omega)
  have hv6 : WellScopedChoraTerm 8 (var 6) = true := wellScoped_var (d := 8) (k := 6) (by omega)
  have hv7 : WellScopedChoraTerm 8 (var 7) = true := wellScoped_var (d := 8) (k := 7) (by omega)
  have hv10_0 : WellScopedChoraTerm 10 (var 0) = true :=
    wellScoped_var (d := 10) (by omega)
  have hv10_1 : WellScopedChoraTerm 10 (var 1) = true :=
    wellScoped_var (d := 10) (k := 1) (by omega)
  have hv10_5 : WellScopedChoraTerm 10 (var 5) = true :=
    wellScoped_var (d := 10) (k := 5) (by omega)
  have hv10_6 : WellScopedChoraTerm 10 (var 6) = true :=
    wellScoped_var (d := 10) (k := 6) (by omega)
  have hv10_8 : WellScopedChoraTerm 10 (var 8) = true :=
    wellScoped_var (d := 10) (k := 8) (by omega)
  have hv10_9 : WellScopedChoraTerm 10 (var 9) = true :=
    wellScoped_var (d := 10) (k := 9) (by omega)
  have hEnv0 : WellScopedChora 8 0 (isEnvOfDepthF (var 3) (var 2)) = true :=
    isEnvOfDepthF_wellScoped hv3 hv2
  have hBA0 : WellScopedChora 8 0 (baseF (var 4)) = true := baseF_wellScoped hv4
  have hW10 : WellScopedChora 8 0 (wLngnTermF (var 7) (var 2) (var 1)) = true :=
    wLngnTermF_wellScoped hv7 hv2 hv1
  have hW20 : WellScopedChora 8 0 (wLngnTermF (var 6) (var 2) (var 0)) = true :=
    wLngnTermF_wellScoped hv6 hv2 hv0
  have hPair0 : WellScopedChora 8 0
      (lngnPairCodeF 0 (var 7) (var 6) (var 5)) = true :=
    lngnPairCodeF_wellScoped' 0 hv7 hv6 hv5
  have hRBase1_0 : WellScopedChora 10 0 (baseF (var 1)) = true :=
    baseF_wellScoped hv10_1
  have hRBase0_0 : WellScopedChora 10 0 (baseF (var 0)) = true :=
    baseF_wellScoped hv10_0
  rw [forallF_eval_canon M trPred _ h h1]
  simp only [forallF_eval_canon M trPred _ h1 h2]
  simp only [forallF_eval_canon M trPred _ h2 h3]
  simp only [forallF_eval_canon M trPred _ h3 h4]
  simp only [forallF_eval_canon M trPred _ h4 h5]
  simp only [forallF_eval_canon M trPred _ h5 h6]
  simp only [forallF_eval_canon M trPred _ h6 h7]
  simp only [forallF_eval_canon M trPred _ h7 h8]
  simp only [impF_eval_canon M trPred _ _ h8 hAnt hCons,
    andF_eval_canon M trPred _ _ hAnt hEnv hRest1,
    andF_eval_canon M trPred _ _ hRest1 hBA hRest2,
    andF_eval_canon M trPred _ _ hRest2 hW1 hRest3,
    andF_eval_canon M trPred _ _ hRest3 hW2 hPair,
    iffF_eval_canon M trPred _ _ hCons hTL hTR,
    existsF_eval_canon M trPred _ hTR hTRb1,
    existsF_eval_canon M trPred _ hTRb1 hTRb2,
    andF_eval_canon M trPred _ _ hTRb2 hRBase1 hRRest1,
    andF_eval_canon M trPred _ _ hRRest1 hRBase0 hRRest2,
    andF_eval_canon M trPred _ _ hRRest2 hRT1 hRRest3,
    andF_eval_canon M trPred _ _ hRRest3 hRT2 hRRel,
    choraEvalWith_cd_drop M trPred (isEnvOfDepthF (var 3) (var 2)) hEnv0 hEnv _ _ cEnv,
    choraEvalWith_cd_drop M trPred (baseF (var 4)) hBA0 hBA _ _ cEnv,
    choraEvalWith_cd_drop M trPred (wLngnTermF (var 7) (var 2) (var 1)) hW10 hW1 _ _ cEnv,
    choraEvalWith_cd_drop M trPred (wLngnTermF (var 6) (var 2) (var 0)) hW20 hW2 _ _ cEnv,
    choraEvalWith_cd_drop M trPred (lngnPairCodeF 0 (var 7) (var 6) (var 5)) hPair0 hPair _ _ cEnv,
    choraEvalWith_cd_drop M trPred (baseF (var 1)) hRBase1_0 hRBase1 _ _ cEnv,
    choraEvalWith_cd_drop M trPred (baseF (var 0)) hRBase0_0 hRBase0 _ _ cEnv,
    isEnvOfDepthF_eval M trPred (var 3) (var 2) hv3 hv2 hEnv0 _ _ _,
    baseF_eval M trPred (var 4) hBA0 hv4 _ _ _,
    wLngnTermF_eval M trPred (var 7) (var 2) (var 1) hv7 hv2 hv1 hW10 _ _ _,
    wLngnTermF_eval M trPred (var 6) (var 2) (var 0) hv6 hv2 hv0 hW20 _ _ _,
    lngnPairCodeF_eval' M trPred 0 (var 7) (var 6) (var 5) hv7 hv6 hv5 hPair0 _ _ _,
    formSatF_eval M trPred (var 5) (var 4) (var 3) hv5 hv4 hv3 hTL _ _ _,
    baseF_eval M trPred (var 1) hRBase1_0 hv10_1 _ _ _,
    baseF_eval M trPred (var 0) hRBase0_0 hv10_0 _ _ _,
    termSatF_eval M trPred (var 9) (var 6) (var 1) (var 5) hv10_9 hv10_6 hv10_1 hv10_5 hRT1 _ _ _,
    termSatF_eval M trPred (var 8) (var 6) (var 0) (var 5) hv10_8 hv10_6 hv10_0 hv10_5 hRT2 _ _ _,
    eqF_eval_canon M trPred (var 1) (var 0) hv10_1 hv10_0 hRRel _ _ _,
    choraEvalTerm_var_zero, choraEvalTerm_var_succ_auto]
  constructor
  · intro H t1 t2 d a E hws1 hws2 henv
    have hspec := H (baseObj M (M.natEmbed (lngnAstTerm t1)))
      (baseObj M (M.natEmbed (lngnAstTerm t2)))
      (baseObj M (M.natEmbed (1 + Nat.pair 0
        (Nat.pair (lngnAstTerm t1) (lngnAstTerm t2)))))
      (baseObj M a) E (baseObj M (M.natEmbed d))
      (baseObj M (M.natEmbed (encodeTerm t1).length))
      (baseObj M (M.natEmbed (encodeTerm t2).length))
      ⟨⟨d, rfl, henv⟩, rfl,
        ⟨lngnAstTerm t1, d, (encodeTerm t1).length, rfl, rfl, rfl,
          t1, hws1, rfl, rfl⟩,
        ⟨lngnAstTerm t2, d, (encodeTerm t2).length, rfl, rfl, rfl,
          t2, hws2, rfl, rfl⟩,
        ⟨lngnAstTerm t1, lngnAstTerm t2,
          1 + Nat.pair 0 (Nat.pair (lngnAstTerm t1) (lngnAstTerm t2)),
          rfl, rfl, rfl, rfl⟩⟩
    have hconvL := expandedFormSat_iff M (cEnv 0)
      (1 + Nat.pair 0 (Nat.pair (lngnAstTerm t1) (lngnAstTerm t2))) a E
    have hconvR := expandedTermPairExists_iff M (cEnv 0)
      (lngnAstTerm t1) (lngnAstTerm t2) a E
    rw [hconvL, hconvR] at hspec
    exact hspec
  · intro H t1O t2O fcO aO EO dO l1O l2O hant
    rcases hant with ⟨⟨dv, hdO, henv⟩, haBase,
      ⟨c1, d1, l1, ht1O, hd1, hl1, t1, hws1, hc1, hlen1⟩,
      ⟨c2, d2, l2, ht2O, hd2, hl2, t2, hws2, hc2, hlen2⟩,
      ⟨av, bv, rv, ht1av, ht2bv, hfc, hrv⟩⟩
    rcases exists_baseObj_of_zero haBase with ⟨aC, rfl⟩
    have hc1av : c1 = av :=
      M.natEmbed_inj (baseObj_injective M (ht1O.symm.trans ht1av))
    have hc2bv : c2 = bv :=
      M.natEmbed_inj (baseObj_injective M (ht2O.symm.trans ht2bv))
    have hd1eq : d1 = dv :=
      M.natEmbed_inj (baseObj_injective M (hd1.symm.trans hdO))
    have hd2eq : d2 = dv :=
      M.natEmbed_inj (baseObj_injective M (hd2.symm.trans hdO))
    have hws1dv : WellScopedTerm dv t1 = true := by
      simpa [hd1eq] using hws1
    have hws2dv : WellScopedTerm dv t2 = true := by
      simpa [hd2eq] using hws2
    have hspec := H t1 t2 dv aC EO hws1dv hws2dv henv
    subst t1O
    subst t2O
    subst fcO
    have hconvL := expandedFormSat_iff M (cEnv 0) rv aC EO
    have hconvR := expandedTermPairExists_iff M (cEnv 0) c1 c2 aC EO
    rw [hconvL, hconvR]
    have hcodefc : rv = lngnAst (.e t1 t2) := by
      rw [hrv, ← hc1av, ← hc2bv, hc1, hc2]
      rfl
    simpa [hcodefc, hc1, hc2] using hspec

private theorem fouSatFormAtomMClauseF_eval (M : UniverseModel.{u})
    (trPred : HigherObj M.Carrier → HigherObj M.Carrier → Prop)
    (h : WellScopedChora 0 1
      (fouSatFormAtomClauseF 1 (fun v₁ v₂ => .m v₁ v₂)) = true)
    (x : HigherObj M.Carrier) (cEnv : Fin 1 → MetaClass M.Carrier) :
    ChoraEvalWith M trPred
        (fouSatFormAtomClauseF 1 (fun v₁ v₂ => .m v₁ v₂))
        h x Fin.elim0 cEnv ↔ FOUSatFormM M (cEnv 0) := by
  unfold fouSatFormAtomClauseF at h ⊢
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
  have hEnv := wf_andF_left hAnt
  have hRest1 := wf_andF_right hAnt
  have hBA := wf_andF_left hRest1
  have hRest2 := wf_andF_right hRest1
  have hW1 := wf_andF_left hRest2
  have hRest3 := wf_andF_right hRest2
  have hW2 := wf_andF_left hRest3
  have hPair := wf_andF_right hRest3
  have hTL := wf_iffF_left hCons
  have hTR := wf_iffF_right hCons
  have hTRb1 := wf_existsF_body hTR
  have hTRb2 := wf_existsF_body hTRb1
  have hRBase1 := wf_andF_left hTRb2
  have hRRest1 := wf_andF_right hTRb2
  have hRBase0 := wf_andF_left hRRest1
  have hRRest2 := wf_andF_right hRRest1
  have hRT1 := wf_andF_left hRRest2
  have hRRest3 := wf_andF_right hRRest2
  have hRT2 := wf_andF_left hRRest3
  have hRRel := wf_andF_right hRRest3
  have hv0 : WellScopedChoraTerm 8 (var 0) = true := wellScoped_var (d := 8) (by omega)
  have hv1 : WellScopedChoraTerm 8 (var 1) = true := wellScoped_var (d := 8) (k := 1) (by omega)
  have hv2 : WellScopedChoraTerm 8 (var 2) = true := wellScoped_var (d := 8) (k := 2) (by omega)
  have hv3 : WellScopedChoraTerm 8 (var 3) = true := wellScoped_var (d := 8) (k := 3) (by omega)
  have hv4 : WellScopedChoraTerm 8 (var 4) = true := wellScoped_var (d := 8) (k := 4) (by omega)
  have hv5 : WellScopedChoraTerm 8 (var 5) = true := wellScoped_var (d := 8) (k := 5) (by omega)
  have hv6 : WellScopedChoraTerm 8 (var 6) = true := wellScoped_var (d := 8) (k := 6) (by omega)
  have hv7 : WellScopedChoraTerm 8 (var 7) = true := wellScoped_var (d := 8) (k := 7) (by omega)
  have hv10_0 : WellScopedChoraTerm 10 (var 0) = true :=
    wellScoped_var (d := 10) (by omega)
  have hv10_1 : WellScopedChoraTerm 10 (var 1) = true :=
    wellScoped_var (d := 10) (k := 1) (by omega)
  have hv10_5 : WellScopedChoraTerm 10 (var 5) = true :=
    wellScoped_var (d := 10) (k := 5) (by omega)
  have hv10_6 : WellScopedChoraTerm 10 (var 6) = true :=
    wellScoped_var (d := 10) (k := 6) (by omega)
  have hv10_8 : WellScopedChoraTerm 10 (var 8) = true :=
    wellScoped_var (d := 10) (k := 8) (by omega)
  have hv10_9 : WellScopedChoraTerm 10 (var 9) = true :=
    wellScoped_var (d := 10) (k := 9) (by omega)
  have hEnv0 : WellScopedChora 8 0 (isEnvOfDepthF (var 3) (var 2)) = true :=
    isEnvOfDepthF_wellScoped hv3 hv2
  have hBA0 : WellScopedChora 8 0 (baseF (var 4)) = true := baseF_wellScoped hv4
  have hW10 : WellScopedChora 8 0 (wLngnTermF (var 7) (var 2) (var 1)) = true :=
    wLngnTermF_wellScoped hv7 hv2 hv1
  have hW20 : WellScopedChora 8 0 (wLngnTermF (var 6) (var 2) (var 0)) = true :=
    wLngnTermF_wellScoped hv6 hv2 hv0
  have hPair0 : WellScopedChora 8 0
      (lngnPairCodeF 1 (var 7) (var 6) (var 5)) = true :=
    lngnPairCodeF_wellScoped' 0 hv7 hv6 hv5
  have hRBase1_0 : WellScopedChora 10 0 (baseF (var 1)) = true :=
    baseF_wellScoped hv10_1
  have hRBase0_0 : WellScopedChora 10 0 (baseF (var 0)) = true :=
    baseF_wellScoped hv10_0
  rw [forallF_eval_canon M trPred _ h h1]
  simp only [forallF_eval_canon M trPred _ h1 h2]
  simp only [forallF_eval_canon M trPred _ h2 h3]
  simp only [forallF_eval_canon M trPred _ h3 h4]
  simp only [forallF_eval_canon M trPred _ h4 h5]
  simp only [forallF_eval_canon M trPred _ h5 h6]
  simp only [forallF_eval_canon M trPred _ h6 h7]
  simp only [forallF_eval_canon M trPred _ h7 h8]
  simp only [impF_eval_canon M trPred _ _ h8 hAnt hCons,
    andF_eval_canon M trPred _ _ hAnt hEnv hRest1,
    andF_eval_canon M trPred _ _ hRest1 hBA hRest2,
    andF_eval_canon M trPred _ _ hRest2 hW1 hRest3,
    andF_eval_canon M trPred _ _ hRest3 hW2 hPair,
    iffF_eval_canon M trPred _ _ hCons hTL hTR,
    existsF_eval_canon M trPred _ hTR hTRb1,
    existsF_eval_canon M trPred _ hTRb1 hTRb2,
    andF_eval_canon M trPred _ _ hTRb2 hRBase1 hRRest1,
    andF_eval_canon M trPred _ _ hRRest1 hRBase0 hRRest2,
    andF_eval_canon M trPred _ _ hRRest2 hRT1 hRRest3,
    andF_eval_canon M trPred _ _ hRRest3 hRT2 hRRel,
    choraEvalWith_cd_drop M trPred (isEnvOfDepthF (var 3) (var 2)) hEnv0 hEnv _ _ cEnv,
    choraEvalWith_cd_drop M trPred (baseF (var 4)) hBA0 hBA _ _ cEnv,
    choraEvalWith_cd_drop M trPred (wLngnTermF (var 7) (var 2) (var 1)) hW10 hW1 _ _ cEnv,
    choraEvalWith_cd_drop M trPred (wLngnTermF (var 6) (var 2) (var 0)) hW20 hW2 _ _ cEnv,
    choraEvalWith_cd_drop M trPred (lngnPairCodeF 1 (var 7) (var 6) (var 5)) hPair0 hPair _ _ cEnv,
    choraEvalWith_cd_drop M trPred (baseF (var 1)) hRBase1_0 hRBase1 _ _ cEnv,
    choraEvalWith_cd_drop M trPred (baseF (var 0)) hRBase0_0 hRBase0 _ _ cEnv,
    isEnvOfDepthF_eval M trPred (var 3) (var 2) hv3 hv2 hEnv0 _ _ _,
    baseF_eval M trPred (var 4) hBA0 hv4 _ _ _,
    wLngnTermF_eval M trPred (var 7) (var 2) (var 1) hv7 hv2 hv1 hW10 _ _ _,
    wLngnTermF_eval M trPred (var 6) (var 2) (var 0) hv6 hv2 hv0 hW20 _ _ _,
    lngnPairCodeF_eval' M trPred 1 (var 7) (var 6) (var 5) hv7 hv6 hv5 hPair0 _ _ _,
    formSatF_eval M trPred (var 5) (var 4) (var 3) hv5 hv4 hv3 hTL _ _ _,
    baseF_eval M trPred (var 1) hRBase1_0 hv10_1 _ _ _,
    baseF_eval M trPred (var 0) hRBase0_0 hv10_0 _ _ _,
    termSatF_eval M trPred (var 9) (var 6) (var 1) (var 5) hv10_9 hv10_6 hv10_1 hv10_5 hRT1 _ _ _,
    termSatF_eval M trPred (var 8) (var 6) (var 0) (var 5) hv10_8 hv10_6 hv10_0 hv10_5 hRT2 _ _ _,
    memF_eval_canon M trPred (var 1) (var 0) hv10_1 hv10_0 hRRel _ _ _,
    choraEvalTerm_var_zero, choraEvalTerm_var_succ_auto]
  constructor
  · intro H t1 t2 d a E hws1 hws2 henv
    have hspec := H (baseObj M (M.natEmbed (lngnAstTerm t1)))
      (baseObj M (M.natEmbed (lngnAstTerm t2)))
      (baseObj M (M.natEmbed (1 + Nat.pair 1
        (Nat.pair (lngnAstTerm t1) (lngnAstTerm t2)))))
      (baseObj M a) E (baseObj M (M.natEmbed d))
      (baseObj M (M.natEmbed (encodeTerm t1).length))
      (baseObj M (M.natEmbed (encodeTerm t2).length))
      ⟨⟨d, rfl, henv⟩, rfl,
        ⟨lngnAstTerm t1, d, (encodeTerm t1).length, rfl, rfl, rfl,
          t1, hws1, rfl, rfl⟩,
        ⟨lngnAstTerm t2, d, (encodeTerm t2).length, rfl, rfl, rfl,
          t2, hws2, rfl, rfl⟩,
        ⟨lngnAstTerm t1, lngnAstTerm t2,
          1 + Nat.pair 1 (Nat.pair (lngnAstTerm t1) (lngnAstTerm t2)),
          rfl, rfl, rfl, rfl⟩⟩
    have hconvL := expandedFormSat_iff M (cEnv 0)
      (1 + Nat.pair 1 (Nat.pair (lngnAstTerm t1) (lngnAstTerm t2))) a E
    have hconvR := expandedTermPairMem_iff M (cEnv 0)
      (lngnAstTerm t1) (lngnAstTerm t2) a E
    rw [hconvL, hconvR] at hspec
    exact hspec
  · intro H t1O t2O fcO aO EO dO l1O l2O hant
    rcases hant with ⟨⟨dv, hdO, henv⟩, haBase,
      ⟨c1, d1, l1, ht1O, hd1, hl1, t1, hws1, hc1, hlen1⟩,
      ⟨c2, d2, l2, ht2O, hd2, hl2, t2, hws2, hc2, hlen2⟩,
      ⟨av, bv, rv, ht1av, ht2bv, hfc, hrv⟩⟩
    rcases exists_baseObj_of_zero haBase with ⟨aC, rfl⟩
    have hc1av : c1 = av :=
      M.natEmbed_inj (baseObj_injective M (ht1O.symm.trans ht1av))
    have hc2bv : c2 = bv :=
      M.natEmbed_inj (baseObj_injective M (ht2O.symm.trans ht2bv))
    have hd1eq : d1 = dv :=
      M.natEmbed_inj (baseObj_injective M (hd1.symm.trans hdO))
    have hd2eq : d2 = dv :=
      M.natEmbed_inj (baseObj_injective M (hd2.symm.trans hdO))
    have hws1dv : WellScopedTerm dv t1 = true := by
      simpa [hd1eq] using hws1
    have hws2dv : WellScopedTerm dv t2 = true := by
      simpa [hd2eq] using hws2
    have hspec := H t1 t2 dv aC EO hws1dv hws2dv henv
    subst t1O
    subst t2O
    subst fcO
    have hconvL := expandedFormSat_iff M (cEnv 0) rv aC EO
    have hconvR := expandedTermPairMem_iff M (cEnv 0) c1 c2 aC EO
    rw [hconvL, hconvR]
    have hcodefc : rv = lngnAst (.m t1 t2) := by
      rw [hrv, ← hc1av, ← hc2bv, hc1, hc2]
      rfl
    simpa [hcodefc, hc1, hc2] using hspec

private theorem fouSatFormCClauseF_eval (M : UniverseModel.{u})
    (trPred : HigherObj M.Carrier → HigherObj M.Carrier → Prop)
    (h : WellScopedChora 0 1 fouSatFormCClauseF = true)
    (x : HigherObj M.Carrier) (cEnv : Fin 1 → MetaClass M.Carrier) :
    ChoraEvalWith M trPred fouSatFormCClauseF h x Fin.elim0 cEnv ↔
      FOUSatFormC M (cEnv 0) := by
  unfold fouSatFormCClauseF at h ⊢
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
  have hEnv := wf_andF_left hAnt
  have hRest1 := wf_andF_right hAnt
  have hBA := wf_andF_left hRest1
  have hRest2 := wf_andF_right hRest1
  have hW1 := wf_andF_left hRest2
  have hRest3 := wf_andF_right hRest2
  have hW2 := wf_andF_left hRest3
  have hPair := wf_andF_right hRest3
  have hTL := wf_iffF_left hCons
  have hTR := wf_iffF_right hCons
  have hTR1 := wf_andF_left hTR
  have hTR2 := wf_andF_right hTR
  have hv0 : WellScopedChoraTerm 8 (var 0) = true := wellScoped_var (d := 8) (by omega)
  have hv1 : WellScopedChoraTerm 8 (var 1) = true := wellScoped_var (d := 8) (k := 1) (by omega)
  have hv2 : WellScopedChoraTerm 8 (var 2) = true := wellScoped_var (d := 8) (k := 2) (by omega)
  have hv3 : WellScopedChoraTerm 8 (var 3) = true := wellScoped_var (d := 8) (k := 3) (by omega)
  have hv4 : WellScopedChoraTerm 8 (var 4) = true := wellScoped_var (d := 8) (k := 4) (by omega)
  have hv5 : WellScopedChoraTerm 8 (var 5) = true := wellScoped_var (d := 8) (k := 5) (by omega)
  have hv6 : WellScopedChoraTerm 8 (var 6) = true := wellScoped_var (d := 8) (k := 6) (by omega)
  have hv7 : WellScopedChoraTerm 8 (var 7) = true := wellScoped_var (d := 8) (k := 7) (by omega)
  have hEnv0 : WellScopedChora 8 0 (isEnvOfDepthF (var 3) (var 2)) = true :=
    isEnvOfDepthF_wellScoped hv3 hv2
  have hBA0 : WellScopedChora 8 0 (baseF (var 4)) = true := baseF_wellScoped hv4
  have hW10 : WellScopedChora 8 0 (wLngnFormF (var 7) (var 2) (var 1)) = true :=
    wLngnFormF_wellScoped hv7 hv2 hv1
  have hW20 : WellScopedChora 8 0 (wLngnFormF (var 6) (var 2) (var 0)) = true :=
    wLngnFormF_wellScoped hv6 hv2 hv0
  have hPair0 : WellScopedChora 8 0
      (lngnPairCodeF 3 (var 7) (var 6) (var 5)) = true :=
    lngnPairCodeF_wellScoped' 3 hv7 hv6 hv5
  rw [forallF_eval_canon M trPred _ h h1]
  simp only [forallF_eval_canon M trPred _ h1 h2]
  simp only [forallF_eval_canon M trPred _ h2 h3]
  simp only [forallF_eval_canon M trPred _ h3 h4]
  simp only [forallF_eval_canon M trPred _ h4 h5]
  simp only [forallF_eval_canon M trPred _ h5 h6]
  simp only [forallF_eval_canon M trPred _ h6 h7]
  simp only [forallF_eval_canon M trPred _ h7 h8]
  simp only [impF_eval_canon M trPred _ _ h8 hAnt hCons,
    andF_eval_canon M trPred _ _ hAnt hEnv hRest1,
    andF_eval_canon M trPred _ _ hRest1 hBA hRest2,
    andF_eval_canon M trPred _ _ hRest2 hW1 hRest3,
    andF_eval_canon M trPred _ _ hRest3 hW2 hPair,
    iffF_eval_canon M trPred _ _ hCons hTL hTR,
    andF_eval_canon M trPred _ _ hTR hTR1 hTR2,
    choraEvalWith_cd_drop M trPred (isEnvOfDepthF (var 3) (var 2)) hEnv0 hEnv _ _ cEnv,
    choraEvalWith_cd_drop M trPred (baseF (var 4)) hBA0 hBA _ _ cEnv,
    choraEvalWith_cd_drop M trPred (wLngnFormF (var 7) (var 2) (var 1)) hW10 hW1 _ _ cEnv,
    choraEvalWith_cd_drop M trPred (wLngnFormF (var 6) (var 2) (var 0)) hW20 hW2 _ _ cEnv,
    choraEvalWith_cd_drop M trPred (lngnPairCodeF 3 (var 7) (var 6) (var 5)) hPair0 hPair _ _ cEnv,
    isEnvOfDepthF_eval M trPred (var 3) (var 2) hv3 hv2 hEnv0 _ _ _,
    baseF_eval M trPred (var 4) hBA0 hv4 _ _ _,
    wLngnFormF_eval M trPred (var 7) (var 2) (var 1) hv7 hv2 hv1 hW10 _ _ _,
    wLngnFormF_eval M trPred (var 6) (var 2) (var 0) hv6 hv2 hv0 hW20 _ _ _,
    lngnPairCodeF_eval' M trPred 3 (var 7) (var 6) (var 5) hv7 hv6 hv5 hPair0 _ _ _,
    formSatF_eval M trPred (var 5) (var 4) (var 3) hv5 hv4 hv3 hTL _ _ _,
    formSatF_eval M trPred (var 7) (var 4) (var 3) hv7 hv4 hv3 hTR1 _ _ _,
    formSatF_eval M trPred (var 6) (var 4) (var 3) hv6 hv4 hv3 hTR2 _ _ _,
    choraEvalTerm_var_zero, choraEvalTerm_var_succ_auto]
  constructor
  · intro H φ ψ d a E hws1 hws2 henv
    have hspec := H (baseObj M (M.natEmbed (lngnAst φ)))
      (baseObj M (M.natEmbed (lngnAst ψ)))
      (baseObj M (M.natEmbed (1 + Nat.pair 3 (Nat.pair (lngnAst φ) (lngnAst ψ)))))
      (baseObj M a) E (baseObj M (M.natEmbed d))
      (baseObj M (M.natEmbed φ.len)) (baseObj M (M.natEmbed ψ.len))
      ⟨⟨d, rfl, henv⟩, rfl,
        ⟨lngnAst φ, d, φ.len, rfl, rfl, rfl, φ, hws1, rfl, rfl⟩,
        ⟨lngnAst ψ, d, ψ.len, rfl, rfl, rfl, ψ, hws2, rfl, rfl⟩,
        ⟨lngnAst φ, lngnAst ψ,
          1 + Nat.pair 3 (Nat.pair (lngnAst φ) (lngnAst ψ)), rfl, rfl, rfl, rfl⟩⟩
    have hconvL := expandedFormSat_iff M (cEnv 0)
      (1 + Nat.pair 3 (Nat.pair (lngnAst φ) (lngnAst ψ))) a E
    have hconv1 := expandedFormSat_iff M (cEnv 0) (lngnAst φ) a E
    have hconv2 := expandedFormSat_iff M (cEnv 0) (lngnAst ψ) a E
    rw [hconvL, hconv1, hconv2] at hspec
    exact hspec
  · intro H φO ψO fcO aO EO dO l1O l2O hant
    rcases hant with ⟨⟨dv, hdO, henv⟩, haBase,
      ⟨c1, d1, l1, hφO, hd1, hl1, φ, hws1, hc1, hlen1⟩,
      ⟨c2, d2, l2, hψO, hd2, hl2, ψ, hws2, hc2, hlen2⟩,
      ⟨av, bv, rv, hφav, hψbv, hfc, hrv⟩⟩
    rcases exists_baseObj_of_zero haBase with ⟨aC, rfl⟩
    have hc1av : c1 = av :=
      M.natEmbed_inj (baseObj_injective M (hφO.symm.trans hφav))
    have hc2bv : c2 = bv :=
      M.natEmbed_inj (baseObj_injective M (hψO.symm.trans hψbv))
    have hd1eq : d1 = dv :=
      M.natEmbed_inj (baseObj_injective M (hd1.symm.trans hdO))
    have hd2eq : d2 = dv :=
      M.natEmbed_inj (baseObj_injective M (hd2.symm.trans hdO))
    have hws1dv : WellScoped dv φ = true := by simpa [hd1eq] using hws1
    have hws2dv : WellScoped dv ψ = true := by simpa [hd2eq] using hws2
    have hspec := H φ ψ dv aC EO hws1dv hws2dv henv
    subst φO
    subst ψO
    subst fcO
    have hconvL := expandedFormSat_iff M (cEnv 0) rv aC EO
    have hconv1 := expandedFormSat_iff M (cEnv 0) c1 aC EO
    have hconv2 := expandedFormSat_iff M (cEnv 0) c2 aC EO
    rw [hconvL, hconv1, hconv2]
    have hcodefc : rv = lngnAst (.c φ ψ) := by
      rw [hrv, ← hc1av, ← hc2bv, hc1, hc2]
      rfl
    simpa [hcodefc, hc1, hc2] using hspec

private theorem fouSatFormQClauseF_eval (M : UniverseModel.{u})
    (trPred : HigherObj M.Carrier → HigherObj M.Carrier → Prop)
    (h : WellScopedChora 0 1 fouSatFormQClauseF = true)
    (x : HigherObj M.Carrier) (cEnv : Fin 1 → MetaClass M.Carrier) :
    ChoraEvalWith M trPred fouSatFormQClauseF h x Fin.elim0 cEnv ↔
      FOUSatFormQ M (cEnv 0) := by
  unfold fouSatFormQClauseF at h ⊢
  have h1 := wf_forallF_body h
  have h2 := wf_forallF_body h1
  have h3 := wf_forallF_body h2
  have h4 := wf_forallF_body h3
  have h5 := wf_forallF_body h4
  have h6 := wf_forallF_body h5
  have h7 := wf_forallF_body h6
  have hAnt := wf_impF_left h7
  have hCons := wf_impF_right h7
  have hEnv := wf_andF_left hAnt
  have hRest1 := wf_andF_right hAnt
  have hBA := wf_andF_left hRest1
  have hRest2 := wf_andF_right hRest1
  have hSucc := wf_andF_left hRest2
  have hRest3 := wf_andF_right hRest2
  have hW := wf_andF_left hRest3
  have hTag := wf_andF_right hRest3
  have hTL := wf_iffF_left hCons
  have hTR := wf_iffF_right hCons
  have hTRb1 := wf_existsF_body hTR
  have hTRb2 := wf_existsF_body hTRb1
  have hRBase := wf_andF_left hTRb2
  have hRr1 := wf_andF_right hTRb2
  have hRBlk := wf_andF_left hRr1
  have hRr2 := wf_andF_right hRr1
  have hRLay := wf_andF_left hRr2
  have hRr3 := wf_andF_right hRr2
  have hRPush := wf_andF_left hRr3
  have hRForm := wf_andF_right hRr3
  have hv0 : WellScopedChoraTerm 7 (var 0) = true := wellScoped_var (d := 7) (by omega)
  have hv1 : WellScopedChoraTerm 7 (var 1) = true := wellScoped_var (d := 7) (k := 1) (by omega)
  have hv2 : WellScopedChoraTerm 7 (var 2) = true := wellScoped_var (d := 7) (k := 2) (by omega)
  have hv3 : WellScopedChoraTerm 7 (var 3) = true := wellScoped_var (d := 7) (k := 3) (by omega)
  have hv4 : WellScopedChoraTerm 7 (var 4) = true := wellScoped_var (d := 7) (k := 4) (by omega)
  have hv5 : WellScopedChoraTerm 7 (var 5) = true := wellScoped_var (d := 7) (k := 5) (by omega)
  have hv6 : WellScopedChoraTerm 7 (var 6) = true := wellScoped_var (d := 7) (k := 6) (by omega)
  have hv90 : WellScopedChoraTerm 9 (var 0) = true := wellScoped_var (d := 9) (by omega)
  have hv91 : WellScopedChoraTerm 9 (var 1) = true := wellScoped_var (d := 9) (k := 1) (by omega)
  have hv95 : WellScopedChoraTerm 9 (var 5) = true := wellScoped_var (d := 9) (k := 5) (by omega)
  have hv96 : WellScopedChoraTerm 9 (var 6) = true := wellScoped_var (d := 9) (k := 6) (by omega)
  have hv98 : WellScopedChoraTerm 9 (var 8) = true := wellScoped_var (d := 9) (k := 8) (by omega)
  have hEnv0 : WellScopedChora 7 0 (isEnvOfDepthF (var 3) (var 2)) = true :=
    isEnvOfDepthF_wellScoped hv3 hv2
  have hBA0 : WellScopedChora 7 0 (baseF (var 4)) = true := baseF_wellScoped hv4
  have hSucc0 : WellScopedChora 7 0 (succF (var 2) (var 1)) = true :=
    succF_wellScoped hv2 hv1
  have hW0 : WellScopedChora 7 0 (wLngnFormF (var 6) (var 1) (var 0)) = true :=
    wLngnFormF_wellScoped hv6 hv1 hv0
  have hTag0 : WellScopedChora 7 0 (taggedCodeF 4 (var 6) (var 5)) = true :=
    taggedCodeF_wellScoped hv6 hv5
  have hRBase0 : WellScopedChora 9 0 (baseF (var 1)) = true := baseF_wellScoped hv91
  have hRBlk0 : WellScopedChora 9 0 (isBlock1F (var 0)) = true := isBlock1F_wellScoped hv90
  have hRLay0 : WellScopedChora 9 0 (isLayer12LikeF (var 0)) = true :=
    isLayer12LikeF_wellScoped hv90
  have hRPush0 : WellScopedChora 9 0 (envPushF (var 5) (var 1) (var 0)) = true :=
    envPushF_wellScoped hv95 hv91 hv90
  rw [forallF_eval_canon M trPred _ h h1]
  simp only [forallF_eval_canon M trPred _ h1 h2]
  simp only [forallF_eval_canon M trPred _ h2 h3]
  simp only [forallF_eval_canon M trPred _ h3 h4]
  simp only [forallF_eval_canon M trPred _ h4 h5]
  simp only [forallF_eval_canon M trPred _ h5 h6]
  simp only [forallF_eval_canon M trPred _ h6 h7]
  simp only [impF_eval_canon M trPred _ _ h7 hAnt hCons,
    andF_eval_canon M trPred _ _ hAnt hEnv hRest1,
    andF_eval_canon M trPred _ _ hRest1 hBA hRest2,
    andF_eval_canon M trPred _ _ hRest2 hSucc hRest3,
    andF_eval_canon M trPred _ _ hRest3 hW hTag,
    iffF_eval_canon M trPred _ _ hCons hTL hTR,
    existsF_eval_canon M trPred _ hTR hTRb1,
    existsF_eval_canon M trPred _ hTRb1 hTRb2,
    andF_eval_canon M trPred _ _ hTRb2 hRBase hRr1,
    andF_eval_canon M trPred _ _ hRr1 hRBlk hRr2,
    andF_eval_canon M trPred _ _ hRr2 hRLay hRr3,
    andF_eval_canon M trPred _ _ hRr3 hRPush hRForm,
    choraEvalWith_cd_drop M trPred (isEnvOfDepthF (var 3) (var 2)) hEnv0 hEnv _ _ cEnv,
    choraEvalWith_cd_drop M trPred (baseF (var 4)) hBA0 hBA _ _ cEnv,
    choraEvalWith_cd_drop M trPred (wLngnFormF (var 6) (var 1) (var 0)) hW0 hW _ _ cEnv,
    choraEvalWith_cd_drop M trPred (taggedCodeF 4 (var 6) (var 5)) hTag0 hTag _ _ cEnv,
    choraEvalWith_cd_drop M trPred (baseF (var 1)) hRBase0 hRBase _ _ cEnv,
    choraEvalWith_cd_drop M trPred (isBlock1F (var 0)) hRBlk0 hRBlk _ _ cEnv,
    choraEvalWith_cd_drop M trPred (isLayer12LikeF (var 0)) hRLay0 hRLay _ _ cEnv,
    choraEvalWith_cd_drop M trPred (envPushF (var 5) (var 1) (var 0)) hRPush0 hRPush _ _ cEnv,
    isEnvOfDepthF_eval M trPred (var 3) (var 2) hv3 hv2 hEnv0 _ _ _,
    baseF_eval M trPred (var 4) hBA0 hv4 _ _ _,
    wLngnFormF_eval M trPred (var 6) (var 1) (var 0) hv6 hv1 hv0 hW0 _ _ _,
    taggedCodeF_eval M trPred 4 (var 6) (var 5) hv6 hv5 hTag0 _ _ _,
    baseF_eval M trPred (var 1) hRBase0 hv91 _ _ _,
    isBlock1F_eval M trPred (var 0) hv90 hRBlk0 _ _ _,
    isLayer12LikeF_eval M trPred (var 0) hv90 hRLay0 _ _ _,
    envPushF_eval M trPred (var 5) (var 1) (var 0) hv95 hv91 hv90 hRPush0 _ _ _,
    formSatF_eval M trPred (var 5) (var 4) (var 3) hv5 hv4 hv3 hTL _ _ _,
    formSatF_eval M trPred (var 8) (var 6) (var 0) hv98 hv96 hv90 hRForm _ _ _,
    choraEvalTerm_var_zero, choraEvalTerm_var_succ_auto]
  constructor
  · intro H φ d a E hws henv
    let y0 := baseObj M (M.natEmbed (lngnAst φ))
    let y1 := baseObj M (M.natEmbed (1 + Nat.pair 4 (lngnAst φ)))
    let y2 := baseObj M a
    let y4 := baseObj M (M.natEmbed d)
    let y5 := baseObj M (M.natEmbed (d + 1))
    let y6 := baseObj M (M.natEmbed φ.len)
    let env7 : Fin 7 → HigherObj M.Carrier :=
      choraPushEnv y6 (choraPushEnv y5 (choraPushEnv y4
        (choraPushEnv E (choraPushEnv y2 (choraPushEnv y1
          (choraPushEnv y0 Fin.elim0))))))
    have hk : ChoraEvalTerm M (var 2) hv2 x env7 =
        baseObj M (M.natEmbed d) := by
      simp [env7, y4, choraEvalTerm_var_succ_auto, choraEvalTerm_var_zero]
    have hSuccVal0 : ChoraEvalWith M trPred (succF (var 2) (var 1)) hSucc0
        x env7 Fin.elim0 :=
      (succF_eval_nat_left M trPred (var 2) (var 1) hSucc0 hv2 hv1 x env7
        Fin.elim0 d hk).2 rfl
    have hSuccVal : ChoraEvalWith M trPred (succF (var 2) (var 1)) hSucc
        x env7 cEnv :=
      (choraEvalWith_cd_drop M trPred (succF (var 2) (var 1)) hSucc0 hSucc
        x env7 cEnv).2 hSuccVal0
    have hspec := H y0 y1 y2 E y4 y5 y6
      ⟨⟨d, rfl, henv⟩, rfl, hSuccVal,
        ⟨lngnAst φ, d + 1, φ.len, rfl, rfl, rfl, φ, hws, rfl, rfl⟩,
        ⟨lngnAst φ, 1 + Nat.pair 4 (lngnAst φ), rfl, rfl, rfl⟩⟩
    have hconvL := expandedFormSat_iff M (cEnv 0)
      (1 + Nat.pair 4 (lngnAst φ)) a E
    have hconvR := expandedQuantifierRHS_iff M (cEnv 0) (lngnAst φ) a E
    rw [hconvL, hconvR] at hspec
    exact hspec
  · intro H φO fcO aO EO dO d'O lO hant
    rcases hant with ⟨⟨dv, hdO, henv⟩, haBase, hSuccC,
      ⟨cv, dw, lv, hφO, hdW, hlO, φ, hwsW, hcode, hlen⟩,
      ⟨pv, rv, hpv, hfc, hrv⟩⟩
    rcases exists_baseObj_of_zero haBase with ⟨aC, rfl⟩
    let env7 : Fin 7 → HigherObj M.Carrier :=
      choraPushEnv lO (choraPushEnv d'O (choraPushEnv dO
        (choraPushEnv EO (choraPushEnv (baseObj M aC) (choraPushEnv fcO
          (choraPushEnv φO Fin.elim0))))))
    have hk : ChoraEvalTerm M (var 2) hv2 x env7 =
        baseObj M (M.natEmbed dv) := by
      simpa [env7, choraEvalTerm_var_succ_auto, choraEvalTerm_var_zero] using hdO
    have hSuccC0 : ChoraEvalWith M trPred (succF (var 2) (var 1)) hSucc0
        x env7 Fin.elim0 :=
      (choraEvalWith_cd_drop M trPred (succF (var 2) (var 1)) hSucc0 hSucc
        x env7 cEnv).1 hSuccC
    have hSuccEval : ChoraEvalTerm M (var 1) hv1 x env7 =
        baseObj M (M.natEmbed (dv + 1)) :=
      (succF_eval_nat_left M trPred (var 2) (var 1) hSucc0 hv2 hv1 x env7
        Fin.elim0 dv hk).1 hSuccC0
    have hSuccEval' : d'O = baseObj M (M.natEmbed (dv + 1)) := by
      simpa [env7, choraEvalTerm_var_succ_auto, choraEvalTerm_var_zero] using hSuccEval
    have hsuccdw : dv + 1 = dw :=
      M.natEmbed_inj (baseObj_injective M (hSuccEval'.symm.trans hdW))
    have hdw : dw = dv + 1 := hsuccdw.symm
    have hwsdv : WellScoped (dv + 1) φ = true := by
      simpa [hdw] using hwsW
    have hspec := H φ dv aC EO hwsdv henv
    have hpvc : pv = cv :=
      M.natEmbed_inj (baseObj_injective M (hpv.symm.trans hφO))
    subst φO
    subst fcO
    have hconvL := expandedFormSat_iff M (cEnv 0) rv aC EO
    have hconvR := expandedQuantifierRHS_iff M (cEnv 0) cv aC EO
    rw [hconvL, hconvR]
    have hcodefc : rv = lngnAst (.q φ) := by
      rw [hrv, hpvc, hcode]
      rfl
    simpa [hcodefc, hcode] using hspec

/-- Exact evaluation of the single closed formula for the nine Tarski clauses. -/
theorem fouSatClosedF_eval (M : UniverseModel.{u})
    (trPred : HigherObj M.Carrier → HigherObj M.Carrier → Prop)
    (h : WellScopedChora 0 1 fouSatClosedF = true)
    (x : HigherObj M.Carrier) (cEnv : Fin 1 → MetaClass M.Carrier) :
    ChoraEvalWith M trPred fouSatClosedF h x Fin.elim0 cEnv ↔
      FOUSatClosed M (cEnv 0) := by
  unfold fouSatClosedF at h ⊢
  unfold FOUSatClosed
  have hX := wf_andF_left h
  have r1 := wf_andF_right h
  have hB := wf_andF_left r1
  have r2 := wf_andF_right r1
  have hU := wf_andF_left r2
  have r3 := wf_andF_right r2
  have hT := wf_andF_left r3
  have r4 := wf_andF_right r3
  have hE := wf_andF_left r4
  have r5 := wf_andF_right r4
  have hM := wf_andF_left r5
  have r6 := wf_andF_right r5
  have hN := wf_andF_left r6
  have r7 := wf_andF_right r6
  have hC := wf_andF_left r7
  have hQ := wf_andF_right r7
  simp only [andF_eval_canon M trPred _ _ h hX r1,
    andF_eval_canon M trPred _ _ r1 hB r2,
    andF_eval_canon M trPred _ _ r2 hU r3,
    andF_eval_canon M trPred _ _ r3 hT r4,
    andF_eval_canon M trPred _ _ r4 hE r5,
    andF_eval_canon M trPred _ _ r5 hM r6,
    andF_eval_canon M trPred _ _ r6 hN r7,
    andF_eval_canon M trPred _ _ r7 hC hQ,
    fouSatTermXClauseF_eval M trPred hX x cEnv,
    fouSatTermBClauseF_eval M trPred hB x cEnv,
    fouSatTermUnaryUClauseF_eval M trPred hU x cEnv,
    fouSatTermUnaryThetaClauseF_eval M trPred hT x cEnv,
    fouSatFormAtomEClauseF_eval M trPred hE x cEnv,
    fouSatFormAtomMClauseF_eval M trPred hM x cEnv,
    fouSatFormNClauseF_eval M trPred hN x cEnv,
    fouSatFormCClauseF_eval M trPred hC x cEnv,
    fouSatFormQClauseF_eval M trPred hQ x cEnv]

end
