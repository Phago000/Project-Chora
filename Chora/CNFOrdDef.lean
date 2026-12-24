/-
Copyright (c) 2026 Project Chora. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Project Chora
-/
module

public import Chora.CNFOrdDefValid

/-!
# Object-language internal order and normality for Cantor normal forms

The comparison and normality closures live in `CNFOrdDefAux` and
`CNFOrdDefValid`; this module adds the normal-form and internal-order formulas.
-/

set_option linter.style.longLine false
set_option linter.unusedSimpArgs false
set_option linter.style.multiGoal false
set_option linter.constructorNameAsVariable false
@[expose] public section

universe u

/-- Canonical normal-form code of a natural number: itself when valid, else zero. -/
def cnfNormF (i r : ChoraTerm) : ChoraFormula :=
  andF (stdNatF i) (andF (stdNatF r)
    (orF (andF (preCnfValidF i) (.e r i))
      (andF (notF (preCnfValidF i)) (zeroF r))))

/-- The internal order on natural codes, via canonical normal forms. -/
def cnfLtF (i j : ChoraTerm) : ChoraFormula :=
  andF (stdNatF i) (andF (stdNatF j)
    (existsF (existsF (andF (cnfNormF (liftTerm 2 i) (var 1))
      (andF (cnfNormF (liftTerm 2 j) (var 0)) (preCnfLtF (var 1) (var 0)))))))

theorem cnfNormF_wellScoped {d : ℕ} {i r : ChoraTerm}
    (hi : WellScopedChoraTerm d i = true) (hr : WellScopedChoraTerm d r = true) :
    WellScopedChora d 0 (cnfNormF i r) = true := by
  unfold cnfNormF
  apply andF_wellScoped
  · exact stdNatF_wellScoped hi
  apply andF_wellScoped
  · exact stdNatF_wellScoped hr
  apply orF_wellScoped
  · apply andF_wellScoped
    · exact preCnfValidF_wellScoped hi
    · exact eqF_wellScoped hr hi
  · apply andF_wellScoped
    · exact notF_wellScoped (preCnfValidF_wellScoped hi)
    · exact zeroF_wellScoped hr

theorem cnfNormF_noTr (i r : ChoraTerm) : noTr (cnfNormF i r) = true := by
  simp [cnfNormF, andF, orF, notF, noTr, stdNatF_noTr, preCnfValidF_noTr, zeroF_noTr]

theorem cnfNormF_len_le (i r : ChoraTerm) :
    (cnfNormF i r).len ≤
      23000000000 + 10000000 * ((encodeChoraTerm i).length + (encodeChoraTerm r).length) := by
  have hv := preCnfValidF_len_le i
  have hsi := stdNatF_len_le i
  have hsr := stdNatF_len_le r
  have hz := zeroF_len_le r
  have hnot := notF_len (preCnfValidF i)
  have heq := eqF_len r i
  simp only [cnfNormF, andF_len, orF_len, heq, hnot]
  omega

private theorem cnfEqF_eval (M : UniverseModel.{u})
    (trPred : HigherObj M.Carrier → HigherObj M.Carrier → Prop) {d : ℕ}
    (u v : ChoraTerm) (hu : WellScopedChoraTerm d u = true)
    (hv : WellScopedChoraTerm d v = true)
    (h : WellScopedChora d 0 (.e u v) = true)
    (pt : HigherObj M.Carrier) (env : Fin d → HigherObj M.Carrier)
    (cEnv : Fin 0 → MetaClass M.Carrier) :
    ChoraEvalWith M trPred (.e u v) h pt env cEnv ↔
      ChoraEvalTerm M u hu pt env = ChoraEvalTerm M v hv pt env := by
  rw [choraEvalWith_proof_irrel M trPred (.e u v) h (eqF_wellScoped hu hv) pt env cEnv]
  simp only [ChoraEvalWith, choraEvalTerm_proof_irrel M d u _ hu,
    choraEvalTerm_proof_irrel M d v _ hv]

theorem cnfNormF_eval_nat (M : UniverseModel.{u})
    (trPred : HigherObj M.Carrier → HigherObj M.Carrier → Prop) {d : ℕ}
    (i r : ChoraTerm) (hi : WellScopedChoraTerm d i = true)
    (hr : WellScopedChoraTerm d r = true)
    (h : WellScopedChora d 0 (cnfNormF i r) = true)
    (pt : HigherObj M.Carrier) (env : Fin d → HigherObj M.Carrier)
    (cEnv : Fin 0 → MetaClass M.Carrier) (iv rv : ℕ)
    (hiv : ChoraEvalTerm M i hi pt env = baseObj M (M.natEmbed iv))
    (hrv : ChoraEvalTerm M r hr pt env = baseObj M (M.natEmbed rv)) :
    ChoraEvalWith M trPred (cnfNormF i r) h pt env cEnv ↔
      rv = (if (PreCNF.decode iv).valid = true then iv else 0) := by
  have hcan : WellScopedChora d 0
      (andF (stdNatF i) (andF (stdNatF r)
        (orF (andF (preCnfValidF i) (.e r i))
          (andF (notF (preCnfValidF i)) (zeroF r))))) = true := by
    simpa only [cnfNormF] using h
  have hiScope := wf_andF_left hcan
  have hrest := wf_andF_right hcan
  have hrScope := wf_andF_left hrest
  have hOr := wf_andF_right hrest
  have hVF : WellScopedChora d 0 (preCnfValidF i) = true :=
    preCnfValidF_wellScoped hi
  have hEq : WellScopedChora d 0 (.e r i) = true := eqF_wellScoped hr hi
  have hNotVF : WellScopedChora d 0 (notF (preCnfValidF i)) = true :=
    notF_wellScoped hVF
  have hZero : WellScopedChora d 0 (zeroF r) = true := zeroF_wellScoped hr
  have hB1 : WellScopedChora d 0 (andF (preCnfValidF i) (.e r i)) = true :=
    andF_wellScoped hVF hEq
  have hB2 : WellScopedChora d 0
      (andF (notF (preCnfValidF i)) (zeroF r)) = true :=
    andF_wellScoped hNotVF hZero
  rw [choraEvalWith_proof_irrel M trPred (cnfNormF i r) h hcan pt env cEnv]
  delta cnfNormF
  rw [andF_eval_canon M trPred (stdNatF i)
    (andF (stdNatF r) (orF (andF (preCnfValidF i) (.e r i))
      (andF (notF (preCnfValidF i)) (zeroF r)))) hcan hiScope hrest pt env cEnv]
  rw [andF_eval_canon M trPred (stdNatF r)
    (orF (andF (preCnfValidF i) (.e r i))
      (andF (notF (preCnfValidF i)) (zeroF r))) hrest hrScope hOr pt env cEnv]
  rw [orF_eval_canon M trPred (andF (preCnfValidF i) (.e r i))
    (andF (notF (preCnfValidF i)) (zeroF r)) hOr hB1 hB2 pt env cEnv]
  rw [andF_eval_canon M trPred (preCnfValidF i) (.e r i) hB1 hVF hEq pt env cEnv]
  rw [andF_eval_canon M trPred (notF (preCnfValidF i)) (zeroF r) hB2
    hNotVF hZero pt env cEnv]
  rw [notF_eval_canon M trPred (preCnfValidF i) hNotVF hVF pt env cEnv]
  rw [stdNatF_eval M trPred i hiScope hi pt env cEnv]
  rw [stdNatF_eval M trPred r hrScope hr pt env cEnv]
  rw [preCnfValidF_eval M trPred i hi hVF pt env cEnv]
  rw [zeroF_eval M trPred r hZero hr pt env cEnv]
  rw [cnfEqF_eval M trPred r i hr hi hEq pt env cEnv]
  have hb : ∀ a b : ℕ,
      baseObj M (M.natEmbed a) = baseObj M (M.natEmbed b) ↔ a = b := by
    intro a b
    constructor
    · intro h
      exact M.natEmbed_inj (baseObj_injective M h)
    · intro h
      rw [h]
  simp only [hiv, hrv, hb]
  by_cases hv : (PreCNF.decode iv).valid = true
  · simp [hv]
  · have hvf : (PreCNF.decode iv).valid = false := by simpa using hv
    simp [hvf]

private theorem cnfOfNat_val (n : ℕ) :
    (cnfOfNat n).val =
      if (PreCNF.decode n).valid = true then PreCNF.decode n else PreCNF.zero := by
  rcases PreCNF.decodeAux_total n n le_rfl with ⟨p, hp, hpe⟩
  have hdec : PreCNF.decode n = p := by simp [PreCNF.decode, hp]
  by_cases h : p.IsNF = true
  · have hval : (PreCNF.decode n).valid = true := by simpa [PreCNF.valid, hdec] using h
    simp [cnfOfNat, hp, h, hval, hdec, PreCNF.valid, CNFOrd.zero]
  · have hval : ¬ ((PreCNF.decode n).valid = true) := by simp [PreCNF.valid, hdec, h]
    simp [cnfOfNat, hp, h, hval, hdec, PreCNF.valid, CNFOrd.zero]

private theorem decode_cnfNormNat (n : ℕ) :
    PreCNF.decode (if (PreCNF.decode n).valid = true then n else 0) =
      if (PreCNF.decode n).valid = true then PreCNF.decode n else PreCNF.zero := by
  by_cases hv : (PreCNF.decode n).valid = true
  · simp [hv]
  · have hd0 : PreCNF.decode 0 = PreCNF.zero := rfl
    simp [hv, hd0]

private theorem cnfOfNat_lt_iff_norm (iv jv : ℕ) :
    (PreCNF.decode (if (PreCNF.decode iv).valid = true then iv else 0)).lt
      (PreCNF.decode (if (PreCNF.decode jv).valid = true then jv else 0)) = true ↔
      cnfOfNat iv < cnfOfNat jv := by
  change (PreCNF.decode (if (PreCNF.decode iv).valid = true then iv else 0)).lt
      (PreCNF.decode (if (PreCNF.decode jv).valid = true then jv else 0)) = true ↔
    PreCNF.lt (cnfOfNat iv).val (cnfOfNat jv).val = true
  rw [decode_cnfNormNat iv, decode_cnfNormNat jv, cnfOfNat_val iv, cnfOfNat_val jv]

theorem cnfLtF_wellScoped {d : ℕ} {i j : ChoraTerm}
    (hi : WellScopedChoraTerm d i = true) (hj : WellScopedChoraTerm d j = true) :
    WellScopedChora d 0 (cnfLtF i j) = true := by
  unfold cnfLtF
  apply andF_wellScoped
  · exact stdNatF_wellScoped hi
  apply andF_wellScoped
  · exact stdNatF_wellScoped hj
  apply existsF_wellScoped
  apply existsF_wellScoped
  apply andF_wellScoped
  · exact cnfNormF_wellScoped (wellScoped_liftTerm 2 hi)
      (wellScoped_var (d := d + 2) (k := 1) (by omega))
  apply andF_wellScoped
  · exact cnfNormF_wellScoped (wellScoped_liftTerm 2 hj)
      (wellScoped_var (d := d + 2) (k := 0) (by omega))
  · exact preCnfLtF_wellScoped (wellScoped_var (d := d + 2) (k := 1) (by omega))
      (wellScoped_var (d := d + 2) (k := 0) (by omega))

theorem cnfLtF_noTr (i j : ChoraTerm) : noTr (cnfLtF i j) = true := by
  simp [cnfLtF, andF, existsF, noTr, stdNatF_noTr, cnfNormF_noTr,
    preCnfLtF_noTr]

theorem cnfLtF_len_le (i j : ChoraTerm) :
    (cnfLtF i j).len ≤
      53000000000 + 100000000 * ((encodeChoraTerm i).length +
        (encodeChoraTerm j).length) := by
  have h1 := cnfNormF_len_le (liftTerm 2 i) (var 1)
  have h2 := cnfNormF_len_le (liftTerm 2 j) (var 0)
  have h3 := preCnfLtF_len_le (var 1) (var 0)
  have hli := liftTerm_len_le 2 i
  have hlj := liftTerm_len_le 2 j
  have h0 := var_len 0
  have h1v := var_len 1
  have hsi := stdNatF_len_le i
  have hsj := stdNatF_len_le j
  simp only [cnfLtF, andF_len, existsF_len, h3]
  omega

private theorem cnfNormF_eval_exists (M : UniverseModel.{u})
    (trPred : HigherObj M.Carrier → HigherObj M.Carrier → Prop) {d : ℕ}
    (i r : ChoraTerm) (hi : WellScopedChoraTerm d i = true)
    (hr : WellScopedChoraTerm d r = true)
    (h : WellScopedChora d 0 (cnfNormF i r) = true)
    (pt : HigherObj M.Carrier) (env : Fin d → HigherObj M.Carrier)
    (cEnv : Fin 0 → MetaClass M.Carrier) :
    ChoraEvalWith M trPred (cnfNormF i r) h pt env cEnv ↔
      ∃ iv rv : ℕ,
        ChoraEvalTerm M i hi pt env = baseObj M (M.natEmbed iv) ∧
        ChoraEvalTerm M r hr pt env = baseObj M (M.natEmbed rv) ∧
        rv = (if (PreCNF.decode iv).valid = true then iv else 0) := by
  have hcan : WellScopedChora d 0
      (andF (stdNatF i) (andF (stdNatF r)
        (orF (andF (preCnfValidF i) (.e r i))
          (andF (notF (preCnfValidF i)) (zeroF r))))) = true := by
    simpa only [cnfNormF] using h
  have hiScope := wf_andF_left hcan
  have hrest := wf_andF_right hcan
  have hrScope := wf_andF_left hrest
  have hOr := wf_andF_right hrest
  constructor
  · intro hC
    have hC1 := (choraEvalWith_proof_irrel M trPred (cnfNormF i r) h hcan pt env cEnv).1 hC
    simp only [cnfNormF] at hC1
    have hC2 := (andF_eval_canon M trPred (stdNatF i)
      (andF (stdNatF r) (orF (andF (preCnfValidF i) (.e r i))
        (andF (notF (preCnfValidF i)) (zeroF r)))) hcan hiScope hrest pt env cEnv).1 hC1
    have hC3 := (andF_eval_canon M trPred (stdNatF r)
      (orF (andF (preCnfValidF i) (.e r i))
        (andF (notF (preCnfValidF i)) (zeroF r))) hrest hrScope hOr pt env cEnv).1 hC2.2
    rcases (stdNatF_eval M trPred i hiScope hi pt env cEnv).1 hC2.1 with ⟨iv, hiv⟩
    rcases (stdNatF_eval M trPred r hrScope hr pt env cEnv).1 hC3.1 with ⟨rv, hrv⟩
    exact ⟨iv, rv, hiv, hrv,
      (cnfNormF_eval_nat M trPred i r hi hr h pt env cEnv iv rv hiv hrv).1 hC⟩
  · rintro ⟨iv, rv, hiv, hrv, hnorm⟩
    exact (cnfNormF_eval_nat M trPred i r hi hr h pt env cEnv iv rv hiv hrv).2 hnorm

private theorem choraEvalTerm_lift2_eq (M : UniverseModel.{u}) {d : ℕ}
    (t : ChoraTerm) (ht : WellScopedChoraTerm d t = true)
    (u w : HigherObj M.Carrier) (pt : HigherObj M.Carrier)
    (env : Fin d → HigherObj M.Carrier) (v : ℕ)
    (hv : ChoraEvalTerm M t ht pt env = baseObj M (M.natEmbed v)) :
    ChoraEvalTerm M (liftTerm 2 t) (wellScoped_liftTerm 2 ht) pt
      (choraPushEnv w (choraPushEnv u env)) = baseObj M (M.natEmbed v) := by
  simp [choraEvalTerm_liftTerm_succ, choraEvalTerm_liftTerm_zero_auto,
    choraEvalTerm_proof_irrel M d t _ ht, hv]

theorem cnfLtF_eval (M : UniverseModel.{u})
    (trPred : HigherObj M.Carrier → HigherObj M.Carrier → Prop) {d : ℕ}
    (i j : ChoraTerm) (hi : WellScopedChoraTerm d i = true)
    (hj : WellScopedChoraTerm d j = true)
    (h : WellScopedChora d 0 (cnfLtF i j) = true)
    (pt : HigherObj M.Carrier) (env : Fin d → HigherObj M.Carrier)
    (cEnv : Fin 0 → MetaClass M.Carrier) :
    ChoraEvalWith M trPred (cnfLtF i j) h pt env cEnv ↔
      ∃ iv jv : ℕ,
        ChoraEvalTerm M i hi pt env = baseObj M (M.natEmbed iv) ∧
        ChoraEvalTerm M j hj pt env = baseObj M (M.natEmbed jv) ∧
        cnfOfNat iv < cnfOfNat jv := by
  have hcan : WellScopedChora d 0
      (andF (stdNatF i) (andF (stdNatF j)
        (existsF (existsF (andF (cnfNormF (liftTerm 2 i) (var 1))
          (andF (cnfNormF (liftTerm 2 j) (var 0)) (preCnfLtF (var 1) (var 0)))))))) = true := by
    simpa only [cnfLtF] using h
  have hiScope := wf_andF_left hcan
  have hrest := wf_andF_right hcan
  have hjScope := wf_andF_left hrest
  have hEx := wf_andF_right hrest
  have hEx1 := wf_existsF_body hEx
  have hEx2 := wf_existsF_body hEx1
  have hli : WellScopedChoraTerm (d + 2) (liftTerm 2 i) = true := wellScoped_liftTerm 2 hi
  have hlj : WellScopedChoraTerm (d + 2) (liftTerm 2 j) = true := wellScoped_liftTerm 2 hj
  have hni : WellScopedChoraTerm (d + 2) (var 1) = true :=
    wellScoped_var (d := d + 2) (by omega)
  have hnj : WellScopedChoraTerm (d + 2) (var 0) = true :=
    wellScoped_var (d := d + 2) (by omega)
  have hNi : WellScopedChora (d + 2) 0
      (cnfNormF (liftTerm 2 i) (var 1)) = true := cnfNormF_wellScoped hli hni
  have hNj : WellScopedChora (d + 2) 0
      (cnfNormF (liftTerm 2 j) (var 0)) = true := cnfNormF_wellScoped hlj hnj
  have hPre : WellScopedChora (d + 2) 0 (preCnfLtF (var 1) (var 0)) = true :=
    preCnfLtF_wellScoped hni hnj
  have hAnd : WellScopedChora (d + 2) 0
      (andF (cnfNormF (liftTerm 2 j) (var 0)) (preCnfLtF (var 1) (var 0))) = true :=
    andF_wellScoped hNj hPre
  rw [choraEvalWith_proof_irrel M trPred (cnfLtF i j) h hcan pt env cEnv]
  delta cnfLtF
  simp only [andF_eval_canon M trPred (stdNatF i)
    (andF (stdNatF j) (existsF (existsF (andF (cnfNormF (liftTerm 2 i) (var 1))
      (andF (cnfNormF (liftTerm 2 j) (var 0)) (preCnfLtF (var 1) (var 0)))))))
    hcan hiScope hrest]
  simp only [andF_eval_canon M trPred (stdNatF j)
    (existsF (existsF (andF (cnfNormF (liftTerm 2 i) (var 1))
      (andF (cnfNormF (liftTerm 2 j) (var 0)) (preCnfLtF (var 1) (var 0))))))
    hrest hjScope hEx]
  simp only [existsF_eval_canon M trPred
    (existsF (andF (cnfNormF (liftTerm 2 i) (var 1))
      (andF (cnfNormF (liftTerm 2 j) (var 0)) (preCnfLtF (var 1) (var 0)))))
    hEx hEx1]
  simp only [existsF_eval_canon M trPred
    (andF (cnfNormF (liftTerm 2 i) (var 1))
      (andF (cnfNormF (liftTerm 2 j) (var 0)) (preCnfLtF (var 1) (var 0))))
    hEx1 hEx2]
  simp only [andF_eval_canon M trPred (cnfNormF (liftTerm 2 i) (var 1))
    (andF (cnfNormF (liftTerm 2 j) (var 0)) (preCnfLtF (var 1) (var 0)))
    hEx2 hNi hAnd]
  simp only [andF_eval_canon M trPred (cnfNormF (liftTerm 2 j) (var 0))
    (preCnfLtF (var 1) (var 0)) hAnd hNj hPre]
  simp only [stdNatF_eval M trPred i hiScope hi]
  simp only [stdNatF_eval M trPred j hjScope hj]
  constructor
  · intro hL
    rcases hL with ⟨⟨iv, hiv⟩, ⟨jv, hjv⟩, ni, nj, hCnI, hCnJ, hPreEval⟩
    have hiv2 : ChoraEvalTerm M (liftTerm 2 i) hli pt
        (choraPushEnv nj (choraPushEnv ni env)) = baseObj M (M.natEmbed iv) :=
      choraEvalTerm_lift2_eq M i hi ni nj pt env iv hiv
    have hjv2 : ChoraEvalTerm M (liftTerm 2 j) hlj pt
        (choraPushEnv nj (choraPushEnv ni env)) = baseObj M (M.natEmbed jv) :=
      choraEvalTerm_lift2_eq M j hj ni nj pt env jv hjv
    rcases (cnfNormF_eval_exists M trPred (liftTerm 2 i) (var 1) hli hni hNi pt
      (choraPushEnv nj (choraPushEnv ni env)) cEnv).1 hCnI with
      ⟨iv', rvi, hiv', hvni, hnormi⟩
    rcases (cnfNormF_eval_exists M trPred (liftTerm 2 j) (var 0) hlj hnj hNj pt
      (choraPushEnv nj (choraPushEnv ni env)) cEnv).1 hCnJ with
      ⟨jv', rvj, hjv', hvnj, hnormj⟩
    have hiv'eq : iv' = iv :=
      M.natEmbed_inj (baseObj_injective M (hiv'.symm.trans hiv2))
    have hjv'eq : jv' = jv :=
      M.natEmbed_inj (baseObj_injective M (hjv'.symm.trans hjv2))
    have hnormi' : rvi = (if (PreCNF.decode iv).valid = true then iv else 0) := by
      simpa [hiv'eq] using hnormi
    have hnormj' : rvj = (if (PreCNF.decode jv).valid = true then jv else 0) := by
      simpa [hjv'eq] using hnormj
    have hltdec : (PreCNF.decode rvi).lt (PreCNF.decode rvj) = true :=
      (preCnfLtF_eval_nat M trPred (var 1) (var 0) hni hnj hPre pt
        (choraPushEnv nj (choraPushEnv ni env)) cEnv rvi rvj hvni hvnj).1 hPreEval
    refine ⟨iv, jv, hiv, hjv, ?_⟩
    exact (cnfOfNat_lt_iff_norm iv jv).1
      (by simpa [hnormi', hnormj'] using hltdec)
  · rintro ⟨iv, jv, hiv, hjv, hlt⟩
    let niCode := if (PreCNF.decode iv).valid = true then iv else 0
    let njCode := if (PreCNF.decode jv).valid = true then jv else 0
    let ni := baseObj M (M.natEmbed niCode)
    let nj := baseObj M (M.natEmbed njCode)
    refine ⟨⟨iv, hiv⟩, ⟨jv, hjv⟩, ni, nj, ?_, ?_, ?_⟩
    · have hiv2 : ChoraEvalTerm M (liftTerm 2 i) hli pt
          (choraPushEnv nj (choraPushEnv ni env)) = baseObj M (M.natEmbed iv) :=
        choraEvalTerm_lift2_eq M i hi ni nj pt env iv hiv
      have hvni : ChoraEvalTerm M (var 1) hni pt
          (choraPushEnv nj (choraPushEnv ni env)) = baseObj M (M.natEmbed niCode) := by
        simp [ni, choraEvalTerm_var_succ_auto, choraEvalTerm_var_zero]
      exact (cnfNormF_eval_nat M trPred (liftTerm 2 i) (var 1) hli hni hNi pt
        (choraPushEnv nj (choraPushEnv ni env)) cEnv iv niCode hiv2 hvni).2 rfl
    · have hjv2 : ChoraEvalTerm M (liftTerm 2 j) hlj pt
          (choraPushEnv nj (choraPushEnv ni env)) = baseObj M (M.natEmbed jv) :=
        choraEvalTerm_lift2_eq M j hj ni nj pt env jv hjv
      have hvnj : ChoraEvalTerm M (var 0) hnj pt
          (choraPushEnv nj (choraPushEnv ni env)) = baseObj M (M.natEmbed njCode) := by
        simp [nj, choraEvalTerm_var_zero]
      exact (cnfNormF_eval_nat M trPred (liftTerm 2 j) (var 0) hlj hnj hNj pt
        (choraPushEnv nj (choraPushEnv ni env)) cEnv jv njCode hjv2 hvnj).2 rfl
    · have hvni : ChoraEvalTerm M (var 1) hni pt
          (choraPushEnv nj (choraPushEnv ni env)) = baseObj M (M.natEmbed niCode) := by
        simp [ni, choraEvalTerm_var_succ_auto, choraEvalTerm_var_zero]
      have hvnj : ChoraEvalTerm M (var 0) hnj pt
          (choraPushEnv nj (choraPushEnv ni env)) = baseObj M (M.natEmbed njCode) := by
        simp [nj, choraEvalTerm_var_zero]
      have hltdec : (PreCNF.decode niCode).lt (PreCNF.decode njCode) = true :=
        (cnfOfNat_lt_iff_norm iv jv).2 hlt
      exact (preCnfLtF_eval_nat M trPred (var 1) (var 0) hni hnj hPre pt
        (choraPushEnv nj (choraPushEnv ni env)) cEnv niCode njCode hvni hvnj).2 hltdec

theorem cnfLtF_eval_nat (M : UniverseModel.{u})
    (trPred : HigherObj M.Carrier → HigherObj M.Carrier → Prop) {d : ℕ}
    (i j : ChoraTerm) (hi : WellScopedChoraTerm d i = true)
    (hj : WellScopedChoraTerm d j = true)
    (h : WellScopedChora d 0 (cnfLtF i j) = true)
    (pt : HigherObj M.Carrier) (env : Fin d → HigherObj M.Carrier)
    (cEnv : Fin 0 → MetaClass M.Carrier) (iv jv : ℕ)
    (hiv : ChoraEvalTerm M i hi pt env = baseObj M (M.natEmbed iv))
    (hjv : ChoraEvalTerm M j hj pt env = baseObj M (M.natEmbed jv)) :
    ChoraEvalWith M trPred (cnfLtF i j) h pt env cEnv ↔
      cnfOfNat iv < cnfOfNat jv := by
  rw [cnfLtF_eval M trPred i j hi hj h pt env cEnv]
  constructor
  · rintro ⟨iv', jv', hiv', hjv', hlt⟩
    have e1 : iv' = iv := M.natEmbed_inj (baseObj_injective M (hiv'.symm.trans hiv))
    have e2 : jv' = jv := M.natEmbed_inj (baseObj_injective M (hjv'.symm.trans hjv))
    simpa [e1, e2] using hlt
  · intro hlt
    exact ⟨iv, jv, hiv, hjv, hlt⟩
