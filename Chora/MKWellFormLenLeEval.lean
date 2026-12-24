/-
Copyright (c) 2026 Project Chora. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Project Chora
-/
module

public import Chora.MKWellFormClosedEval

/-!
# Evaluation of the length-bounded level-indexed closed MK predicate
-/

set_option linter.style.longLine false
set_option linter.unusedSimpArgs false
set_option linter.style.multiGoal false
set_option linter.longDeclaration false
@[expose] public section

universe u

/-- Numeric reading of `mkValidClosedLenLeF`. -/
theorem mkValidClosedLenLeF_eval_nat (M : UniverseModel.{u})
    (trPred : HigherObj M.Carrier → HigherObj M.Carrier → Prop) {dep : ℕ}
    (lvl c n : ChoraTerm)
    (hlvl : WellScopedChoraTerm dep lvl = true)
    (hc : WellScopedChoraTerm dep c = true)
    (hn : WellScopedChoraTerm dep n = true)
    (h : WellScopedChora dep 0 (mkValidClosedLenLeF lvl c n) = true)
    (x : HigherObj M.Carrier) (env : Fin dep → HigherObj M.Carrier)
    (cEnv : Fin 0 → MetaClass M.Carrier) (lvlv cv nv : ℕ)
    (hlvlv : ChoraEvalTerm M lvl hlvl x env = baseObj M (M.natEmbed lvlv))
    (hcv : ChoraEvalTerm M c hc x env = baseObj M (M.natEmbed cv))
    (hnv : ChoraEvalTerm M n hn x env = baseObj M (M.natEmbed nv)) :
    ChoraEvalWith M trPred (mkValidClosedLenLeF lvl c n) h x env cEnv ↔
      ∃ φ : SDMKFormula, sdMkValidAtLevel lvlv φ = true ∧
        SDMKFormula.WellScoped 0 0 φ = true ∧
        cv = sdMkAstNat φ ∧ φ.len ≤ nv := by
  have hExp : WellScopedChora dep 0 (mkValidClosedLenLeF lvl c n) = true := h
  rw [choraEvalWith_proof_irrel M trPred (mkValidClosedLenLeF lvl c n) h hExp
    x env cEnv]
  unfold mkValidClosedLenLeF at hExp ⊢
  have hExists1 := wf_existsF_body hExp
  have hBody := wf_existsF_body hExists1
  have hZero := wf_andF_left hBody
  have hRest := wf_andF_right hBody
  have hNatLeWf := wf_andF_left hRest
  have hOr := wf_andF_right hRest
  have hv1 : WellScopedChoraTerm (dep + 2) (var 1) = true :=
    wellScoped_var (d := dep + 2) (k := 1) (by omega)
  have hv0 : WellScopedChoraTerm (dep + 2) (var 0) = true :=
    wellScoped_var (d := dep + 2) (by omega)
  have hZLift : WellScopedChora (dep + 2) 0
      (zeroF (liftTerm 2 lvl)) = true :=
    zeroF_wellScoped (wellScoped_liftTerm 2 hlvl)
  have hWFalse : WellScopedChora (dep + 2) 0
      (wMkFormF false (liftTerm 2 c) (var 1) (var 1) (var 0)) = true :=
    wMkFormF_wellScoped false (wellScoped_liftTerm 2 hc) hv1 hv1 hv0
  have hWTrue : WellScopedChora (dep + 2) 0
      (wMkFormF true (liftTerm 2 c) (var 1) (var 1) (var 0)) = true :=
    wMkFormF_wellScoped true (wellScoped_liftTerm 2 hc) hv1 hv1 hv0
  have hB1 : WellScopedChora (dep + 2) 0
      (mkValidFalseBranchF lvl c) = true := by
    unfold mkValidFalseBranchF
    exact andF_wellScoped hZLift hWFalse
  have hNZLift : WellScopedChora (dep + 2) 0
      (notF (zeroF (liftTerm 2 lvl))) = true := notF_wellScoped hZLift
  have hB2 : WellScopedChora (dep + 2) 0
      (mkValidTrueBranchF lvl c) = true := by
    unfold mkValidTrueBranchF
    exact andF_wellScoped hNZLift hWTrue
  rw [existsF_eval_canon M trPred _ hExp hExists1 x env cEnv]
  constructor
  · rintro ⟨zVal, hzE⟩
    rw [existsF_eval_canon M trPred _ hExists1 hBody x (choraPushEnv zVal env) cEnv] at hzE
    rcases hzE with ⟨lVal, hbody⟩
    let env2 : Fin (dep + 2) → HigherObj M.Carrier :=
      choraPushEnv lVal (choraPushEnv zVal env)
    change ChoraEvalWith M trPred
      (andF (zeroF (var 1))
        (andF (natLeF (var 0) (liftTerm 2 n)) (mkValidAtLevelOrF lvl c)))
      hBody x env2 cEnv at hbody
    rw [andF_eval_canonical M trPred (zeroF (var 1)) _ (h := hBody) hZero hRest
      x env2 cEnv] at hbody
    rcases hbody with ⟨hZeroE, hRestE⟩
    rw [andF_eval_canonical M trPred (natLeF (var 0) (liftTerm 2 n)) _
      (h := hRest) hNatLeWf hOr x env2 cEnv] at hRestE
    rcases hRestE with ⟨hNatLeE, hOrE⟩
    have hVar1Term : ChoraEvalTerm M (var 1) hv1 x env2 =
        baseObj M (M.natEmbed 0) :=
      (zeroF_eval M trPred (var 1) hZero hv1 x env2 cEnv).1 hZeroE
    change ChoraEvalWith M trPred
      (orF (mkValidFalseBranchF lvl c) (mkValidTrueBranchF lvl c))
      hOr x env2 cEnv at hOrE
    rw [orF_eval_canon M trPred (mkValidFalseBranchF lvl c)
      (mkValidTrueBranchF lvl c) hOr hB1 hB2 x env2 cEnv] at hOrE
    rcases hOrE with hBranch | hBranch
    · change ChoraEvalWith M trPred
        (andF (zeroF (liftTerm 2 lvl))
          (wMkFormF false (liftTerm 2 c) (var 1) (var 1) (var 0)))
        hB1 x env2 cEnv at hBranch
      rw [andF_eval_canonical M trPred (zeroF (liftTerm 2 lvl)) _
        (h := hB1) hZLift hWFalse x env2 cEnv] at hBranch
      rcases hBranch with ⟨hZeroLvlE, hWE⟩
      have hZeroLvlTerm : ChoraEvalTerm M (liftTerm 2 lvl)
          (wellScoped_liftTerm 2 hlvl) x env2 = baseObj M (M.natEmbed 0) :=
        (zeroF_eval M trPred (liftTerm 2 lvl) hZLift
          (wellScoped_liftTerm 2 hlvl) x env2 cEnv).1 hZeroLvlE
      have hLvlTerm : ChoraEvalTerm M lvl hlvl x env = baseObj M (M.natEmbed 0) := by
        simpa only [env2, choraEvalTerm_liftTerm_succ, choraEvalTerm_liftTerm_zero_auto,
          choraEvalTerm_proof_irrel M dep lvl _ hlvl] using hZeroLvlTerm
      have hlvlv0 : lvlv = 0 :=
        M.natEmbed_inj (baseObj_injective M (hlvlv.symm.trans hLvlTerm))
      rcases (wMkFormF_eval M trPred false (liftTerm 2 c) (var 1) (var 1) (var 0)
        (wellScoped_liftTerm 2 hc) hv1 hv1 hv0 hWFalse x env2 cEnv).1 hWE with
        ⟨cv', dv', cdv', lv', hcvE, hdvE, hcdvE, hlvE, φ, hws, hno, hcast, hlen⟩
      have hcvE' := hcvE
      simp only [env2, choraEvalTerm_liftTerm_succ, choraEvalTerm_liftTerm_zero_auto,
        choraEvalTerm_proof_irrel M dep c _ hc] at hcvE'
      have e1 : cv' = cv :=
        M.natEmbed_inj (baseObj_injective M (hcvE'.symm.trans hcv))
      have e2 : dv' = 0 :=
        M.natEmbed_inj (baseObj_injective M (hdvE.symm.trans hVar1Term))
      have e3 : cdv' = 0 :=
        M.natEmbed_inj (baseObj_injective M (hcdvE.symm.trans hVar1Term))
      have hLiftN : ChoraEvalTerm M (liftTerm 2 n) (wellScoped_liftTerm 2 hn)
          x env2 = baseObj M (M.natEmbed nv) := by
        simp only [env2, choraEvalTerm_liftTerm_succ, choraEvalTerm_liftTerm_zero_auto,
          choraEvalTerm_proof_irrel M dep n _ hn, hnv]
      have hlenle : lv' ≤ nv :=
        (natLeF_eval_nat M trPred (var 0) (liftTerm 2 n) hNatLeWf hv0
          (wellScoped_liftTerm 2 hn) x env2 cEnv lv' nv hlvE hLiftN).1 hNatLeE
      have hws0 : SDMKFormula.WellScoped 0 0 φ = true := by
        simpa only [e2, e3] using hws
      have hno0 : φ.noTr = true := by
        rcases hno with hbad | hgood
        · exact (Bool.false_ne_true hbad).elim
        · exact hgood
      have hvalid : sdMkValidAtLevel lvlv φ = true := by
        rw [hlvlv0, sdMkValidAtLevel_zero_iff]
        exact ⟨hws0, hno0⟩
      have hcast' : cv = sdMkAstNat φ := by
        rw [← e1]
        exact hcast
      have hbound : φ.len ≤ nv := by
        simpa only [hlen] using hlenle
      exact ⟨φ, hvalid, hws0, hcast', hbound⟩
    · change ChoraEvalWith M trPred
        (andF (notF (zeroF (liftTerm 2 lvl)))
          (wMkFormF true (liftTerm 2 c) (var 1) (var 1) (var 0)))
        hB2 x env2 cEnv at hBranch
      rw [andF_eval_canonical M trPred (notF (zeroF (liftTerm 2 lvl))) _
        (h := hB2) hNZLift hWTrue x env2 cEnv] at hBranch
      rcases hBranch with ⟨hNZ, hWE⟩
      have hLvlNotZero : ChoraEvalTerm M lvl hlvl x env ≠
          baseObj M (M.natEmbed 0) := by
        intro hL
        have hLift : ChoraEvalTerm M (liftTerm 2 lvl)
            (wellScoped_liftTerm 2 hlvl) x env2 = baseObj M (M.natEmbed 0) := by
          simpa only [env2, choraEvalTerm_liftTerm_succ, choraEvalTerm_liftTerm_zero_auto,
            choraEvalTerm_proof_irrel M dep lvl _ hlvl] using hL
        have hZeroLiftE : ChoraEvalWith M trPred (zeroF (liftTerm 2 lvl))
            hZLift x env2 cEnv :=
          (zeroF_eval M trPred (liftTerm 2 lvl) hZLift
            (wellScoped_liftTerm 2 hlvl) x env2 cEnv).2 hLift
        exact hNZ hZeroLiftE
      have hne : lvlv ≠ 0 := by
        intro hz
        apply hLvlNotZero
        rw [hlvlv, hz]
      rcases (wMkFormF_eval M trPred true (liftTerm 2 c) (var 1) (var 1) (var 0)
        (wellScoped_liftTerm 2 hc) hv1 hv1 hv0 hWTrue x env2 cEnv).1 hWE with
        ⟨cv', dv', cdv', lv', hcvE, hdvE, hcdvE, hlvE, φ, hws, hno, hcast, hlen⟩
      have hcvE' := hcvE
      simp only [env2, choraEvalTerm_liftTerm_succ, choraEvalTerm_liftTerm_zero_auto,
        choraEvalTerm_proof_irrel M dep c _ hc] at hcvE'
      have e1 : cv' = cv :=
        M.natEmbed_inj (baseObj_injective M (hcvE'.symm.trans hcv))
      have e2 : dv' = 0 :=
        M.natEmbed_inj (baseObj_injective M (hdvE.symm.trans hVar1Term))
      have e3 : cdv' = 0 :=
        M.natEmbed_inj (baseObj_injective M (hcdvE.symm.trans hVar1Term))
      have hLiftN : ChoraEvalTerm M (liftTerm 2 n) (wellScoped_liftTerm 2 hn)
          x env2 = baseObj M (M.natEmbed nv) := by
        simp only [env2, choraEvalTerm_liftTerm_succ, choraEvalTerm_liftTerm_zero_auto,
          choraEvalTerm_proof_irrel M dep n _ hn, hnv]
      have hlenle : lv' ≤ nv :=
        (natLeF_eval_nat M trPred (var 0) (liftTerm 2 n) hNatLeWf hv0
          (wellScoped_liftTerm 2 hn) x env2 cEnv lv' nv hlvE hLiftN).1 hNatLeE
      have hws0 : SDMKFormula.WellScoped 0 0 φ = true := by
        simpa only [e2, e3] using hws
      have hvalid : sdMkValidAtLevel lvlv φ = true := by
        rcases Nat.exists_eq_succ_of_ne_zero hne with ⟨m, hm⟩
        rw [hm, sdMkValidAtLevel_succ_iff]
        exact hws0
      have hcast' : cv = sdMkAstNat φ := by
        rw [← e1]
        exact hcast
      have hbound : φ.len ≤ nv := by
        simpa only [hlen] using hlenle
      exact ⟨φ, hvalid, hws0, hcast', hbound⟩
  · rintro ⟨φ, hvalid, hws0, hcast, hbound⟩
    let zVal : HigherObj M.Carrier := baseObj M (M.natEmbed 0)
    let lVal : HigherObj M.Carrier := baseObj M (M.natEmbed φ.len)
    let env2 : Fin (dep + 2) → HigherObj M.Carrier :=
      choraPushEnv lVal (choraPushEnv zVal env)
    have hVar1Term : ChoraEvalTerm M (var 1) hv1 x env2 =
        baseObj M (M.natEmbed 0) := by
      simp only [env2, zVal, choraEvalTerm_var_succ_auto, choraEvalTerm_var_zero]
    have hVar0Term : ChoraEvalTerm M (var 0) hv0 x env2 =
        baseObj M (M.natEmbed φ.len) := by
      simp only [env2, lVal, choraEvalTerm_var_zero]
    have hLiftC : ChoraEvalTerm M (liftTerm 2 c) (wellScoped_liftTerm 2 hc)
        x env2 = baseObj M (M.natEmbed cv) := by
      simp only [env2, choraEvalTerm_liftTerm_succ, choraEvalTerm_liftTerm_zero_auto,
        choraEvalTerm_proof_irrel M dep c _ hc, hcv]
    have hLiftLvl : ChoraEvalTerm M (liftTerm 2 lvl) (wellScoped_liftTerm 2 hlvl)
        x env2 = baseObj M (M.natEmbed lvlv) := by
      simp only [env2, choraEvalTerm_liftTerm_succ, choraEvalTerm_liftTerm_zero_auto,
        choraEvalTerm_proof_irrel M dep lvl _ hlvl, hlvlv]
    have hLiftN : ChoraEvalTerm M (liftTerm 2 n) (wellScoped_liftTerm 2 hn)
        x env2 = baseObj M (M.natEmbed nv) := by
      simp only [env2, choraEvalTerm_liftTerm_succ, choraEvalTerm_liftTerm_zero_auto,
        choraEvalTerm_proof_irrel M dep n _ hn, hnv]
    have hZeroE : ChoraEvalWith M trPred (zeroF (var 1)) hZero x env2 cEnv :=
      (zeroF_eval M trPred (var 1) hZero hv1 x env2 cEnv).2 hVar1Term
    have hNatLeE : ChoraEvalWith M trPred
        (natLeF (var 0) (liftTerm 2 n)) hNatLeWf x env2 cEnv :=
      (natLeF_eval_nat M trPred (var 0) (liftTerm 2 n) hNatLeWf hv0
        (wellScoped_liftTerm 2 hn) x env2 cEnv φ.len nv hVar0Term hLiftN).2 hbound
    by_cases hlvlzero : lvlv = 0
    · have hZeroLift : ChoraEvalWith M trPred (zeroF (liftTerm 2 lvl))
          hZLift x env2 cEnv := by
        apply (zeroF_eval M trPred (liftTerm 2 lvl) hZLift
          (wellScoped_liftTerm 2 hlvl) x env2 cEnv).2
        simp only [hLiftLvl, hlvlzero]
      have hno0 : φ.noTr = true := by
        have hv := hvalid
        rw [hlvlzero, sdMkValidAtLevel_zero_iff] at hv
        exact hv.2
      have hWE : ChoraEvalWith M trPred
          (wMkFormF false (liftTerm 2 c) (var 1) (var 1) (var 0))
          hWFalse x env2 cEnv := by
        apply (wMkFormF_eval M trPred false (liftTerm 2 c) (var 1) (var 1) (var 0)
          (wellScoped_liftTerm 2 hc) hv1 hv1 hv0 hWFalse x env2 cEnv).2
        refine ⟨cv, 0, 0, φ.len, hLiftC, hVar1Term, hVar1Term, hVar0Term,
          φ, hws0, Or.inr hno0, hcast, rfl⟩
      have hB1E : ChoraEvalWith M trPred (mkValidFalseBranchF lvl c)
          hB1 x env2 cEnv :=
        (andF_eval_canonical M trPred (zeroF (liftTerm 2 lvl)) _
          (h := hB1) hZLift hWFalse x env2 cEnv).2 ⟨hZeroLift, hWE⟩
      have hOrE : ChoraEvalWith M trPred (mkValidAtLevelOrF lvl c)
          hOr x env2 cEnv :=
        (orF_eval_canon M trPred (mkValidFalseBranchF lvl c)
          (mkValidTrueBranchF lvl c) hOr hB1 hB2 x env2 cEnv).2 (Or.inl hB1E)
      have hRestE : ChoraEvalWith M trPred
          (andF (natLeF (var 0) (liftTerm 2 n)) (mkValidAtLevelOrF lvl c))
          hRest x env2 cEnv :=
        (andF_eval_canonical M trPred (natLeF (var 0) (liftTerm 2 n)) _
          (h := hRest) hNatLeWf hOr x env2 cEnv).2 ⟨hNatLeE, hOrE⟩
      have hBodyE : ChoraEvalWith M trPred (mkValidBoundBodyF lvl c n)
          hBody x env2 cEnv :=
        (andF_eval_canonical M trPred (zeroF (var 1)) _ (h := hBody)
          hZero hRest x env2 cEnv).2 ⟨hZeroE, hRestE⟩
      have hExistsE : ChoraEvalWith M trPred
          (existsF (mkValidBoundBodyF lvl c n))
          hExists1 x (choraPushEnv zVal env) cEnv :=
        (existsF_eval_canon M trPred _ hExists1 hBody
          x (choraPushEnv zVal env) cEnv).2 ⟨lVal, hBodyE⟩
      exact ⟨zVal, hExistsE⟩
    · have hNotZeroEv : ChoraEvalWith M trPred
          (notF (zeroF (liftTerm 2 lvl))) hNZLift x env2 cEnv := by
        apply (notF_eval M trPred (zeroF (liftTerm 2 lvl)) hNZLift x env2 cEnv).2
        intro hz
        have hzTerm : ChoraEvalTerm M (liftTerm 2 lvl)
            (wellScoped_liftTerm 2 hlvl) x env2 = baseObj M (M.natEmbed 0) :=
          (zeroF_eval M trPred (liftTerm 2 lvl) hZLift
            (wellScoped_liftTerm 2 hlvl) x env2 cEnv).1 hz
        have : lvlv = 0 :=
          M.natEmbed_inj (baseObj_injective M (hLiftLvl.symm.trans hzTerm))
        exact hlvlzero this
      have hWE : ChoraEvalWith M trPred
          (wMkFormF true (liftTerm 2 c) (var 1) (var 1) (var 0))
          hWTrue x env2 cEnv := by
        apply (wMkFormF_eval M trPred true (liftTerm 2 c) (var 1) (var 1) (var 0)
          (wellScoped_liftTerm 2 hc) hv1 hv1 hv0 hWTrue x env2 cEnv).2
        refine ⟨cv, 0, 0, φ.len, hLiftC, hVar1Term, hVar1Term, hVar0Term,
          φ, hws0, Or.inl rfl, hcast, rfl⟩
      have hB2E : ChoraEvalWith M trPred (mkValidTrueBranchF lvl c)
          hB2 x env2 cEnv :=
        (andF_eval_canonical M trPred (notF (zeroF (liftTerm 2 lvl))) _
          (h := hB2) hNZLift hWTrue x env2 cEnv).2 ⟨hNotZeroEv, hWE⟩
      have hOrE : ChoraEvalWith M trPred (mkValidAtLevelOrF lvl c)
          hOr x env2 cEnv :=
        (orF_eval_canon M trPred (mkValidFalseBranchF lvl c)
          (mkValidTrueBranchF lvl c) hOr hB1 hB2 x env2 cEnv).2 (Or.inr hB2E)
      have hRestE : ChoraEvalWith M trPred
          (andF (natLeF (var 0) (liftTerm 2 n)) (mkValidAtLevelOrF lvl c))
          hRest x env2 cEnv :=
        (andF_eval_canonical M trPred (natLeF (var 0) (liftTerm 2 n)) _
          (h := hRest) hNatLeWf hOr x env2 cEnv).2 ⟨hNatLeE, hOrE⟩
      have hBodyE : ChoraEvalWith M trPred (mkValidBoundBodyF lvl c n)
          hBody x env2 cEnv :=
        (andF_eval_canonical M trPred (zeroF (var 1)) _ (h := hBody)
          hZero hRest x env2 cEnv).2 ⟨hZeroE, hRestE⟩
      have hExistsE : ChoraEvalWith M trPred
          (existsF (mkValidBoundBodyF lvl c n))
          hExists1 x (choraPushEnv zVal env) cEnv :=
        (existsF_eval_canon M trPred _ hExists1 hBody
          x (choraPushEnv zVal env) cEnv).2 ⟨lVal, hBodyE⟩
      exact ⟨zVal, hExistsE⟩
