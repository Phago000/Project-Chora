/-
Copyright (c) 2026 Project Chora. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Project Chora
-/
module

public import Chora.OrigFreeInEvalFormExTail2F

/-!
# Evaluation of the existential free-in tail (variable and opening tokens)
-/
set_option linter.style.longLine false
set_option linter.unusedSimpArgs false
set_option linter.style.multiGoal false
set_option linter.style.numericProjections false
set_option linter.longDeclaration false
@[expose] public section

theorem origFreeInExTailF_eval_gen (M : UniverseModel.{u})
    (trPred : HigherObj M.Carrier → HigherObj M.Carrier → Prop) {d : ℕ}
    (exSeq i code k G : ChoraTerm)
    (hex : WellScopedChoraTerm d exSeq = true) (hi : WellScopedChoraTerm d i = true)
    (hc : WellScopedChoraTerm d code = true) (hk : WellScopedChoraTerm d k = true)
    (hG : WellScopedChoraTerm d G = true)
    (h : WellScopedChora d 0 (origFreeInExTailF.{u} exSeq i code k G) = true)
    (x : HigherObj M.Carrier) (env : Fin d → HigherObj M.Carrier)
    (cEnv : Fin 0 → MetaClass M.Carrier)
    (exv iv cv kv : ℕ)
    (hexe : ChoraEvalTerm M exSeq hex x env = baseObj M (M.natEmbed exv))
    (hie : ChoraEvalTerm M i hi x env = baseObj M (M.natEmbed iv))
    (hce : ChoraEvalTerm M code hc x env = baseObj M (M.natEmbed cv))
    (hke : ChoraEvalTerm M k hk x env = baseObj M (M.natEmbed kv))
    (gv : HigherObj M.Carrier) (hGv : ChoraEvalTerm M G hG x env = gv) :
    ChoraEvalWith M trPred (origFreeInExTailF.{u} exSeq i code k G) h x env cEnv ↔
      ∃ sv sl sr Pv : ℕ, ∃ A D : List ℕ,
        OrigSymVarPred iv sv ∧ OrigSymLpPred sl ∧ OrigSymRpPred sr ∧
        higherMem M (baseObj M (M.natEmbed (code3 2 Pv kv))) gv ∧
        kv ≠ iv ∧ Pv = origEncode D ∧
        exv = origEncode A ∧
        cv = origEncode (A ++ [sv] ++ [sl] ++ D ++ [sr]) := by
  have hbody := wf_existsF_body (wf_existsF_body h)
  have hstd1 := wf_andF_left hbody
  have hrestA := wf_andF_right hbody
  have hstd0 := wf_andF_left hrestA
  have hrestB := wf_andF_right hrestA
  have hsym := wf_andF_left hrestB
  have hrestC := wf_andF_right hrestB
  have hlp := wf_andF_left hrestC
  have htail := wf_andF_right hrestC
  have hvar1 : WellScopedChoraTerm (d + 2) (var 1) = true :=
    wellScoped_var (d := d + 2) (k := 1) (by omega)
  have hvar0 : WellScopedChoraTerm (d + 2) (var 0) = true :=
    wellScoped_var (d := d + 2) (by omega)
  have hli := wellScoped_liftTerm 2 hi
  have hlc := wellScoped_liftTerm 2 hc
  have hlk := wellScoped_liftTerm 2 hk
  have hlG := wellScoped_liftTerm 2 hG
  unfold origFreeInExTailF
  rw [existsF_eval_canon M trPred _ h (wf_existsF_body h) x env cEnv]
  constructor
  · rintro ⟨varw, hy⟩
    rw [existsF_eval_canon M trPred _ (wf_existsF_body h) hbody x
      (choraPushEnv varw env) cEnv] at hy
    rcases hy with ⟨lpw, hbodyE⟩
    rw [andF_eval_canon M trPred _ _ hbody hstd1 hrestA x _ cEnv] at hbodyE
    rcases hbodyE with ⟨hstd1E, hrestAE⟩
    rw [andF_eval_canon M trPred _ _ hrestA hstd0 hrestB x _ cEnv] at hrestAE
    rcases hrestAE with ⟨hstd0E, hrestBE⟩
    rw [andF_eval_canon M trPred _ _ hrestB hsym hrestC x _ cEnv] at hrestBE
    rcases hrestBE with ⟨hsymE, hrestCE⟩
    rw [andF_eval_canon M trPred _ _ hrestC hlp htail x _ cEnv] at hrestCE
    rcases hrestCE with ⟨hlpE, htailE⟩
    rcases (stdNatF_eval M trPred (var 1) hstd1 hvar1 x _ cEnv).1 hstd1E with ⟨varv, hvarv⟩
    rcases (stdNatF_eval M trPred (var 0) hstd0 hvar0 x _ cEnv).1 hstd0E with ⟨lpv, hlpv⟩
    have hvar1e : ChoraEvalTerm M (var 1) hvar1 x
        (choraPushEnv lpw (choraPushEnv varw env)) = varw := by
      rw [choraEvalTerm_var_succ_auto M lpw x (choraPushEnv varw env) hvar1]
      exact choraEvalTerm_var_zero M varw x env _
    have hvar0e : ChoraEvalTerm M (var 0) hvar0 x
        (choraPushEnv lpw (choraPushEnv varw env)) = lpw :=
      choraEvalTerm_var_zero M lpw x (choraPushEnv varw env) hvar0
    have hvarwEq : varw = baseObj M (M.natEmbed varv) := by rw [← hvar1e]; exact hvarv
    have hlpwEq : lpw = baseObj M (M.natEmbed lpv) := by rw [← hvar0e]; exact hlpv
    have hvarvE : ChoraEvalTerm M (var 1) hvar1 x
        (choraPushEnv lpw (choraPushEnv varw env)) = baseObj M (M.natEmbed varv) := by
      rw [hvar1e]; exact hvarwEq
    have hlpvE : ChoraEvalTerm M (var 0) hvar0 x
        (choraPushEnv lpw (choraPushEnv varw env)) = baseObj M (M.natEmbed lpv) := by
      rw [hvar0e]; exact hlpwEq
    have hliE : ChoraEvalTerm M (liftTerm 2 i) hli x
        (choraPushEnv lpw (choraPushEnv varw env)) = baseObj M (M.natEmbed iv) := by
      rw [eval_lift2 M i hli lpw varw x env hi, hie]
    have hlcE : ChoraEvalTerm M (liftTerm 2 code) hlc x
        (choraPushEnv lpw (choraPushEnv varw env)) = baseObj M (M.natEmbed cv) := by
      rw [eval_lift2 M code hlc lpw varw x env hc, hce]
    have hlkE : ChoraEvalTerm M (liftTerm 2 k) hlk x
        (choraPushEnv lpw (choraPushEnv varw env)) = baseObj M (M.natEmbed kv) := by
      rw [eval_lift2 M k hlk lpw varw x env hk, hke]
    have hlGE : ChoraEvalTerm M (liftTerm 2 G) hlG x
        (choraPushEnv lpw (choraPushEnv varw env)) = gv := by
      rw [eval_lift2 M G hlG lpw varw x env hG, hGv]
    have hsymR := (origSyntaxSymIdxF_eval_nat origSymVarR M trPred (liftTerm 2 i)
      (var 1) hli hvar1 hsym x (choraPushEnv lpw (choraPushEnv varw env)) cEnv iv varv
      hliE hvarvE).1 hsymE
    have hlpR := (origSyntaxSymAtF_eval_nat origSymLpR M trPred (var 0) hvar0 hlp x
      (choraPushEnv lpw (choraPushEnv varw env)) cEnv
      lpv hlpvE).1 hlpE
    have htailR := (origFreeInExTail2F_eval_gen M trPred (liftTerm 2 exSeq) (var 1)
      (var 0) (liftTerm 2 i) (liftTerm 2 code) (liftTerm 2 k) (liftTerm 2 G)
      (wellScoped_liftTerm 2 hex) hvar1 hvar0 hli hlc hlk hlG htail x
      (choraPushEnv lpw (choraPushEnv varw env)) cEnv
      exv varv lpv iv cv kv
      (by rw [eval_lift2 M exSeq (wellScoped_liftTerm 2 hex) lpw varw x env hex, hexe])
      hvarvE hlpvE hliE hlcE hlkE gv hlGE).1 htailE
    rcases hsymR with ⟨sv, hsvR, hvarvsv⟩
    rcases hlpR with ⟨sl, hslR, hlpvsl⟩
    rcases htailR with ⟨Pv, rv, ⟨sr, hsrr, hrv⟩, hmemR, hneq, A, B, C, D, E,
      hA, hB, hC, hD, hrvE, hcv⟩
    have hBe : B = [sv] := origEncode_injective (hB.symm.trans hvarvsv)
    have hCe : C = [sl] := origEncode_injective (hC.symm.trans hlpvsl)
    have hEe : E = [sr] := origEncode_injective (hrvE.symm.trans hrv)
    subst hBe; subst hCe; subst hEe
    exact ⟨sv, sl, sr, Pv, A, D, hsvR, hslR, hsrr, hmemR, hneq, hD, hA, hcv⟩
  · rintro ⟨sv, sl, sr, Pv, A, D, hsvR, hslR, hsrr, hmemv, hneq, hPvEq, hA, hcv⟩
    let varw : HigherObj M.Carrier := baseObj M (M.natEmbed (origEncode [sv]))
    let lpw : HigherObj M.Carrier := baseObj M (M.natEmbed (origEncode [sl]))
    let envR : Fin (d + 2) → HigherObj M.Carrier :=
      choraPushEnv lpw (choraPushEnv varw env)
    refine ⟨varw, ?_⟩
    rw [existsF_eval_canon M trPred _ (wf_existsF_body h) hbody x _ cEnv]
    refine ⟨lpw, ?_⟩
    rw [andF_eval_canon M trPred _ _ hbody hstd1 hrestA x _ cEnv]
    constructor
    · exact (stdNatF_eval M trPred (var 1) hstd1 hvar1 x _ cEnv).2 ⟨origEncode [sv], by
        dsimp only [envR, varw, lpw]
        rw [choraEvalTerm_var_succ_auto M _ x _ hvar1]
        exact choraEvalTerm_var_zero M _ x env _⟩
    rw [andF_eval_canon M trPred _ _ hrestA hstd0 hrestB x _ cEnv]
    constructor
    · exact (stdNatF_eval M trPred (var 0) hstd0 hvar0 x _ cEnv).2
        ⟨origEncode [sl], choraEvalTerm_var_zero M _ x _ hvar0⟩
    rw [andF_eval_canon M trPred _ _ hrestB hsym hrestC x _ cEnv]
    constructor
    · have hvarvE : ChoraEvalTerm M (var 1) hvar1 x envR =
          baseObj M (M.natEmbed (origEncode [sv])) := by
        dsimp only [envR, varw, lpw]
        rw [choraEvalTerm_var_succ_auto M _ x _ hvar1]
        exact choraEvalTerm_var_zero M _ x env _
      have hliE : ChoraEvalTerm M (liftTerm 2 i) hli x envR = baseObj M (M.natEmbed iv) := by
        dsimp only [envR, varw, lpw]
        rw [eval_lift2 M i hli _ _ x env hi, hie]
      exact (origSyntaxSymIdxF_eval_nat origSymVarR M trPred (liftTerm 2 i)
        (var 1) hli hvar1 hsym x envR cEnv iv (origEncode [sv]) hliE hvarvE).2
        ⟨sv, hsvR, rfl⟩
    rw [andF_eval_canon M trPred _ _ hrestC hlp htail x _ cEnv]
    constructor
    · have hlpvE : ChoraEvalTerm M (var 0) hvar0 x envR =
          baseObj M (M.natEmbed (origEncode [sl])) := by
        dsimp only [envR, varw, lpw]
        exact choraEvalTerm_var_zero M _ x _ hvar0
      exact (origSyntaxSymAtF_eval_nat origSymLpR M trPred (var 0) hvar0 hlp x envR cEnv
        (origEncode [sl]) hlpvE).2 ⟨sl, hslR, rfl⟩
    · have hvarvE : ChoraEvalTerm M (var 1) hvar1 x envR =
          baseObj M (M.natEmbed (origEncode [sv])) := by
        dsimp only [envR, varw, lpw]
        rw [choraEvalTerm_var_succ_auto M _ x _ hvar1]
        exact choraEvalTerm_var_zero M _ x env _
      have hlpvE : ChoraEvalTerm M (var 0) hvar0 x envR =
          baseObj M (M.natEmbed (origEncode [sl])) := by
        dsimp only [envR, varw, lpw]
        exact choraEvalTerm_var_zero M _ x _ hvar0
      have hliE : ChoraEvalTerm M (liftTerm 2 i) hli x envR = baseObj M (M.natEmbed iv) := by
        dsimp only [envR, varw, lpw]
        rw [eval_lift2 M i hli _ _ x env hi, hie]
      have hlcE : ChoraEvalTerm M (liftTerm 2 code) hlc x envR = baseObj M (M.natEmbed cv) := by
        dsimp only [envR, varw, lpw]
        rw [eval_lift2 M code hlc _ _ x env hc, hce]
      have hlkE : ChoraEvalTerm M (liftTerm 2 k) hlk x envR = baseObj M (M.natEmbed kv) := by
        dsimp only [envR, varw, lpw]
        rw [eval_lift2 M k hlk _ _ x env hk, hke]
      have hlGE : ChoraEvalTerm M (liftTerm 2 G) hlG x envR = gv := by
        dsimp only [envR, varw, lpw]
        rw [eval_lift2 M G hlG _ _ x env hG, hGv]
      have hlexE : ChoraEvalTerm M (liftTerm 2 exSeq) (wellScoped_liftTerm 2 hex) x envR =
          baseObj M (M.natEmbed exv) := by
        dsimp only [envR, varw, lpw]
        rw [eval_lift2 M exSeq (wellScoped_liftTerm 2 hex) _ _ x env hex, hexe]
      refine (origFreeInExTail2F_eval_gen M trPred (liftTerm 2 exSeq) (var 1) (var 0)
        (liftTerm 2 i) (liftTerm 2 code) (liftTerm 2 k) (liftTerm 2 G)
        (wellScoped_liftTerm 2 hex) hvar1 hvar0 hli hlc hlk hlG htail x envR cEnv
        exv (origEncode [sv]) (origEncode [sl]) iv cv kv hlexE hvarvE hlpvE hliE hlcE hlkE gv hlGE).2 ?_
      refine ⟨Pv, origEncode [sr], ⟨sr, hsrr, rfl⟩, hmemv, hneq,
        A, [sv], [sl], D, [sr], hA, rfl, rfl, hPvEq, rfl, ?_⟩
      exact hcv
