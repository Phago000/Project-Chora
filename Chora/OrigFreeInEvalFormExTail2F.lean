/-
Copyright (c) 2026 Project Chora. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Project Chora
-/
module

public import Chora.OrigFreeInEvalFormBaseF

/-!
# Evaluation of the existential free-in tail (child, inequality, closing tokens)
-/
set_option linter.style.longLine false
set_option linter.unusedSimpArgs false
set_option linter.style.multiGoal false
set_option linter.style.numericProjections false
set_option linter.longDeclaration false
@[expose] public section

theorem origFreeInExTail2F_eval_gen (M : UniverseModel.{u})
    (trPred : HigherObj M.Carrier → HigherObj M.Carrier → Prop) {d : ℕ}
    (exSeq varSeq lpSeq i code k G : ChoraTerm)
    (hex : WellScopedChoraTerm d exSeq = true) (hvar : WellScopedChoraTerm d varSeq = true)
    (hlp : WellScopedChoraTerm d lpSeq = true) (hi : WellScopedChoraTerm d i = true)
    (hc : WellScopedChoraTerm d code = true) (hk : WellScopedChoraTerm d k = true)
    (hG : WellScopedChoraTerm d G = true)
    (h : WellScopedChora d 0
      (origFreeInExTail2F.{u} exSeq varSeq lpSeq i code k G) = true)
    (x : HigherObj M.Carrier) (env : Fin d → HigherObj M.Carrier)
    (cEnv : Fin 0 → MetaClass M.Carrier)
    (exv varv lpv iv cv kv : ℕ)
    (hexe : ChoraEvalTerm M exSeq hex x env = baseObj M (M.natEmbed exv))
    (hvare : ChoraEvalTerm M varSeq hvar x env = baseObj M (M.natEmbed varv))
    (hlpe : ChoraEvalTerm M lpSeq hlp x env = baseObj M (M.natEmbed lpv))
    (hie : ChoraEvalTerm M i hi x env = baseObj M (M.natEmbed iv))
    (hce : ChoraEvalTerm M code hc x env = baseObj M (M.natEmbed cv))
    (hke : ChoraEvalTerm M k hk x env = baseObj M (M.natEmbed kv))
    (gv : HigherObj M.Carrier) (hGv : ChoraEvalTerm M G hG x env = gv) :
    ChoraEvalWith M trPred
      (origFreeInExTail2F.{u} exSeq varSeq lpSeq i code k G) h x env cEnv ↔
      ∃ Pv rv : ℕ,
        (∃ sr : ℕ, OrigSymRpPred sr ∧ rv = origEncode [sr]) ∧
        higherMem M (baseObj M (M.natEmbed (code3 2 Pv kv))) gv ∧
        kv ≠ iv ∧
        ∃ A B C D E : List ℕ, exv = origEncode A ∧ varv = origEncode B ∧
          lpv = origEncode C ∧ Pv = origEncode D ∧ rv = origEncode E ∧
          cv = origEncode (A ++ B ++ C ++ D ++ E) := by
  have hbody := wf_existsF_body (wf_existsF_body h)
  have hstd1 := wf_andF_left hbody
  have hrestA := wf_andF_right hbody
  have hstd0 := wf_andF_left hrestA
  have hrestB := wf_andF_right hrestA
  have hrp := wf_andF_left hrestB
  have hrestC := wf_andF_right hrestB
  have hmem := wf_andF_left hrestC
  have hrestD := wf_andF_right hrestC
  have hnot := wf_andF_left hrestD
  have hcat := wf_andF_right hrestD
  have hvar1 : WellScopedChoraTerm (d + 2) (var 1) = true :=
    wellScoped_var (d := d + 2) (k := 1) (by omega)
  have hvar0 : WellScopedChoraTerm (d + 2) (var 0) = true :=
    wellScoped_var (d := d + 2) (by omega)
  have hlex := wellScoped_liftTerm 2 hex
  have hlvar := wellScoped_liftTerm 2 hvar
  have hllp := wellScoped_liftTerm 2 hlp
  have hli := wellScoped_liftTerm 2 hi
  have hlc := wellScoped_liftTerm 2 hc
  have hlk := wellScoped_liftTerm 2 hk
  have hlG := wellScoped_liftTerm 2 hG
  unfold origFreeInExTail2F
  rw [existsF_eval_canon M trPred _ h (wf_existsF_body h) x env cEnv]
  constructor
  · rintro ⟨Pw, hy⟩
    rw [existsF_eval_canon M trPred _ (wf_existsF_body h) hbody x
      (choraPushEnv Pw env) cEnv] at hy
    rcases hy with ⟨rw, hbodyE⟩
    rw [andF_eval_canon M trPred _ _ hbody hstd1 hrestA x _ cEnv] at hbodyE
    rcases hbodyE with ⟨hstd1E, hrestAE⟩
    rw [andF_eval_canon M trPred _ _ hrestA hstd0 hrestB x _ cEnv] at hrestAE
    rcases hrestAE with ⟨hstd0E, hrestBE⟩
    rw [andF_eval_canon M trPred _ _ hrestB hrp hrestC x _ cEnv] at hrestBE
    rcases hrestBE with ⟨hrpE, hrestCE⟩
    rw [andF_eval_canon M trPred _ _ hrestC hmem hrestD x _ cEnv] at hrestCE
    rcases hrestCE with ⟨hmemE, hrestDE⟩
    rw [andF_eval_canon M trPred _ _ hrestD hnot hcat x _ cEnv] at hrestDE
    rcases hrestDE with ⟨hnotE, hcatE⟩
    rcases (stdNatF_eval M trPred (var 1) hstd1 hvar1 x _ cEnv).1 hstd1E with ⟨Pv, hPv⟩
    rcases (stdNatF_eval M trPred (var 0) hstd0 hvar0 x _ cEnv).1 hstd0E with ⟨rv, hrv⟩
    have hvar1e : ChoraEvalTerm M (var 1) hvar1 x
        (choraPushEnv rw (choraPushEnv Pw env)) = Pw := by
      rw [choraEvalTerm_var_succ_auto M rw x (choraPushEnv Pw env) hvar1]
      exact choraEvalTerm_var_zero M Pw x env _
    have hvar0e : ChoraEvalTerm M (var 0) hvar0 x
        (choraPushEnv rw (choraPushEnv Pw env)) = rw :=
      choraEvalTerm_var_zero M rw x (choraPushEnv Pw env) hvar0
    have hPwEq : Pw = baseObj M (M.natEmbed Pv) := by rw [← hvar1e]; exact hPv
    have hrwEq : rw = baseObj M (M.natEmbed rv) := by rw [← hvar0e]; exact hrv
    have hPvE : ChoraEvalTerm M (var 1) hvar1 x
        (choraPushEnv rw (choraPushEnv Pw env)) = baseObj M (M.natEmbed Pv) := by
      rw [hvar1e]; exact hPwEq
    have hrvE : ChoraEvalTerm M (var 0) hvar0 x
        (choraPushEnv rw (choraPushEnv Pw env)) = baseObj M (M.natEmbed rv) := by
      rw [hvar0e]; exact hrwEq
    have hrpR := (origSyntaxSymAtF_eval_nat origSymRpR M trPred (var 0) hvar0 hrp x _ cEnv
      rv hrvE).1 hrpE
    have hlkE : ChoraEvalTerm M (liftTerm 2 k) hlk x
        (choraPushEnv rw (choraPushEnv Pw env)) = baseObj M (M.natEmbed kv) := by
      rw [eval_lift2 M k hlk rw Pw x env hk, hke]
    have hliE : ChoraEvalTerm M (liftTerm 2 i) hli x
        (choraPushEnv rw (choraPushEnv Pw env)) = baseObj M (M.natEmbed iv) := by
      rw [eval_lift2 M i hli rw Pw x env hi, hie]
    have hlGE : ChoraEvalTerm M (liftTerm 2 G) hlG x
        (choraPushEnv rw (choraPushEnv Pw env)) = gv := by
      rw [eval_lift2 M G hlG rw Pw x env hG, hGv]
    have hmemR := (origFreeInMemNatF_eval_nat M trPred 2 (var 1) (liftTerm 2 k)
      (liftTerm 2 G) hvar1 hlk hlG hmem x (choraPushEnv rw (choraPushEnv Pw env))
      cEnv Pv kv hPvE hlkE gv hlGE).1 hmemE
    have hnotR := (origFreeInEvalFormNotEq_eval_nat M trPred (liftTerm 2 k) (liftTerm 2 i)
      hlk hli hnot x (choraPushEnv rw (choraPushEnv Pw env)) cEnv kv iv
      hlkE hliE).1 hnotE
    have hlexE : ChoraEvalTerm M (liftTerm 2 exSeq) hlex x
        (choraPushEnv rw (choraPushEnv Pw env)) = baseObj M (M.natEmbed exv) := by
      rw [eval_lift2 M exSeq hlex rw Pw x env hex, hexe]
    have hlvarE : ChoraEvalTerm M (liftTerm 2 varSeq) hlvar x
        (choraPushEnv rw (choraPushEnv Pw env)) = baseObj M (M.natEmbed varv) := by
      rw [eval_lift2 M varSeq hlvar rw Pw x env hvar, hvare]
    have hllpE : ChoraEvalTerm M (liftTerm 2 lpSeq) hllp x
        (choraPushEnv rw (choraPushEnv Pw env)) = baseObj M (M.natEmbed lpv) := by
      rw [eval_lift2 M lpSeq hllp rw Pw x env hlp, hlpe]
    have hlcE : ChoraEvalTerm M (liftTerm 2 code) hlc x
        (choraPushEnv rw (choraPushEnv Pw env)) = baseObj M (M.natEmbed cv) := by
      rw [eval_lift2 M code hlc rw Pw x env hc, hce]
    have hcatR := (origSyntaxCat5F_eval_gen M trPred (liftTerm 2 exSeq) (liftTerm 2 varSeq)
      (liftTerm 2 lpSeq) (var 1) (var 0) (liftTerm 2 code)
      hlex hlvar hllp hvar1 hvar0 hlc hcat x (choraPushEnv rw (choraPushEnv Pw env)) cEnv
      exv varv lpv Pv rv cv hlexE hlvarE hllpE hPvE hrvE hlcE).1 hcatE
    exact ⟨Pv, rv, hrpR, hmemR, hnotR, hcatR⟩
  · rintro ⟨Pv, rv, ⟨sr, hsr, hrv⟩, hmemv, hneq, A, B, C, D, E,
      hA, hB, hC, hD, hEeq, hcvProof⟩
    let Pw : HigherObj M.Carrier := baseObj M (M.natEmbed Pv)
    let rw : HigherObj M.Carrier := baseObj M (M.natEmbed rv)
    let envR : Fin (d + 2) → HigherObj M.Carrier :=
      choraPushEnv rw (choraPushEnv Pw env)
    refine ⟨Pw, ?_⟩
    rw [existsF_eval_canon M trPred _ (wf_existsF_body h) hbody x _ cEnv]
    refine ⟨rw, ?_⟩
    rw [andF_eval_canon M trPred _ _ hbody hstd1 hrestA x _ cEnv]
    constructor
    · exact (stdNatF_eval M trPred (var 1) hstd1 hvar1 x _ cEnv).2 ⟨Pv, by
        dsimp only [envR, Pw, rw]
        rw [choraEvalTerm_var_succ_auto M _ x _ hvar1]
        exact choraEvalTerm_var_zero M _ x env _⟩
    rw [andF_eval_canon M trPred _ _ hrestA hstd0 hrestB x _ cEnv]
    constructor
    · exact (stdNatF_eval M trPred (var 0) hstd0 hvar0 x _ cEnv).2
        ⟨rv, choraEvalTerm_var_zero M _ x _ hvar0⟩
    rw [andF_eval_canon M trPred _ _ hrestB hrp hrestC x _ cEnv]
    constructor
    · have hrvE : ChoraEvalTerm M (var 0) hvar0 x envR = baseObj M (M.natEmbed rv) := by
        dsimp only [envR, Pw, rw]
        exact choraEvalTerm_var_zero M _ x _ hvar0
      exact (origSyntaxSymAtF_eval_nat origSymRpR M trPred (var 0) hvar0 hrp x envR cEnv
        rv hrvE).2 ⟨sr, hsr, hrv⟩
    rw [andF_eval_canon M trPred _ _ hrestC hmem hrestD x _ cEnv]
    constructor
    · have hPvE : ChoraEvalTerm M (var 1) hvar1 x envR = baseObj M (M.natEmbed Pv) := by
        dsimp only [envR, Pw, rw]
        rw [choraEvalTerm_var_succ_auto M _ x _ hvar1]
        exact choraEvalTerm_var_zero M _ x env _
      have hlkE : ChoraEvalTerm M (liftTerm 2 k) hlk x envR = baseObj M (M.natEmbed kv) := by
        dsimp only [envR, Pw, rw]
        rw [eval_lift2 M k hlk _ _ x env hk, hke]
      have hlGE : ChoraEvalTerm M (liftTerm 2 G) hlG x envR = gv := by
        dsimp only [envR, Pw, rw]
        rw [eval_lift2 M G hlG _ _ x env hG, hGv]
      exact (origFreeInMemNatF_eval_nat M trPred 2 (var 1) (liftTerm 2 k)
        (liftTerm 2 G) hvar1 hlk hlG hmem x envR cEnv Pv kv hPvE hlkE gv hlGE).2 hmemv
    rw [andF_eval_canon M trPred _ _ hrestD hnot hcat x _ cEnv]
    constructor
    · have hlkE : ChoraEvalTerm M (liftTerm 2 k) hlk x envR = baseObj M (M.natEmbed kv) := by
        dsimp only [envR, Pw, rw]
        rw [eval_lift2 M k hlk _ _ x env hk, hke]
      have hliE : ChoraEvalTerm M (liftTerm 2 i) hli x envR = baseObj M (M.natEmbed iv) := by
        dsimp only [envR, Pw, rw]
        rw [eval_lift2 M i hli _ _ x env hi, hie]
      exact (origFreeInEvalFormNotEq_eval_nat M trPred (liftTerm 2 k) (liftTerm 2 i)
        hlk hli hnot x envR cEnv kv iv hlkE hliE).2 hneq
    · have hPvE : ChoraEvalTerm M (var 1) hvar1 x envR = baseObj M (M.natEmbed Pv) := by
        dsimp only [envR, Pw, rw]
        rw [choraEvalTerm_var_succ_auto M _ x _ hvar1]
        exact choraEvalTerm_var_zero M _ x env _
      have hrvE : ChoraEvalTerm M (var 0) hvar0 x envR = baseObj M (M.natEmbed rv) := by
        dsimp only [envR, Pw, rw]
        exact choraEvalTerm_var_zero M _ x _ hvar0
      have hlexE : ChoraEvalTerm M (liftTerm 2 exSeq) hlex x envR = baseObj M (M.natEmbed exv) := by
        dsimp only [envR, Pw, rw]
        rw [eval_lift2 M exSeq hlex _ _ x env hex, hexe]
      have hlvarE : ChoraEvalTerm M (liftTerm 2 varSeq) hlvar x envR = baseObj M (M.natEmbed varv) := by
        dsimp only [envR, Pw, rw]
        rw [eval_lift2 M varSeq hlvar _ _ x env hvar, hvare]
      have hllpE : ChoraEvalTerm M (liftTerm 2 lpSeq) hllp x envR = baseObj M (M.natEmbed lpv) := by
        dsimp only [envR, Pw, rw]
        rw [eval_lift2 M lpSeq hllp _ _ x env hlp, hlpe]
      have hlcE : ChoraEvalTerm M (liftTerm 2 code) hlc x envR =
          baseObj M (M.natEmbed cv) := by
        dsimp only [envR, Pw, rw]
        rw [eval_lift2 M code hlc _ _ x env hc, hce]
      exact (origSyntaxCat5F_eval_gen M trPred (liftTerm 2 exSeq) (liftTerm 2 varSeq)
        (liftTerm 2 lpSeq) (var 1) (var 0) (liftTerm 2 code)
        hlex hlvar hllp hvar1 hvar0 hlc hcat x envR cEnv
        exv varv lpv Pv rv cv
        hlexE hlvarE hllpE hPvE hrvE hlcE).2
        ⟨A, B, C, D, E, hA, hB, hC, hD, hEeq, hcvProof⟩
