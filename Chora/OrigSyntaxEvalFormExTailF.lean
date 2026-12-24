/-
Copyright (c) 2026 Project Chora. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Project Chora
-/
module

public import Chora.OrigSyntaxEvalFormTailsF

/-!
# Evaluation of the existential-formula tails
-/
set_option linter.style.longLine false
set_option linter.unusedSimpArgs false
set_option linter.style.multiGoal false
set_option linter.style.numericProjections false
set_option linter.longDeclaration false
@[expose] public section
theorem origSyntaxExTail2F_eval_gen (M : UniverseModel.{u})
    (trPred : HigherObj M.Carrier → HigherObj M.Carrier → Prop) {d : ℕ}
    (exC varC lpC P code : ChoraTerm) (hex : WellScopedChoraTerm d exC = true)
    (hvar : WellScopedChoraTerm d varC = true) (hlp : WellScopedChoraTerm d lpC = true)
    (hP : WellScopedChoraTerm d P = true) (hc : WellScopedChoraTerm d code = true)
    (h : WellScopedChora d 0 (origSyntaxExTail2F.{u} exC varC lpC P code) = true)
    (x : HigherObj M.Carrier) (env : Fin d → HigherObj M.Carrier)
    (cEnv : Fin 0 → MetaClass M.Carrier) (exv varv lpv Pv cv : ℕ)
    (hexe : ChoraEvalTerm M exC hex x env = baseObj M (M.natEmbed exv))
    (hvare : ChoraEvalTerm M varC hvar x env = baseObj M (M.natEmbed varv))
    (hlpe : ChoraEvalTerm M lpC hlp x env = baseObj M (M.natEmbed lpv))
    (hPe : ChoraEvalTerm M P hP x env = baseObj M (M.natEmbed Pv))
    (hce : ChoraEvalTerm M code hc x env = baseObj M (M.natEmbed cv)) :
    ChoraEvalWith M trPred (origSyntaxExTail2F.{u} exC varC lpC P code) h x env cEnv ↔
      ∃ rv : ℕ, (∃ sr : ℕ, OrigSymRpPred sr ∧ rv = origEncode [sr]) ∧
        ∃ A B C D E : List ℕ, exv = origEncode A ∧ varv = origEncode B ∧
          lpv = origEncode C ∧ Pv = origEncode D ∧ rv = origEncode E ∧
          cv = origEncode (A ++ B ++ C ++ D ++ E) := by
  have hbody : WellScopedChora (d + 1) 0
      (andF (stdNatF (var 0))
        (andF (origSyntaxSymAtF.{u} origSymRpR (var 0))
          (origSyntaxCat5F.{u} (liftTerm 1 exC) (liftTerm 1 varC) (liftTerm 1 lpC)
            (liftTerm 1 P) (var 0) (liftTerm 1 code)))) = true := wf_existsF_body h
  have hstd := wf_andF_left hbody
  have hrest := wf_andF_right hbody
  have hrp := wf_andF_left hrest
  have hcat := wf_andF_right hrest
  have hvar0 : WellScopedChoraTerm (d + 1) (var 0) = true :=
    wellScoped_var (d := d + 1) (by omega)
  have hlex := wellScoped_liftTerm 1 hex
  have hlvar := wellScoped_liftTerm 1 hvar
  have hllp := wellScoped_liftTerm 1 hlp
  have hlP := wellScoped_liftTerm 1 hP
  have hlc := wellScoped_liftTerm 1 hc
  unfold origSyntaxExTail2F
  rw [existsF_eval_canon M trPred _ h hbody x env cEnv]
  constructor
  · rintro ⟨y, hy⟩
    rw [andF_eval_canon M trPred _ _ hbody hstd hrest x (choraPushEnv y env) cEnv] at hy
    rcases hy with ⟨hstdE, hrestE⟩
    rw [andF_eval_canon M trPred _ _ hrest hrp hcat x (choraPushEnv y env) cEnv] at hrestE
    rcases hrestE with ⟨hrpE, hcatE⟩
    rcases (stdNatF_eval M trPred (var 0) hstd hvar0 x (choraPushEnv y env) cEnv).1 hstdE with
      ⟨rv, hrv⟩
    have hrvE : ChoraEvalTerm M (var 0) hvar0 x (choraPushEnv y env) =
        baseObj M (M.natEmbed rv) := by
      rw [choraEvalTerm_var_zero M y x env hvar0]; exact hrv
    have hrpR := (origSyntaxSymAtF_eval_nat origSymRpR M trPred (var 0) hvar0 hrp x
      (choraPushEnv y env) cEnv rv hrvE).1 hrpE
    have hlexE : ChoraEvalTerm M (liftTerm 1 exC) hlex x (choraPushEnv y env) =
        baseObj M (M.natEmbed exv) := by rw [eval_lift1 M exC hlex y x env hex, hexe]
    have hlvarE : ChoraEvalTerm M (liftTerm 1 varC) hlvar x (choraPushEnv y env) =
        baseObj M (M.natEmbed varv) := by rw [eval_lift1 M varC hlvar y x env hvar, hvare]
    have hllpE : ChoraEvalTerm M (liftTerm 1 lpC) hllp x (choraPushEnv y env) =
        baseObj M (M.natEmbed lpv) := by rw [eval_lift1 M lpC hllp y x env hlp, hlpe]
    have hlPE : ChoraEvalTerm M (liftTerm 1 P) hlP x (choraPushEnv y env) =
        baseObj M (M.natEmbed Pv) := by rw [eval_lift1 M P hlP y x env hP, hPe]
    have hlcE : ChoraEvalTerm M (liftTerm 1 code) hlc x (choraPushEnv y env) =
        baseObj M (M.natEmbed cv) := by rw [eval_lift1 M code hlc y x env hc, hce]
    have hcatR := (origSyntaxCat5F_eval_gen M trPred (liftTerm 1 exC) (liftTerm 1 varC)
      (liftTerm 1 lpC) (liftTerm 1 P) (var 0) (liftTerm 1 code) hlex hlvar hllp hlP hvar0 hlc
      hcat x (choraPushEnv y env) cEnv exv varv lpv Pv rv cv
      hlexE hlvarE hllpE hlPE hrvE hlcE).1 hcatE
    exact ⟨rv, hrpR, hcatR⟩
  · rintro ⟨rv, ⟨sr, hsr, hrv⟩, A, B, C, D, E, hA, hB, hC, hD, hE, hcv⟩
    refine ⟨baseObj M (M.natEmbed rv), ?_⟩
    rw [andF_eval_canon M trPred _ _ hbody hstd hrest x _ cEnv]
    constructor
    · exact (stdNatF_eval M trPred (var 0) hstd hvar0 x _ cEnv).2
        ⟨rv, choraEvalTerm_var_zero M _ x env hvar0⟩
    rw [andF_eval_canon M trPred _ _ hrest hrp hcat x _ cEnv]
    constructor
    · exact (origSyntaxSymAtF_eval_nat origSymRpR M trPred (var 0) hvar0 hrp x _ cEnv rv
        (choraEvalTerm_var_zero M _ x env hvar0)).2 ⟨sr, hsr, hrv⟩
    · exact (origSyntaxCat5F_eval_gen M trPred (liftTerm 1 exC) (liftTerm 1 varC)
        (liftTerm 1 lpC) (liftTerm 1 P) (var 0) (liftTerm 1 code) hlex hlvar hllp hlP hvar0 hlc
        hcat x _ cEnv exv varv lpv Pv rv cv
        (by rw [eval_lift1 M exC hlex _ x env hex, hexe])
        (by rw [eval_lift1 M varC hlvar _ x env hvar, hvare])
        (by rw [eval_lift1 M lpC hllp _ x env hlp, hlpe])
        (by rw [eval_lift1 M P hlP _ x env hP, hPe])
        (choraEvalTerm_var_zero M _ x env hvar0)
        (by rw [eval_lift1 M code hlc _ x env hc, hce])).2
        ⟨A, B, C, D, E, hA, hB, hC, hD, hE, hcv⟩

private theorem origSyntaxExTailF_forward (M : UniverseModel.{u})
    (trPred : HigherObj M.Carrier → HigherObj M.Carrier → Prop) {d : ℕ}
    (exC varC code G : ChoraTerm) (hex : WellScopedChoraTerm d exC = true)
    (hvar : WellScopedChoraTerm d varC = true) (hc : WellScopedChoraTerm d code = true)
    (hG : WellScopedChoraTerm d G = true)
    (h : WellScopedChora d 0 (origSyntaxExTailF.{u} exC varC code G) = true)
    (x : HigherObj M.Carrier) (env : Fin d → HigherObj M.Carrier)
    (cEnv : Fin 0 → MetaClass M.Carrier) (exv varv cv : ℕ)
    (hexe : ChoraEvalTerm M exC hex x env = baseObj M (M.natEmbed exv))
    (hvare : ChoraEvalTerm M varC hvar x env = baseObj M (M.natEmbed varv))
    (hce : ChoraEvalTerm M code hc x env = baseObj M (M.natEmbed cv))
    (gv : HigherObj M.Carrier) (hGv : ChoraEvalTerm M G hG x env = gv) :
    ChoraEvalWith M trPred (origSyntaxExTailF.{u} exC varC code G) h x env cEnv →
      ∃ lpv Pv : ℕ, ∃ A B C D E : List ℕ,
        (∃ sl : ℕ, OrigSymLpPred sl ∧ lpv = origEncode [sl]) ∧
        higherMem M (baseObj M (M.natEmbed (code3 2 Pv 0))) gv ∧
        (∃ sr : ℕ, OrigSymRpPred sr ∧ E = [sr]) ∧
        exv = origEncode A ∧ varv = origEncode B ∧ lpv = origEncode C ∧
        Pv = origEncode D ∧ cv = origEncode (A ++ B ++ C ++ D ++ E) := by
    intro hE
    have hbody := wf_existsF_body (wf_existsF_body h)
    have hstd1 := wf_andF_left hbody
    have hrestA := wf_andF_right hbody
    have hstd0 := wf_andF_left hrestA
    have hrestB := wf_andF_right hrestA
    have hlp := wf_andF_left hrestB
    have hrestC := wf_andF_right hrestB
    have hch := wf_andF_left hrestC
    have htail := wf_andF_right hrestC
    have hvar1 : WellScopedChoraTerm (d + 2) (var 1) = true :=
      wellScoped_var (d := d + 2) (k := 1) (by omega)
    have hvar0 : WellScopedChoraTerm (d + 2) (var 0) = true :=
      wellScoped_var (d := d + 2) (by omega)
    have hlex := wellScoped_liftTerm 2 hex
    have hlvar := wellScoped_liftTerm 2 hvar
    have hlc := wellScoped_liftTerm 2 hc
    have hlG := wellScoped_liftTerm 2 hG
    unfold origSyntaxExTailF at hE
    rw [existsF_eval_canon M trPred _ h (wf_existsF_body h) x env cEnv] at hE
    rcases hE with ⟨lpw, hy⟩
    rw [existsF_eval_canon M trPred _ (wf_existsF_body h) hbody x
      (choraPushEnv lpw env) cEnv] at hy
    rcases hy with ⟨Pw, hbodyE⟩
    rw [andF_eval_canon M trPred _ _ hbody hstd1 hrestA x _ cEnv] at hbodyE
    rcases hbodyE with ⟨hstd1E, hrestAE⟩
    rw [andF_eval_canon M trPred _ _ hrestA hstd0 hrestB x _ cEnv] at hrestAE
    rcases hrestAE with ⟨hstd0E, hrestBE⟩
    rw [andF_eval_canon M trPred _ _ hrestB hlp hrestC x _ cEnv] at hrestBE
    rcases hrestBE with ⟨hlpE, hrestCE⟩
    rw [andF_eval_canon M trPred _ _ hrestC hch htail x _ cEnv] at hrestCE
    rcases hrestCE with ⟨hchE, htailE⟩
    rcases (stdNatF_eval M trPred (var 1) hstd1 hvar1 x _ cEnv).1 hstd1E with ⟨lpv, hlpv⟩
    rcases (stdNatF_eval M trPred (var 0) hstd0 hvar0 x _ cEnv).1 hstd0E with ⟨Pv, hPv⟩
    have hvar1e : ChoraEvalTerm M (var 1) hvar1 x
        (choraPushEnv Pw (choraPushEnv lpw env)) = lpw := by
      rw [choraEvalTerm_var_succ_auto M Pw x (choraPushEnv lpw env) hvar1]
      exact choraEvalTerm_var_zero M lpw x env _
    have hvar0e : ChoraEvalTerm M (var 0) hvar0 x
        (choraPushEnv Pw (choraPushEnv lpw env)) = Pw :=
      choraEvalTerm_var_zero M Pw x (choraPushEnv lpw env) hvar0
    have hlpwEq : lpw = baseObj M (M.natEmbed lpv) := by rw [← hvar1e]; exact hlpv
    have hPwEq : Pw = baseObj M (M.natEmbed Pv) := by rw [← hvar0e]; exact hPv
    have hlpvE : ChoraEvalTerm M (var 1) hvar1 x
        (choraPushEnv Pw (choraPushEnv lpw env)) = baseObj M (M.natEmbed lpv) := by
      rw [hvar1e]; exact hlpwEq
    have hPvE : ChoraEvalTerm M (var 0) hvar0 x
        (choraPushEnv Pw (choraPushEnv lpw env)) = baseObj M (M.natEmbed Pv) := by
      rw [hvar0e]; exact hPwEq
    have hlpR := (origSyntaxSymAtF_eval_nat origSymLpR M trPred (var 1) hvar1 hlp x
      (choraPushEnv Pw (choraPushEnv lpw env)) cEnv
      lpv hlpvE).1 hlpE
    have hlGE : ChoraEvalTerm M (liftTerm 2 G) hlG x
        (choraPushEnv Pw (choraPushEnv lpw env)) = gv := by
      rw [eval_lift2 M G hlG Pw lpw x env hG, hGv]
    have hchR := (origSyntaxFormChildF_eval_nat M trPred (var 0) (liftTerm 2 G) hvar0 hlG hch x
      (choraPushEnv Pw (choraPushEnv lpw env)) cEnv Pv hPvE gv hlGE).1 hchE
    have hlexE : ChoraEvalTerm M (liftTerm 2 exC) hlex x
        (choraPushEnv Pw (choraPushEnv lpw env)) = baseObj M (M.natEmbed exv) := by
      rw [eval_lift2 M exC hlex Pw lpw x env hex, hexe]
    have hlvarE : ChoraEvalTerm M (liftTerm 2 varC) hlvar x
        (choraPushEnv Pw (choraPushEnv lpw env)) = baseObj M (M.natEmbed varv) := by
      rw [eval_lift2 M varC hlvar Pw lpw x env hvar, hvare]
    have hlcE : ChoraEvalTerm M (liftTerm 2 code) hlc x
        (choraPushEnv Pw (choraPushEnv lpw env)) = baseObj M (M.natEmbed cv) := by
      rw [eval_lift2 M code hlc Pw lpw x env hc, hce]
    have htailR := (origSyntaxExTail2F_eval_gen M trPred (liftTerm 2 exC) (liftTerm 2 varC)
      (var 1) (var 0) (liftTerm 2 code) hlex hlvar hvar1 hvar0 hlc htail x
      (choraPushEnv Pw (choraPushEnv lpw env)) cEnv
      exv varv lpv Pv cv hlexE hlvarE hlpvE hPvE hlcE).1 htailE
    rcases hlpR with ⟨sl, hsl, hlpvsl⟩
    rcases htailR with ⟨rv, ⟨sr, hsr, hrvsr⟩, A, B, C, D, E, hA, hB, hC, hD, hrvE, hcv⟩
    have hE : E = [sr] := origEncode_injective (hrvE.symm.trans hrvsr)
    exact ⟨lpv, Pv, A, B, C, D, E, ⟨sl, hsl, hlpvsl⟩, hchR, ⟨sr, hsr, hE⟩,
      hA, hB, hC, hD, hcv⟩

private theorem origSyntaxExTailF_reverse (M : UniverseModel.{u})
    (trPred : HigherObj M.Carrier → HigherObj M.Carrier → Prop) {d : ℕ}
    (exC varC code G : ChoraTerm) (hex : WellScopedChoraTerm d exC = true)
    (hvar : WellScopedChoraTerm d varC = true) (hc : WellScopedChoraTerm d code = true)
    (hG : WellScopedChoraTerm d G = true)
    (h : WellScopedChora d 0 (origSyntaxExTailF.{u} exC varC code G) = true)
    (x : HigherObj M.Carrier) (env : Fin d → HigherObj M.Carrier)
    (cEnv : Fin 0 → MetaClass M.Carrier) (exv varv cv : ℕ)
    (hexe : ChoraEvalTerm M exC hex x env = baseObj M (M.natEmbed exv))
    (hvare : ChoraEvalTerm M varC hvar x env = baseObj M (M.natEmbed varv))
    (hce : ChoraEvalTerm M code hc x env = baseObj M (M.natEmbed cv))
    (gv : HigherObj M.Carrier) (hGv : ChoraEvalTerm M G hG x env = gv) :
    (∃ lpv Pv : ℕ, ∃ A B C D E : List ℕ,
        (∃ sl : ℕ, OrigSymLpPred sl ∧ lpv = origEncode [sl]) ∧
        higherMem M (baseObj M (M.natEmbed (code3 2 Pv 0))) gv ∧
        (∃ sr : ℕ, OrigSymRpPred sr ∧ E = [sr]) ∧
        exv = origEncode A ∧ varv = origEncode B ∧ lpv = origEncode C ∧
        Pv = origEncode D ∧ cv = origEncode (A ++ B ++ C ++ D ++ E)) →
    ChoraEvalWith M trPred (origSyntaxExTailF.{u} exC varC code G) h x env cEnv := by
    have hbody := wf_existsF_body (wf_existsF_body h)
    have hstd1 := wf_andF_left hbody
    have hrestA := wf_andF_right hbody
    have hstd0 := wf_andF_left hrestA
    have hrestB := wf_andF_right hrestA
    have hlp := wf_andF_left hrestB
    have hrestC := wf_andF_right hrestB
    have hch := wf_andF_left hrestC
    have htail := wf_andF_right hrestC
    have hvar1 : WellScopedChoraTerm (d + 2) (var 1) = true :=
      wellScoped_var (d := d + 2) (k := 1) (by omega)
    have hvar0 : WellScopedChoraTerm (d + 2) (var 0) = true :=
      wellScoped_var (d := d + 2) (by omega)
    have hlex := wellScoped_liftTerm 2 hex
    have hlvar := wellScoped_liftTerm 2 hvar
    have hlc := wellScoped_liftTerm 2 hc
    have hlG := wellScoped_liftTerm 2 hG
    unfold origSyntaxExTailF
    rw [existsF_eval_canon M trPred _ h (wf_existsF_body h) x env cEnv]
    rintro ⟨lpv, Pv, A, B, C, D, E, ⟨sl, hsl, hlpv⟩, hchmem, ⟨sr, hsr, hE⟩,
        hA, hB, hC, hD, hcv⟩
    let lpw : HigherObj M.Carrier := baseObj M (M.natEmbed lpv)
    let Pw : HigherObj M.Carrier := baseObj M (M.natEmbed Pv)
    let envR : Fin (d + 2) → HigherObj M.Carrier :=
      choraPushEnv Pw (choraPushEnv lpw env)
    refine ⟨lpw, ?_⟩
    rw [existsF_eval_canon M trPred _ (wf_existsF_body h) hbody x _ cEnv]
    refine ⟨Pw, ?_⟩
    rw [andF_eval_canon M trPred _ _ hbody hstd1 hrestA x _ cEnv]
    constructor
    · exact (stdNatF_eval M trPred (var 1) hstd1 hvar1 x _ cEnv).2 ⟨lpv, by
        dsimp only [envR, lpw, Pw]
        rw [choraEvalTerm_var_succ_auto M _ x _ hvar1]
        exact choraEvalTerm_var_zero M _ x env _⟩
    rw [andF_eval_canon M trPred _ _ hrestA hstd0 hrestB x _ cEnv]
    constructor
    · exact (stdNatF_eval M trPred (var 0) hstd0 hvar0 x _ cEnv).2
        ⟨Pv, choraEvalTerm_var_zero M _ x _ hvar0⟩
    rw [andF_eval_canon M trPred _ _ hrestB hlp hrestC x _ cEnv]
    constructor
    · have hlpvE : ChoraEvalTerm M (var 1) hvar1 x envR = baseObj M (M.natEmbed lpv) := by
        dsimp only [envR, lpw, Pw]
        rw [choraEvalTerm_var_succ_auto M _ x _ hvar1]
        exact choraEvalTerm_var_zero M _ x env _
      exact (origSyntaxSymAtF_eval_nat origSymLpR M trPred (var 1) hvar1 hlp x envR cEnv
        lpv hlpvE).2 ⟨sl, hsl, hlpv⟩
    rw [andF_eval_canon M trPred _ _ hrestC hch htail x _ cEnv]
    constructor
    · have hPvE : ChoraEvalTerm M (var 0) hvar0 x envR = baseObj M (M.natEmbed Pv) :=
        choraEvalTerm_var_zero M _ x _ hvar0
      have hlGE : ChoraEvalTerm M (liftTerm 2 G) hlG x envR = gv := by
        dsimp only [envR, lpw, Pw]
        rw [eval_lift2 M G hlG _ _ x env hG, hGv]
      exact (origSyntaxFormChildF_eval_nat M trPred (var 0) (liftTerm 2 G) hvar0 hlG hch x envR cEnv Pv hPvE gv hlGE).2 hchmem
    · have hlpvE : ChoraEvalTerm M (var 1) hvar1 x envR = baseObj M (M.natEmbed lpv) := by
        dsimp only [envR, lpw, Pw]
        rw [choraEvalTerm_var_succ_auto M _ x _ hvar1]
        exact choraEvalTerm_var_zero M _ x env _
      have hPvE : ChoraEvalTerm M (var 0) hvar0 x envR = baseObj M (M.natEmbed Pv) :=
        choraEvalTerm_var_zero M _ x _ hvar0
      have hlexE : ChoraEvalTerm M (liftTerm 2 exC) hlex x envR = baseObj M (M.natEmbed exv) := by
        dsimp only [envR, lpw, Pw]
        rw [eval_lift2 M exC hlex _ _ x env hex, hexe]
      have hlvarE : ChoraEvalTerm M (liftTerm 2 varC) hlvar x envR = baseObj M (M.natEmbed varv) := by
        dsimp only [envR, lpw, Pw]
        rw [eval_lift2 M varC hlvar _ _ x env hvar, hvare]
      have hlcE : ChoraEvalTerm M (liftTerm 2 code) hlc x envR = baseObj M (M.natEmbed cv) := by
        dsimp only [envR, lpw, Pw]
        rw [eval_lift2 M code hlc _ _ x env hc, hce]
      exact (origSyntaxExTail2F_eval_gen M trPred (liftTerm 2 exC) (liftTerm 2 varC)
        (var 1) (var 0) (liftTerm 2 code) hlex hlvar hvar1 hvar0 hlc htail x envR cEnv
        exv varv lpv Pv cv hlexE hlvarE hlpvE hPvE hlcE).2
        ⟨origEncode [sr], ⟨sr, hsr, rfl⟩, A, B, C, D, E, hA, hB, hC, hD,
          by rw [hE], hcv⟩

theorem origSyntaxExTailF_eval_gen (M : UniverseModel.{u})
    (trPred : HigherObj M.Carrier → HigherObj M.Carrier → Prop) {d : ℕ}
    (exC varC code G : ChoraTerm) (hex : WellScopedChoraTerm d exC = true)
    (hvar : WellScopedChoraTerm d varC = true) (hc : WellScopedChoraTerm d code = true)
    (hG : WellScopedChoraTerm d G = true)
    (h : WellScopedChora d 0 (origSyntaxExTailF.{u} exC varC code G) = true)
    (x : HigherObj M.Carrier) (env : Fin d → HigherObj M.Carrier)
    (cEnv : Fin 0 → MetaClass M.Carrier) (exv varv cv : ℕ)
    (hexe : ChoraEvalTerm M exC hex x env = baseObj M (M.natEmbed exv))
    (hvare : ChoraEvalTerm M varC hvar x env = baseObj M (M.natEmbed varv))
    (hce : ChoraEvalTerm M code hc x env = baseObj M (M.natEmbed cv))
    (gv : HigherObj M.Carrier) (hGv : ChoraEvalTerm M G hG x env = gv) :
    ChoraEvalWith M trPred (origSyntaxExTailF.{u} exC varC code G) h x env cEnv ↔
      ∃ lpv Pv : ℕ, ∃ A B C D E : List ℕ,
        (∃ sl : ℕ, OrigSymLpPred sl ∧ lpv = origEncode [sl]) ∧
        higherMem M (baseObj M (M.natEmbed (code3 2 Pv 0))) gv ∧
        (∃ sr : ℕ, OrigSymRpPred sr ∧ E = [sr]) ∧
        exv = origEncode A ∧ varv = origEncode B ∧ lpv = origEncode C ∧
        Pv = origEncode D ∧ cv = origEncode (A ++ B ++ C ++ D ++ E) := by
  exact ⟨origSyntaxExTailF_forward M trPred exC varC code G hex hvar hc hG h x env cEnv exv varv cv hexe hvare hce gv hGv, origSyntaxExTailF_reverse M trPred exC varC code G hex hvar hc hG h x env cEnv exv varv cv hexe hvare hce gv hGv⟩
