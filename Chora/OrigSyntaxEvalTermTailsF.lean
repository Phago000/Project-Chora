/-
Copyright (c) 2026 Project Chora. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Project Chora
-/
module

public import Chora.OrigSyntaxEvalTermBaseF

/-!
# Evaluation of the existential tails of the term rules

The tails are evaluated with an abstract child formula: `origSyntaxChildEval`
fixes its intended natural-code semantics, so the kernel never unfolds a
concrete child formula inside the composite tests.
-/
set_option linter.style.longLine false
set_option linter.unusedSimpArgs false
set_option linter.style.multiGoal false
set_option linter.style.numericProjections false
set_option linter.longDeclaration false
@[expose] public section

/-- Evaluation of the wrapping tail with an abstract child formula. -/
theorem origSyntaxWrapTailF_eval_gen (M : UniverseModel.{u})
    (trPred : HigherObj M.Carrier → HigherObj M.Carrier → Prop) {d : ℕ}
    (child : ChoraTerm → ChoraTerm → ChoraFormula) (ck : ℕ)
    (hchild : origSyntaxChildEval M trPred child ck)
    (u l c G : ChoraTerm) (hu : WellScopedChoraTerm d u = true)
    (hl : WellScopedChoraTerm d l = true) (hc : WellScopedChoraTerm d c = true)
    (hG : WellScopedChoraTerm d G = true)
    (h : WellScopedChora d 0 (origSyntaxWrapTailF.{u} child u l c G) = true)
    (x : HigherObj M.Carrier) (env : Fin d → HigherObj M.Carrier)
    (cEnv : Fin 0 → MetaClass M.Carrier) (uv lv cv : ℕ)
    (hue : ChoraEvalTerm M u hu x env = baseObj M (M.natEmbed uv))
    (hle : ChoraEvalTerm M l hl x env = baseObj M (M.natEmbed lv))
    (hce : ChoraEvalTerm M c hc x env = baseObj M (M.natEmbed cv))
    (gv : HigherObj M.Carrier) (hGv : ChoraEvalTerm M G hG x env = gv) :
    ChoraEvalWith M trPred (origSyntaxWrapTailF.{u} child u l c G) h x env cEnv ↔
      ∃ tv rv : ℕ,
        higherMem M (baseObj M (M.natEmbed (code3 ck tv 0))) gv ∧
        (∃ sv : ℕ, OrigSymRpPred sv ∧ rv = origEncode [sv]) ∧
        ∃ A B C D : List ℕ, uv = origEncode A ∧ lv = origEncode B ∧
          tv = origEncode C ∧ rv = origEncode D ∧ cv = origEncode (A ++ B ++ C ++ D) := by
  have hbody : WellScopedChora (d + 2) 0
      (andF (stdNatF (var 1)) (andF (stdNatF (var 0))
        (andF (child (var 1) (liftTerm 2 G))
          (andF (origSyntaxSymAtF.{u} origSymRpR (var 0))
            (origSeqConcat4F.{u} (liftTerm 2 u) (liftTerm 2 l) (var 1) (var 0)
              (liftTerm 2 c)))))) = true := wf_existsF_body (wf_existsF_body h)
  have hstd1 := wf_andF_left hbody
  have hrestA := wf_andF_right hbody
  have hstd0 := wf_andF_left hrestA
  have hrestB := wf_andF_right hrestA
  have hch := wf_andF_left hrestB
  have hrestC := wf_andF_right hrestB
  have hrp := wf_andF_left hrestC
  have hcat := wf_andF_right hrestC
  have hvar1 : WellScopedChoraTerm (d + 2) (var 1) = true :=
    wellScoped_var (d := d + 2) (k := 1) (by omega)
  have hvar0 : WellScopedChoraTerm (d + 2) (var 0) = true :=
    wellScoped_var (d := d + 2) (by omega)
  have hlu : WellScopedChoraTerm (d + 2) (liftTerm 2 u) = true := wellScoped_liftTerm 2 hu
  have hll : WellScopedChoraTerm (d + 2) (liftTerm 2 l) = true := wellScoped_liftTerm 2 hl
  have hlc : WellScopedChoraTerm (d + 2) (liftTerm 2 c) = true := wellScoped_liftTerm 2 hc
  have hlG : WellScopedChoraTerm (d + 2) (liftTerm 2 G) = true := wellScoped_liftTerm 2 hG
  unfold origSyntaxWrapTailF
  rw [existsF_eval_canon M trPred _ h (wf_existsF_body h) x env cEnv]
  constructor
  · rintro ⟨tvw, hy⟩
    rw [existsF_eval_canon M trPred _ (wf_existsF_body h) hbody x
      (choraPushEnv tvw env) cEnv] at hy
    rcases hy with ⟨rvw, hbodyE⟩
    rw [andF_eval_canon M trPred _ _ hbody hstd1 hrestA x
      (choraPushEnv rvw (choraPushEnv tvw env)) cEnv] at hbodyE
    rcases hbodyE with ⟨hstd1E, hrestAE⟩
    rw [andF_eval_canon M trPred _ _ hrestA hstd0 hrestB x _ cEnv] at hrestAE
    rcases hrestAE with ⟨hstd0E, hrestBE⟩
    rw [andF_eval_canon M trPred _ _ hrestB hch hrestC x _ cEnv] at hrestBE
    rcases hrestBE with ⟨hchE, hrestCE⟩
    rw [andF_eval_canon M trPred _ _ hrestC hrp hcat x _ cEnv] at hrestCE
    rcases hrestCE with ⟨hrpE, hcatE⟩
    rcases (stdNatF_eval M trPred (var 1) hstd1 hvar1 x _ cEnv).1 hstd1E with ⟨tv, htv⟩
    rcases (stdNatF_eval M trPred (var 0) hstd0 hvar0 x _ cEnv).1 hstd0E with ⟨rv, hrv⟩
    have hvar1e : ChoraEvalTerm M (var 1) hvar1 x
        (choraPushEnv rvw (choraPushEnv tvw env)) = tvw := by
      rw [choraEvalTerm_var_succ_auto M rvw x (choraPushEnv tvw env) hvar1]
      exact choraEvalTerm_var_zero M tvw x env _
    have hvar0e : ChoraEvalTerm M (var 0) hvar0 x
        (choraPushEnv rvw (choraPushEnv tvw env)) = rvw :=
      choraEvalTerm_var_zero M rvw x (choraPushEnv tvw env) hvar0
    have htvw : tvw = baseObj M (M.natEmbed tv) := by rw [← hvar1e]; exact htv
    have hrvw : rvw = baseObj M (M.natEmbed rv) := by rw [← hvar0e]; exact hrv
    have htvE : ChoraEvalTerm M (var 1) hvar1 x
        (choraPushEnv rvw (choraPushEnv tvw env)) = baseObj M (M.natEmbed tv) := by
      rw [hvar1e]; exact htvw
    have hrvE : ChoraEvalTerm M (var 0) hvar0 x
        (choraPushEnv rvw (choraPushEnv tvw env)) = baseObj M (M.natEmbed rv) := by
      rw [hvar0e]; exact hrvw
    have hGl : ChoraEvalTerm M (liftTerm 2 G) hlG x
        (choraPushEnv rvw (choraPushEnv tvw env)) = gv := by
      rw [eval_lift2 M G hlG rvw tvw x env hG, hGv]
    have hchmem := (hchild (var 1) (liftTerm 2 G) hvar1 hlG hch x
      (choraPushEnv rvw (choraPushEnv tvw env)) cEnv tv htvE gv hGl).1 hchE
    have hrpR := (origSyntaxSymAtF_eval_nat origSymRpR M trPred (var 0) hvar0 hrp x
      (choraPushEnv rvw (choraPushEnv tvw env)) cEnv rv hrvE).1 hrpE
    have huE : ChoraEvalTerm M (liftTerm 2 u) hlu x
        (choraPushEnv rvw (choraPushEnv tvw env)) = baseObj M (M.natEmbed uv) := by
      rw [eval_lift2 M u hlu rvw tvw x env hu, hue]
    have hlE : ChoraEvalTerm M (liftTerm 2 l) hll x
        (choraPushEnv rvw (choraPushEnv tvw env)) = baseObj M (M.natEmbed lv) := by
      rw [eval_lift2 M l hll rvw tvw x env hl, hle]
    have hcE : ChoraEvalTerm M (liftTerm 2 c) hlc x
        (choraPushEnv rvw (choraPushEnv tvw env)) = baseObj M (M.natEmbed cv) := by
      rw [eval_lift2 M c hlc rvw tvw x env hc, hce]
    have hcatR := (origSeqConcat4F_eval_nat M trPred (liftTerm 2 u) (liftTerm 2 l)
      (var 1) (var 0) (liftTerm 2 c) hlu hll hvar1 hvar0 hlc hcat x _ cEnv
      uv lv tv rv cv huE hlE htvE hrvE hcE).1 hcatE
    rcases hrpR with ⟨sv, hsv, hrvsv⟩
    rcases hcatR with ⟨A, B, C, D, hA, hB, hC, hD, hcv⟩
    exact ⟨tv, rv, hchmem, ⟨sv, hsv, hrvsv⟩, A, B, C, D, hA, hB, hC, hD, hcv⟩
  · rintro ⟨tv, rv, hchmem, ⟨sv, hsv, hrvsv⟩, A, B, C, D, hA, hB, hC, hD, hcv⟩
    refine ⟨baseObj M (M.natEmbed tv), ?_⟩
    rw [existsF_eval_canon M trPred _ (wf_existsF_body h) hbody x
      (choraPushEnv (baseObj M (M.natEmbed tv)) env) cEnv]
    refine ⟨baseObj M (M.natEmbed rv), ?_⟩
    rw [andF_eval_canon M trPred _ _ hbody hstd1 hrestA x _ cEnv]
    constructor
    · exact (stdNatF_eval M trPred (var 1) hstd1 hvar1 x _ cEnv).2
        ⟨tv, choraEvalTerm_var_succ_auto M (baseObj M (M.natEmbed rv)) x
          (choraPushEnv (baseObj M (M.natEmbed tv)) env) hvar1 |> fun h => by
            rw [h]; exact choraEvalTerm_var_zero M _ x env _⟩
    rw [andF_eval_canon M trPred _ _ hrestA hstd0 hrestB x _ cEnv]
    constructor
    · exact (stdNatF_eval M trPred (var 0) hstd0 hvar0 x _ cEnv).2
        ⟨rv, choraEvalTerm_var_zero M _ x _ hvar0⟩
    rw [andF_eval_canon M trPred _ _ hrestB hch hrestC x _ cEnv]
    constructor
    · have htvE : ChoraEvalTerm M (var 1) hvar1 x
          (choraPushEnv (baseObj M (M.natEmbed rv)) (choraPushEnv (baseObj M (M.natEmbed tv)) env)) =
          baseObj M (M.natEmbed tv) := by
        rw [choraEvalTerm_var_succ_auto M (baseObj M (M.natEmbed rv)) x
          (choraPushEnv (baseObj M (M.natEmbed tv)) env) hvar1]
        exact choraEvalTerm_var_zero M _ x env _
      have hGl : ChoraEvalTerm M (liftTerm 2 G) hlG x
          (choraPushEnv (baseObj M (M.natEmbed rv)) (choraPushEnv (baseObj M (M.natEmbed tv)) env)) = gv := by
        rw [eval_lift2 M G hlG _ _ x env hG, hGv]
      exact (hchild (var 1) (liftTerm 2 G) hvar1 hlG hch x
        (choraPushEnv (baseObj M (M.natEmbed rv))
          (choraPushEnv (baseObj M (M.natEmbed tv)) env)) cEnv tv htvE gv hGl).2 hchmem
    rw [andF_eval_canon M trPred _ _ hrestC hrp hcat x _ cEnv]
    constructor
    · have hrvE : ChoraEvalTerm M (var 0) hvar0 x
          (choraPushEnv (baseObj M (M.natEmbed rv)) (choraPushEnv (baseObj M (M.natEmbed tv)) env)) =
          baseObj M (M.natEmbed rv) := choraEvalTerm_var_zero M _ x _ hvar0
      exact (origSyntaxSymAtF_eval_nat origSymRpR M trPred (var 0) hvar0 hrp x _ cEnv rv hrvE).2
        ⟨sv, hsv, hrvsv⟩
    · have htvE : ChoraEvalTerm M (var 1) hvar1 x
          (choraPushEnv (baseObj M (M.natEmbed rv)) (choraPushEnv (baseObj M (M.natEmbed tv)) env)) =
          baseObj M (M.natEmbed tv) := by
        rw [choraEvalTerm_var_succ_auto M (baseObj M (M.natEmbed rv)) x
          (choraPushEnv (baseObj M (M.natEmbed tv)) env) hvar1]
        exact choraEvalTerm_var_zero M _ x env _
      have hrvE : ChoraEvalTerm M (var 0) hvar0 x
          (choraPushEnv (baseObj M (M.natEmbed rv)) (choraPushEnv (baseObj M (M.natEmbed tv)) env)) =
          baseObj M (M.natEmbed rv) := choraEvalTerm_var_zero M _ x _ hvar0
      have huE : ChoraEvalTerm M (liftTerm 2 u) hlu x
          (choraPushEnv (baseObj M (M.natEmbed rv)) (choraPushEnv (baseObj M (M.natEmbed tv)) env)) =
          baseObj M (M.natEmbed uv) := by
        rw [eval_lift2 M u hlu _ _ x env hu, hue]
      have hlE : ChoraEvalTerm M (liftTerm 2 l) hll x
          (choraPushEnv (baseObj M (M.natEmbed rv)) (choraPushEnv (baseObj M (M.natEmbed tv)) env)) =
          baseObj M (M.natEmbed lv) := by
        rw [eval_lift2 M l hll _ _ x env hl, hle]
      have hcE : ChoraEvalTerm M (liftTerm 2 c) hlc x
          (choraPushEnv (baseObj M (M.natEmbed rv)) (choraPushEnv (baseObj M (M.natEmbed tv)) env)) =
          baseObj M (M.natEmbed cv) := by
        rw [eval_lift2 M c hlc _ _ x env hc, hce]
      exact (origSeqConcat4F_eval_nat M trPred (liftTerm 2 u) (liftTerm 2 l)
        (var 1) (var 0) (liftTerm 2 c) hlu hll hvar1 hvar0 hlc hcat x _ cEnv
        uv lv tv rv cv huE hlE htvE hrvE hcE).2 ⟨A, B, C, D, hA, hB, hC, hD, hcv⟩

/-- Evaluation of the indexed-symbol tail. -/
theorem origSyntaxIdx3TailF_eval_gen {R : ℕ → ℕ → ℕ → Prop} (r : ChoraRel3.{u} R)
    (M : UniverseModel.{u})
    (trPred : HigherObj M.Carrier → HigherObj M.Carrier → Prop) {d : ℕ}
    (i ℓ code G : ChoraTerm) (hi : WellScopedChoraTerm d i = true)
    (hl : WellScopedChoraTerm d ℓ = true) (hc : WellScopedChoraTerm d code = true)
    (hG : WellScopedChoraTerm d G = true)
    (h : WellScopedChora d 0 (origSyntaxIdx3TailF.{u} r i ℓ code G) = true)
    (x : HigherObj M.Carrier) (env : Fin d → HigherObj M.Carrier)
    (cEnv : Fin 0 → MetaClass M.Carrier) (iv lv cv : ℕ)
    (hie : ChoraEvalTerm M i hi x env = baseObj M (M.natEmbed iv))
    (hle : ChoraEvalTerm M ℓ hl x env = baseObj M (M.natEmbed lv))
    (hce : ChoraEvalTerm M code hc x env = baseObj M (M.natEmbed cv))
    (gv : HigherObj M.Carrier) (hGv : ChoraEvalTerm M G hG x env = gv) :
    ChoraEvalWith M trPred (origSyntaxIdx3TailF.{u} r i ℓ code G) h x env cEnv ↔
      ∃ sv : ℕ, ∃ argsC : List ℕ, R iv lv sv ∧
        higherMem M (baseObj M (M.natEmbed (code3 1 (origEncode argsC) lv))) gv ∧
        cv = origEncode ([sv] ++ argsC) := by
  have hbody : WellScopedChora (d + 2) 0
      (andF (stdNatF (var 1)) (andF (stdNatF (var 0))
        (andF (origSyntaxSymIdx2F.{u} r (liftTerm 2 i) (liftTerm 2 ℓ) (var 1))
          (andF (origSyntaxListChildF (var 0) (liftTerm 2 ℓ) (liftTerm 2 G))
            (origSeqConcatF.{u} (var 1) (var 0) (liftTerm 2 code)))))) = true :=
    wf_existsF_body (wf_existsF_body h)
  have hstd1 := wf_andF_left hbody
  have hrestA := wf_andF_right hbody
  have hstd0 := wf_andF_left hrestA
  have hrestB := wf_andF_right hrestA
  have hsym := wf_andF_left hrestB
  have hrestC := wf_andF_right hrestB
  have hlist := wf_andF_left hrestC
  have hcat := wf_andF_right hrestC
  have hvar1 : WellScopedChoraTerm (d + 2) (var 1) = true :=
    wellScoped_var (d := d + 2) (k := 1) (by omega)
  have hvar0 : WellScopedChoraTerm (d + 2) (var 0) = true :=
    wellScoped_var (d := d + 2) (by omega)
  have hli : WellScopedChoraTerm (d + 2) (liftTerm 2 i) = true := wellScoped_liftTerm 2 hi
  have hll : WellScopedChoraTerm (d + 2) (liftTerm 2 ℓ) = true := wellScoped_liftTerm 2 hl
  have hlc : WellScopedChoraTerm (d + 2) (liftTerm 2 code) = true := wellScoped_liftTerm 2 hc
  have hlG : WellScopedChoraTerm (d + 2) (liftTerm 2 G) = true := wellScoped_liftTerm 2 hG
  unfold origSyntaxIdx3TailF
  rw [existsF_eval_canon M trPred _ h (wf_existsF_body h) x env cEnv]
  constructor
  · rintro ⟨scw, hy⟩
    rw [existsF_eval_canon M trPred _ (wf_existsF_body h) hbody x
      (choraPushEnv scw env) cEnv] at hy
    rcases hy with ⟨argsw, hbodyE⟩
    rw [andF_eval_canon M trPred _ _ hbody hstd1 hrestA x _ cEnv] at hbodyE
    rcases hbodyE with ⟨hstd1E, hrestAE⟩
    rw [andF_eval_canon M trPred _ _ hrestA hstd0 hrestB x _ cEnv] at hrestAE
    rcases hrestAE with ⟨hstd0E, hrestBE⟩
    rw [andF_eval_canon M trPred _ _ hrestB hsym hrestC x _ cEnv] at hrestBE
    rcases hrestBE with ⟨hsymE, hrestCE⟩
    rw [andF_eval_canon M trPred _ _ hrestC hlist hcat x _ cEnv] at hrestCE
    rcases hrestCE with ⟨hlistE, hcatE⟩
    rcases (stdNatF_eval M trPred (var 1) hstd1 hvar1 x _ cEnv).1 hstd1E with ⟨scv, hsc⟩
    rcases (stdNatF_eval M trPred (var 0) hstd0 hvar0 x _ cEnv).1 hstd0E with ⟨argsv, hargs⟩
    have hvar1e : ChoraEvalTerm M (var 1) hvar1 x
        (choraPushEnv argsw (choraPushEnv scw env)) = scw := by
      rw [choraEvalTerm_var_succ_auto M argsw x (choraPushEnv scw env) hvar1]
      exact choraEvalTerm_var_zero M scw x env _
    have hvar0e : ChoraEvalTerm M (var 0) hvar0 x
        (choraPushEnv argsw (choraPushEnv scw env)) = argsw :=
      choraEvalTerm_var_zero M argsw x (choraPushEnv scw env) hvar0
    have hscw : scw = baseObj M (M.natEmbed scv) := by rw [← hvar1e]; exact hsc
    have hargsw : argsw = baseObj M (M.natEmbed argsv) := by rw [← hvar0e]; exact hargs
    have hscE : ChoraEvalTerm M (var 1) hvar1 x
        (choraPushEnv argsw (choraPushEnv scw env)) = baseObj M (M.natEmbed scv) := by
      rw [hvar1e]; exact hscw
    have hargsE : ChoraEvalTerm M (var 0) hvar0 x
        (choraPushEnv argsw (choraPushEnv scw env)) = baseObj M (M.natEmbed argsv) := by
      rw [hvar0e]; exact hargsw
    have hliE : ChoraEvalTerm M (liftTerm 2 i) hli x
        (choraPushEnv argsw (choraPushEnv scw env)) = baseObj M (M.natEmbed iv) := by
      rw [eval_lift2 M i hli argsw scw x env hi, hie]
    have hllE : ChoraEvalTerm M (liftTerm 2 ℓ) hll x
        (choraPushEnv argsw (choraPushEnv scw env)) = baseObj M (M.natEmbed lv) := by
      rw [eval_lift2 M ℓ hll argsw scw x env hl, hle]
    have hlGE : ChoraEvalTerm M (liftTerm 2 G) hlG x
        (choraPushEnv argsw (choraPushEnv scw env)) = gv := by
      rw [eval_lift2 M G hlG argsw scw x env hG, hGv]
    have hsymR := (origSyntaxSymIdx2F_eval_nat r M trPred (liftTerm 2 i) (liftTerm 2 ℓ)
      (var 1) hli hll hvar1 hsym x _ cEnv iv lv scv hliE hllE hscE).1 hsymE
    have hlistR := (origSyntaxListChildF_eval_nat M trPred (var 0) (liftTerm 2 ℓ)
      (liftTerm 2 G) hvar0 hll hlG hlist x _ cEnv argsv lv hargsE hllE gv hlGE).1 hlistE
    have hcatR := (origSeqConcatF_eval_nat M trPred (var 1) (var 0) (liftTerm 2 code)
      hvar1 hvar0 hlc hcat x _ cEnv scv argsv cv hscE hargsE
      (by rw [eval_lift2 M code hlc argsw scw x env hc, hce])).1 hcatE
    rcases hsymR with ⟨sv, hsvR, hscv⟩
    rcases hcatR with ⟨A, B, hA, hB, hcv⟩
    have hAe : A = [sv] := origEncode_injective (hA.symm.trans hscv)
    subst hAe
    exact ⟨sv, B, hsvR, by rw [← hB]; exact hlistR, by rw [hcv]⟩
  · rintro ⟨sv, argsC, hsvR, hlistmem, hcv⟩
    let envR : Fin (d + 2) → HigherObj M.Carrier :=
      choraPushEnv (baseObj M (M.natEmbed (origEncode argsC)))
        (choraPushEnv (baseObj M (M.natEmbed (origEncode [sv]))) env)
    refine ⟨baseObj M (M.natEmbed (origEncode [sv])), ?_⟩
    rw [existsF_eval_canon M trPred _ (wf_existsF_body h) hbody x
      (choraPushEnv (baseObj M (M.natEmbed (origEncode [sv]))) env) cEnv]
    refine ⟨baseObj M (M.natEmbed (origEncode argsC)), ?_⟩
    rw [andF_eval_canon M trPred _ _ hbody hstd1 hrestA x _ cEnv]
    constructor
    · exact (stdNatF_eval M trPred (var 1) hstd1 hvar1 x _ cEnv).2
        ⟨origEncode [sv], by
          rw [choraEvalTerm_var_succ_auto M (baseObj M (M.natEmbed (origEncode argsC))) x
            (choraPushEnv (baseObj M (M.natEmbed (origEncode [sv]))) env) hvar1]
          exact choraEvalTerm_var_zero M _ x env _⟩
    rw [andF_eval_canon M trPred _ _ hrestA hstd0 hrestB x _ cEnv]
    constructor
    · exact (stdNatF_eval M trPred (var 0) hstd0 hvar0 x _ cEnv).2
        ⟨origEncode argsC, choraEvalTerm_var_zero M _ x _ hvar0⟩
    rw [andF_eval_canon M trPred _ _ hrestB hsym hrestC x _ cEnv]
    constructor
    · have hscE : ChoraEvalTerm M (var 1) hvar1 x envR =
          baseObj M (M.natEmbed (origEncode [sv])) := by
        dsimp only [envR]
        rw [choraEvalTerm_var_succ_auto M _ x _ hvar1]
        exact choraEvalTerm_var_zero M _ x env _
      have hliE : ChoraEvalTerm M (liftTerm 2 i) hli x envR = baseObj M (M.natEmbed iv) := by
        dsimp only [envR]
        rw [eval_lift2 M i hli _ _ x env hi, hie]
      have hllE : ChoraEvalTerm M (liftTerm 2 ℓ) hll x envR = baseObj M (M.natEmbed lv) := by
        dsimp only [envR]
        rw [eval_lift2 M ℓ hll _ _ x env hl, hle]
      exact (origSyntaxSymIdx2F_eval_nat r M trPred (liftTerm 2 i) (liftTerm 2 ℓ)
        (var 1) hli hll hvar1 hsym x envR cEnv iv lv (origEncode [sv]) hliE hllE hscE).2
        ⟨sv, hsvR, rfl⟩
    rw [andF_eval_canon M trPred _ _ hrestC hlist hcat x _ cEnv]
    constructor
    · have hargsE : ChoraEvalTerm M (var 0) hvar0 x envR =
          baseObj M (M.natEmbed (origEncode argsC)) :=
        choraEvalTerm_var_zero M _ x _ hvar0
      have hllE : ChoraEvalTerm M (liftTerm 2 ℓ) hll x envR = baseObj M (M.natEmbed lv) := by
        dsimp only [envR]
        rw [eval_lift2 M ℓ hll _ _ x env hl, hle]
      have hlGE : ChoraEvalTerm M (liftTerm 2 G) hlG x envR = gv := by
        dsimp only [envR]
        rw [eval_lift2 M G hlG _ _ x env hG, hGv]
      exact (origSyntaxListChildF_eval_nat M trPred (var 0) (liftTerm 2 ℓ)
        (liftTerm 2 G) hvar0 hll hlG hlist x envR cEnv (origEncode argsC) lv
        hargsE hllE gv hlGE).2 hlistmem
    · have hscE : ChoraEvalTerm M (var 1) hvar1 x envR =
          baseObj M (M.natEmbed (origEncode [sv])) := by
        dsimp only [envR]
        rw [choraEvalTerm_var_succ_auto M _ x _ hvar1]
        exact choraEvalTerm_var_zero M _ x env _
      have hargsE : ChoraEvalTerm M (var 0) hvar0 x envR =
          baseObj M (M.natEmbed (origEncode argsC)) :=
        choraEvalTerm_var_zero M _ x _ hvar0
      have hcE : ChoraEvalTerm M (liftTerm 2 code) hlc x envR = baseObj M (M.natEmbed cv) := by
        dsimp only [envR]
        rw [eval_lift2 M code hlc _ _ x env hc, hce]
      exact (origSeqConcatF_eval_nat M trPred (var 1) (var 0) (liftTerm 2 code)
        hvar1 hvar0 hlc hcat x envR cEnv (origEncode [sv]) (origEncode argsC) cv
        hscE hargsE hcE).2 ⟨[sv], argsC, rfl, rfl, hcv⟩
