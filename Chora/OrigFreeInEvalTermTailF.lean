/-
Copyright (c) 2026 Project Chora. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Project Chora
-/
module

public import Chora.OrigFreeInEvalTermBaseF

/-!
# Evaluation of the unary and indexed free-in tails
-/
set_option linter.style.longLine false
set_option linter.unusedSimpArgs false
set_option linter.style.multiGoal false
set_option linter.style.numericProjections false
set_option linter.longDeclaration false
@[expose] public section

theorem origFreeInUnaryTailF_eval_gen (M : UniverseModel.{u})
    (trPred : HigherObj M.Carrier → HigherObj M.Carrier → Prop) {d : ℕ}
    (child : ChoraTerm → ChoraTerm → ChoraTerm → ChoraFormula)
    (Q : ℕ → ℕ → HigherObj M.Carrier → Prop)
    (hchild : OrigFreeInChildEval M trPred child Q)
    (u l code k G : ChoraTerm) (hu : WellScopedChoraTerm d u = true)
    (hl : WellScopedChoraTerm d l = true) (hc : WellScopedChoraTerm d code = true)
    (hk : WellScopedChoraTerm d k = true) (hG : WellScopedChoraTerm d G = true)
    (h : WellScopedChora d 0 (origFreeInUnaryTailF.{u} child u l code k G) = true)
    (x : HigherObj M.Carrier) (env : Fin d → HigherObj M.Carrier)
    (cEnv : Fin 0 → MetaClass M.Carrier) (uv lv cv kv : ℕ)
    (hue : ChoraEvalTerm M u hu x env = baseObj M (M.natEmbed uv))
    (hle : ChoraEvalTerm M l hl x env = baseObj M (M.natEmbed lv))
    (hce : ChoraEvalTerm M code hc x env = baseObj M (M.natEmbed cv))
    (hke : ChoraEvalTerm M k hk x env = baseObj M (M.natEmbed kv))
    (gv : HigherObj M.Carrier) (hGv : ChoraEvalTerm M G hG x env = gv) :
    ChoraEvalWith M trPred (origFreeInUnaryTailF.{u} child u l code k G) h x env cEnv ↔
      ∃ tv rv : ℕ, Q tv kv gv ∧
        (∃ sr : ℕ, OrigSymRpPred sr ∧ rv = origEncode [sr]) ∧
        ∃ A B C D : List ℕ, uv = origEncode A ∧ lv = origEncode B ∧
          tv = origEncode C ∧ rv = origEncode D ∧ cv = origEncode (A ++ B ++ C ++ D) := by
  have hbody := wf_existsF_body (wf_existsF_body h)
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
  have hlu := wellScoped_liftTerm 2 hu
  have hll := wellScoped_liftTerm 2 hl
  have hlc := wellScoped_liftTerm 2 hc
  have hlk := wellScoped_liftTerm 2 hk
  have hlG := wellScoped_liftTerm 2 hG
  unfold origFreeInUnaryTailF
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
    have hkvE : ChoraEvalTerm M (liftTerm 2 k) hlk x
        (choraPushEnv rvw (choraPushEnv tvw env)) = baseObj M (M.natEmbed kv) := by
      rw [eval_lift2 M k hlk rvw tvw x env hk, hke]
    have hGE : ChoraEvalTerm M (liftTerm 2 G) hlG x
        (choraPushEnv rvw (choraPushEnv tvw env)) = gv := by
      rw [eval_lift2 M G hlG rvw tvw x env hG, hGv]
    have hchmem := (hchild (var 1) (liftTerm 2 k) (liftTerm 2 G) hvar1 hlk hlG hch x
      (choraPushEnv rvw (choraPushEnv tvw env)) cEnv tv kv htvE hkvE gv hGE).1 hchE
    have hrpR := (origSyntaxSymAtF_eval_nat origSymRpR M trPred (var 0) hvar0 hrp x
      (choraPushEnv rvw (choraPushEnv tvw env)) cEnv rv hrvE).1 hrpE
    have huE : ChoraEvalTerm M (liftTerm 2 u) hlu x
        (choraPushEnv rvw (choraPushEnv tvw env)) = baseObj M (M.natEmbed uv) := by
      rw [eval_lift2 M u hlu rvw tvw x env hu, hue]
    have hlE : ChoraEvalTerm M (liftTerm 2 l) hll x
        (choraPushEnv rvw (choraPushEnv tvw env)) = baseObj M (M.natEmbed lv) := by
      rw [eval_lift2 M l hll rvw tvw x env hl, hle]
    have hcE : ChoraEvalTerm M (liftTerm 2 code) hlc x
        (choraPushEnv rvw (choraPushEnv tvw env)) = baseObj M (M.natEmbed cv) := by
      rw [eval_lift2 M code hlc rvw tvw x env hc, hce]
    have hcatR := (origSeqConcat4F_eval_nat M trPred (liftTerm 2 u) (liftTerm 2 l)
      (var 1) (var 0) (liftTerm 2 code) hlu hll hvar1 hvar0 hlc hcat x _ cEnv
      uv lv tv rv cv huE hlE htvE hrvE hcE).1 hcatE
    exact ⟨tv, rv, hchmem, hrpR, hcatR⟩
  · rintro ⟨tv, rv, hQ, ⟨sr, hsr, hrv⟩, A, B, C, D, hA, hB, hC, hD, hcv⟩
    let tvw : HigherObj M.Carrier := baseObj M (M.natEmbed tv)
    let rvw : HigherObj M.Carrier := baseObj M (M.natEmbed rv)
    let envR : Fin (d + 2) → HigherObj M.Carrier :=
      choraPushEnv rvw (choraPushEnv tvw env)
    refine ⟨tvw, ?_⟩
    rw [existsF_eval_canon M trPred _ (wf_existsF_body h) hbody x _ cEnv]
    refine ⟨rvw, ?_⟩
    rw [andF_eval_canon M trPred _ _ hbody hstd1 hrestA x _ cEnv]
    constructor
    · exact (stdNatF_eval M trPred (var 1) hstd1 hvar1 x _ cEnv).2 ⟨tv, by
        dsimp only [envR, rvw, tvw]
        rw [choraEvalTerm_var_succ_auto M _ x _ hvar1]
        exact choraEvalTerm_var_zero M _ x env _⟩
    rw [andF_eval_canon M trPred _ _ hrestA hstd0 hrestB x _ cEnv]
    constructor
    · exact (stdNatF_eval M trPred (var 0) hstd0 hvar0 x _ cEnv).2
        ⟨rv, choraEvalTerm_var_zero M _ x _ hvar0⟩
    rw [andF_eval_canon M trPred _ _ hrestB hch hrestC x _ cEnv]
    constructor
    · have htvE : ChoraEvalTerm M (var 1) hvar1 x envR = baseObj M (M.natEmbed tv) := by
        dsimp only [envR, rvw, tvw]
        rw [choraEvalTerm_var_succ_auto M _ x _ hvar1]
        exact choraEvalTerm_var_zero M _ x env _
      have hkvE : ChoraEvalTerm M (liftTerm 2 k) hlk x envR = baseObj M (M.natEmbed kv) := by
        dsimp only [envR, rvw, tvw]
        rw [eval_lift2 M k hlk _ _ x env hk, hke]
      have hGE : ChoraEvalTerm M (liftTerm 2 G) hlG x envR = gv := by
        dsimp only [envR, rvw, tvw]
        rw [eval_lift2 M G hlG _ _ x env hG, hGv]
      exact (hchild (var 1) (liftTerm 2 k) (liftTerm 2 G) hvar1 hlk hlG hch x envR cEnv
        tv kv htvE hkvE gv hGE).2 hQ
    rw [andF_eval_canon M trPred _ _ hrestC hrp hcat x _ cEnv]
    constructor
    · have hrvE : ChoraEvalTerm M (var 0) hvar0 x envR = baseObj M (M.natEmbed rv) := by
        dsimp only [envR, rvw, tvw]
        exact choraEvalTerm_var_zero M _ x _ hvar0
      exact (origSyntaxSymAtF_eval_nat origSymRpR M trPred (var 0) hvar0 hrp x envR cEnv
        rv hrvE).2 ⟨sr, hsr, hrv⟩
    · have htvE : ChoraEvalTerm M (var 1) hvar1 x envR = baseObj M (M.natEmbed tv) := by
        dsimp only [envR, rvw, tvw]
        rw [choraEvalTerm_var_succ_auto M _ x _ hvar1]
        exact choraEvalTerm_var_zero M _ x env _
      have hrvE : ChoraEvalTerm M (var 0) hvar0 x envR = baseObj M (M.natEmbed rv) := by
        dsimp only [envR, rvw, tvw]
        exact choraEvalTerm_var_zero M _ x _ hvar0
      have huE : ChoraEvalTerm M (liftTerm 2 u) hlu x envR = baseObj M (M.natEmbed uv) := by
        dsimp only [envR, rvw, tvw]
        rw [eval_lift2 M u hlu _ _ x env hu, hue]
      have hlE : ChoraEvalTerm M (liftTerm 2 l) hll x envR = baseObj M (M.natEmbed lv) := by
        dsimp only [envR, rvw, tvw]
        rw [eval_lift2 M l hll _ _ x env hl, hle]
      have hcE : ChoraEvalTerm M (liftTerm 2 code) hlc x envR = baseObj M (M.natEmbed cv) := by
        dsimp only [envR, rvw, tvw]
        rw [eval_lift2 M code hlc _ _ x env hc, hce]
      exact (origSeqConcat4F_eval_nat M trPred (liftTerm 2 u) (liftTerm 2 l)
        (var 1) (var 0) (liftTerm 2 code) hlu hll hvar1 hvar0 hlc hcat x envR cEnv
        uv lv tv rv cv huE hlE htvE hrvE hcE).2
        ⟨A, B, C, D, hA, hB, hC, hD, hcv⟩

theorem origFreeInIdx3TailF_eval_gen {R : ℕ → ℕ → ℕ → Prop}
    (r : ChoraRel3.{u} R) (M : UniverseModel.{u})
    (trPred : HigherObj M.Carrier → HigherObj M.Carrier → Prop) {d : ℕ} (ck : ℕ)
    (i arity code k G : ChoraTerm) (hi : WellScopedChoraTerm d i = true)
    (ha : WellScopedChoraTerm d arity = true) (hc : WellScopedChoraTerm d code = true)
    (hk : WellScopedChoraTerm d k = true) (hG : WellScopedChoraTerm d G = true)
    (h : WellScopedChora d 0 (origFreeInIdx3TailF.{u} r ck i arity code k G) = true)
    (x : HigherObj M.Carrier) (env : Fin d → HigherObj M.Carrier)
    (cEnv : Fin 0 → MetaClass M.Carrier) (iv lv cv kv : ℕ)
    (hie : ChoraEvalTerm M i hi x env = baseObj M (M.natEmbed iv))
    (hae : ChoraEvalTerm M arity ha x env = baseObj M (M.natEmbed lv))
    (hce : ChoraEvalTerm M code hc x env = baseObj M (M.natEmbed cv))
    (hke : ChoraEvalTerm M k hk x env = baseObj M (M.natEmbed kv))
    (gv : HigherObj M.Carrier) (hGv : ChoraEvalTerm M G hG x env = gv) :
    ChoraEvalWith M trPred (origFreeInIdx3TailF.{u} r ck i arity code k G) h x env cEnv ↔
      ∃ sv argsCode : ℕ, ∃ ts : OrigTermList,
        R iv lv sv ∧
        argsCode = origSyntaxListCode ts ∧ lv = ts.len ∧
        higherMem M (baseObj M (M.natEmbed (code3 ck argsCode kv))) gv ∧
        cv = origEncode ([sv] ++ (toTokensTermList ts).map symCode) := by
  have hbody := wf_existsF_body (wf_existsF_body h)
  have hstd1 := wf_andF_left hbody
  have hrestA := wf_andF_right hbody
  have hstd0 := wf_andF_left hrestA
  have hrestB := wf_andF_right hrestA
  have hsym := wf_andF_left hrestB
  have hrestC := wf_andF_right hrestB
  have hlist := wf_andF_left hrestC
  have hrestD := wf_andF_right hrestC
  have hmem := wf_andF_left hrestD
  have hcat := wf_andF_right hrestD
  have hvar1 : WellScopedChoraTerm (d + 2) (var 1) = true :=
    wellScoped_var (d := d + 2) (k := 1) (by omega)
  have hvar0 : WellScopedChoraTerm (d + 2) (var 0) = true :=
    wellScoped_var (d := d + 2) (by omega)
  have hli := wellScoped_liftTerm 2 hi
  have hla := wellScoped_liftTerm 2 ha
  have hlc := wellScoped_liftTerm 2 hc
  have hlk := wellScoped_liftTerm 2 hk
  have hlG := wellScoped_liftTerm 2 hG
  unfold origFreeInIdx3TailF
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
    rw [andF_eval_canon M trPred _ _ hrestC hlist hrestD x _ cEnv] at hrestCE
    rcases hrestCE with ⟨hlistE, hrestDE⟩
    rw [andF_eval_canon M trPred _ _ hrestD hmem hcat x _ cEnv] at hrestDE
    rcases hrestDE with ⟨hmemE, hcatE⟩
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
    have hlaE : ChoraEvalTerm M (liftTerm 2 arity) hla x
        (choraPushEnv argsw (choraPushEnv scw env)) = baseObj M (M.natEmbed lv) := by
      rw [eval_lift2 M arity hla argsw scw x env ha, hae]
    have hlcE : ChoraEvalTerm M (liftTerm 2 code) hlc x
        (choraPushEnv argsw (choraPushEnv scw env)) = baseObj M (M.natEmbed cv) := by
      rw [eval_lift2 M code hlc argsw scw x env hc, hce]
    have hlkE : ChoraEvalTerm M (liftTerm 2 k) hlk x
        (choraPushEnv argsw (choraPushEnv scw env)) = baseObj M (M.natEmbed kv) := by
      rw [eval_lift2 M k hlk argsw scw x env hk, hke]
    have hlGE : ChoraEvalTerm M (liftTerm 2 G) hlG x
        (choraPushEnv argsw (choraPushEnv scw env)) = gv := by
      rw [eval_lift2 M G hlG argsw scw x env hG, hGv]
    have hsymR := (origSyntaxSymIdx2F_eval_nat r M trPred (liftTerm 2 i) (liftTerm 2 arity)
      (var 1) hli hla hvar1 hsym x _ cEnv iv lv scv hliE hlaE hscE).1 hsymE
    have hlistR := (origSyntaxListGuardF_eval_nat M trPred (var 0) (liftTerm 2 arity)
      hvar0 hla hlist x _ cEnv argsv lv hargsE hlaE).1 hlistE
    have hmemR := (origFreeInMemNatF_eval_nat M trPred ck (var 0) (liftTerm 2 k)
      (liftTerm 2 G) hvar0 hlk hlG hmem x _ cEnv argsv kv hargsE hlkE gv hlGE).1 hmemE
    have hcatR := (origSeqConcatF_eval_nat M trPred (var 1) (var 0) (liftTerm 2 code)
      hvar1 hvar0 hlc hcat x _ cEnv scv argsv cv hscE hargsE hlcE).1 hcatE
    rcases hsymR with ⟨sv, hsvR, hscv⟩
    rcases hlistR with ⟨ts, htsCode, htsLen⟩
    rcases hcatR with ⟨A, B, hA, hB, hcv⟩
    have hAe : A = [sv] := origEncode_injective (hA.symm.trans hscv)
    have hBe : B = (toTokensTermList ts).map symCode := by
      apply origEncode_injective
      rw [← hB, htsCode]
      rfl
    subst hAe; subst hBe
    refine ⟨sv, argsv, ts, hsvR, ?_, ?_, ?_, ?_⟩
    · exact htsCode
    · exact htsLen
    · exact hmemR
    · rw [hcv]
  · rintro ⟨sv, argsCode, ts, hR, hargs, hlv, hmemSem, hcv⟩
    let scw : HigherObj M.Carrier := baseObj M (M.natEmbed (origEncode [sv]))
    let argsw : HigherObj M.Carrier := baseObj M (M.natEmbed argsCode)
    let envR : Fin (d + 2) → HigherObj M.Carrier :=
      choraPushEnv argsw (choraPushEnv scw env)
    have hscv : origEncode [sv] = origEncode [sv] := rfl
    refine ⟨scw, ?_⟩
    rw [existsF_eval_canon M trPred _ (wf_existsF_body h) hbody x _ cEnv]
    refine ⟨argsw, ?_⟩
    rw [andF_eval_canon M trPred _ _ hbody hstd1 hrestA x _ cEnv]
    constructor
    · exact (stdNatF_eval M trPred (var 1) hstd1 hvar1 x _ cEnv).2 ⟨origEncode [sv], by
        dsimp only [envR, scw, argsw]
        rw [choraEvalTerm_var_succ_auto M _ x _ hvar1]
        exact choraEvalTerm_var_zero M _ x env _⟩
    rw [andF_eval_canon M trPred _ _ hrestA hstd0 hrestB x _ cEnv]
    constructor
    · exact (stdNatF_eval M trPred (var 0) hstd0 hvar0 x _ cEnv).2
        ⟨argsCode, choraEvalTerm_var_zero M _ x _ hvar0⟩
    rw [andF_eval_canon M trPred _ _ hrestB hsym hrestC x _ cEnv]
    constructor
    · have hscE : ChoraEvalTerm M (var 1) hvar1 x envR = baseObj M (M.natEmbed (origEncode [sv])) := by
        dsimp only [envR, scw, argsw]
        rw [choraEvalTerm_var_succ_auto M _ x _ hvar1]
        exact choraEvalTerm_var_zero M _ x env _
      have hliE : ChoraEvalTerm M (liftTerm 2 i) hli x envR = baseObj M (M.natEmbed iv) := by
        dsimp only [envR, scw, argsw]
        rw [eval_lift2 M i hli _ _ x env hi, hie]
      have hlaE : ChoraEvalTerm M (liftTerm 2 arity) hla x envR = baseObj M (M.natEmbed lv) := by
        dsimp only [envR, scw, argsw]
        rw [eval_lift2 M arity hla _ _ x env ha, hae]
      exact (origSyntaxSymIdx2F_eval_nat r M trPred (liftTerm 2 i) (liftTerm 2 arity)
        (var 1) hli hla hvar1 hsym x envR cEnv iv lv (origEncode [sv]) hliE hlaE hscE).2
        ⟨sv, hR, rfl⟩
    rw [andF_eval_canon M trPred _ _ hrestC hlist hrestD x _ cEnv]
    constructor
    · have hargsE : ChoraEvalTerm M (var 0) hvar0 x envR = baseObj M (M.natEmbed argsCode) := by
        dsimp only [envR, scw, argsw]
        exact choraEvalTerm_var_zero M _ x _ hvar0
      have hlaE : ChoraEvalTerm M (liftTerm 2 arity) hla x envR = baseObj M (M.natEmbed lv) := by
        dsimp only [envR, scw, argsw]
        rw [eval_lift2 M arity hla _ _ x env ha, hae]
      exact (origSyntaxListGuardF_eval_nat M trPred (var 0) (liftTerm 2 arity)
        hvar0 hla hlist x envR cEnv argsCode lv hargsE hlaE).2
        ⟨ts, hargs, hlv⟩
    rw [andF_eval_canon M trPred _ _ hrestD hmem hcat x _ cEnv]
    constructor
    · have hargsE : ChoraEvalTerm M (var 0) hvar0 x envR = baseObj M (M.natEmbed argsCode) := by
        dsimp only [envR, scw, argsw]
        exact choraEvalTerm_var_zero M _ x _ hvar0
      have hlkE : ChoraEvalTerm M (liftTerm 2 k) hlk x envR = baseObj M (M.natEmbed kv) := by
        dsimp only [envR, scw, argsw]
        rw [eval_lift2 M k hlk _ _ x env hk, hke]
      have hlGE : ChoraEvalTerm M (liftTerm 2 G) hlG x envR = gv := by
        dsimp only [envR, scw, argsw]
        rw [eval_lift2 M G hlG _ _ x env hG, hGv]
      exact (origFreeInMemNatF_eval_nat M trPred ck (var 0) (liftTerm 2 k)
        (liftTerm 2 G) hvar0 hlk hlG hmem x envR cEnv argsCode kv hargsE hlkE gv hlGE).2 hmemSem
    · have hscE : ChoraEvalTerm M (var 1) hvar1 x envR = baseObj M (M.natEmbed (origEncode [sv])) := by
        dsimp only [envR, scw, argsw]
        rw [choraEvalTerm_var_succ_auto M _ x _ hvar1]
        exact choraEvalTerm_var_zero M _ x env _
      have hargsE : ChoraEvalTerm M (var 0) hvar0 x envR = baseObj M (M.natEmbed argsCode) := by
        dsimp only [envR, scw, argsw]
        exact choraEvalTerm_var_zero M _ x _ hvar0
      have hlcE : ChoraEvalTerm M (liftTerm 2 code) hlc x envR = baseObj M (M.natEmbed cv) := by
        dsimp only [envR, scw, argsw]
        rw [eval_lift2 M code hlc _ _ x env hc, hce]
      exact (origSeqConcatF_eval_nat M trPred (var 1) (var 0) (liftTerm 2 code)
        hvar1 hvar0 hlc hcat x envR cEnv (origEncode [sv]) argsCode cv hscE hargsE hlcE).2
        ⟨[sv], (toTokensTermList ts).map symCode, rfl, hargs, hcv⟩
