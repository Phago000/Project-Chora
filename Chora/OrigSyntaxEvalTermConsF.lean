/-
Copyright (c) 2026 Project Chora. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Project Chora
-/
module

public import Chora.OrigSyntaxEvalTermTailsF

/-!
# Evaluation of the cons-rule tails

This module evaluates the predecessor-length gadget and the cons tail.
-/
set_option linter.style.longLine false
set_option linter.unusedSimpArgs false
set_option linter.style.multiGoal false
set_option linter.style.numericProjections false
set_option linter.longDeclaration false
@[expose] public section
theorem origSyntaxConsPreF_eval_nat (M : UniverseModel.{u})
    (trPred : HigherObj M.Carrier → HigherObj M.Carrier → Prop) {d : ℕ}
    (ts arity G : ChoraTerm) (hts : WellScopedChoraTerm d ts = true)
    (ha : WellScopedChoraTerm d arity = true) (hG : WellScopedChoraTerm d G = true)
    (h : WellScopedChora d 0 (origSyntaxConsPreF ts arity G) = true)
    (x : HigherObj M.Carrier) (env : Fin d → HigherObj M.Carrier)
    (cEnv : Fin 0 → MetaClass M.Carrier) (tsv av : ℕ)
    (htse : ChoraEvalTerm M ts hts x env = baseObj M (M.natEmbed tsv))
    (hae : ChoraEvalTerm M arity ha x env = baseObj M (M.natEmbed av))
    (gv : HigherObj M.Carrier) (hGv : ChoraEvalTerm M G hG x env = gv) :
    ChoraEvalWith M trPred (origSyntaxConsPreF ts arity G) h x env cEnv ↔
      ∃ pre : ℕ, higherMem M (baseObj M (M.natEmbed (code3 1 tsv pre))) gv ∧
        av = pre + 1 := by
  have hbody : WellScopedChora (d + 1) 0
      (andF (stdNatF (var 0))
        (andF (origSyntaxListChildF (liftTerm 1 ts) (var 0) (liftTerm 1 G))
          (succF (var 0) (liftTerm 1 arity)))) = true := wf_existsF_body h
  have hstd := wf_andF_left hbody
  have hrest := wf_andF_right hbody
  have hlist := wf_andF_left hrest
  have hsucc := wf_andF_right hrest
  have hvar0 : WellScopedChoraTerm (d + 1) (var 0) = true :=
    wellScoped_var (d := d + 1) (by omega)
  have hlts : WellScopedChoraTerm (d + 1) (liftTerm 1 ts) = true := wellScoped_liftTerm 1 hts
  have hla : WellScopedChoraTerm (d + 1) (liftTerm 1 arity) = true := wellScoped_liftTerm 1 ha
  have hlG : WellScopedChoraTerm (d + 1) (liftTerm 1 G) = true := wellScoped_liftTerm 1 hG
  unfold origSyntaxConsPreF
  rw [existsF_eval_canon M trPred _ h hbody x env cEnv]
  constructor
  · rintro ⟨y, hy⟩
    rw [andF_eval_canon M trPred _ _ hbody hstd hrest x (choraPushEnv y env) cEnv] at hy
    rcases hy with ⟨hstdE, hrestE⟩
    rw [andF_eval_canon M trPred _ _ hrest hlist hsucc x (choraPushEnv y env) cEnv] at hrestE
    rcases hrestE with ⟨hlistE, hsuccE⟩
    rcases (stdNatF_eval M trPred (var 0) hstd hvar0 x (choraPushEnv y env) cEnv).1 hstdE with
      ⟨pre, hpre⟩
    have hvE : ChoraEvalTerm M (var 0) hvar0 x (choraPushEnv y env) =
        baseObj M (M.natEmbed pre) := by
      rw [choraEvalTerm_var_zero M y x env hvar0]; exact hpre
    have htsE : ChoraEvalTerm M (liftTerm 1 ts) hlts x (choraPushEnv y env) =
        baseObj M (M.natEmbed tsv) := by
      rw [eval_lift1 M ts hlts y x env hts, htse]
    have hGE : ChoraEvalTerm M (liftTerm 1 G) hlG x (choraPushEnv y env) = gv := by
      rw [eval_lift1 M G hlG y x env hG, hGv]
    have hlistR := (origSyntaxListChildF_eval_nat M trPred (liftTerm 1 ts) (var 0)
      (liftTerm 1 G) hlts hvar0 hlG hlist x (choraPushEnv y env) cEnv tsv pre
      htsE hvE gv hGE).1 hlistE
    have hsuccR := (succF_eval_nat_left M trPred (var 0) (liftTerm 1 arity) hsucc
      hvar0 hla x (choraPushEnv y env) cEnv pre hvE).1 hsuccE
    have hlaE : ChoraEvalTerm M (liftTerm 1 arity) hla x (choraPushEnv y env) =
        baseObj M (M.natEmbed av) := by
      rw [eval_lift1 M arity hla y x env ha, hae]
    have hav : av = pre + 1 :=
      M.natEmbed_inj (baseObj_injective M (hlaE.symm.trans hsuccR))
    exact ⟨pre, hlistR, hav⟩
  · rintro ⟨pre, hmem, hav⟩
    refine ⟨baseObj M (M.natEmbed pre), ?_⟩
    rw [andF_eval_canon M trPred _ _ hbody hstd hrest x _ cEnv]
    constructor
    · exact (stdNatF_eval M trPred (var 0) hstd hvar0 x _ cEnv).2
        ⟨pre, choraEvalTerm_var_zero M _ x env hvar0⟩
    rw [andF_eval_canon M trPred _ _ hrest hlist hsucc x _ cEnv]
    constructor
    · have htsE : ChoraEvalTerm M (liftTerm 1 ts) hlts x
          (choraPushEnv (baseObj M (M.natEmbed pre)) env) = baseObj M (M.natEmbed tsv) := by
        rw [eval_lift1 M ts hlts _ x env hts, htse]
      have hGE : ChoraEvalTerm M (liftTerm 1 G) hlG x
          (choraPushEnv (baseObj M (M.natEmbed pre)) env) = gv := by
        rw [eval_lift1 M G hlG _ x env hG, hGv]
      exact (origSyntaxListChildF_eval_nat M trPred (liftTerm 1 ts) (var 0)
        (liftTerm 1 G) hlts hvar0 hlG hlist x _ cEnv tsv pre
        htsE (choraEvalTerm_var_zero M _ x env hvar0) gv hGE).2 hmem
    · have hlaE : ChoraEvalTerm M (liftTerm 1 arity) hla x
          (choraPushEnv (baseObj M (M.natEmbed pre)) env) = baseObj M (M.natEmbed (pre + 1)) := by
        rw [eval_lift1 M arity hla _ x env ha, hae, hav]
      exact (succF_eval_nat_left M trPred (var 0) (liftTerm 1 arity) hsucc
        hvar0 hla x _ cEnv pre (choraEvalTerm_var_zero M _ x env hvar0)).2 hlaE

/-- Evaluation of the cons-rule tail. -/
theorem origSyntaxConsTailF_eval_gen (M : UniverseModel.{u})
    (trPred : HigherObj M.Carrier → HigherObj M.Carrier → Prop) {d : ℕ}
    (l t code arity G : ChoraTerm) (hl : WellScopedChoraTerm d l = true)
    (ht : WellScopedChoraTerm d t = true) (hc : WellScopedChoraTerm d code = true)
    (ha : WellScopedChoraTerm d arity = true) (hG : WellScopedChoraTerm d G = true)
    (h : WellScopedChora d 0 (origSyntaxConsTailF.{u} l t code arity G) = true)
    (x : HigherObj M.Carrier) (env : Fin d → HigherObj M.Carrier)
    (cEnv : Fin 0 → MetaClass M.Carrier) (lv tv cv av : ℕ)
    (hle : ChoraEvalTerm M l hl x env = baseObj M (M.natEmbed lv))
    (hte : ChoraEvalTerm M t ht x env = baseObj M (M.natEmbed tv))
    (hce : ChoraEvalTerm M code hc x env = baseObj M (M.natEmbed cv))
    (hae : ChoraEvalTerm M arity ha x env = baseObj M (M.natEmbed av))
    (gv : HigherObj M.Carrier) (hGv : ChoraEvalTerm M G hG x env = gv) :
    ChoraEvalWith M trPred (origSyntaxConsTailF.{u} l t code arity G) h x env cEnv ↔
      ∃ rv tsv pre : ℕ,
        (∃ sv : ℕ, OrigSymRpPred sv ∧ rv = origEncode [sv]) ∧
        higherMem M (baseObj M (M.natEmbed (code3 1 tsv pre))) gv ∧ av = pre + 1 ∧
        ∃ A B C D : List ℕ, lv = origEncode A ∧ tv = origEncode B ∧
          rv = origEncode C ∧ tsv = origEncode D ∧ cv = origEncode (A ++ B ++ C ++ D) := by
  have hbody : WellScopedChora (d + 2) 0
      (andF (stdNatF (var 1)) (andF (stdNatF (var 0))
        (andF (origSyntaxSymAtF.{u} origSymRpR (var 1))
          (andF (origSeqConcat4F.{u} (liftTerm 2 l) (liftTerm 2 t) (var 1) (var 0)
            (liftTerm 2 code))
            (origSyntaxConsPreF (var 0) (liftTerm 2 arity) (liftTerm 2 G)))))) = true :=
    wf_existsF_body (wf_existsF_body h)
  have hstd1 := wf_andF_left hbody
  have hrestA := wf_andF_right hbody
  have hstd0 := wf_andF_left hrestA
  have hrestB := wf_andF_right hrestA
  have hrp := wf_andF_left hrestB
  have hrestC := wf_andF_right hrestB
  have hcat := wf_andF_left hrestC
  have hpre := wf_andF_right hrestC
  have hvar1 : WellScopedChoraTerm (d + 2) (var 1) = true :=
    wellScoped_var (d := d + 2) (k := 1) (by omega)
  have hvar0 : WellScopedChoraTerm (d + 2) (var 0) = true :=
    wellScoped_var (d := d + 2) (by omega)
  have hll : WellScopedChoraTerm (d + 2) (liftTerm 2 l) = true := wellScoped_liftTerm 2 hl
  have hlt : WellScopedChoraTerm (d + 2) (liftTerm 2 t) = true := wellScoped_liftTerm 2 ht
  have hlc : WellScopedChoraTerm (d + 2) (liftTerm 2 code) = true := wellScoped_liftTerm 2 hc
  have hla : WellScopedChoraTerm (d + 2) (liftTerm 2 arity) = true := wellScoped_liftTerm 2 ha
  have hlG : WellScopedChoraTerm (d + 2) (liftTerm 2 G) = true := wellScoped_liftTerm 2 hG
  unfold origSyntaxConsTailF
  rw [existsF_eval_canon M trPred _ h (wf_existsF_body h) x env cEnv]
  constructor
  · rintro ⟨rvw, hy⟩
    rw [existsF_eval_canon M trPred _ (wf_existsF_body h) hbody x
      (choraPushEnv rvw env) cEnv] at hy
    rcases hy with ⟨tsw, hbodyE⟩
    rw [andF_eval_canon M trPred _ _ hbody hstd1 hrestA x _ cEnv] at hbodyE
    rcases hbodyE with ⟨hstd1E, hrestAE⟩
    rw [andF_eval_canon M trPred _ _ hrestA hstd0 hrestB x _ cEnv] at hrestAE
    rcases hrestAE with ⟨hstd0E, hrestBE⟩
    rw [andF_eval_canon M trPred _ _ hrestB hrp hrestC x _ cEnv] at hrestBE
    rcases hrestBE with ⟨hrpE, hrestCE⟩
    rw [andF_eval_canon M trPred _ _ hrestC hcat hpre x _ cEnv] at hrestCE
    rcases hrestCE with ⟨hcatE, hpreE⟩
    rcases (stdNatF_eval M trPred (var 1) hstd1 hvar1 x _ cEnv).1 hstd1E with ⟨rv, hrv⟩
    rcases (stdNatF_eval M trPred (var 0) hstd0 hvar0 x _ cEnv).1 hstd0E with ⟨tsv, htsv⟩
    have hvar1e : ChoraEvalTerm M (var 1) hvar1 x
        (choraPushEnv tsw (choraPushEnv rvw env)) = rvw := by
      rw [choraEvalTerm_var_succ_auto M tsw x (choraPushEnv rvw env) hvar1]
      exact choraEvalTerm_var_zero M rvw x env _
    have hvar0e : ChoraEvalTerm M (var 0) hvar0 x
        (choraPushEnv tsw (choraPushEnv rvw env)) = tsw :=
      choraEvalTerm_var_zero M tsw x (choraPushEnv rvw env) hvar0
    have hrvE : ChoraEvalTerm M (var 1) hvar1 x
        (choraPushEnv tsw (choraPushEnv rvw env)) = baseObj M (M.natEmbed rv) := by
      rw [hvar1e]; rw [← hvar1e] at hrv; exact hrv
    have htsvE : ChoraEvalTerm M (var 0) hvar0 x
        (choraPushEnv tsw (choraPushEnv rvw env)) = baseObj M (M.natEmbed tsv) := by
      rw [hvar0e]; rw [← hvar0e] at htsv; exact htsv
    have hrpR := (origSyntaxSymAtF_eval_nat origSymRpR M trPred (var 1) hvar1 hrp x
      (choraPushEnv tsw (choraPushEnv rvw env)) cEnv rv hrvE).1 hrpE
    have hllE : ChoraEvalTerm M (liftTerm 2 l) hll x
        (choraPushEnv tsw (choraPushEnv rvw env)) = baseObj M (M.natEmbed lv) := by
      rw [eval_lift2 M l hll tsw rvw x env hl, hle]
    have hltE : ChoraEvalTerm M (liftTerm 2 t) hlt x
        (choraPushEnv tsw (choraPushEnv rvw env)) = baseObj M (M.natEmbed tv) := by
      rw [eval_lift2 M t hlt tsw rvw x env ht, hte]
    have hlcE : ChoraEvalTerm M (liftTerm 2 code) hlc x
        (choraPushEnv tsw (choraPushEnv rvw env)) = baseObj M (M.natEmbed cv) := by
      rw [eval_lift2 M code hlc tsw rvw x env hc, hce]
    have hcatR := (origSeqConcat4F_eval_nat M trPred (liftTerm 2 l) (liftTerm 2 t)
      (var 1) (var 0) (liftTerm 2 code) hll hlt hvar1 hvar0 hlc hcat x _ cEnv
      lv tv rv tsv cv hllE hltE hrvE htsvE hlcE).1 hcatE
    have hlaE : ChoraEvalTerm M (liftTerm 2 arity) hla x
        (choraPushEnv tsw (choraPushEnv rvw env)) = baseObj M (M.natEmbed av) := by
      rw [eval_lift2 M arity hla tsw rvw x env ha, hae]
    have hlGE : ChoraEvalTerm M (liftTerm 2 G) hlG x
        (choraPushEnv tsw (choraPushEnv rvw env)) = gv := by
      rw [eval_lift2 M G hlG tsw rvw x env hG, hGv]
    have hpreR := (origSyntaxConsPreF_eval_nat M trPred (var 0) (liftTerm 2 arity)
      (liftTerm 2 G) hvar0 hla hlG hpre x _ cEnv tsv av htsvE hlaE gv hlGE).1 hpreE
    rcases hrpR with ⟨sv, hsv, hrvsv⟩
    rcases hpreR with ⟨pre, hmem, hav⟩
    rcases hcatR with ⟨A, B, C, D, hA, hB, hC, hD, hcv⟩
    exact ⟨rv, tsv, pre, ⟨sv, hsv, hrvsv⟩, hmem, hav, A, B, C, D, hA, hB, hC, hD, hcv⟩
  · rintro ⟨rv, tsv, pre, ⟨sv, hsv, hrvsv⟩, hmem, hav, A, B, C, D, hA, hB, hC, hD, hcv⟩
    let envR : Fin (d + 2) → HigherObj M.Carrier :=
      choraPushEnv (baseObj M (M.natEmbed tsv))
        (choraPushEnv (baseObj M (M.natEmbed rv)) env)
    refine ⟨baseObj M (M.natEmbed rv), ?_⟩
    rw [existsF_eval_canon M trPred _ (wf_existsF_body h) hbody x _ cEnv]
    refine ⟨baseObj M (M.natEmbed tsv), ?_⟩
    rw [andF_eval_canon M trPred _ _ hbody hstd1 hrestA x _ cEnv]
    constructor
    · exact (stdNatF_eval M trPred (var 1) hstd1 hvar1 x _ cEnv).2
        ⟨rv, by
          rw [choraEvalTerm_var_succ_auto M (baseObj M (M.natEmbed tsv)) x
            (choraPushEnv (baseObj M (M.natEmbed rv)) env) hvar1]
          exact choraEvalTerm_var_zero M _ x env _⟩
    rw [andF_eval_canon M trPred _ _ hrestA hstd0 hrestB x _ cEnv]
    constructor
    · exact (stdNatF_eval M trPred (var 0) hstd0 hvar0 x _ cEnv).2
        ⟨tsv, choraEvalTerm_var_zero M _ x _ hvar0⟩
    rw [andF_eval_canon M trPred _ _ hrestB hrp hrestC x _ cEnv]
    constructor
    · have hrvE : ChoraEvalTerm M (var 1) hvar1 x envR = baseObj M (M.natEmbed rv) := by
        dsimp only [envR]
        rw [choraEvalTerm_var_succ_auto M (baseObj M (M.natEmbed tsv)) x
          (choraPushEnv (baseObj M (M.natEmbed rv)) env) hvar1]
        exact choraEvalTerm_var_zero M _ x env _
      exact (origSyntaxSymAtF_eval_nat origSymRpR M trPred (var 1) hvar1 hrp x envR cEnv rv hrvE).2
        ⟨sv, hsv, hrvsv⟩
    rw [andF_eval_canon M trPred _ _ hrestC hcat hpre x _ cEnv]
    constructor
    · have hrvE : ChoraEvalTerm M (var 1) hvar1 x envR = baseObj M (M.natEmbed rv) := by
        dsimp only [envR]
        rw [choraEvalTerm_var_succ_auto M (baseObj M (M.natEmbed tsv)) x
          (choraPushEnv (baseObj M (M.natEmbed rv)) env) hvar1]
        exact choraEvalTerm_var_zero M _ x env _
      have htsvE : ChoraEvalTerm M (var 0) hvar0 x envR = baseObj M (M.natEmbed tsv) :=
        choraEvalTerm_var_zero M _ x _ hvar0
      have hllE : ChoraEvalTerm M (liftTerm 2 l) hll x envR = baseObj M (M.natEmbed lv) := by
        dsimp only [envR]
        rw [eval_lift2 M l hll _ _ x env hl, hle]
      have hltE : ChoraEvalTerm M (liftTerm 2 t) hlt x envR = baseObj M (M.natEmbed tv) := by
        dsimp only [envR]
        rw [eval_lift2 M t hlt _ _ x env ht, hte]
      have hlcE : ChoraEvalTerm M (liftTerm 2 code) hlc x envR = baseObj M (M.natEmbed cv) := by
        dsimp only [envR]
        rw [eval_lift2 M code hlc _ _ x env hc, hce]
      exact (origSeqConcat4F_eval_nat M trPred (liftTerm 2 l) (liftTerm 2 t)
        (var 1) (var 0) (liftTerm 2 code) hll hlt hvar1 hvar0 hlc hcat x envR cEnv
        lv tv rv tsv cv hllE hltE hrvE htsvE hlcE).2 ⟨A, B, C, D, hA, hB, hC, hD, hcv⟩
    · have htsvE : ChoraEvalTerm M (var 0) hvar0 x envR = baseObj M (M.natEmbed tsv) :=
        choraEvalTerm_var_zero M _ x _ hvar0
      have hlaE : ChoraEvalTerm M (liftTerm 2 arity) hla x envR = baseObj M (M.natEmbed av) := by
        dsimp only [envR]
        rw [eval_lift2 M arity hla _ _ x env ha, hae]
      have hlGE : ChoraEvalTerm M (liftTerm 2 G) hlG x envR = gv := by
        dsimp only [envR]
        rw [eval_lift2 M G hlG _ _ x env hG, hGv]
      exact (origSyntaxConsPreF_eval_nat M trPred (var 0) (liftTerm 2 arity)
        (liftTerm 2 G) hvar0 hla hlG hpre x envR cEnv tsv av htsvE hlaE gv hlGE).2
        ⟨pre, hmem, hav⟩
