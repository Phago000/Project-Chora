/-
Copyright (c) 2026 Project Chora. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Project Chora
-/
module

public import Chora.OrigSyntaxEvalFormAuxF

/-!
# Evaluation of the binary and existential formula tails
-/
set_option linter.style.longLine false
set_option linter.unusedSimpArgs false
set_option linter.style.multiGoal false
set_option linter.style.numericProjections false
set_option linter.longDeclaration false
@[expose] public section

theorem origSyntaxBinTail2F_eval_gen (M : UniverseModel.{u})
    (trPred : HigherObj M.Carrier → HigherObj M.Carrier → Prop) {d : ℕ}
    (l t1 m t2 code : ChoraTerm) (hl : WellScopedChoraTerm d l = true)
    (ht1 : WellScopedChoraTerm d t1 = true) (hm : WellScopedChoraTerm d m = true)
    (ht2 : WellScopedChoraTerm d t2 = true) (hc : WellScopedChoraTerm d code = true)
    (h : WellScopedChora d 0 (origSyntaxBinTail2F.{u} l t1 m t2 code) = true)
    (x : HigherObj M.Carrier) (env : Fin d → HigherObj M.Carrier)
    (cEnv : Fin 0 → MetaClass M.Carrier) (lv t1v mv t2v cv : ℕ)
    (hle : ChoraEvalTerm M l hl x env = baseObj M (M.natEmbed lv))
    (ht1e : ChoraEvalTerm M t1 ht1 x env = baseObj M (M.natEmbed t1v))
    (hme : ChoraEvalTerm M m hm x env = baseObj M (M.natEmbed mv))
    (ht2e : ChoraEvalTerm M t2 ht2 x env = baseObj M (M.natEmbed t2v))
    (hce : ChoraEvalTerm M code hc x env = baseObj M (M.natEmbed cv)) :
    ChoraEvalWith M trPred (origSyntaxBinTail2F.{u} l t1 m t2 code) h x env cEnv ↔
      ∃ rv : ℕ, (∃ sr : ℕ, OrigSymRpPred sr ∧ rv = origEncode [sr]) ∧
        ∃ A B C D E : List ℕ, lv = origEncode A ∧ t1v = origEncode B ∧
          mv = origEncode C ∧ t2v = origEncode D ∧ rv = origEncode E ∧
          cv = origEncode (A ++ B ++ C ++ D ++ E) := by
  have hbody : WellScopedChora (d + 1) 0
      (andF (stdNatF (var 0))
        (andF (origSyntaxSymAtF.{u} origSymRpR (var 0))
          (origSyntaxCat5F.{u} (liftTerm 1 l) (liftTerm 1 t1) (liftTerm 1 m)
            (liftTerm 1 t2) (var 0) (liftTerm 1 code)))) = true := wf_existsF_body h
  have hstd := wf_andF_left hbody
  have hrest := wf_andF_right hbody
  have hrp := wf_andF_left hrest
  have hcat := wf_andF_right hrest
  have hvar : WellScopedChoraTerm (d + 1) (var 0) = true :=
    wellScoped_var (d := d + 1) (by omega)
  have hll := wellScoped_liftTerm 1 hl
  have hlt1 := wellScoped_liftTerm 1 ht1
  have hlm := wellScoped_liftTerm 1 hm
  have hlt2 := wellScoped_liftTerm 1 ht2
  have hlc := wellScoped_liftTerm 1 hc
  unfold origSyntaxBinTail2F
  rw [existsF_eval_canon M trPred _ h hbody x env cEnv]
  constructor
  · rintro ⟨y, hy⟩
    rw [andF_eval_canon M trPred _ _ hbody hstd hrest x (choraPushEnv y env) cEnv] at hy
    rcases hy with ⟨hstdE, hrestE⟩
    rw [andF_eval_canon M trPred _ _ hrest hrp hcat x (choraPushEnv y env) cEnv] at hrestE
    rcases hrestE with ⟨hrpE, hcatE⟩
    rcases (stdNatF_eval M trPred (var 0) hstd hvar x (choraPushEnv y env) cEnv).1 hstdE with
      ⟨rv, hrv⟩
    have hrvE : ChoraEvalTerm M (var 0) hvar x (choraPushEnv y env) =
        baseObj M (M.natEmbed rv) := by
      rw [choraEvalTerm_var_zero M y x env hvar]; exact hrv
    have hrpR := (origSyntaxSymAtF_eval_nat origSymRpR M trPred (var 0) hvar hrp x
      (choraPushEnv y env) cEnv rv hrvE).1 hrpE
    have hllE : ChoraEvalTerm M (liftTerm 1 l) hll x (choraPushEnv y env) =
        baseObj M (M.natEmbed lv) := by rw [eval_lift1 M l hll y x env hl, hle]
    have hlt1E : ChoraEvalTerm M (liftTerm 1 t1) hlt1 x (choraPushEnv y env) =
        baseObj M (M.natEmbed t1v) := by rw [eval_lift1 M t1 hlt1 y x env ht1, ht1e]
    have hlmE : ChoraEvalTerm M (liftTerm 1 m) hlm x (choraPushEnv y env) =
        baseObj M (M.natEmbed mv) := by rw [eval_lift1 M m hlm y x env hm, hme]
    have hlt2E : ChoraEvalTerm M (liftTerm 1 t2) hlt2 x (choraPushEnv y env) =
        baseObj M (M.natEmbed t2v) := by rw [eval_lift1 M t2 hlt2 y x env ht2, ht2e]
    have hlcE : ChoraEvalTerm M (liftTerm 1 code) hlc x (choraPushEnv y env) =
        baseObj M (M.natEmbed cv) := by rw [eval_lift1 M code hlc y x env hc, hce]
    have hcatR := (origSyntaxCat5F_eval_gen M trPred (liftTerm 1 l) (liftTerm 1 t1)
      (liftTerm 1 m) (liftTerm 1 t2) (var 0) (liftTerm 1 code) hll hlt1 hlm hlt2 hvar hlc
      hcat x (choraPushEnv y env) cEnv lv t1v mv t2v rv cv hllE hlt1E hlmE hlt2E hrvE hlcE).1 hcatE
    exact ⟨rv, hrpR, hcatR⟩
  · rintro ⟨rv, ⟨sr, hsr, hrv⟩, A, B, C, D, E, hA, hB, hC, hD, hE, hcv⟩
    refine ⟨baseObj M (M.natEmbed rv), ?_⟩
    rw [andF_eval_canon M trPred _ _ hbody hstd hrest x _ cEnv]
    constructor
    · exact (stdNatF_eval M trPred (var 0) hstd hvar x _ cEnv).2
        ⟨rv, choraEvalTerm_var_zero M _ x env hvar⟩
    rw [andF_eval_canon M trPred _ _ hrest hrp hcat x _ cEnv]
    constructor
    · exact (origSyntaxSymAtF_eval_nat origSymRpR M trPred (var 0) hvar hrp x _ cEnv rv
        (choraEvalTerm_var_zero M _ x env hvar)).2 ⟨sr, hsr, hrv⟩
    · exact (origSyntaxCat5F_eval_gen M trPred (liftTerm 1 l) (liftTerm 1 t1)
        (liftTerm 1 m) (liftTerm 1 t2) (var 0) (liftTerm 1 code) hll hlt1 hlm hlt2 hvar hlc
        hcat x _ cEnv lv t1v mv t2v rv cv
        (by rw [eval_lift1 M l hll _ x env hl, hle])
        (by rw [eval_lift1 M t1 hlt1 _ x env ht1, ht1e])
        (by rw [eval_lift1 M m hlm _ x env hm, hme])
        (by rw [eval_lift1 M t2 hlt2 _ x env ht2, ht2e])
        (choraEvalTerm_var_zero M _ x env hvar)
        (by rw [eval_lift1 M code hlc _ x env hc, hce])).2
        ⟨A, B, C, D, E, hA, hB, hC, hD, hE, hcv⟩

theorem origSyntaxBinTailF_eval_gen (M : UniverseModel.{u})
    (trPred : HigherObj M.Carrier → HigherObj M.Carrier → Prop) {d : ℕ}
    {R : ℕ → Prop} (mid : ChoraRel1.{u} R)
    (child : ChoraTerm → ChoraTerm → ChoraFormula) (ck : ℕ)
    (hchild : origSyntaxChildEval M trPred child ck)
    (l t1 code G : ChoraTerm) (hl : WellScopedChoraTerm d l = true)
    (ht1 : WellScopedChoraTerm d t1 = true) (hc : WellScopedChoraTerm d code = true)
    (hG : WellScopedChoraTerm d G = true)
    (h : WellScopedChora d 0 (origSyntaxBinTailF.{u} mid child l t1 code G) = true)
    (x : HigherObj M.Carrier) (env : Fin d → HigherObj M.Carrier)
    (cEnv : Fin 0 → MetaClass M.Carrier) (lv t1v cv : ℕ)
    (hle : ChoraEvalTerm M l hl x env = baseObj M (M.natEmbed lv))
    (ht1e : ChoraEvalTerm M t1 ht1 x env = baseObj M (M.natEmbed t1v))
    (hce : ChoraEvalTerm M code hc x env = baseObj M (M.natEmbed cv))
    (gv : HigherObj M.Carrier) (hGv : ChoraEvalTerm M G hG x env = gv) :
    ChoraEvalWith M trPred (origSyntaxBinTailF.{u} mid child l t1 code G) h x env cEnv ↔
      ∃ mv t2v : ℕ, ∃ A B C D E : List ℕ,
        (∃ sm : ℕ, R sm ∧ mv = origEncode [sm]) ∧
        higherMem M (baseObj M (M.natEmbed (code3 ck t2v 0))) gv ∧
        (∃ sr : ℕ, OrigSymRpPred sr ∧ E = [sr]) ∧
        lv = origEncode A ∧ t1v = origEncode B ∧ mv = origEncode C ∧
        t2v = origEncode D ∧ cv = origEncode (A ++ B ++ C ++ D ++ E) := by
  have hbody : WellScopedChora (d + 2) 0
      (andF (stdNatF (var 1)) (andF (stdNatF (var 0))
        (andF (origSyntaxSymAtF.{u} mid (var 1))
          (andF (child (var 0) (liftTerm 2 G))
            (origSyntaxBinTail2F.{u} (liftTerm 2 l) (liftTerm 2 t1) (var 1) (var 0)
              (liftTerm 2 code)))))) = true :=
    wf_existsF_body (wf_existsF_body h)
  have hstd1 := wf_andF_left hbody
  have hrestA := wf_andF_right hbody
  have hstd0 := wf_andF_left hrestA
  have hrestB := wf_andF_right hrestA
  have hmid := wf_andF_left hrestB
  have hrestC := wf_andF_right hrestB
  have hch := wf_andF_left hrestC
  have htail := wf_andF_right hrestC
  have hvar1 : WellScopedChoraTerm (d + 2) (var 1) = true :=
    wellScoped_var (d := d + 2) (k := 1) (by omega)
  have hvar0 : WellScopedChoraTerm (d + 2) (var 0) = true :=
    wellScoped_var (d := d + 2) (by omega)
  have hll := wellScoped_liftTerm 2 hl
  have hlt1 := wellScoped_liftTerm 2 ht1
  have hlc := wellScoped_liftTerm 2 hc
  have hlG := wellScoped_liftTerm 2 hG
  unfold origSyntaxBinTailF
  rw [existsF_eval_canon M trPred _ h (wf_existsF_body h) x env cEnv]
  constructor
  · rintro ⟨mw, hy⟩
    rw [existsF_eval_canon M trPred _ (wf_existsF_body h) hbody x
      (choraPushEnv mw env) cEnv] at hy
    rcases hy with ⟨tw, hbodyE⟩
    rw [andF_eval_canon M trPred _ _ hbody hstd1 hrestA x _ cEnv] at hbodyE
    rcases hbodyE with ⟨hstd1E, hrestAE⟩
    rw [andF_eval_canon M trPred _ _ hrestA hstd0 hrestB x _ cEnv] at hrestAE
    rcases hrestAE with ⟨hstd0E, hrestBE⟩
    rw [andF_eval_canon M trPred _ _ hrestB hmid hrestC x _ cEnv] at hrestBE
    rcases hrestBE with ⟨hmidE, hrestCE⟩
    rw [andF_eval_canon M trPred _ _ hrestC hch htail x _ cEnv] at hrestCE
    rcases hrestCE with ⟨hchE, htailE⟩
    rcases (stdNatF_eval M trPred (var 1) hstd1 hvar1 x _ cEnv).1 hstd1E with ⟨mv, hmv⟩
    rcases (stdNatF_eval M trPred (var 0) hstd0 hvar0 x _ cEnv).1 hstd0E with ⟨t2v, ht2v⟩
    have hvar1e : ChoraEvalTerm M (var 1) hvar1 x
        (choraPushEnv tw (choraPushEnv mw env)) = mw := by
      rw [choraEvalTerm_var_succ_auto M tw x (choraPushEnv mw env) hvar1]
      exact choraEvalTerm_var_zero M mw x env _
    have hvar0e : ChoraEvalTerm M (var 0) hvar0 x
        (choraPushEnv tw (choraPushEnv mw env)) = tw :=
      choraEvalTerm_var_zero M tw x (choraPushEnv mw env) hvar0
    have hmwEq : mw = baseObj M (M.natEmbed mv) := by rw [← hvar1e]; exact hmv
    have htwEq : tw = baseObj M (M.natEmbed t2v) := by rw [← hvar0e]; exact ht2v
    have hmvE : ChoraEvalTerm M (var 1) hvar1 x
        (choraPushEnv tw (choraPushEnv mw env)) = baseObj M (M.natEmbed mv) := by
      rw [hvar1e]; exact hmwEq
    have ht2vE : ChoraEvalTerm M (var 0) hvar0 x
        (choraPushEnv tw (choraPushEnv mw env)) = baseObj M (M.natEmbed t2v) := by
      rw [hvar0e]; exact htwEq
    have hmidR := (origSyntaxSymAtF_eval_nat mid M trPred (var 1) hvar1 hmid x _ cEnv
      mv hmvE).1 hmidE
    have hlGE : ChoraEvalTerm M (liftTerm 2 G) hlG x
        (choraPushEnv tw (choraPushEnv mw env)) = gv := by
      rw [eval_lift2 M G hlG tw mw x env hG, hGv]
    have hchR := (hchild (var 0) (liftTerm 2 G) hvar0 hlG hch x _ cEnv t2v ht2vE gv hlGE).1 hchE
    have hllE : ChoraEvalTerm M (liftTerm 2 l) hll x
        (choraPushEnv tw (choraPushEnv mw env)) = baseObj M (M.natEmbed lv) := by
      rw [eval_lift2 M l hll tw mw x env hl, hle]
    have hlt1E : ChoraEvalTerm M (liftTerm 2 t1) hlt1 x
        (choraPushEnv tw (choraPushEnv mw env)) = baseObj M (M.natEmbed t1v) := by
      rw [eval_lift2 M t1 hlt1 tw mw x env ht1, ht1e]
    have hlcE : ChoraEvalTerm M (liftTerm 2 code) hlc x
        (choraPushEnv tw (choraPushEnv mw env)) = baseObj M (M.natEmbed cv) := by
      rw [eval_lift2 M code hlc tw mw x env hc, hce]
    have htailR := (origSyntaxBinTail2F_eval_gen M trPred (liftTerm 2 l) (liftTerm 2 t1)
      (var 1) (var 0) (liftTerm 2 code) hll hlt1 hvar1 hvar0 hlc htail x _ cEnv
      lv t1v mv t2v cv hllE hlt1E hmvE ht2vE hlcE).1 htailE
    rcases htailR with ⟨rv, ⟨sr, hsr, hrvsr⟩, A, B, C, D, E, hA, hB, hC, hD, hrvE, hcv⟩
    have hE : E = [sr] := origEncode_injective (hrvE.symm.trans hrvsr)
    exact ⟨mv, t2v, A, B, C, D, E, hmidR, hchR, ⟨sr, hsr, hE⟩, hA, hB, hC, hD, hcv⟩
  · rintro ⟨mv, t2v, A, B, C, D, E, ⟨sm, hsm, hmv⟩, hchmem, ⟨sr, hsr, hE⟩,
      hA, hB, hC, hD, hcv⟩
    let mw : HigherObj M.Carrier := baseObj M (M.natEmbed mv)
    let tw : HigherObj M.Carrier := baseObj M (M.natEmbed t2v)
    let envR : Fin (d + 2) → HigherObj M.Carrier :=
      choraPushEnv tw (choraPushEnv mw env)
    refine ⟨mw, ?_⟩
    rw [existsF_eval_canon M trPred _ (wf_existsF_body h) hbody x _ cEnv]
    refine ⟨tw, ?_⟩
    rw [andF_eval_canon M trPred _ _ hbody hstd1 hrestA x _ cEnv]
    constructor
    · exact (stdNatF_eval M trPred (var 1) hstd1 hvar1 x _ cEnv).2 ⟨mv, by
        dsimp only [envR, mw, tw]
        rw [choraEvalTerm_var_succ_auto M _ x _ hvar1]
        exact choraEvalTerm_var_zero M _ x env _⟩
    rw [andF_eval_canon M trPred _ _ hrestA hstd0 hrestB x _ cEnv]
    constructor
    · exact (stdNatF_eval M trPred (var 0) hstd0 hvar0 x _ cEnv).2
        ⟨t2v, choraEvalTerm_var_zero M _ x _ hvar0⟩
    rw [andF_eval_canon M trPred _ _ hrestB hmid hrestC x _ cEnv]
    constructor
    · have hmvE : ChoraEvalTerm M (var 1) hvar1 x envR = baseObj M (M.natEmbed mv) := by
        dsimp only [envR, mw, tw]
        rw [choraEvalTerm_var_succ_auto M _ x _ hvar1]
        exact choraEvalTerm_var_zero M _ x env _
      exact (origSyntaxSymAtF_eval_nat mid M trPred (var 1) hvar1 hmid x envR cEnv mv
        hmvE).2 ⟨sm, hsm, hmv⟩
    rw [andF_eval_canon M trPred _ _ hrestC hch htail x _ cEnv]
    constructor
    · have ht2vE : ChoraEvalTerm M (var 0) hvar0 x envR = baseObj M (M.natEmbed t2v) :=
        choraEvalTerm_var_zero M _ x _ hvar0
      have hlGE : ChoraEvalTerm M (liftTerm 2 G) hlG x envR = gv := by
        dsimp only [envR, mw, tw]
        rw [eval_lift2 M G hlG _ _ x env hG, hGv]
      exact (hchild (var 0) (liftTerm 2 G) hvar0 hlG hch x envR cEnv t2v ht2vE gv hlGE).2 hchmem
    · have hmvE : ChoraEvalTerm M (var 1) hvar1 x envR = baseObj M (M.natEmbed mv) := by
        dsimp only [envR, mw, tw]
        rw [choraEvalTerm_var_succ_auto M _ x _ hvar1]
        exact choraEvalTerm_var_zero M _ x env _
      have ht2vE : ChoraEvalTerm M (var 0) hvar0 x envR = baseObj M (M.natEmbed t2v) :=
        choraEvalTerm_var_zero M _ x _ hvar0
      have hllE : ChoraEvalTerm M (liftTerm 2 l) hll x envR = baseObj M (M.natEmbed lv) := by
        dsimp only [envR, mw, tw]
        rw [eval_lift2 M l hll _ _ x env hl, hle]
      have hlt1E : ChoraEvalTerm M (liftTerm 2 t1) hlt1 x envR = baseObj M (M.natEmbed t1v) := by
        dsimp only [envR, mw, tw]
        rw [eval_lift2 M t1 hlt1 _ _ x env ht1, ht1e]
      have hlcE : ChoraEvalTerm M (liftTerm 2 code) hlc x envR = baseObj M (M.natEmbed cv) := by
        dsimp only [envR, mw, tw]
        rw [eval_lift2 M code hlc _ _ x env hc, hce]
      exact (origSyntaxBinTail2F_eval_gen M trPred (liftTerm 2 l) (liftTerm 2 t1)
        (var 1) (var 0) (liftTerm 2 code) hll hlt1 hvar1 hvar0 hlc htail x envR cEnv
        lv t1v mv t2v cv hllE hlt1E hmvE ht2vE hlcE).2
        ⟨origEncode [sr], ⟨sr, hsr, rfl⟩, A, B, C, D, E, hA, hB, hC, hD,
          by rw [hE], hcv⟩

theorem origSyntaxInfixTailF_eval_gen (M : UniverseModel.{u})
    (trPred : HigherObj M.Carrier → HigherObj M.Carrier → Prop) {d : ℕ}
    {R : ℕ → Prop} (mid : ChoraRel1.{u} R)
    (child : ChoraTerm → ChoraTerm → ChoraFormula) (ck : ℕ)
    (hchild : origSyntaxChildEval M trPred child ck)
    (t1 code G : ChoraTerm)
    (ht1 : WellScopedChoraTerm d t1 = true) (hc : WellScopedChoraTerm d code = true)
    (hG : WellScopedChoraTerm d G = true)
    (h : WellScopedChora d 0 (origSyntaxInfixTailF.{u} mid child t1 code G) = true)
    (x : HigherObj M.Carrier) (env : Fin d → HigherObj M.Carrier)
    (cEnv : Fin 0 → MetaClass M.Carrier) (t1v cv : ℕ)
    (ht1e : ChoraEvalTerm M t1 ht1 x env = baseObj M (M.natEmbed t1v))
    (hce : ChoraEvalTerm M code hc x env = baseObj M (M.natEmbed cv))
    (gv : HigherObj M.Carrier) (hGv : ChoraEvalTerm M G hG x env = gv) :
    ChoraEvalWith M trPred (origSyntaxInfixTailF.{u} mid child t1 code G) h x env cEnv ↔
      ∃ mv t2v : ℕ, ∃ B C D : List ℕ,
        (∃ sm : ℕ, R sm ∧ mv = origEncode [sm]) ∧
        higherMem M (baseObj M (M.natEmbed (code3 ck t2v 0))) gv ∧
        t1v = origEncode B ∧ mv = origEncode C ∧
        t2v = origEncode D ∧ cv = origEncode (B ++ C ++ D) := by
  have hbody : WellScopedChora (d + 2) 0
      (andF (stdNatF (var 1)) (andF (stdNatF (var 0))
        (andF (origSyntaxSymAtF.{u} mid (var 1))
          (andF (child (var 0) (liftTerm 2 G))
            (origSeqConcat3F.{u} (liftTerm 2 t1) (var 1) (var 0)
              (liftTerm 2 code)))))) = true :=
    wf_existsF_body (wf_existsF_body h)
  have hstd1 := wf_andF_left hbody
  have hrestA := wf_andF_right hbody
  have hstd0 := wf_andF_left hrestA
  have hrestB := wf_andF_right hrestA
  have hmid := wf_andF_left hrestB
  have hrestC := wf_andF_right hrestB
  have hch := wf_andF_left hrestC
  have hcat := wf_andF_right hrestC
  have hvar1 : WellScopedChoraTerm (d + 2) (var 1) = true :=
    wellScoped_var (d := d + 2) (k := 1) (by omega)
  have hvar0 : WellScopedChoraTerm (d + 2) (var 0) = true :=
    wellScoped_var (d := d + 2) (by omega)
  have hlt1 := wellScoped_liftTerm 2 ht1
  have hlc := wellScoped_liftTerm 2 hc
  have hlG := wellScoped_liftTerm 2 hG
  unfold origSyntaxInfixTailF
  rw [existsF_eval_canon M trPred _ h (wf_existsF_body h) x env cEnv]
  constructor
  · rintro ⟨mw, hy⟩
    rw [existsF_eval_canon M trPred _ (wf_existsF_body h) hbody x
      (choraPushEnv mw env) cEnv] at hy
    rcases hy with ⟨tw, hbodyE⟩
    rw [andF_eval_canon M trPred _ _ hbody hstd1 hrestA x _ cEnv] at hbodyE
    rcases hbodyE with ⟨hstd1E, hrestAE⟩
    rw [andF_eval_canon M trPred _ _ hrestA hstd0 hrestB x _ cEnv] at hrestAE
    rcases hrestAE with ⟨hstd0E, hrestBE⟩
    rw [andF_eval_canon M trPred _ _ hrestB hmid hrestC x _ cEnv] at hrestBE
    rcases hrestBE with ⟨hmidE, hrestCE⟩
    rw [andF_eval_canon M trPred _ _ hrestC hch hcat x _ cEnv] at hrestCE
    rcases hrestCE with ⟨hchE, hcatE⟩
    rcases (stdNatF_eval M trPred (var 1) hstd1 hvar1 x _ cEnv).1 hstd1E with ⟨mv, hmv⟩
    rcases (stdNatF_eval M trPred (var 0) hstd0 hvar0 x _ cEnv).1 hstd0E with ⟨t2v, ht2v⟩
    have hvar1e : ChoraEvalTerm M (var 1) hvar1 x
        (choraPushEnv tw (choraPushEnv mw env)) = mw := by
      rw [choraEvalTerm_var_succ_auto M tw x (choraPushEnv mw env) hvar1]
      exact choraEvalTerm_var_zero M mw x env _
    have hvar0e : ChoraEvalTerm M (var 0) hvar0 x
        (choraPushEnv tw (choraPushEnv mw env)) = tw :=
      choraEvalTerm_var_zero M tw x (choraPushEnv mw env) hvar0
    have hmvE : ChoraEvalTerm M (var 1) hvar1 x
        (choraPushEnv tw (choraPushEnv mw env)) = baseObj M (M.natEmbed mv) := by
      rw [hvar1e]; rw [← hvar1e]; exact hmv
    have ht2vE : ChoraEvalTerm M (var 0) hvar0 x
        (choraPushEnv tw (choraPushEnv mw env)) = baseObj M (M.natEmbed t2v) := by
      rw [hvar0e]; rw [← hvar0e]; exact ht2v
    have hmidR := (origSyntaxSymAtF_eval_nat mid M trPred (var 1) hvar1 hmid x _ cEnv
      mv hmvE).1 hmidE
    have hlGE : ChoraEvalTerm M (liftTerm 2 G) hlG x
        (choraPushEnv tw (choraPushEnv mw env)) = gv := by
      rw [eval_lift2 M G hlG tw mw x env hG, hGv]
    have hchR := (hchild (var 0) (liftTerm 2 G) hvar0 hlG hch x _ cEnv t2v ht2vE gv hlGE).1 hchE
    have hlt1E : ChoraEvalTerm M (liftTerm 2 t1) hlt1 x
        (choraPushEnv tw (choraPushEnv mw env)) = baseObj M (M.natEmbed t1v) := by
      rw [eval_lift2 M t1 hlt1 tw mw x env ht1, ht1e]
    have hlcE : ChoraEvalTerm M (liftTerm 2 code) hlc x
        (choraPushEnv tw (choraPushEnv mw env)) = baseObj M (M.natEmbed cv) := by
      rw [eval_lift2 M code hlc tw mw x env hc, hce]
    rcases (origSeqConcat3F_eval_nat M trPred (liftTerm 2 t1) (var 1) (var 0)
      (liftTerm 2 code) hlt1 hvar1 hvar0 hlc hcat x _ cEnv t1v mv t2v cv
      hlt1E hmvE ht2vE hlcE).1 hcatE with ⟨B, C, D, hB, hC, hD, hcv⟩
    exact ⟨mv, t2v, B, C, D, hmidR, hchR, hB, hC, hD, hcv⟩
  · rintro ⟨mv, t2v, B, C, D, ⟨sm, hsm, hmv⟩, hchmem, hB, hC, hD, hcv⟩
    let mw : HigherObj M.Carrier := baseObj M (M.natEmbed mv)
    let tw : HigherObj M.Carrier := baseObj M (M.natEmbed t2v)
    let envR : Fin (d + 2) → HigherObj M.Carrier :=
      choraPushEnv tw (choraPushEnv mw env)
    refine ⟨mw, ?_⟩
    rw [existsF_eval_canon M trPred _ (wf_existsF_body h) hbody x _ cEnv]
    refine ⟨tw, ?_⟩
    rw [andF_eval_canon M trPred _ _ hbody hstd1 hrestA x _ cEnv]
    constructor
    · exact (stdNatF_eval M trPred (var 1) hstd1 hvar1 x _ cEnv).2 ⟨mv, by
        dsimp only [envR, mw, tw]
        rw [choraEvalTerm_var_succ_auto M _ x _ hvar1]
        exact choraEvalTerm_var_zero M _ x env _⟩
    rw [andF_eval_canon M trPred _ _ hrestA hstd0 hrestB x _ cEnv]
    constructor
    · exact (stdNatF_eval M trPred (var 0) hstd0 hvar0 x _ cEnv).2
        ⟨t2v, choraEvalTerm_var_zero M _ x _ hvar0⟩
    rw [andF_eval_canon M trPred _ _ hrestB hmid hrestC x _ cEnv]
    constructor
    · have hmvE : ChoraEvalTerm M (var 1) hvar1 x envR = baseObj M (M.natEmbed mv) := by
        dsimp only [envR, mw, tw]
        rw [choraEvalTerm_var_succ_auto M _ x _ hvar1]
        exact choraEvalTerm_var_zero M _ x env _
      exact (origSyntaxSymAtF_eval_nat mid M trPred (var 1) hvar1 hmid x envR cEnv mv
        hmvE).2 ⟨sm, hsm, hmv⟩
    rw [andF_eval_canon M trPred _ _ hrestC hch hcat x _ cEnv]
    constructor
    · have ht2vE : ChoraEvalTerm M (var 0) hvar0 x envR = baseObj M (M.natEmbed t2v) :=
        choraEvalTerm_var_zero M _ x _ hvar0
      have hlGE : ChoraEvalTerm M (liftTerm 2 G) hlG x envR = gv := by
        dsimp only [envR, mw, tw]
        rw [eval_lift2 M G hlG _ _ x env hG, hGv]
      exact (hchild (var 0) (liftTerm 2 G) hvar0 hlG hch x envR cEnv t2v ht2vE gv hlGE).2 hchmem
    · have hmvE : ChoraEvalTerm M (var 1) hvar1 x envR = baseObj M (M.natEmbed mv) := by
        dsimp only [envR, mw, tw]
        rw [choraEvalTerm_var_succ_auto M _ x _ hvar1]
        exact choraEvalTerm_var_zero M _ x env _
      have ht2vE : ChoraEvalTerm M (var 0) hvar0 x envR = baseObj M (M.natEmbed t2v) :=
        choraEvalTerm_var_zero M _ x _ hvar0
      have hlt1E : ChoraEvalTerm M (liftTerm 2 t1) hlt1 x envR = baseObj M (M.natEmbed t1v) := by
        dsimp only [envR, mw, tw]
        rw [eval_lift2 M t1 hlt1 _ _ x env ht1, ht1e]
      have hlcE : ChoraEvalTerm M (liftTerm 2 code) hlc x envR = baseObj M (M.natEmbed cv) := by
        dsimp only [envR, mw, tw]
        rw [eval_lift2 M code hlc _ _ x env hc, hce]
      exact (origSeqConcat3F_eval_nat M trPred (liftTerm 2 t1) (var 1) (var 0)
        (liftTerm 2 code) hlt1 hvar1 hvar0 hlc hcat x envR cEnv t1v mv t2v cv
        hlt1E hmvE ht2vE hlcE).2 ⟨B, C, D, hB, hC, hD, hcv⟩

