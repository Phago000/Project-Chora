/-
Copyright (c) 2026 Project Chora. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Project Chora
-/
module

public import Chora.OrigFreeInEvalTermTailF

/-!
# Evaluation of the cons free-in tails
-/
set_option linter.style.longLine false
set_option linter.unusedSimpArgs false
set_option linter.style.multiGoal false
set_option linter.style.numericProjections false
set_option linter.longDeclaration false
@[expose] public section

theorem origFreeInConsTail2F_eval_nat (M : UniverseModel.{u})
    (trPred : HigherObj M.Carrier → HigherObj M.Carrier → Prop) {d : ℕ}
    (lpSeq tCode tsArity tsCode code k G : ChoraTerm)
    (hlp : WellScopedChoraTerm d lpSeq = true) (ht : WellScopedChoraTerm d tCode = true)
    (hts : WellScopedChoraTerm d tsCode = true) (hc : WellScopedChoraTerm d code = true)
    (h : WellScopedChora d 0 (origFreeInConsTail2F.{u} lpSeq tCode tsArity tsCode code k G) = true)
    (x : HigherObj M.Carrier) (env : Fin d → HigherObj M.Carrier)
    (cEnv : Fin 0 → MetaClass M.Carrier) (lv tv tsv cv : ℕ)
    (hlpe : ChoraEvalTerm M lpSeq hlp x env = baseObj M (M.natEmbed lv))
    (hte : ChoraEvalTerm M tCode ht x env = baseObj M (M.natEmbed tv))
    (htse : ChoraEvalTerm M tsCode hts x env = baseObj M (M.natEmbed tsv))
    (hce : ChoraEvalTerm M code hc x env = baseObj M (M.natEmbed cv)) :
    ChoraEvalWith M trPred (origFreeInConsTail2F.{u} lpSeq tCode tsArity tsCode code k G)
      h x env cEnv ↔
      ∃ rv : ℕ, (∃ sr : ℕ, OrigSymRpPred sr ∧ rv = origEncode [sr]) ∧
        ∃ A B C D : List ℕ, lv = origEncode A ∧ tv = origEncode B ∧
          rv = origEncode C ∧ tsv = origEncode D ∧ cv = origEncode (A ++ B ++ C ++ D) := by
  have hbody := wf_existsF_body h
  have hstd := wf_andF_left hbody
  have hrest := wf_andF_right hbody
  have hrp := wf_andF_left hrest
  have hcat := wf_andF_right hrest
  have hvar : WellScopedChoraTerm (d + 1) (var 0) = true :=
    wellScoped_var (d := d + 1) (by omega)
  have hll := wellScoped_liftTerm 1 hlp
  have hlt := wellScoped_liftTerm 1 ht
  have hlts := wellScoped_liftTerm 1 hts
  have hlc := wellScoped_liftTerm 1 hc
  unfold origFreeInConsTail2F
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
    have hllE : ChoraEvalTerm M (liftTerm 1 lpSeq) hll x (choraPushEnv y env) =
        baseObj M (M.natEmbed lv) := by rw [eval_lift1 M lpSeq hll y x env hlp, hlpe]
    have hltE : ChoraEvalTerm M (liftTerm 1 tCode) hlt x (choraPushEnv y env) =
        baseObj M (M.natEmbed tv) := by rw [eval_lift1 M tCode hlt y x env ht, hte]
    have hltsE : ChoraEvalTerm M (liftTerm 1 tsCode) hlts x (choraPushEnv y env) =
        baseObj M (M.natEmbed tsv) := by rw [eval_lift1 M tsCode hlts y x env hts, htse]
    have hlcE : ChoraEvalTerm M (liftTerm 1 code) hlc x (choraPushEnv y env) =
        baseObj M (M.natEmbed cv) := by rw [eval_lift1 M code hlc y x env hc, hce]
    have hcatR := (origSeqConcat4F_eval_nat M trPred (liftTerm 1 lpSeq) (liftTerm 1 tCode)
      (var 0) (liftTerm 1 tsCode) (liftTerm 1 code) hll hlt hvar hlts hlc hcat
      x (choraPushEnv y env) cEnv lv tv rv tsv cv hllE hltE hrvE hltsE hlcE).1 hcatE
    exact ⟨rv, hrpR, hcatR⟩
  · rintro ⟨rv, ⟨sr, hsr, hrv⟩, A, B, C, D, hA, hB, hC, hD, hcv⟩
    refine ⟨baseObj M (M.natEmbed rv), ?_⟩
    rw [andF_eval_canon M trPred _ _ hbody hstd hrest x _ cEnv]
    constructor
    · exact (stdNatF_eval M trPred (var 0) hstd hvar x _ cEnv).2
        ⟨rv, choraEvalTerm_var_zero M _ x env hvar⟩
    rw [andF_eval_canon M trPred _ _ hrest hrp hcat x _ cEnv]
    constructor
    · exact (origSyntaxSymAtF_eval_nat origSymRpR M trPred (var 0) hvar hrp x _ cEnv rv
        (choraEvalTerm_var_zero M _ x env hvar)).2 ⟨sr, hsr, hrv⟩
    · exact (origSeqConcat4F_eval_nat M trPred (liftTerm 1 lpSeq) (liftTerm 1 tCode)
        (var 0) (liftTerm 1 tsCode) (liftTerm 1 code) hll hlt hvar hlts hlc hcat
        x _ cEnv lv tv rv tsv cv
        (by rw [eval_lift1 M lpSeq hll _ x env hlp, hlpe])
        (by rw [eval_lift1 M tCode hlt _ x env ht, hte])
        (choraEvalTerm_var_zero M _ x env hvar)
        (by rw [eval_lift1 M tsCode hlts _ x env hts, htse])
        (by rw [eval_lift1 M code hlc _ x env hc, hce])).2
        ⟨A, B, C, D, hA, hB, hC, hD, hcv⟩

theorem origFreeInConsTailF_eval_nat (M : UniverseModel.{u})
    (trPred : HigherObj M.Carrier → HigherObj M.Carrier → Prop) {d : ℕ}
    (lpSeq tCode code k G : ChoraTerm)
    (hlp : WellScopedChoraTerm d lpSeq = true) (ht : WellScopedChoraTerm d tCode = true)
    (hc : WellScopedChoraTerm d code = true) (hk : WellScopedChoraTerm d k = true)
    (hG : WellScopedChoraTerm d G = true)
    (h : WellScopedChora d 0 (origFreeInConsTailF.{u} lpSeq tCode code k G) = true)
    (x : HigherObj M.Carrier) (env : Fin d → HigherObj M.Carrier)
    (cEnv : Fin 0 → MetaClass M.Carrier) (lv tv cv kv : ℕ)
    (hlpe : ChoraEvalTerm M lpSeq hlp x env = baseObj M (M.natEmbed lv))
    (hte : ChoraEvalTerm M tCode ht x env = baseObj M (M.natEmbed tv))
    (hce : ChoraEvalTerm M code hc x env = baseObj M (M.natEmbed cv))
    (hke : ChoraEvalTerm M k hk x env = baseObj M (M.natEmbed kv))
    (gv : HigherObj M.Carrier) (hGv : ChoraEvalTerm M G hG x env = gv) :
    ChoraEvalWith M trPred (origFreeInConsTailF.{u} lpSeq tCode code k G) h x env cEnv ↔
      ∃ rv : ℕ, (∃ sr : ℕ, OrigSymRpPred sr ∧ rv = origEncode [sr]) ∧
        ∃ tsv tsArity : ℕ, ∃ A B C D : List ℕ,
          lv = origEncode A ∧ tv = origEncode B ∧ rv = origEncode C ∧
          tsv = origEncode D ∧ cv = origEncode (A ++ B ++ C ++ D) ∧
          ((higherMem M (baseObj M (M.natEmbed (code3 0 tv kv))) gv ∧
              ∃ ts : OrigTermList, tsv = origSyntaxListCode ts ∧ tsArity = ts.len) ∨
            (higherMem M (baseObj M (M.natEmbed (code3 1 tsv kv))) gv ∧
              ∃ t : OrigTerm, tv = origSyntaxTermCode t)) := by
  have hbody := wf_existsF_body (wf_existsF_body h)
  have hstd1 := wf_andF_left hbody
  have hrestA := wf_andF_right hbody
  have hstd0 := wf_andF_left hrestA
  have hrestB := wf_andF_right hrestA
  have hor := wf_andF_left hrestB
  have htail := wf_andF_right hrestB
  have hvar1 : WellScopedChoraTerm (d + 2) (var 1) = true :=
    wellScoped_var (d := d + 2) (k := 1) (by omega)
  have hvar0 : WellScopedChoraTerm (d + 2) (var 0) = true :=
    wellScoped_var (d := d + 2) (by omega)
  have hllp := wellScoped_liftTerm 2 hlp
  have hlt := wellScoped_liftTerm 2 ht
  have hlc := wellScoped_liftTerm 2 hc
  have hlk := wellScoped_liftTerm 2 hk
  have hlG := wellScoped_liftTerm 2 hG
  have hAws : WellScopedChora (d + 2) 0
      (andF (origFreeInMemNatF 0 (liftTerm 2 tCode) (liftTerm 2 k) (liftTerm 2 G))
        (origSyntaxListGuardF.{u} (var 0) (var 1))) = true :=
    andF_wellScoped (origFreeInMemNatF_wellScoped hlt hlk hlG)
      (origSyntaxListGuardF_wellScoped hvar0 hvar1)
  have hBws : WellScopedChora (d + 2) 0
      (andF (origFreeInMemNatF 1 (var 0) (liftTerm 2 k) (liftTerm 2 G))
        (origSyntaxGuardZeroF.{u} 0 (liftTerm 2 tCode))) = true :=
    andF_wellScoped (origFreeInMemNatF_wellScoped hvar0 hlk hlG)
      (origSyntaxGuardZeroF_wellScoped hlt)
  unfold origFreeInConsTailF
  rw [existsF_eval_canon M trPred _ h (wf_existsF_body h) x env cEnv]
  constructor
  · rintro ⟨arw, hy⟩
    rw [existsF_eval_canon M trPred _ (wf_existsF_body h) hbody x
      (choraPushEnv arw env) cEnv] at hy
    rcases hy with ⟨tsw, hbodyE⟩
    rw [andF_eval_canon M trPred _ _ hbody hstd1 hrestA x _ cEnv] at hbodyE
    rcases hbodyE with ⟨hstd1E, hrestAE⟩
    rw [andF_eval_canon M trPred _ _ hrestA hstd0 hrestB x _ cEnv] at hrestAE
    rcases hrestAE with ⟨hstd0E, hrestBE⟩
    rw [andF_eval_canon M trPred _ _ hrestB hor htail x _ cEnv] at hrestBE
    rcases hrestBE with ⟨horE, htailE⟩
    rcases (stdNatF_eval M trPred (var 1) hstd1 hvar1 x _ cEnv).1 hstd1E with ⟨arv, harv⟩
    rcases (stdNatF_eval M trPred (var 0) hstd0 hvar0 x _ cEnv).1 hstd0E with ⟨tsv, htsv⟩
    have hvar1e : ChoraEvalTerm M (var 1) hvar1 x
        (choraPushEnv tsw (choraPushEnv arw env)) = arw := by
      rw [choraEvalTerm_var_succ_auto M tsw x (choraPushEnv arw env) hvar1]
      exact choraEvalTerm_var_zero M arw x env _
    have hvar0e : ChoraEvalTerm M (var 0) hvar0 x
        (choraPushEnv tsw (choraPushEnv arw env)) = tsw :=
      choraEvalTerm_var_zero M tsw x (choraPushEnv arw env) hvar0
    have harwEq : arw = baseObj M (M.natEmbed arv) := by rw [← hvar1e]; exact harv
    have htswEq : tsw = baseObj M (M.natEmbed tsv) := by rw [← hvar0e]; exact htsv
    have hvar1E : ChoraEvalTerm M (var 1) hvar1 x
        (choraPushEnv tsw (choraPushEnv arw env)) = baseObj M (M.natEmbed arv) := by
      rw [hvar1e]; exact harwEq
    have hvar0E : ChoraEvalTerm M (var 0) hvar0 x
        (choraPushEnv tsw (choraPushEnv arw env)) = baseObj M (M.natEmbed tsv) := by
      rw [hvar0e]; exact htswEq
    have hltE : ChoraEvalTerm M (liftTerm 2 tCode) hlt x
        (choraPushEnv tsw (choraPushEnv arw env)) = baseObj M (M.natEmbed tv) := by
      rw [eval_lift2 M tCode hlt tsw arw x env ht, hte]
    have hlkE : ChoraEvalTerm M (liftTerm 2 k) hlk x
        (choraPushEnv tsw (choraPushEnv arw env)) = baseObj M (M.natEmbed kv) := by
      rw [eval_lift2 M k hlk tsw arw x env hk, hke]
    have hlGE : ChoraEvalTerm M (liftTerm 2 G) hlG x
        (choraPushEnv tsw (choraPushEnv arw env)) = gv := by
      rw [eval_lift2 M G hlG tsw arw x env hG, hGv]
    have hllpE : ChoraEvalTerm M (liftTerm 2 lpSeq) hllp x
        (choraPushEnv tsw (choraPushEnv arw env)) = baseObj M (M.natEmbed lv) := by
      rw [eval_lift2 M lpSeq hllp tsw arw x env hlp, hlpe]
    have hlcE : ChoraEvalTerm M (liftTerm 2 code) hlc x
        (choraPushEnv tsw (choraPushEnv arw env)) = baseObj M (M.natEmbed cv) := by
      rw [eval_lift2 M code hlc tsw arw x env hc, hce]
    have horR := (orF_eval_canon M trPred _ _ hor hAws hBws x
      (choraPushEnv tsw (choraPushEnv arw env)) cEnv).1 horE
    have htailR := (origFreeInConsTail2F_eval_nat M trPred (liftTerm 2 lpSeq)
      (liftTerm 2 tCode) (var 1) (var 0) (liftTerm 2 code) (liftTerm 2 k) (liftTerm 2 G)
      hllp hlt hvar0 hlc htail x (choraPushEnv tsw (choraPushEnv arw env)) cEnv
      lv tv tsv cv hllpE hltE hvar0E hlcE).1 htailE
    have hbranch : (higherMem M (baseObj M (M.natEmbed (code3 0 tv kv))) gv ∧
          ∃ ts : OrigTermList, tsv = origSyntaxListCode ts ∧ arv = ts.len) ∨
        (higherMem M (baseObj M (M.natEmbed (code3 1 tsv kv))) gv ∧
          ∃ t : OrigTerm, tv = origSyntaxTermCode t) := by
      rcases horR with hA | hB
      · rw [andF_eval_canon M trPred _ _ hAws (wf_andF_left hAws) (wf_andF_right hAws)
          x (choraPushEnv tsw (choraPushEnv arw env)) cEnv] at hA
        rcases hA with ⟨hmA, hgA⟩
        have hm := (origFreeInMemNatF_eval_nat M trPred 0 (liftTerm 2 tCode) (liftTerm 2 k)
          (liftTerm 2 G) hlt hlk hlG (wf_andF_left hAws) x
          (choraPushEnv tsw (choraPushEnv arw env)) cEnv tv kv hltE hlkE gv hlGE).1 hmA
        have hg := (origSyntaxListGuardF_eval_nat M trPred (var 0) (var 1)
          hvar0 hvar1 (wf_andF_right hAws) x (choraPushEnv tsw (choraPushEnv arw env)) cEnv
          tsv arv hvar0E hvar1E).1 hgA
        exact Or.inl ⟨hm, hg⟩
      · rw [andF_eval_canon M trPred _ _ hBws (wf_andF_left hBws) (wf_andF_right hBws)
          x (choraPushEnv tsw (choraPushEnv arw env)) cEnv] at hB
        rcases hB with ⟨hmB, hgB⟩
        have hm := (origFreeInMemNatF_eval_nat M trPred 1 (var 0) (liftTerm 2 k)
          (liftTerm 2 G) hvar0 hlk hlG (wf_andF_left hBws) x
          (choraPushEnv tsw (choraPushEnv arw env)) cEnv tsv kv hvar0E hlkE gv hlGE).1 hmB
        have hg := (origSyntaxGuardZeroF_eval_nat M trPred 0 (liftTerm 2 tCode)
          hlt (wf_andF_right hBws) x (choraPushEnv tsw (choraPushEnv arw env)) cEnv
          tv hltE).1 hgB
        rcases hg with h0 | h1 | h2
        · exact Or.inr ⟨hm, h0.2⟩
        · exact absurd h1.1 (by decide)
        · exact absurd h2.1 (by decide)
    rcases htailR with ⟨rv, ⟨sr, hsr, hrv⟩, A, B, C, D, hA, hB, hC, hD, hcv⟩
    exact ⟨rv, ⟨sr, hsr, hrv⟩, tsv, arv, A, B, C, D, hA, hB, hC, hD, hcv, hbranch⟩
  · rintro ⟨rv, ⟨sr, hsr, hrv⟩, tsv, arv, A, B, C, D, hA, hB, hC, hD, hcv, hbranch⟩
    let arw : HigherObj M.Carrier := baseObj M (M.natEmbed arv)
    let tsw : HigherObj M.Carrier := baseObj M (M.natEmbed tsv)
    let envR : Fin (d + 2) → HigherObj M.Carrier :=
      choraPushEnv tsw (choraPushEnv arw env)
    have hvar1E : ChoraEvalTerm M (var 1) hvar1 x envR = baseObj M (M.natEmbed arv) := by
      dsimp only [envR, arw, tsw]
      rw [choraEvalTerm_var_succ_auto M _ x _ hvar1]
      exact choraEvalTerm_var_zero M _ x env _
    have hvar0E : ChoraEvalTerm M (var 0) hvar0 x envR = baseObj M (M.natEmbed tsv) := by
      dsimp only [envR, arw, tsw]
      exact choraEvalTerm_var_zero M _ x _ hvar0
    have hltE : ChoraEvalTerm M (liftTerm 2 tCode) hlt x envR = baseObj M (M.natEmbed tv) := by
      dsimp only [envR, arw, tsw]
      rw [eval_lift2 M tCode hlt _ _ x env ht, hte]
    have hlkE : ChoraEvalTerm M (liftTerm 2 k) hlk x envR = baseObj M (M.natEmbed kv) := by
      dsimp only [envR, arw, tsw]
      rw [eval_lift2 M k hlk _ _ x env hk, hke]
    have hlGE : ChoraEvalTerm M (liftTerm 2 G) hlG x envR = gv := by
      dsimp only [envR, arw, tsw]
      rw [eval_lift2 M G hlG _ _ x env hG, hGv]
    have hllpE : ChoraEvalTerm M (liftTerm 2 lpSeq) hllp x envR = baseObj M (M.natEmbed lv) := by
      dsimp only [envR, arw, tsw]
      rw [eval_lift2 M lpSeq hllp _ _ x env hlp, hlpe]
    have hlcE : ChoraEvalTerm M (liftTerm 2 code) hlc x envR = baseObj M (M.natEmbed cv) := by
      dsimp only [envR, arw, tsw]
      rw [eval_lift2 M code hlc _ _ x env hc, hce]
    have htailB : ChoraEvalWith M trPred
        (origFreeInConsTail2F.{u} (liftTerm 2 lpSeq) (liftTerm 2 tCode) (var 1) (var 0)
          (liftTerm 2 code) (liftTerm 2 k) (liftTerm 2 G))
        htail x envR cEnv := by
      refine (origFreeInConsTail2F_eval_nat M trPred (liftTerm 2 lpSeq)
        (liftTerm 2 tCode) (var 1) (var 0) (liftTerm 2 code) (liftTerm 2 k) (liftTerm 2 G)
        hllp hlt hvar0 hlc htail x envR cEnv lv tv tsv cv hllpE hltE hvar0E hlcE).2
        ⟨rv, ⟨sr, hsr, hrv⟩, A, B, C, D, hA, hB, hC, hD, hcv⟩
    have horB : ChoraEvalWith M trPred
        (orF (andF (origFreeInMemNatF 0 (liftTerm 2 tCode) (liftTerm 2 k) (liftTerm 2 G))
              (origSyntaxListGuardF.{u} (var 0) (var 1)))
          (andF (origFreeInMemNatF 1 (var 0) (liftTerm 2 k) (liftTerm 2 G))
              (origSyntaxGuardZeroF.{u} 0 (liftTerm 2 tCode)))) hor x envR cEnv := by
      apply (orF_eval_canon M trPred _ _ hor hAws hBws x envR cEnv).2
      rcases hbranch with hA' | hB'
      · rcases hA' with ⟨hmem0, ts, htsCode, htsLen⟩
        have hm := (origFreeInMemNatF_eval_nat M trPred 0 (liftTerm 2 tCode) (liftTerm 2 k)
          (liftTerm 2 G) hlt hlk hlG (wf_andF_left hAws) x envR cEnv tv kv
          hltE hlkE gv hlGE).2 hmem0
        have hg := (origSyntaxListGuardF_eval_nat M trPred (var 0) (var 1)
          hvar0 hvar1 (wf_andF_right hAws) x envR cEnv tsv arv hvar0E hvar1E).2
          ⟨ts, htsCode, htsLen⟩
        exact Or.inl ((andF_eval_canon M trPred _ _ hAws (wf_andF_left hAws)
          (wf_andF_right hAws) x envR cEnv).2 ⟨hm, hg⟩)
      · rcases hB' with ⟨hmem1, t, htvCode⟩
        have hm := (origFreeInMemNatF_eval_nat M trPred 1 (var 0) (liftTerm 2 k)
          (liftTerm 2 G) hvar0 hlk hlG (wf_andF_left hBws) x envR cEnv tsv kv
          hvar0E hlkE gv hlGE).2 hmem1
        have hg := (origSyntaxGuardZeroF_eval_nat M trPred 0 (liftTerm 2 tCode)
          hlt (wf_andF_right hBws) x envR cEnv tv hltE).2
          (Or.inl ⟨rfl, t, htvCode⟩)
        exact Or.inr ((andF_eval_canon M trPred _ _ hBws (wf_andF_left hBws)
          (wf_andF_right hBws) x envR cEnv).2 ⟨hm, hg⟩)
    refine ⟨arw, ?_⟩
    rw [existsF_eval_canon M trPred _ (wf_existsF_body h) hbody x _ cEnv]
    refine ⟨tsw, ?_⟩
    rw [andF_eval_canon M trPred _ _ hbody hstd1 hrestA x _ cEnv]
    constructor
    · exact (stdNatF_eval M trPred (var 1) hstd1 hvar1 x _ cEnv).2 ⟨arv, by
        dsimp only [envR, arw, tsw]
        rw [choraEvalTerm_var_succ_auto M _ x _ hvar1]
        exact choraEvalTerm_var_zero M _ x env _⟩
    rw [andF_eval_canon M trPred _ _ hrestA hstd0 hrestB x _ cEnv]
    constructor
    · exact (stdNatF_eval M trPred (var 0) hstd0 hvar0 x _ cEnv).2
        ⟨tsv, choraEvalTerm_var_zero M _ x _ hvar0⟩
    rw [andF_eval_canon M trPred _ _ hrestB hor htail x _ cEnv]
    exact ⟨horB, htailB⟩
