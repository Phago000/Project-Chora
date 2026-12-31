/-
Copyright (c) 2026 Project Chora. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Project Chora
-/
module

public import Chora.OrigFreeInEvalFormBinTailF

/-!
# Evaluation of the binary formula free-in body (`mem`, `imp`)
-/
set_option linter.style.longLine false
set_option linter.unusedSimpArgs false
set_option linter.style.multiGoal false
set_option linter.style.numericProjections false
set_option linter.longDeclaration false
@[expose] public section

theorem origFreeInBinBodyF_origBodyEval {R : ℕ → Prop} (mid : ChoraRel1.{u} R)
    (M : UniverseModel.{u})
    (trPred : HigherObj M.Carrier → HigherObj M.Carrier → Prop) (kc ck : ℕ)
    (guard : ChoraTerm → ChoraFormula) (Gv : ℕ → Prop)
    (hguard : OrigFreeInGuardEval M trPred guard Gv)
    (hguardws : ∀ {e : ℕ} {t : ChoraTerm}, WellScopedChoraTerm e t = true →
      WellScopedChora e 0 (guard t) = true) :
    OrigBodyEval M trPred
      (origFreeInBinBodyF.{u} mid kc (fun t kk gg => origFreeInMemNatF ck t kk gg) guard)
      (OrigFreeInBinSem M R kc ck Gv) := by
  intro e kind code arity g hkind hcode harity hg hws x env cEnv gv hgv
  have hkindws := wf_andF_left hws
  have hrest := wf_andF_right hws
  have hcodews := wf_andF_left hrest
  have hrest2 := wf_andF_right hrest
  have hkeyws := wf_andF_left hrest2
  have hex := wf_andF_right hrest2
  have hex1 := wf_existsF_body hex
  have hbody := wf_existsF_body hex1
  have hstd1 := wf_andF_left hbody
  have hrestA := wf_andF_right hbody
  have hstd0 := wf_andF_left hrestA
  have hrestB := wf_andF_right hrestA
  have hlp := wf_andF_left hrestB
  have htail := wf_andF_right hrestB
  have hvar1 : WellScopedChoraTerm (e + 2) (var 1) = true :=
    wellScoped_var (d := e + 2) (k := 1) (by omega)
  have hvar0 : WellScopedChoraTerm (e + 2) (var 0) = true :=
    wellScoped_var (d := e + 2) (by omega)
  have hlcode := wellScoped_liftTerm 2 hcode
  have hlkey := wellScoped_liftTerm 2 harity
  have hlG := wellScoped_liftTerm 2 hg
  have hchild : OrigFreeInChildEval M trPred
      (fun t kk gg => origFreeInMemNatF ck t kk gg)
      (fun tv kv gvv => higherMem M (baseObj M (M.natEmbed (code3 ck tv kv))) gvv) :=
    origFreeInMemNatF_childEval M trPred ck
  have hchildws : ∀ {e' : ℕ} {t kk gg : ChoraTerm}, WellScopedChoraTerm e' t = true →
      WellScopedChoraTerm e' kk = true → WellScopedChoraTerm e' gg = true →
      WellScopedChora e' 0 (origFreeInMemNatF ck t kk gg) = true := by
    intro e' t kk gg ht hkk hgg
    exact origFreeInMemNatF_wellScoped ht hkk hgg
  unfold origFreeInBinBodyF
  rw [andF_eval_canon M trPred _ _ hws hkindws hrest x env cEnv]
  rw [andF_eval_canon M trPred _ _ hrest hcodews hrest2 x env cEnv]
  rw [andF_eval_canon M trPred _ _ hrest2 hkeyws hex x env cEnv]
  rw [existsF_eval_canon M trPred _ hex hex1 x env cEnv]
  constructor
  · rintro ⟨hkE, hcodeE, hkeyE, lw, hbodyE⟩
    rw [existsF_eval_canon M trPred _ hex1 hbody x (choraPushEnv lw env) cEnv] at hbodyE
    rcases hbodyE with ⟨tw, hbodyE⟩
    rw [andF_eval_canon M trPred _ _ hbody hstd1 hrestA x
      (choraPushEnv tw (choraPushEnv lw env)) cEnv] at hbodyE
    rcases hbodyE with ⟨hstd1E, hrestAE⟩
    rw [andF_eval_canon M trPred _ _ hrestA hstd0 hrestB x _ cEnv] at hrestAE
    rcases hrestAE with ⟨hstd0E, hrestBE⟩
    rw [andF_eval_canon M trPred _ _ hrestB hlp htail x _ cEnv] at hrestBE
    rcases hrestBE with ⟨hlpE, htailE⟩
    have hkEq := (constNatF_eval M trPred kc kind hkindws hkind x env cEnv).1 hkE
    rcases (stdNatF_eval M trPred code hcodews hcode x env cEnv).1 hcodeE with ⟨cv, hcvE⟩
    rcases (stdNatF_eval M trPred arity hkeyws harity x env cEnv).1 hkeyE with ⟨av, havE⟩
    rcases (stdNatF_eval M trPred (var 1) hstd1 hvar1 x _ cEnv).1 hstd1E with ⟨lv, hlv⟩
    rcases (stdNatF_eval M trPred (var 0) hstd0 hvar0 x _ cEnv).1 hstd0E with ⟨t1v, ht1v⟩
    have hvar1e : ChoraEvalTerm M (var 1) hvar1 x
        (choraPushEnv tw (choraPushEnv lw env)) = lw := by
      rw [choraEvalTerm_var_succ_auto M tw x (choraPushEnv lw env) hvar1]
      exact choraEvalTerm_var_zero M lw x env _
    have hvar0e : ChoraEvalTerm M (var 0) hvar0 x
        (choraPushEnv tw (choraPushEnv lw env)) = tw :=
      choraEvalTerm_var_zero M tw x (choraPushEnv lw env) hvar0
    have hlwEq : lw = baseObj M (M.natEmbed lv) := by rw [← hvar1e]; exact hlv
    have htwEq : tw = baseObj M (M.natEmbed t1v) := by rw [← hvar0e]; exact ht1v
    have hlvE : ChoraEvalTerm M (var 1) hvar1 x
        (choraPushEnv tw (choraPushEnv lw env)) = baseObj M (M.natEmbed lv) := by
      rw [hvar1e]; exact hlwEq
    have ht1vE : ChoraEvalTerm M (var 0) hvar0 x
        (choraPushEnv tw (choraPushEnv lw env)) = baseObj M (M.natEmbed t1v) := by
      rw [hvar0e]; exact htwEq
    have hlpR := (origSyntaxSymAtF_eval_nat origSymLpR M trPred (var 1) hvar1 hlp x
      (choraPushEnv tw (choraPushEnv lw env)) cEnv
      lv hlvE).1 hlpE
    have hlcE : ChoraEvalTerm M (liftTerm 2 code) hlcode x
        (choraPushEnv tw (choraPushEnv lw env)) =
        baseObj M (M.natEmbed cv) := by
      rw [eval_lift2 M code hlcode tw lw x env hcode, hcvE]
    have hlkE : ChoraEvalTerm M (liftTerm 2 arity) hlkey x
        (choraPushEnv tw (choraPushEnv lw env)) =
        baseObj M (M.natEmbed av) := by
      rw [eval_lift2 M arity hlkey tw lw x env harity, havE]
    have hlGE : ChoraEvalTerm M (liftTerm 2 g) hlG x
        (choraPushEnv tw (choraPushEnv lw env)) = gv := by
      rw [eval_lift2 M g hlG tw lw x env hg, hgv]
    have htailR := (origFreeInBinTailF_eval_gen mid M trPred
      (fun t kk gg => origFreeInMemNatF ck t kk gg)
      (fun tv kv gvv => higherMem M (baseObj M (M.natEmbed (code3 ck tv kv))) gvv)
      guard Gv hchild hguard hchildws hguardws
      (var 1) (var 0) (liftTerm 2 code) (liftTerm 2 arity) (liftTerm 2 g)
      hvar1 hvar0 hlcode hlkey hlG htail x (choraPushEnv tw (choraPushEnv lw env))
      cEnv lv t1v cv av hlvE ht1vE hlcE hlkE gv hlGE).1 htailE
    rcases hlpR with ⟨sl, hsl, hlvsl⟩
    rcases htailR with ⟨mv, t2v, A, B, C, D, E, ⟨sm, hsmR, hmvsm⟩,
      ⟨sr, hsrr, hEsr⟩, hA, hB, hC, hD, hcv, hbranch⟩
    have hAe : A = [sl] := origEncode_injective (hA.symm.trans hlvsl)
    have hCe : C = [sm] := origEncode_injective (hC.symm.trans hmvsm)
    subst hAe; subst hCe; subst hEsr
    exact ⟨kc, cv, av, hkEq, hcvE, havE, rfl,
      sl, sm, sr, t1v, t2v, B, D, hsl, hsmR, hsrr, hB, hD, hbranch, hcv⟩
  · rintro ⟨kv, cv, av, hkE, hcE, haE, hkv,
      sl, sm, sr, t1v, t2v, B, D, hsl, hsmR, hsrr, hB, hD, hbranch, hcv⟩
    let lw : HigherObj M.Carrier := baseObj M (M.natEmbed (origEncode [sl]))
    let tw : HigherObj M.Carrier := baseObj M (M.natEmbed t1v)
    let envR : Fin (e + 2) → HigherObj M.Carrier :=
      choraPushEnv tw (choraPushEnv lw env)
    refine ⟨?_, ?_, ?_, lw, ?_⟩
    · exact (constNatF_eval M trPred kc kind hkindws hkind x env cEnv).2
        (by rw [hkE, hkv])
    · exact (stdNatF_eval M trPred code hcodews hcode x env cEnv).2 ⟨cv, hcE⟩
    · exact (stdNatF_eval M trPred arity hkeyws harity x env cEnv).2 ⟨av, haE⟩
    · rw [existsF_eval_canon M trPred _ hex1 hbody x (choraPushEnv lw env) cEnv]
      refine ⟨tw, ?_⟩
      rw [andF_eval_canon M trPred _ _ hbody hstd1 hrestA x _ cEnv]
      constructor
      · exact (stdNatF_eval M trPred (var 1) hstd1 hvar1 x _ cEnv).2 ⟨origEncode [sl], by
          dsimp only [envR, lw, tw]
          rw [choraEvalTerm_var_succ_auto M _ x _ hvar1]
          exact choraEvalTerm_var_zero M _ x env _⟩
      rw [andF_eval_canon M trPred _ _ hrestA hstd0 hrestB x _ cEnv]
      constructor
      · exact (stdNatF_eval M trPred (var 0) hstd0 hvar0 x _ cEnv).2
          ⟨t1v, choraEvalTerm_var_zero M _ x _ hvar0⟩
      rw [andF_eval_canon M trPred _ _ hrestB hlp htail x _ cEnv]
      constructor
      · have hlvE : ChoraEvalTerm M (var 1) hvar1 x envR =
            baseObj M (M.natEmbed (origEncode [sl])) := by
          dsimp only [envR, lw, tw]
          rw [choraEvalTerm_var_succ_auto M _ x _ hvar1]
          exact choraEvalTerm_var_zero M _ x env _
        exact (origSyntaxSymAtF_eval_nat origSymLpR M trPred (var 1) hvar1 hlp x envR cEnv
          (origEncode [sl]) hlvE).2 ⟨sl, hsl, rfl⟩
      · have hlvE : ChoraEvalTerm M (var 1) hvar1 x envR =
            baseObj M (M.natEmbed (origEncode [sl])) := by
          dsimp only [envR, lw, tw]
          rw [choraEvalTerm_var_succ_auto M _ x _ hvar1]
          exact choraEvalTerm_var_zero M _ x env _
        have ht1vE : ChoraEvalTerm M (var 0) hvar0 x envR = baseObj M (M.natEmbed t1v) := by
          dsimp only [envR, lw, tw]
          exact choraEvalTerm_var_zero M _ x _ hvar0
        have hlcE : ChoraEvalTerm M (liftTerm 2 code) hlcode x envR = baseObj M (M.natEmbed cv) := by
          dsimp only [envR, lw, tw]
          rw [eval_lift2 M code hlcode _ _ x env hcode, hcE]
        have hlkE : ChoraEvalTerm M (liftTerm 2 arity) hlkey x envR = baseObj M (M.natEmbed av) := by
          dsimp only [envR, lw, tw]
          rw [eval_lift2 M arity hlkey _ _ x env harity, haE]
        have hlGE : ChoraEvalTerm M (liftTerm 2 g) hlG x envR = gv := by
          dsimp only [envR, lw, tw]
          rw [eval_lift2 M g hlG _ _ x env hg, hgv]
        refine (origFreeInBinTailF_eval_gen mid M trPred
          (fun t kk gg => origFreeInMemNatF ck t kk gg)
          (fun tv kv gvv => higherMem M (baseObj M (M.natEmbed (code3 ck tv kv))) gvv)
          guard Gv hchild hguard hchildws hguardws
          (var 1) (var 0) (liftTerm 2 code) (liftTerm 2 arity) (liftTerm 2 g)
          hvar1 hvar0 hlcode hlkey hlG htail x envR cEnv
          (origEncode [sl]) t1v cv av hlvE ht1vE hlcE hlkE gv hlGE).2 ?_
        refine ⟨origEncode [sm], t2v, [sl], B, [sm], D, [sr],
          ⟨sm, hsmR, rfl⟩, ⟨sr, hsrr, rfl⟩,
          rfl, hB, rfl, hD, ?_, hbranch⟩
        rw [hcv]

theorem origFreeInInfixTailF_eval_gen {R : ℕ → Prop} (mid : ChoraRel1.{u} R)
    (M : UniverseModel.{u})
    (trPred : HigherObj M.Carrier → HigherObj M.Carrier → Prop) {d : ℕ}
    (child : ChoraTerm → ChoraTerm → ChoraTerm → ChoraFormula)
    (Q : ℕ → ℕ → HigherObj M.Carrier → Prop)
    (guard : ChoraTerm → ChoraFormula) (Gv : ℕ → Prop)
    (hchild : OrigFreeInChildEval M trPred child Q)
    (hguard : OrigFreeInGuardEval M trPred guard Gv)
    (hchildws : ∀ {e : ℕ} {t kk gg : ChoraTerm}, WellScopedChoraTerm e t = true →
      WellScopedChoraTerm e kk = true → WellScopedChoraTerm e gg = true →
      WellScopedChora e 0 (child t kk gg) = true)
    (hguardws : ∀ {e : ℕ} {t : ChoraTerm}, WellScopedChoraTerm e t = true →
      WellScopedChora e 0 (guard t) = true)
    (t1 code k G : ChoraTerm)
    (ht1 : WellScopedChoraTerm d t1 = true)
    (hc : WellScopedChoraTerm d code = true) (hk : WellScopedChoraTerm d k = true)
    (hG : WellScopedChoraTerm d G = true)
    (h : WellScopedChora d 0
      (origFreeInInfixTailF.{u} mid child guard t1 code k G) = true)
    (x : HigherObj M.Carrier) (env : Fin d → HigherObj M.Carrier)
    (cEnv : Fin 0 → MetaClass M.Carrier)
    (t1v cv kv : ℕ)
    (ht1e : ChoraEvalTerm M t1 ht1 x env = baseObj M (M.natEmbed t1v))
    (hce : ChoraEvalTerm M code hc x env = baseObj M (M.natEmbed cv))
    (hke : ChoraEvalTerm M k hk x env = baseObj M (M.natEmbed kv))
    (gv : HigherObj M.Carrier) (hGv : ChoraEvalTerm M G hG x env = gv) :
    ChoraEvalWith M trPred (origFreeInInfixTailF.{u} mid child guard t1 code k G)
      h x env cEnv ↔
      ∃ mv t2v : ℕ, ∃ B C D : List ℕ,
        (∃ sm : ℕ, R sm ∧ mv = origEncode [sm]) ∧
        t1v = origEncode B ∧ mv = origEncode C ∧
        t2v = origEncode D ∧ cv = origEncode (B ++ C ++ D) ∧
        ((Q t1v kv gv ∧ Gv t2v) ∨ (Q t2v kv gv ∧ Gv t1v)) := by
  have hbody := wf_existsF_body (wf_existsF_body h)
  have hstd1 := wf_andF_left hbody
  have hrestA := wf_andF_right hbody
  have hstd0 := wf_andF_left hrestA
  have hrestB := wf_andF_right hrestA
  have hmid := wf_andF_left hrestB
  have hrestC := wf_andF_right hrestB
  have hor := wf_andF_left hrestC
  have hcat := wf_andF_right hrestC
  have hvar1 : WellScopedChoraTerm (d + 2) (var 1) = true :=
    wellScoped_var (d := d + 2) (k := 1) (by omega)
  have hvar0 : WellScopedChoraTerm (d + 2) (var 0) = true :=
    wellScoped_var (d := d + 2) (by omega)
  have hlt1 := wellScoped_liftTerm 2 ht1
  have hlc := wellScoped_liftTerm 2 hc
  have hlk := wellScoped_liftTerm 2 hk
  have hlG := wellScoped_liftTerm 2 hG
  have hAws : WellScopedChora (d + 2) 0
      (andF (child (liftTerm 2 t1) (liftTerm 2 k) (liftTerm 2 G))
        (guard (var 0))) = true :=
    andF_wellScoped (hchildws hlt1 hlk hlG) (hguardws hvar0)
  have hBws : WellScopedChora (d + 2) 0
      (andF (child (var 0) (liftTerm 2 k) (liftTerm 2 G))
        (guard (liftTerm 2 t1))) = true :=
    andF_wellScoped (hchildws hvar0 hlk hlG) (hguardws hlt1)
  unfold origFreeInInfixTailF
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
    rw [andF_eval_canon M trPred _ _ hrestC hor hcat x _ cEnv] at hrestCE
    rcases hrestCE with ⟨horE, hcatE⟩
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
    have hlt1E : ChoraEvalTerm M (liftTerm 2 t1) hlt1 x
        (choraPushEnv tw (choraPushEnv mw env)) = baseObj M (M.natEmbed t1v) := by
      rw [eval_lift2 M t1 hlt1 tw mw x env ht1, ht1e]
    have hlcE : ChoraEvalTerm M (liftTerm 2 code) hlc x
        (choraPushEnv tw (choraPushEnv mw env)) = baseObj M (M.natEmbed cv) := by
      rw [eval_lift2 M code hlc tw mw x env hc, hce]
    have hlkE : ChoraEvalTerm M (liftTerm 2 k) hlk x
        (choraPushEnv tw (choraPushEnv mw env)) = baseObj M (M.natEmbed kv) := by
      rw [eval_lift2 M k hlk tw mw x env hk, hke]
    have hlGE : ChoraEvalTerm M (liftTerm 2 G) hlG x
        (choraPushEnv tw (choraPushEnv mw env)) = gv := by
      rw [eval_lift2 M G hlG tw mw x env hG, hGv]
    have horR := (orF_eval_canon M trPred
      (andF (child (liftTerm 2 t1) (liftTerm 2 k) (liftTerm 2 G)) (guard (var 0)))
      (andF (child (var 0) (liftTerm 2 k) (liftTerm 2 G)) (guard (liftTerm 2 t1)))
      hor hAws hBws x _ cEnv).1 horE
    have hbranch : (Q t1v kv gv ∧ Gv t2v) ∨ (Q t2v kv gv ∧ Gv t1v) := by
      rcases horR with hA | hB
      · rw [andF_eval_canon M trPred _ _ hAws (wf_andF_left hAws) (wf_andF_right hAws)
          x _ cEnv] at hA
        rcases hA with ⟨hchE, hgE⟩
        have hq := (hchild (liftTerm 2 t1) (liftTerm 2 k) (liftTerm 2 G)
          hlt1 hlk hlG (wf_andF_left hAws) x _ cEnv t1v kv
          hlt1E hlkE gv hlGE).1 hchE
        have hg := (hguard (var 0) hvar0 (wf_andF_right hAws)
          x _ cEnv t2v ht2vE).1 hgE
        exact Or.inl ⟨hq, hg⟩
      · rw [andF_eval_canon M trPred _ _ hBws (wf_andF_left hBws) (wf_andF_right hBws)
          x _ cEnv] at hB
        rcases hB with ⟨hchE, hgE⟩
        have hq := (hchild (var 0) (liftTerm 2 k) (liftTerm 2 G)
          hvar0 hlk hlG (wf_andF_left hBws) x _ cEnv t2v kv
          ht2vE hlkE gv hlGE).1 hchE
        have hg := (hguard (liftTerm 2 t1) hlt1 (wf_andF_right hBws)
          x _ cEnv t1v hlt1E).1 hgE
        exact Or.inr ⟨hq, hg⟩
    rcases (origSeqConcat3F_eval_nat M trPred (liftTerm 2 t1) (var 1) (var 0)
      (liftTerm 2 code) hlt1 hvar1 hvar0 hlc hcat x _ cEnv t1v mv t2v cv
      hlt1E hmvE ht2vE hlcE).1 hcatE with ⟨B, C, D, hB, hC, hD, hcv⟩
    exact ⟨mv, t2v, B, C, D, hmidR, hB, hC, hD, hcv, hbranch⟩
  · rintro ⟨mv, t2v, B, C, D, ⟨sm, hsm, hmv⟩, hB, hC, hD, hcv, hbr⟩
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
      exact (origSyntaxSymAtF_eval_nat mid M trPred (var 1) hvar1 hmid x envR cEnv
        mv hmvE).2 ⟨sm, hsm, hmv⟩
    rw [andF_eval_canon M trPred _ _ hrestC hor hcat x _ cEnv]
    constructor
    · rcases hbr with ⟨hq, hg⟩ | ⟨hq, hg⟩
      · apply (orF_eval_canon M trPred
          (andF (child (liftTerm 2 t1) (liftTerm 2 k) (liftTerm 2 G)) (guard (var 0)))
          (andF (child (var 0) (liftTerm 2 k) (liftTerm 2 G)) (guard (liftTerm 2 t1)))
          hor hAws hBws x envR cEnv).2
        apply Or.inl
        rw [andF_eval_canon M trPred _ _ hAws (wf_andF_left hAws) (wf_andF_right hAws)
          x envR cEnv]
        constructor
        · have hlt1E : ChoraEvalTerm M (liftTerm 2 t1) hlt1 x envR =
              baseObj M (M.natEmbed t1v) := by
            dsimp only [envR, mw, tw]; rw [eval_lift2 M t1 hlt1 _ _ x env ht1, ht1e]
          have hlkE : ChoraEvalTerm M (liftTerm 2 k) hlk x envR =
              baseObj M (M.natEmbed kv) := by
            dsimp only [envR, mw, tw]; rw [eval_lift2 M k hlk _ _ x env hk, hke]
          have hlGE : ChoraEvalTerm M (liftTerm 2 G) hlG x envR = gv := by
            dsimp only [envR, mw, tw]; rw [eval_lift2 M G hlG _ _ x env hG, hGv]
          exact (hchild (liftTerm 2 t1) (liftTerm 2 k) (liftTerm 2 G)
            hlt1 hlk hlG (wf_andF_left hAws) x envR cEnv t1v kv
            hlt1E hlkE gv hlGE).2 hq
        · have ht2vE : ChoraEvalTerm M (var 0) hvar0 x envR = baseObj M (M.natEmbed t2v) :=
            choraEvalTerm_var_zero M _ x _ hvar0
          exact (hguard (var 0) hvar0 (wf_andF_right hAws) x envR cEnv t2v ht2vE).2 hg
      · apply (orF_eval_canon M trPred
          (andF (child (liftTerm 2 t1) (liftTerm 2 k) (liftTerm 2 G)) (guard (var 0)))
          (andF (child (var 0) (liftTerm 2 k) (liftTerm 2 G)) (guard (liftTerm 2 t1)))
          hor hAws hBws x envR cEnv).2
        apply Or.inr
        rw [andF_eval_canon M trPred _ _ hBws (wf_andF_left hBws) (wf_andF_right hBws)
          x envR cEnv]
        constructor
        · have ht2vE : ChoraEvalTerm M (var 0) hvar0 x envR = baseObj M (M.natEmbed t2v) :=
            choraEvalTerm_var_zero M _ x _ hvar0
          have hlkE : ChoraEvalTerm M (liftTerm 2 k) hlk x envR =
              baseObj M (M.natEmbed kv) := by
            dsimp only [envR, mw, tw]; rw [eval_lift2 M k hlk _ _ x env hk, hke]
          have hlGE : ChoraEvalTerm M (liftTerm 2 G) hlG x envR = gv := by
            dsimp only [envR, mw, tw]; rw [eval_lift2 M G hlG _ _ x env hG, hGv]
          exact (hchild (var 0) (liftTerm 2 k) (liftTerm 2 G)
            hvar0 hlk hlG (wf_andF_left hBws) x envR cEnv t2v kv
            ht2vE hlkE gv hlGE).2 hq
        · have hlt1E : ChoraEvalTerm M (liftTerm 2 t1) hlt1 x envR =
              baseObj M (M.natEmbed t1v) := by
            dsimp only [envR, mw, tw]; rw [eval_lift2 M t1 hlt1 _ _ x env ht1, ht1e]
          exact (hguard (liftTerm 2 t1) hlt1 (wf_andF_right hBws) x envR cEnv t1v hlt1E).2 hg
    · have hmvE : ChoraEvalTerm M (var 1) hvar1 x envR = baseObj M (M.natEmbed mv) := by
        dsimp only [envR, mw, tw]
        rw [choraEvalTerm_var_succ_auto M _ x _ hvar1]
        exact choraEvalTerm_var_zero M _ x env _
      have ht2vE : ChoraEvalTerm M (var 0) hvar0 x envR = baseObj M (M.natEmbed t2v) :=
        choraEvalTerm_var_zero M _ x _ hvar0
      have hlt1E : ChoraEvalTerm M (liftTerm 2 t1) hlt1 x envR = baseObj M (M.natEmbed t1v) := by
        dsimp only [envR, mw, tw]; rw [eval_lift2 M t1 hlt1 _ _ x env ht1, ht1e]
      have hlcE : ChoraEvalTerm M (liftTerm 2 code) hlc x envR = baseObj M (M.natEmbed cv) := by
        dsimp only [envR, mw, tw]; rw [eval_lift2 M code hlc _ _ x env hc, hce]
      exact (origSeqConcat3F_eval_nat M trPred (liftTerm 2 t1) (var 1) (var 0)
        (liftTerm 2 code) hlt1 hvar1 hvar0 hlc hcat x envR cEnv t1v mv t2v cv
        hlt1E hmvE ht2vE hlcE).2 ⟨B, C, D, hB, hC, hD, hcv⟩

theorem origFreeInInfixBodyF_eval_gen {R : ℕ → Prop} (mid : ChoraRel1.{u} R)
    (M : UniverseModel.{u})
    (trPred : HigherObj M.Carrier → HigherObj M.Carrier → Prop) (kc ck : ℕ)
    (guard : ChoraTerm → ChoraFormula) (Gv : ℕ → Prop)
    (hguard : OrigFreeInGuardEval M trPred guard Gv)
    (hguardws : ∀ {e : ℕ} {t : ChoraTerm}, WellScopedChoraTerm e t = true →
      WellScopedChora e 0 (guard t) = true) :
    OrigBodyEval M trPred
      (origFreeInInfixBodyF.{u} mid kc (fun t kk gg => origFreeInMemNatF ck t kk gg) guard)
      (OrigFreeInInfixSem M R kc ck Gv) := by
  intro e kind code arity g hkind hcode harity hg hws x env cEnv gv hgv
  have hkindws := wf_andF_left hws
  have hrest := wf_andF_right hws
  have hcodews := wf_andF_left hrest
  have hrest2 := wf_andF_right hrest
  have hkeyws := wf_andF_left hrest2
  have hex := wf_andF_right hrest2
  have hbody := wf_existsF_body hex
  have hstd0 := wf_andF_left hbody
  have htail := wf_andF_right hbody
  have hvar0 : WellScopedChoraTerm (e + 1) (var 0) = true :=
    wellScoped_var (d := e + 1) (by omega)
  have hlcode := wellScoped_liftTerm 1 hcode
  have hlkey := wellScoped_liftTerm 1 harity
  have hlG := wellScoped_liftTerm 1 hg
  have hchild : OrigFreeInChildEval M trPred
      (fun t kk gg => origFreeInMemNatF ck t kk gg)
      (fun tv kv gvv => higherMem M (baseObj M (M.natEmbed (code3 ck tv kv))) gvv) :=
    origFreeInMemNatF_childEval M trPred ck
  have hchildws : ∀ {e' : ℕ} {t kk gg : ChoraTerm}, WellScopedChoraTerm e' t = true →
      WellScopedChoraTerm e' kk = true → WellScopedChoraTerm e' gg = true →
      WellScopedChora e' 0 (origFreeInMemNatF ck t kk gg) = true := by
    intro e' t kk gg ht hkk hgg
    exact origFreeInMemNatF_wellScoped ht hkk hgg
  unfold origFreeInInfixBodyF
  rw [andF_eval_canon M trPred _ _ hws hkindws hrest x env cEnv]
  rw [andF_eval_canon M trPred _ _ hrest hcodews hrest2 x env cEnv]
  rw [andF_eval_canon M trPred _ _ hrest2 hkeyws hex x env cEnv]
  rw [existsF_eval_canon M trPred _ hex hbody x env cEnv]
  constructor
  · rintro ⟨hkE, hcodeE, hkeyE, tw, hbodyE⟩
    rw [andF_eval_canon M trPred _ _ hbody hstd0 htail x (choraPushEnv tw env) cEnv] at hbodyE
    rcases hbodyE with ⟨hstd0E, htailE⟩
    have hkEq := (constNatF_eval M trPred kc kind hkindws hkind x env cEnv).1 hkE
    rcases (stdNatF_eval M trPred code hcodews hcode x env cEnv).1 hcodeE with ⟨cv, hcvE⟩
    rcases (stdNatF_eval M trPred arity hkeyws harity x env cEnv).1 hkeyE with ⟨av, havE⟩
    rcases (stdNatF_eval M trPred (var 0) hstd0 hvar0 x _ cEnv).1 hstd0E with ⟨t1v, ht1v⟩
    have hvar0e : ChoraEvalTerm M (var 0) hvar0 x (choraPushEnv tw env) = tw :=
      choraEvalTerm_var_zero M tw x env hvar0
    have ht1vE : ChoraEvalTerm M (var 0) hvar0 x (choraPushEnv tw env) =
        baseObj M (M.natEmbed t1v) := by
      rw [hvar0e]; rw [← hvar0e]; exact ht1v
    have hlcE : ChoraEvalTerm M (liftTerm 1 code) hlcode x (choraPushEnv tw env) =
        baseObj M (M.natEmbed cv) := by
      rw [eval_lift1 M code hlcode tw x env hcode, hcvE]
    have hlkE : ChoraEvalTerm M (liftTerm 1 arity) hlkey x (choraPushEnv tw env) =
        baseObj M (M.natEmbed av) := by
      rw [eval_lift1 M arity hlkey tw x env harity, havE]
    have hlGE : ChoraEvalTerm M (liftTerm 1 g) hlG x (choraPushEnv tw env) = gv := by
      rw [eval_lift1 M g hlG tw x env hg, hgv]
    have htailR := (origFreeInInfixTailF_eval_gen mid M trPred
      (fun t kk gg => origFreeInMemNatF ck t kk gg)
      (fun tv kv gvv => higherMem M (baseObj M (M.natEmbed (code3 ck tv kv))) gvv)
      guard Gv hchild hguard hchildws hguardws
      (var 0) (liftTerm 1 code) (liftTerm 1 arity) (liftTerm 1 g)
      hvar0 hlcode hlkey hlG htail x (choraPushEnv tw env)
      cEnv t1v cv av ht1vE hlcE hlkE gv hlGE).1 htailE
    rcases htailR with ⟨mv, t2v, B, C, D, ⟨sm, hsmR, hmvsm⟩, hB, hC, hD, hcv, hbranch⟩
    have hCe : C = [sm] := origEncode_injective (hC.symm.trans hmvsm)
    subst hCe
    exact ⟨kc, cv, av, hkEq, hcvE, havE, rfl,
      sm, t1v, t2v, B, D, hsmR, hB, hD, hbranch, hcv⟩
  · rintro ⟨kv, cv, av, hkE, hcE, haE, hkv,
      sm, t1v, t2v, B, D, hsmR, hB, hD, hbranch, hcv⟩
    let tw : HigherObj M.Carrier := baseObj M (M.natEmbed t1v)
    let envR : Fin (e + 1) → HigherObj M.Carrier := choraPushEnv tw env
    refine ⟨?_, ?_, ?_, tw, ?_⟩
    · exact (constNatF_eval M trPred kc kind hkindws hkind x env cEnv).2
        (by rw [hkE, hkv])
    · exact (stdNatF_eval M trPred code hcodews hcode x env cEnv).2 ⟨cv, hcE⟩
    · exact (stdNatF_eval M trPred arity hkeyws harity x env cEnv).2 ⟨av, haE⟩
    · rw [andF_eval_canon M trPred _ _ hbody hstd0 htail x envR cEnv]
      constructor
      · exact (stdNatF_eval M trPred (var 0) hstd0 hvar0 x envR cEnv).2
          ⟨t1v, choraEvalTerm_var_zero M _ x env hvar0⟩
      · have ht1vE : ChoraEvalTerm M (var 0) hvar0 x envR = baseObj M (M.natEmbed t1v) :=
          choraEvalTerm_var_zero M _ x env hvar0
        have hlcE : ChoraEvalTerm M (liftTerm 1 code) hlcode x envR = baseObj M (M.natEmbed cv) := by
          dsimp only [envR, tw]; rw [eval_lift1 M code hlcode _ x env hcode, hcE]
        have hlkE : ChoraEvalTerm M (liftTerm 1 arity) hlkey x envR = baseObj M (M.natEmbed av) := by
          dsimp only [envR, tw]; rw [eval_lift1 M arity hlkey _ x env harity, haE]
        have hlGE : ChoraEvalTerm M (liftTerm 1 g) hlG x envR = gv := by
          dsimp only [envR, tw]; rw [eval_lift1 M g hlG _ x env hg, hgv]
        refine (origFreeInInfixTailF_eval_gen mid M trPred
          (fun t kk gg => origFreeInMemNatF ck t kk gg)
          (fun tv kv gvv => higherMem M (baseObj M (M.natEmbed (code3 ck tv kv))) gvv)
          guard Gv hchild hguard hchildws hguardws
          (var 0) (liftTerm 1 code) (liftTerm 1 arity) (liftTerm 1 g)
          hvar0 hlcode hlkey hlG htail x envR cEnv
          t1v cv av ht1vE hlcE hlkE gv hlGE).2 ?_
        refine ⟨origEncode [sm], t2v, B, [sm], D,
          ⟨sm, hsmR, rfl⟩, hB, rfl, hD, ?_, hbranch⟩
        rw [hcv]
