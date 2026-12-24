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
