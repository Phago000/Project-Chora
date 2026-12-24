/-
Copyright (c) 2026 Project Chora. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Project Chora
-/
module

public import Chora.OrigFreeInEvalTermTailF

/-!
# Evaluation of the free-in indexed-symbol body (`func`, `rel`)
-/
set_option linter.style.longLine false
set_option linter.unusedSimpArgs false
set_option linter.style.multiGoal false
set_option linter.style.numericProjections false
set_option linter.longDeclaration false
@[expose] public section

theorem origFreeInIdx3BodyF_origBodyEval {R : ℕ → ℕ → ℕ → Prop}
    (r : ChoraRel3.{u} R) (M : UniverseModel.{u})
    (trPred : HigherObj M.Carrier → HigherObj M.Carrier → Prop) (kc ck : ℕ) :
    OrigBodyEval M trPred (origFreeInIdx3BodyF.{u} r kc ck)
      (fun kv cv kk gv => kv = kc ∧
        ∃ iv lv sv argsCode : ℕ, ∃ ts : OrigTermList,
          R iv lv sv ∧ argsCode = origSyntaxListCode ts ∧ lv = ts.len ∧
          higherMem M (baseObj M (M.natEmbed (code3 ck argsCode kk))) gv ∧
          cv = origEncode ([sv] ++ (toTokensTermList ts).map symCode)) := by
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
  have htail := wf_andF_right hrestA
  have hvar1 : WellScopedChoraTerm (e + 2) (var 1) = true :=
    wellScoped_var (d := e + 2) (k := 1) (by omega)
  have hvar0 : WellScopedChoraTerm (e + 2) (var 0) = true :=
    wellScoped_var (d := e + 2) (by omega)
  have hlcode := wellScoped_liftTerm 2 hcode
  have hlkey := wellScoped_liftTerm 2 harity
  have hlG := wellScoped_liftTerm 2 hg
  unfold origFreeInIdx3BodyF
  rw [andF_eval_canon M trPred _ _ hws hkindws hrest x env cEnv]
  rw [andF_eval_canon M trPred _ _ hrest hcodews hrest2 x env cEnv]
  rw [andF_eval_canon M trPred _ _ hrest2 hkeyws hex x env cEnv]
  rw [existsF_eval_canon M trPred _ hex hex1 x env cEnv]
  constructor
  · rintro ⟨hkE, hcodeE, hkeyE, iw, hbodyE⟩
    rw [existsF_eval_canon M trPred _ hex1 hbody x (choraPushEnv iw env) cEnv] at hbodyE
    rcases hbodyE with ⟨lw, hbodyE⟩
    rw [andF_eval_canon M trPred _ _ hbody hstd1 hrestA x
      (choraPushEnv lw (choraPushEnv iw env)) cEnv] at hbodyE
    rcases hbodyE with ⟨hstd1E, hrestAE⟩
    rw [andF_eval_canon M trPred _ _ hrestA hstd0 htail x _ cEnv] at hrestAE
    rcases hrestAE with ⟨hstd0E, htailE⟩
    have hkEq := (constNatF_eval M trPred kc kind hkindws hkind x env cEnv).1 hkE
    rcases (stdNatF_eval M trPred code hcodews hcode x env cEnv).1 hcodeE with ⟨cv, hcvE⟩
    rcases (stdNatF_eval M trPred arity hkeyws harity x env cEnv).1 hkeyE with ⟨av, havE⟩
    rcases (stdNatF_eval M trPred (var 1) hstd1 hvar1 x _ cEnv).1 hstd1E with ⟨iv, hiv⟩
    rcases (stdNatF_eval M trPred (var 0) hstd0 hvar0 x _ cEnv).1 hstd0E with ⟨lv, hlv⟩
    have hvar1e : ChoraEvalTerm M (var 1) hvar1 x
        (choraPushEnv lw (choraPushEnv iw env)) = iw := by
      rw [choraEvalTerm_var_succ_auto M lw x (choraPushEnv iw env) hvar1]
      exact choraEvalTerm_var_zero M iw x env _
    have hvar0e : ChoraEvalTerm M (var 0) hvar0 x
        (choraPushEnv lw (choraPushEnv iw env)) = lw :=
      choraEvalTerm_var_zero M lw x (choraPushEnv iw env) hvar0
    have hiwEq : iw = baseObj M (M.natEmbed iv) := by rw [← hvar1e]; exact hiv
    have hlwEq : lw = baseObj M (M.natEmbed lv) := by rw [← hvar0e]; exact hlv
    have hivE : ChoraEvalTerm M (var 1) hvar1 x
        (choraPushEnv lw (choraPushEnv iw env)) = baseObj M (M.natEmbed iv) := by
      rw [hvar1e]; exact hiwEq
    have hlvE : ChoraEvalTerm M (var 0) hvar0 x
        (choraPushEnv lw (choraPushEnv iw env)) = baseObj M (M.natEmbed lv) := by
      rw [hvar0e]; exact hlwEq
    have hlcE : ChoraEvalTerm M (liftTerm 2 code) hlcode x
        (choraPushEnv lw (choraPushEnv iw env)) = baseObj M (M.natEmbed cv) := by
      rw [eval_lift2 M code hlcode lw iw x env hcode, hcvE]
    have hlkE : ChoraEvalTerm M (liftTerm 2 arity) hlkey x
        (choraPushEnv lw (choraPushEnv iw env)) = baseObj M (M.natEmbed av) := by
      rw [eval_lift2 M arity hlkey lw iw x env harity, havE]
    have hlGE : ChoraEvalTerm M (liftTerm 2 g) hlG x
        (choraPushEnv lw (choraPushEnv iw env)) = gv := by
      rw [eval_lift2 M g hlG lw iw x env hg, hgv]
    have htailR := (origFreeInIdx3TailF_eval_gen r M trPred ck (var 1) (var 0)
      (liftTerm 2 code) (liftTerm 2 arity) (liftTerm 2 g)
      hvar1 hvar0 hlcode hlkey hlG htail x _ cEnv iv lv cv av
      hivE hlvE hlcE hlkE gv hlGE).1 htailE
    rcases htailR with ⟨sv, argsCode, ts, hR, hargs, hlen, hmem, hcv⟩
    exact ⟨kc, cv, av, hkEq, hcvE, havE, rfl,
      iv, lv, sv, argsCode, ts, hR, hargs, hlen, hmem, hcv⟩
  · rintro ⟨kv, cv, av, hkE, hcE, haE, hkv,
      iv, lv, sv, argsCode, ts, hR, hargs, hlen, hmem, hcv⟩
    let iw : HigherObj M.Carrier := baseObj M (M.natEmbed iv)
    let lw : HigherObj M.Carrier := baseObj M (M.natEmbed lv)
    let envR : Fin (e + 2) → HigherObj M.Carrier :=
      choraPushEnv lw (choraPushEnv iw env)
    refine ⟨?_, ?_, ?_, iw, ?_⟩
    · exact (constNatF_eval M trPred kc kind hkindws hkind x env cEnv).2
        (by rw [hkE, hkv])
    · exact (stdNatF_eval M trPred code hcodews hcode x env cEnv).2 ⟨cv, hcE⟩
    · exact (stdNatF_eval M trPred arity hkeyws harity x env cEnv).2 ⟨av, haE⟩
    · rw [existsF_eval_canon M trPred _ hex1 hbody x (choraPushEnv iw env) cEnv]
      refine ⟨lw, ?_⟩
      rw [andF_eval_canon M trPred _ _ hbody hstd1 hrestA x _ cEnv]
      constructor
      · exact (stdNatF_eval M trPred (var 1) hstd1 hvar1 x _ cEnv).2 ⟨iv, by
          dsimp only [envR, iw, lw]
          rw [choraEvalTerm_var_succ_auto M _ x _ hvar1]
          exact choraEvalTerm_var_zero M _ x env _⟩
      rw [andF_eval_canon M trPred _ _ hrestA hstd0 htail x _ cEnv]
      constructor
      · exact (stdNatF_eval M trPred (var 0) hstd0 hvar0 x _ cEnv).2
          ⟨lv, choraEvalTerm_var_zero M _ x _ hvar0⟩
      · have hivE : ChoraEvalTerm M (var 1) hvar1 x envR = baseObj M (M.natEmbed iv) := by
          dsimp only [envR, iw, lw]
          rw [choraEvalTerm_var_succ_auto M _ x _ hvar1]
          exact choraEvalTerm_var_zero M _ x env _
        have hlvE : ChoraEvalTerm M (var 0) hvar0 x envR = baseObj M (M.natEmbed lv) := by
          dsimp only [envR, iw, lw]
          exact choraEvalTerm_var_zero M _ x _ hvar0
        have hlcE : ChoraEvalTerm M (liftTerm 2 code) hlcode x envR = baseObj M (M.natEmbed cv) := by
          dsimp only [envR, iw, lw]
          rw [eval_lift2 M code hlcode _ _ x env hcode, hcE]
        have hlkE : ChoraEvalTerm M (liftTerm 2 arity) hlkey x envR = baseObj M (M.natEmbed av) := by
          dsimp only [envR, iw, lw]
          rw [eval_lift2 M arity hlkey _ _ x env harity, haE]
        have hlGE : ChoraEvalTerm M (liftTerm 2 g) hlG x envR = gv := by
          dsimp only [envR, iw, lw]
          rw [eval_lift2 M g hlG _ _ x env hg, hgv]
        exact (origFreeInIdx3TailF_eval_gen r M trPred ck (var 1) (var 0)
          (liftTerm 2 code) (liftTerm 2 arity) (liftTerm 2 g)
          hvar1 hvar0 hlcode hlkey hlG htail x envR cEnv iv lv cv av
          hivE hlvE hlcE hlkE gv hlGE).2
          ⟨sv, argsCode, ts, hR, hargs, hlen, hmem, hcv⟩

theorem origFreeInIdx3BodyF_eval_gen {R : ℕ → ℕ → ℕ → Prop}
    (r : ChoraRel3.{u} R) (M : UniverseModel.{u})
    (trPred : HigherObj M.Carrier → HigherObj M.Carrier → Prop) (kc ck : ℕ) {d : ℕ}
    (kind code k G : ChoraTerm) (hk : WellScopedChoraTerm d kind = true)
    (hc : WellScopedChoraTerm d code = true) (hkey : WellScopedChoraTerm d k = true)
    (hG : WellScopedChoraTerm d G = true)
    (h : WellScopedChora d 0 (origFreeInIdx3BodyF.{u} r kc ck kind code k G) = true)
    (x : HigherObj M.Carrier) (env : Fin d → HigherObj M.Carrier)
    (cEnv : Fin 0 → MetaClass M.Carrier) (gv : HigherObj M.Carrier)
    (hGv : ChoraEvalTerm M G hG x env = gv) :
    ChoraEvalWith M trPred (origFreeInIdx3BodyF.{u} r kc ck kind code k G) h x env cEnv ↔
      ∃ kv cv kk : ℕ,
        ChoraEvalTerm M kind hk x env = baseObj M (M.natEmbed kv) ∧
        ChoraEvalTerm M code hc x env = baseObj M (M.natEmbed cv) ∧
        ChoraEvalTerm M k hkey x env = baseObj M (M.natEmbed kk) ∧
        (kv = kc ∧
          ∃ iv lv sv argsCode : ℕ, ∃ ts : OrigTermList,
            R iv lv sv ∧ argsCode = origSyntaxListCode ts ∧ lv = ts.len ∧
            higherMem M (baseObj M (M.natEmbed (code3 ck argsCode kk))) gv ∧
            cv = origEncode ([sv] ++ (toTokensTermList ts).map symCode)) := by
  exact origFreeInIdx3BodyF_origBodyEval r M trPred kc ck kind code k G
    hk hc hkey hG h x env cEnv gv hGv
