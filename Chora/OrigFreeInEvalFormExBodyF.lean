/-
Copyright (c) 2026 Project Chora. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Project Chora
-/
module

public import Chora.OrigFreeInEvalFormExTailF

/-!
# Evaluation of the existential free-in body
-/
set_option linter.style.longLine false
set_option linter.unusedSimpArgs false
set_option linter.style.multiGoal false
set_option linter.style.numericProjections false
set_option linter.longDeclaration false
@[expose] public section

theorem origFreeInExBodyF_origBodyEval (M : UniverseModel.{u})
    (trPred : HigherObj M.Carrier → HigherObj M.Carrier → Prop) :
    OrigBodyEval M trPred (origFreeInExBodyF.{u}) (OrigFreeInExSem.{u} M) := by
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
  have hexsym := wf_andF_left hrestB
  have htail := wf_andF_right hrestB
  have hvar1 : WellScopedChoraTerm (e + 2) (var 1) = true :=
    wellScoped_var (d := e + 2) (k := 1) (by omega)
  have hvar0 : WellScopedChoraTerm (e + 2) (var 0) = true :=
    wellScoped_var (d := e + 2) (by omega)
  have hlcode := wellScoped_liftTerm 2 hcode
  have hlkey := wellScoped_liftTerm 2 harity
  have hlG := wellScoped_liftTerm 2 hg
  unfold origFreeInExBodyF
  rw [andF_eval_canon M trPred _ _ hws hkindws hrest x env cEnv]
  rw [andF_eval_canon M trPred _ _ hrest hcodews hrest2 x env cEnv]
  rw [andF_eval_canon M trPred _ _ hrest2 hkeyws hex x env cEnv]
  rw [existsF_eval_canon M trPred _ hex hex1 x env cEnv]
  constructor
  · rintro ⟨hkE, hcodeE, hkeyE, exw, hbodyE⟩
    rw [existsF_eval_canon M trPred _ hex1 hbody x (choraPushEnv exw env) cEnv] at hbodyE
    rcases hbodyE with ⟨iw, hbodyE⟩
    rw [andF_eval_canon M trPred _ _ hbody hstd1 hrestA x
      (choraPushEnv iw (choraPushEnv exw env)) cEnv] at hbodyE
    rcases hbodyE with ⟨hstd1E, hrestAE⟩
    rw [andF_eval_canon M trPred _ _ hrestA hstd0 hrestB x _ cEnv] at hrestAE
    rcases hrestAE with ⟨hstd0E, hrestBE⟩
    rw [andF_eval_canon M trPred _ _ hrestB hexsym htail x _ cEnv] at hrestBE
    rcases hrestBE with ⟨hexsymE, htailE⟩
    have hkEq := (constNatF_eval M trPred 2 kind hkindws hkind x env cEnv).1 hkE
    rcases (stdNatF_eval M trPred code hcodews hcode x env cEnv).1 hcodeE with ⟨cv, hcvE⟩
    rcases (stdNatF_eval M trPred arity hkeyws harity x env cEnv).1 hkeyE with ⟨av, havE⟩
    rcases (stdNatF_eval M trPred (var 1) hstd1 hvar1 x _ cEnv).1 hstd1E with ⟨exv, hexv⟩
    rcases (stdNatF_eval M trPred (var 0) hstd0 hvar0 x _ cEnv).1 hstd0E with ⟨iv, hiv⟩
    have hvar1e : ChoraEvalTerm M (var 1) hvar1 x
        (choraPushEnv iw (choraPushEnv exw env)) = exw := by
      rw [choraEvalTerm_var_succ_auto M iw x (choraPushEnv exw env) hvar1]
      exact choraEvalTerm_var_zero M exw x env _
    have hvar0e : ChoraEvalTerm M (var 0) hvar0 x
        (choraPushEnv iw (choraPushEnv exw env)) = iw :=
      choraEvalTerm_var_zero M iw x (choraPushEnv exw env) hvar0
    have hexwEq : exw = baseObj M (M.natEmbed exv) := by rw [← hvar1e]; exact hexv
    have hiwEq : iw = baseObj M (M.natEmbed iv) := by rw [← hvar0e]; exact hiv
    have hexvE : ChoraEvalTerm M (var 1) hvar1 x
        (choraPushEnv iw (choraPushEnv exw env)) = baseObj M (M.natEmbed exv) := by
      rw [hvar1e]; exact hexwEq
    have hivE : ChoraEvalTerm M (var 0) hvar0 x
        (choraPushEnv iw (choraPushEnv exw env)) = baseObj M (M.natEmbed iv) := by
      rw [hvar0e]; exact hiwEq
    have hexsymR := (origSyntaxSymAtF_eval_nat origSymExR M trPred (var 1) hvar1 hexsym x
      (choraPushEnv iw (choraPushEnv exw env)) cEnv exv hexvE).1 hexsymE
    have hlcE : ChoraEvalTerm M (liftTerm 2 code) hlcode x
        (choraPushEnv iw (choraPushEnv exw env)) = baseObj M (M.natEmbed cv) := by
      rw [eval_lift2 M code hlcode iw exw x env hcode, hcvE]
    have hlkE : ChoraEvalTerm M (liftTerm 2 arity) hlkey x
        (choraPushEnv iw (choraPushEnv exw env)) = baseObj M (M.natEmbed av) := by
      rw [eval_lift2 M arity hlkey iw exw x env harity, havE]
    have hlGE : ChoraEvalTerm M (liftTerm 2 g) hlG x
        (choraPushEnv iw (choraPushEnv exw env)) = gv := by
      rw [eval_lift2 M g hlG iw exw x env hg, hgv]
    have htailR := (origFreeInExTailF_eval_gen M trPred (var 1) (var 0)
      (liftTerm 2 code) (liftTerm 2 arity) (liftTerm 2 g)
      hvar1 hvar0 hlcode hlkey hlG htail x _ cEnv exv iv cv av
      hexvE hivE hlcE hlkE gv hlGE).1 htailE
    rcases hexsymR with ⟨sex, hsex, hexvsex⟩
    rcases htailR with ⟨sv, sl, sr, Pv, A, D, hsvR, hslR, hsrr, hmemR, hneq, hPvEq, hA, hcv⟩
    have hAe : A = [sex] := origEncode_injective (hA.symm.trans hexvsex)
    subst hAe
    rw [hPvEq] at hmemR
    exact ⟨2, cv, av, hkEq, hcvE, havE, rfl,
      sex, sv, sl, sr, iv, D, hsex, hsvR, hslR, hsrr, hmemR, hneq, hcv⟩
  · rintro ⟨kv, cv, av, hkE, hcE, haE, hkv,
      sex, sv, sl, sr, iv, D, hsex, hsvR, hslR, hsrr, hmemv, hneq, hcv⟩
    let exw : HigherObj M.Carrier := baseObj M (M.natEmbed (origEncode [sex]))
    let iw : HigherObj M.Carrier := baseObj M (M.natEmbed iv)
    let envR : Fin (e + 2) → HigherObj M.Carrier :=
      choraPushEnv iw (choraPushEnv exw env)
    refine ⟨?_, ?_, ?_, exw, ?_⟩
    · exact (constNatF_eval M trPred 2 kind hkindws hkind x env cEnv).2
        (by rw [hkE, hkv])
    · exact (stdNatF_eval M trPred code hcodews hcode x env cEnv).2 ⟨cv, hcE⟩
    · exact (stdNatF_eval M trPred arity hkeyws harity x env cEnv).2 ⟨av, haE⟩
    · rw [existsF_eval_canon M trPred _ hex1 hbody x (choraPushEnv exw env) cEnv]
      refine ⟨iw, ?_⟩
      rw [andF_eval_canon M trPred _ _ hbody hstd1 hrestA x _ cEnv]
      constructor
      · exact (stdNatF_eval M trPred (var 1) hstd1 hvar1 x _ cEnv).2 ⟨origEncode [sex], by
          dsimp only [envR, exw, iw]
          rw [choraEvalTerm_var_succ_auto M _ x _ hvar1]
          exact choraEvalTerm_var_zero M _ x env _⟩
      rw [andF_eval_canon M trPred _ _ hrestA hstd0 hrestB x _ cEnv]
      constructor
      · exact (stdNatF_eval M trPred (var 0) hstd0 hvar0 x _ cEnv).2
          ⟨iv, choraEvalTerm_var_zero M _ x _ hvar0⟩
      rw [andF_eval_canon M trPred _ _ hrestB hexsym htail x _ cEnv]
      constructor
      · have hexvE : ChoraEvalTerm M (var 1) hvar1 x envR =
            baseObj M (M.natEmbed (origEncode [sex])) := by
          dsimp only [envR, exw, iw]
          rw [choraEvalTerm_var_succ_auto M _ x _ hvar1]
          exact choraEvalTerm_var_zero M _ x env _
        exact (origSyntaxSymAtF_eval_nat origSymExR M trPred (var 1) hvar1 hexsym x envR cEnv
          (origEncode [sex]) hexvE).2 ⟨sex, hsex, rfl⟩
      · have hexvE : ChoraEvalTerm M (var 1) hvar1 x envR =
            baseObj M (M.natEmbed (origEncode [sex])) := by
          dsimp only [envR, exw, iw]
          rw [choraEvalTerm_var_succ_auto M _ x _ hvar1]
          exact choraEvalTerm_var_zero M _ x env _
        have hivE : ChoraEvalTerm M (var 0) hvar0 x envR = baseObj M (M.natEmbed iv) := by
          dsimp only [envR, exw, iw]
          exact choraEvalTerm_var_zero M _ x _ hvar0
        have hlcE : ChoraEvalTerm M (liftTerm 2 code) hlcode x envR =
            baseObj M (M.natEmbed cv) := by
          dsimp only [envR, exw, iw]
          rw [eval_lift2 M code hlcode _ _ x env hcode, hcE]
        have hlkE : ChoraEvalTerm M (liftTerm 2 arity) hlkey x envR =
            baseObj M (M.natEmbed av) := by
          dsimp only [envR, exw, iw]
          rw [eval_lift2 M arity hlkey _ _ x env harity, haE]
        have hlGE : ChoraEvalTerm M (liftTerm 2 g) hlG x envR = gv := by
          dsimp only [envR, exw, iw]
          rw [eval_lift2 M g hlG _ _ x env hg, hgv]
        refine (origFreeInExTailF_eval_gen M trPred (var 1) (var 0)
          (liftTerm 2 code) (liftTerm 2 arity) (liftTerm 2 g)
          hvar1 hvar0 hlcode hlkey hlG htail x envR cEnv
          (origEncode [sex]) iv cv av hexvE hivE hlcE hlkE gv hlGE).2 ?_
        refine ⟨sv, sl, sr, origEncode D, [sex], D, hsvR, hslR, hsrr,
          hmemv, hneq, rfl, rfl, ?_⟩
        rw [hcv]
