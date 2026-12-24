/-
Copyright (c) 2026 Project Chora. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Project Chora
-/
module

public import Chora.OrigFreeInEvalTermConsTailF

/-!
# Evaluation of the cons free-in body
-/
set_option linter.style.longLine false
set_option linter.unusedSimpArgs false
set_option linter.style.multiGoal false
set_option linter.style.numericProjections false
set_option linter.longDeclaration false
@[expose] public section

theorem origFreeInConsBodyF_origBodyEval (M : UniverseModel.{u})
    (trPred : HigherObj M.Carrier → HigherObj M.Carrier → Prop) :
    OrigBodyEval M trPred (origFreeInConsBodyF.{u})
      (fun kv cv kk gv => kv = 1 ∧
        ((∃ sl sr tv tsv : ℕ, ∃ T : List ℕ, ∃ ts : OrigTermList,
            OrigSymLpPred sl ∧ OrigSymRpPred sr ∧
            higherMem M (baseObj M (M.natEmbed (code3 0 tv kk))) gv ∧
            tv = origEncode T ∧ tsv = origSyntaxListCode ts ∧
            cv = origEncode ([sl] ++ T ++ [sr] ++ (toTokensTermList ts).map symCode)) ∨
          (∃ sl sr tv tsv : ℕ, ∃ t : OrigTerm, ∃ tsC : List ℕ,
            OrigSymLpPred sl ∧ OrigSymRpPred sr ∧
            higherMem M (baseObj M (M.natEmbed (code3 1 tsv kk))) gv ∧
            tv = origSyntaxTermCode t ∧ tsv = origEncode tsC ∧
            cv = origEncode ([sl] ++ (toTokensTerm t).map symCode ++ [sr] ++ tsC)))) := by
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
  have hlpws := wf_andF_left hrestB
  have htail := wf_andF_right hrestB
  have hvar1 : WellScopedChoraTerm (e + 2) (var 1) = true :=
    wellScoped_var (d := e + 2) (k := 1) (by omega)
  have hvar0 : WellScopedChoraTerm (e + 2) (var 0) = true :=
    wellScoped_var (d := e + 2) (by omega)
  have hlcode := wellScoped_liftTerm 2 hcode
  have hlkey := wellScoped_liftTerm 2 harity
  have hlG := wellScoped_liftTerm 2 hg
  unfold origFreeInConsBodyF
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
    rw [andF_eval_canon M trPred _ _ hrestB hlpws htail x _ cEnv] at hrestBE
    rcases hrestBE with ⟨hlpE, htailE⟩
    have hkEq := (constNatF_eval M trPred 1 kind hkindws hkind x env cEnv).1 hkE
    rcases (stdNatF_eval M trPred code hcodews hcode x env cEnv).1 hcodeE with ⟨cv, hcvE⟩
    rcases (stdNatF_eval M trPred arity hkeyws harity x env cEnv).1 hkeyE with ⟨av, havE⟩
    rcases (stdNatF_eval M trPred (var 1) hstd1 hvar1 x _ cEnv).1 hstd1E with ⟨lv, hlv⟩
    rcases (stdNatF_eval M trPred (var 0) hstd0 hvar0 x _ cEnv).1 hstd0E with ⟨tv, htv⟩
    have hvar1e : ChoraEvalTerm M (var 1) hvar1 x
        (choraPushEnv tw (choraPushEnv lw env)) = lw := by
      rw [choraEvalTerm_var_succ_auto M tw x (choraPushEnv lw env) hvar1]
      exact choraEvalTerm_var_zero M lw x env _
    have hvar0e : ChoraEvalTerm M (var 0) hvar0 x
        (choraPushEnv tw (choraPushEnv lw env)) = tw :=
      choraEvalTerm_var_zero M tw x (choraPushEnv lw env) hvar0
    have hlwEq : lw = baseObj M (M.natEmbed lv) := by rw [← hvar1e]; exact hlv
    have htwEq : tw = baseObj M (M.natEmbed tv) := by rw [← hvar0e]; exact htv
    have hlvE : ChoraEvalTerm M (var 1) hvar1 x
        (choraPushEnv tw (choraPushEnv lw env)) = baseObj M (M.natEmbed lv) := by
      rw [hvar1e]; exact hlwEq
    have htvE : ChoraEvalTerm M (var 0) hvar0 x
        (choraPushEnv tw (choraPushEnv lw env)) = baseObj M (M.natEmbed tv) := by
      rw [hvar0e]; exact htwEq
    have hlpR := (origSyntaxSymAtF_eval_nat origSymLpR M trPred (var 1) hvar1 hlpws x
      (choraPushEnv tw (choraPushEnv lw env)) cEnv lv hlvE).1 hlpE
    have hlcE : ChoraEvalTerm M (liftTerm 2 code) hlcode x
        (choraPushEnv tw (choraPushEnv lw env)) = baseObj M (M.natEmbed cv) := by
      rw [eval_lift2 M code hlcode tw lw x env hcode, hcvE]
    have hlkE : ChoraEvalTerm M (liftTerm 2 arity) hlkey x
        (choraPushEnv tw (choraPushEnv lw env)) = baseObj M (M.natEmbed av) := by
      rw [eval_lift2 M arity hlkey tw lw x env harity, havE]
    have hlGE : ChoraEvalTerm M (liftTerm 2 g) hlG x
        (choraPushEnv tw (choraPushEnv lw env)) = gv := by
      rw [eval_lift2 M g hlG tw lw x env hg, hgv]
    have htailR := (origFreeInConsTailF_eval_nat M trPred (var 1) (var 0)
      (liftTerm 2 code) (liftTerm 2 arity) (liftTerm 2 g)
      hvar1 hvar0 hlcode hlkey hlG htail x (choraPushEnv tw (choraPushEnv lw env)) cEnv
      lv tv cv av hlvE htvE hlcE hlkE gv hlGE).1 htailE
    rcases hlpR with ⟨sl, hsl, hlvs⟩
    rcases htailR with ⟨rv, ⟨sr, hsrr, hrv⟩, tsv, tsArityV, A, B, C, D,
      hA, hB, hC, hD, hcv, hbranch⟩
    have hAe : A = [sl] := origEncode_injective (hA.symm.trans hlvs)
    have hCe : C = [sr] := origEncode_injective (hC.symm.trans hrv)
    subst hAe; subst hCe
    refine ⟨1, cv, av, hkEq, hcvE, havE, rfl, ?_⟩
    rcases hbranch with ⟨hmem0, ts, htsCode, htsLen⟩ | ⟨hmem1, t, htvCode⟩
    · have htsEncode : tsv = origEncode ((toTokensTermList ts).map symCode) := by
        simpa [origSyntaxListCode] using htsCode
      have hDts : D = (toTokensTermList ts).map symCode :=
        origEncode_injective (hD.symm.trans htsEncode)
      subst hDts
      exact Or.inl ⟨sl, sr, tv, tsv, B, ts, hsl, hsrr, hmem0, hB, htsCode, hcv⟩
    · have htvEncode : tv = origEncode ((toTokensTerm t).map symCode) := by
        simpa [origSyntaxTermCode] using htvCode
      have hBt : B = (toTokensTerm t).map symCode :=
        origEncode_injective (hB.symm.trans htvEncode)
      subst hBt
      exact Or.inr ⟨sl, sr, tv, tsv, t, D, hsl, hsrr, hmem1, htvCode, hD, hcv⟩
  · rintro ⟨kv, cv, av, hkE, hcE, haE, hkv, hbranch⟩
    rcases hbranch with hA | hB
    · rcases hA with ⟨sl, sr, tv, tsv, T, ts, hsl, hsrr, hmem0, htv, hlist, hcv⟩
      let lw : HigherObj M.Carrier := baseObj M (M.natEmbed (origEncode [sl]))
      let tw : HigherObj M.Carrier := baseObj M (M.natEmbed tv)
      let envR : Fin (e + 2) → HigherObj M.Carrier :=
        choraPushEnv tw (choraPushEnv lw env)
      have hlvE : ChoraEvalTerm M (var 1) hvar1 x envR =
          baseObj M (M.natEmbed (origEncode [sl])) := by
        dsimp only [envR, lw, tw]
        rw [choraEvalTerm_var_succ_auto M _ x _ hvar1]
        exact choraEvalTerm_var_zero M _ x env _
      have htvE : ChoraEvalTerm M (var 0) hvar0 x envR = baseObj M (M.natEmbed tv) := by
        dsimp only [envR, lw, tw]
        exact choraEvalTerm_var_zero M _ x _ hvar0
      have hlcE : ChoraEvalTerm M (liftTerm 2 code) hlcode x envR =
          baseObj M (M.natEmbed cv) := by
        dsimp only [envR, lw, tw]
        rw [eval_lift2 M code hlcode _ _ x env hcode, hcE]
      have hlkE : ChoraEvalTerm M (liftTerm 2 arity) hlkey x envR =
          baseObj M (M.natEmbed av) := by
        dsimp only [envR, lw, tw]
        rw [eval_lift2 M arity hlkey _ _ x env harity, haE]
      have hlGE : ChoraEvalTerm M (liftTerm 2 g) hlG x envR = gv := by
        dsimp only [envR, lw, tw]
        rw [eval_lift2 M g hlG _ _ x env hg, hgv]
      have hlpE : ChoraEvalWith M trPred
          (origSyntaxSymAtF.{u} origSymLpR (var 1)) hlpws x envR cEnv := by
        exact (origSyntaxSymAtF_eval_nat origSymLpR M trPred (var 1) hvar1 hlpws x envR
          cEnv (origEncode [sl]) hlvE).2 ⟨sl, hsl, rfl⟩
      have htailB : ChoraEvalWith M trPred
          (origFreeInConsTailF.{u} (var 1) (var 0) (liftTerm 2 code)
            (liftTerm 2 arity) (liftTerm 2 g)) htail x envR cEnv := by
        refine (origFreeInConsTailF_eval_nat M trPred (var 1) (var 0)
          (liftTerm 2 code) (liftTerm 2 arity) (liftTerm 2 g)
          hvar1 hvar0 hlcode hlkey hlG htail x envR cEnv (origEncode [sl]) tv cv av
          hlvE htvE hlcE hlkE gv hlGE).2 ?_
        refine ⟨origEncode [sr], ⟨sr, hsrr, rfl⟩,
          origEncode ((toTokensTermList ts).map symCode), ts.len,
          [sl], T, [sr], (toTokensTermList ts).map symCode,
          rfl, htv, rfl, rfl, hcv, Or.inl ⟨hmem0, ts, ?_, rfl⟩⟩
        rfl
      refine ⟨?_, ?_, ?_, lw, ?_⟩
      · exact (constNatF_eval M trPred 1 kind hkindws hkind x env cEnv).2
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
            ⟨tv, choraEvalTerm_var_zero M _ x _ hvar0⟩
        rw [andF_eval_canon M trPred _ _ hrestB hlpws htail x _ cEnv]
        exact ⟨hlpE, htailB⟩
    · rcases hB with ⟨sl, sr, tv, tsv, t, tsC, hsl, hsrr, hmem1, htv, htsvEq, hcv⟩
      let lw : HigherObj M.Carrier := baseObj M (M.natEmbed (origEncode [sl]))
      let tw : HigherObj M.Carrier := baseObj M (M.natEmbed tv)
      let envR : Fin (e + 2) → HigherObj M.Carrier :=
        choraPushEnv tw (choraPushEnv lw env)
      have hlvE : ChoraEvalTerm M (var 1) hvar1 x envR =
          baseObj M (M.natEmbed (origEncode [sl])) := by
        dsimp only [envR, lw, tw]
        rw [choraEvalTerm_var_succ_auto M _ x _ hvar1]
        exact choraEvalTerm_var_zero M _ x env _
      have htvE : ChoraEvalTerm M (var 0) hvar0 x envR = baseObj M (M.natEmbed tv) := by
        dsimp only [envR, lw, tw]
        exact choraEvalTerm_var_zero M _ x _ hvar0
      have hlcE : ChoraEvalTerm M (liftTerm 2 code) hlcode x envR =
          baseObj M (M.natEmbed cv) := by
        dsimp only [envR, lw, tw]
        rw [eval_lift2 M code hlcode _ _ x env hcode, hcE]
      have hlkE : ChoraEvalTerm M (liftTerm 2 arity) hlkey x envR =
          baseObj M (M.natEmbed av) := by
        dsimp only [envR, lw, tw]
        rw [eval_lift2 M arity hlkey _ _ x env harity, haE]
      have hlGE : ChoraEvalTerm M (liftTerm 2 g) hlG x envR = gv := by
        dsimp only [envR, lw, tw]
        rw [eval_lift2 M g hlG _ _ x env hg, hgv]
      have hlpE : ChoraEvalWith M trPred
          (origSyntaxSymAtF.{u} origSymLpR (var 1)) hlpws x envR cEnv := by
        exact (origSyntaxSymAtF_eval_nat origSymLpR M trPred (var 1) hvar1 hlpws x envR
          cEnv (origEncode [sl]) hlvE).2 ⟨sl, hsl, rfl⟩
      have htailB : ChoraEvalWith M trPred
          (origFreeInConsTailF.{u} (var 1) (var 0) (liftTerm 2 code)
            (liftTerm 2 arity) (liftTerm 2 g)) htail x envR cEnv := by
        refine (origFreeInConsTailF_eval_nat M trPred (var 1) (var 0)
          (liftTerm 2 code) (liftTerm 2 arity) (liftTerm 2 g)
          hvar1 hvar0 hlcode hlkey hlG htail x envR cEnv (origEncode [sl]) tv cv av
          hlvE htvE hlcE hlkE gv hlGE).2 ?_
        refine ⟨origEncode [sr], ⟨sr, hsrr, rfl⟩, tsv, 0,
          [sl], (toTokensTerm t).map symCode, [sr], tsC,
          rfl, ?_, rfl, htsvEq, hcv, Or.inr ⟨hmem1, t, htv⟩⟩
        simpa [origSyntaxTermCode] using htv
      refine ⟨?_, ?_, ?_, lw, ?_⟩
      · exact (constNatF_eval M trPred 1 kind hkindws hkind x env cEnv).2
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
            ⟨tv, choraEvalTerm_var_zero M _ x _ hvar0⟩
        rw [andF_eval_canon M trPred _ _ hrestB hlpws htail x _ cEnv]
        exact ⟨hlpE, htailB⟩

theorem origFreeInConsBodyF_eval_nat (M : UniverseModel.{u})
    (trPred : HigherObj M.Carrier → HigherObj M.Carrier → Prop) {d : ℕ}
    (kind code k G : ChoraTerm) (hk : WellScopedChoraTerm d kind = true)
    (hc : WellScopedChoraTerm d code = true) (hkey : WellScopedChoraTerm d k = true)
    (hG : WellScopedChoraTerm d G = true)
    (h : WellScopedChora d 0 (origFreeInConsBodyF.{u} kind code k G) = true)
    (x : HigherObj M.Carrier) (env : Fin d → HigherObj M.Carrier)
    (cEnv : Fin 0 → MetaClass M.Carrier) (gv : HigherObj M.Carrier)
    (hGv : ChoraEvalTerm M G hG x env = gv) :
    ChoraEvalWith M trPred (origFreeInConsBodyF.{u} kind code k G) h x env cEnv ↔
      ∃ kv cv kk : ℕ,
        ChoraEvalTerm M kind hk x env = baseObj M (M.natEmbed kv) ∧
        ChoraEvalTerm M code hc x env = baseObj M (M.natEmbed cv) ∧
        ChoraEvalTerm M k hkey x env = baseObj M (M.natEmbed kk) ∧
        (kv = 1 ∧
          ((∃ sl sr tv tsv : ℕ, ∃ T : List ℕ, ∃ ts : OrigTermList,
              OrigSymLpPred sl ∧ OrigSymRpPred sr ∧
              higherMem M (baseObj M (M.natEmbed (code3 0 tv kk))) gv ∧
              tv = origEncode T ∧ tsv = origSyntaxListCode ts ∧
              cv = origEncode ([sl] ++ T ++ [sr] ++ (toTokensTermList ts).map symCode)) ∨
            (∃ sl sr tv tsv : ℕ, ∃ t : OrigTerm, ∃ tsC : List ℕ,
              OrigSymLpPred sl ∧ OrigSymRpPred sr ∧
              higherMem M (baseObj M (M.natEmbed (code3 1 tsv kk))) gv ∧
              tv = origSyntaxTermCode t ∧ tsv = origEncode tsC ∧
              cv = origEncode ([sl] ++ (toTokensTerm t).map symCode ++ [sr] ++ tsC)))) := by
  exact origFreeInConsBodyF_origBodyEval M trPred kind code k G hk hc hkey hG h
    x env cEnv gv hGv
