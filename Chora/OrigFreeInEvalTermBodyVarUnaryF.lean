/-
Copyright (c) 2026 Project Chora. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Project Chora
-/
module

public import Chora.OrigFreeInEvalTermTailF

/-!
# Evaluation of the free-in var and unary bodies
-/
set_option linter.style.longLine false
set_option linter.unusedSimpArgs false
set_option linter.style.multiGoal false
set_option linter.style.numericProjections false
set_option linter.longDeclaration false
@[expose] public section

theorem origFreeInVarBodyF_origBodyEval (M : UniverseModel.{u})
    (trPred : HigherObj M.Carrier → HigherObj M.Carrier → Prop) :
    OrigBodyEval M trPred (origFreeInVarBodyF.{u})
      (fun kv cv kk _gv => kv = 0 ∧ cv = origEncode [symCode (.var kk)]) := by
  intro e kind code arity g hkind hcode harity hg hws x env cEnv gv _hgv
  have hrest := wf_andF_right hws
  have hstdcode := wf_andF_left hrest
  have hrest2 := wf_andF_right hrest
  have hstdkey := wf_andF_left hrest2
  have hsym := wf_andF_right hrest2
  unfold origFreeInVarBodyF
  rw [andF_eval_canon M trPred _ _ hws (wf_andF_left hws) hrest x env cEnv]
  rw [andF_eval_canon M trPred _ _ hrest hstdcode hrest2 x env cEnv]
  rw [andF_eval_canon M trPred _ _ hrest2 hstdkey hsym x env cEnv]
  constructor
  · rintro ⟨hkE, hrestE⟩
    rcases hrestE with ⟨hcodeE, hrestE⟩
    rcases hrestE with ⟨hkeyE, hsymE⟩
    have hkEq := (constNatF_eval M trPred 0 kind (wf_andF_left hws) hkind x env cEnv).1 hkE
    rcases (stdNatF_eval M trPred code hstdcode hcode x env cEnv).1 hcodeE with ⟨cv, hcvE⟩
    rcases (stdNatF_eval M trPred arity hstdkey harity x env cEnv).1 hkeyE with ⟨av, havE⟩
    have hsymR := (origSyntaxSymIdxF_eval_nat origSymVarR M trPred arity code
      harity hcode hsym x env cEnv av cv havE hcvE).1 hsymE
    rcases hsymR with ⟨sv, hsvR, hcvsv⟩
    have hsvEq : sv = symCode (.var av) := (origSymVarPred_iff_symCode av sv).1 hsvR
    refine ⟨0, cv, av, hkEq, hcvE, havE, rfl, ?_⟩
    rw [hcvsv, hsvEq]
  · rintro ⟨kv, cv, av, hkE, hcE, haE, hkv, hcv⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · exact (constNatF_eval M trPred 0 kind (wf_andF_left hws) hkind x env cEnv).2
        (by rw [hkE, hkv])
    · exact (stdNatF_eval M trPred code hstdcode hcode x env cEnv).2 ⟨cv, hcE⟩
    · exact (stdNatF_eval M trPred arity hstdkey harity x env cEnv).2 ⟨av, haE⟩
    · exact (origSyntaxSymIdxF_eval_nat origSymVarR M trPred arity code
        harity hcode hsym x env cEnv av cv haE hcE).2
        ⟨symCode (.var av), (origSymVarPred_iff_symCode av _).2 rfl, hcv⟩

theorem origFreeInVarBodyF_eval_nat (M : UniverseModel.{u})
    (trPred : HigherObj M.Carrier → HigherObj M.Carrier → Prop) {d : ℕ}
    (kind code k G : ChoraTerm) (hk : WellScopedChoraTerm d kind = true)
    (hc : WellScopedChoraTerm d code = true) (hkey : WellScopedChoraTerm d k = true)
    (hG : WellScopedChoraTerm d G = true)
    (h : WellScopedChora d 0 (origFreeInVarBodyF.{u} kind code k G) = true)
    (x : HigherObj M.Carrier) (env : Fin d → HigherObj M.Carrier)
    (cEnv : Fin 0 → MetaClass M.Carrier) (gv : HigherObj M.Carrier)
    (hGv : ChoraEvalTerm M G hG x env = gv) :
    ChoraEvalWith M trPred (origFreeInVarBodyF.{u} kind code k G) h x env cEnv ↔
      ∃ kv cv kk : ℕ,
        ChoraEvalTerm M kind hk x env = baseObj M (M.natEmbed kv) ∧
        ChoraEvalTerm M code hc x env = baseObj M (M.natEmbed cv) ∧
        ChoraEvalTerm M k hkey x env = baseObj M (M.natEmbed kk) ∧
        (kv = 0 ∧ cv = origEncode [symCode (.var kk)]) := by
  exact origFreeInVarBodyF_origBodyEval M trPred kind code k G hk hc hkey hG h
    x env cEnv gv hGv

theorem origFreeInUnaryBodyF_origBodyEval (M : UniverseModel.{u})
    (trPred : HigherObj M.Carrier → HigherObj M.Carrier → Prop) {R : ℕ → Prop}
    (head : ChoraRel1.{u} R) (kc : ℕ)
    (child : ChoraTerm → ChoraTerm → ChoraTerm → ChoraFormula)
    (Q : ℕ → ℕ → HigherObj M.Carrier → Prop)
    (hchild : OrigFreeInChildEval M trPred child Q) :
    OrigBodyEval M trPred (origFreeInUnaryBodyF.{u} head kc child)
      (fun kv cv kk gv => kv = kc ∧
        ∃ su sl sr : ℕ, ∃ C : List ℕ,
          R su ∧ OrigSymLpPred sl ∧ OrigSymRpPred sr ∧
          Q (origEncode C) kk gv ∧
          cv = origEncode ([su] ++ [sl] ++ C ++ [sr])) := by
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
  have hheadws := wf_andF_left hrestB
  have hrestC := wf_andF_right hrestB
  have hlpws := wf_andF_left hrestC
  have htail := wf_andF_right hrestC
  have hvar1 : WellScopedChoraTerm (e + 2) (var 1) = true :=
    wellScoped_var (d := e + 2) (k := 1) (by omega)
  have hvar0 : WellScopedChoraTerm (e + 2) (var 0) = true :=
    wellScoped_var (d := e + 2) (by omega)
  have hlcode := wellScoped_liftTerm 2 hcode
  have hlkey := wellScoped_liftTerm 2 harity
  have hlG := wellScoped_liftTerm 2 hg
  unfold origFreeInUnaryBodyF
  rw [andF_eval_canon M trPred _ _ hws hkindws hrest x env cEnv]
  rw [andF_eval_canon M trPred _ _ hrest hcodews hrest2 x env cEnv]
  rw [andF_eval_canon M trPred _ _ hrest2 hkeyws hex x env cEnv]
  rw [existsF_eval_canon M trPred _ hex hex1 x env cEnv]
  constructor
  · rintro ⟨hkE, hcodeE, hkeyE, uw, hbodyE⟩
    rw [existsF_eval_canon M trPred _ hex1 hbody x (choraPushEnv uw env) cEnv] at hbodyE
    rcases hbodyE with ⟨lw, hbodyE⟩
    rw [andF_eval_canon M trPred _ _ hbody hstd1 hrestA x
      (choraPushEnv lw (choraPushEnv uw env)) cEnv] at hbodyE
    rcases hbodyE with ⟨hstd1E, hrestAE⟩
    rw [andF_eval_canon M trPred _ _ hrestA hstd0 hrestB x _ cEnv] at hrestAE
    rcases hrestAE with ⟨hstd0E, hrestBE⟩
    rw [andF_eval_canon M trPred _ _ hrestB hheadws hrestC x _ cEnv] at hrestBE
    rcases hrestBE with ⟨hheadE, hrestCE⟩
    rw [andF_eval_canon M trPred _ _ hrestC hlpws htail x _ cEnv] at hrestCE
    rcases hrestCE with ⟨hlpE, htailE⟩
    have hkEq := (constNatF_eval M trPred kc kind hkindws hkind x env cEnv).1 hkE
    rcases (stdNatF_eval M trPred code hcodews hcode x env cEnv).1 hcodeE with ⟨cv, hcvE⟩
    rcases (stdNatF_eval M trPred arity hkeyws harity x env cEnv).1 hkeyE with ⟨av, havE⟩
    rcases (stdNatF_eval M trPred (var 1) hstd1 hvar1 x _ cEnv).1 hstd1E with ⟨uv, huv⟩
    rcases (stdNatF_eval M trPred (var 0) hstd0 hvar0 x _ cEnv).1 hstd0E with ⟨lv, hlv⟩
    have hvar1e : ChoraEvalTerm M (var 1) hvar1 x
        (choraPushEnv lw (choraPushEnv uw env)) = uw := by
      rw [choraEvalTerm_var_succ_auto M lw x (choraPushEnv uw env) hvar1]
      exact choraEvalTerm_var_zero M uw x env _
    have hvar0e : ChoraEvalTerm M (var 0) hvar0 x
        (choraPushEnv lw (choraPushEnv uw env)) = lw :=
      choraEvalTerm_var_zero M lw x (choraPushEnv uw env) hvar0
    have huwEq : uw = baseObj M (M.natEmbed uv) := by rw [← hvar1e]; exact huv
    have hlwEq : lw = baseObj M (M.natEmbed lv) := by rw [← hvar0e]; exact hlv
    have huvE : ChoraEvalTerm M (var 1) hvar1 x
        (choraPushEnv lw (choraPushEnv uw env)) = baseObj M (M.natEmbed uv) := by
      rw [hvar1e]; exact huwEq
    have hlvE : ChoraEvalTerm M (var 0) hvar0 x
        (choraPushEnv lw (choraPushEnv uw env)) = baseObj M (M.natEmbed lv) := by
      rw [hvar0e]; exact hlwEq
    have hheadR := (origSyntaxSymAtF_eval_nat head M trPred (var 1) hvar1 hheadws x _ cEnv
      uv huvE).1 hheadE
    have hlpR := (origSyntaxSymAtF_eval_nat origSymLpR M trPred (var 0) hvar0 hlpws x _ cEnv
      lv hlvE).1 hlpE
    have hlcE : ChoraEvalTerm M (liftTerm 2 code) hlcode x
        (choraPushEnv lw (choraPushEnv uw env)) = baseObj M (M.natEmbed cv) := by
      rw [eval_lift2 M code hlcode lw uw x env hcode, hcvE]
    have hlkE : ChoraEvalTerm M (liftTerm 2 arity) hlkey x
        (choraPushEnv lw (choraPushEnv uw env)) = baseObj M (M.natEmbed av) := by
      rw [eval_lift2 M arity hlkey lw uw x env harity, havE]
    have hlGE : ChoraEvalTerm M (liftTerm 2 g) hlG x
        (choraPushEnv lw (choraPushEnv uw env)) = gv := by
      rw [eval_lift2 M g hlG lw uw x env hg, hgv]
    have htailR := (origFreeInUnaryTailF_eval_gen M trPred child Q hchild
      (var 1) (var 0) (liftTerm 2 code) (liftTerm 2 arity) (liftTerm 2 g)
      hvar1 hvar0 hlcode hlkey hlG htail x _ cEnv uv lv cv av huvE hlvE hlcE hlkE gv hlGE).1 htailE
    rcases hheadR with ⟨su, hsuR, huvsu⟩
    rcases hlpR with ⟨sl, hslR, hlvs⟩
    rcases htailR with ⟨tv, rv, hchmem, ⟨sr, hsrr, hrv⟩, A, B, C, D, hA, hB, hC, hD, hcv⟩
    have hAe : A = [su] := origEncode_injective (hA.symm.trans huvsu)
    have hBe : B = [sl] := origEncode_injective (hB.symm.trans hlvs)
    have hDe : D = [sr] := origEncode_injective (hD.symm.trans hrv)
    subst hAe; subst hBe; subst hDe
    refine ⟨kc, cv, av, hkEq, hcvE, havE, rfl, su, sl, sr, C, hsuR, hslR, hsrr, ?_, ?_⟩
    · rw [← hC]; exact hchmem
    · rw [hcv]
  · rintro ⟨kv, cv, av, hkE, hcE, haE, hkv, su, sl, sr, C, hsuR, hslR, hsrr, hchmem, hcv⟩
    let ucode : ℕ := origEncode [su]
    let lcode : ℕ := origEncode [sl]
    let rcode : ℕ := origEncode [sr]
    let envR : Fin (e + 2) → HigherObj M.Carrier :=
      choraPushEnv (baseObj M (M.natEmbed lcode))
        (choraPushEnv (baseObj M (M.natEmbed ucode)) env)
    refine ⟨?_, ?_, ?_, baseObj M (M.natEmbed ucode), ?_⟩
    · exact (constNatF_eval M trPred kc kind hkindws hkind x env cEnv).2
        (by rw [hkE, hkv])
    · exact (stdNatF_eval M trPred code hcodews hcode x env cEnv).2 ⟨cv, hcE⟩
    · exact (stdNatF_eval M trPred arity hkeyws harity x env cEnv).2 ⟨av, haE⟩
    · rw [existsF_eval_canon M trPred _ hex1 hbody x
        (choraPushEnv (baseObj M (M.natEmbed ucode)) env) cEnv]
      refine ⟨baseObj M (M.natEmbed lcode), ?_⟩
      rw [andF_eval_canon M trPred _ _ hbody hstd1 hrestA x _ cEnv]
      constructor
      · exact (stdNatF_eval M trPred (var 1) hstd1 hvar1 x _ cEnv).2 ⟨ucode, by
          dsimp only [envR, ucode, lcode]
          rw [choraEvalTerm_var_succ_auto M _ x _ hvar1]
          exact choraEvalTerm_var_zero M _ x env _⟩
      rw [andF_eval_canon M trPred _ _ hrestA hstd0 hrestB x _ cEnv]
      constructor
      · exact (stdNatF_eval M trPred (var 0) hstd0 hvar0 x _ cEnv).2
          ⟨lcode, choraEvalTerm_var_zero M _ x _ hvar0⟩
      rw [andF_eval_canon M trPred _ _ hrestB hheadws hrestC x _ cEnv]
      constructor
      · have huvE : ChoraEvalTerm M (var 1) hvar1 x envR = baseObj M (M.natEmbed ucode) := by
          dsimp only [envR, ucode, lcode]
          rw [choraEvalTerm_var_succ_auto M _ x _ hvar1]
          exact choraEvalTerm_var_zero M _ x env _
        exact (origSyntaxSymAtF_eval_nat head M trPred (var 1) hvar1 hheadws x envR cEnv
          ucode huvE).2 ⟨su, hsuR, rfl⟩
      rw [andF_eval_canon M trPred _ _ hrestC hlpws htail x _ cEnv]
      constructor
      · have hlvE : ChoraEvalTerm M (var 0) hvar0 x envR = baseObj M (M.natEmbed lcode) :=
          choraEvalTerm_var_zero M _ x _ hvar0
        exact (origSyntaxSymAtF_eval_nat origSymLpR M trPred (var 0) hvar0 hlpws x envR cEnv
          lcode hlvE).2 ⟨sl, hslR, rfl⟩
      · have huvE : ChoraEvalTerm M (var 1) hvar1 x envR = baseObj M (M.natEmbed ucode) := by
          dsimp only [envR, ucode, lcode]
          rw [choraEvalTerm_var_succ_auto M _ x _ hvar1]
          exact choraEvalTerm_var_zero M _ x env _
        have hlvE : ChoraEvalTerm M (var 0) hvar0 x envR = baseObj M (M.natEmbed lcode) :=
          choraEvalTerm_var_zero M _ x _ hvar0
        have hlcE : ChoraEvalTerm M (liftTerm 2 code) hlcode x envR =
            baseObj M (M.natEmbed cv) := by
          dsimp only [envR, ucode, lcode]
          rw [eval_lift2 M code hlcode _ _ x env hcode, hcE]
        have hlkE : ChoraEvalTerm M (liftTerm 2 arity) hlkey x envR =
            baseObj M (M.natEmbed av) := by
          dsimp only [envR, ucode, lcode]
          rw [eval_lift2 M arity hlkey _ _ x env harity, haE]
        have hlGE : ChoraEvalTerm M (liftTerm 2 g) hlG x envR = gv := by
          dsimp only [envR, ucode, lcode]
          rw [eval_lift2 M g hlG _ _ x env hg, hgv]
        refine (origFreeInUnaryTailF_eval_gen M trPred child Q hchild
          (var 1) (var 0) (liftTerm 2 code) (liftTerm 2 arity) (liftTerm 2 g)
          hvar1 hvar0 hlcode hlkey hlG htail x envR cEnv ucode lcode cv av
          huvE hlvE hlcE hlkE gv hlGE).2 ?_
        refine ⟨origEncode C, rcode, hchmem, ⟨sr, hsrr, rfl⟩, [su], [sl], C, [sr],
          rfl, rfl, rfl, rfl, ?_⟩
        rw [hcv]

theorem origFreeInUnaryBodyF_eval_gen (M : UniverseModel.{u})
    (trPred : HigherObj M.Carrier → HigherObj M.Carrier → Prop) {R : ℕ → Prop}
    (head : ChoraRel1.{u} R) (kc : ℕ)
    (child : ChoraTerm → ChoraTerm → ChoraTerm → ChoraFormula)
    (Q : ℕ → ℕ → HigherObj M.Carrier → Prop)
    (hchild : OrigFreeInChildEval M trPred child Q) {d : ℕ}
    (kind code k G : ChoraTerm) (hk : WellScopedChoraTerm d kind = true)
    (hc : WellScopedChoraTerm d code = true) (hkey : WellScopedChoraTerm d k = true)
    (hG : WellScopedChoraTerm d G = true)
    (h : WellScopedChora d 0 (origFreeInUnaryBodyF.{u} head kc child kind code k G) = true)
    (x : HigherObj M.Carrier) (env : Fin d → HigherObj M.Carrier)
    (cEnv : Fin 0 → MetaClass M.Carrier) (gv : HigherObj M.Carrier)
    (hGv : ChoraEvalTerm M G hG x env = gv) :
    ChoraEvalWith M trPred (origFreeInUnaryBodyF.{u} head kc child kind code k G)
      h x env cEnv ↔
      ∃ kv cv kk : ℕ,
        ChoraEvalTerm M kind hk x env = baseObj M (M.natEmbed kv) ∧
        ChoraEvalTerm M code hc x env = baseObj M (M.natEmbed cv) ∧
        ChoraEvalTerm M k hkey x env = baseObj M (M.natEmbed kk) ∧
        (kv = kc ∧ ∃ su sl sr : ℕ, ∃ C : List ℕ,
          R su ∧ OrigSymLpPred sl ∧ OrigSymRpPred sr ∧
          Q (origEncode C) kk gv ∧
          cv = origEncode ([su] ++ [sl] ++ C ++ [sr])) := by
  exact origFreeInUnaryBodyF_origBodyEval M trPred head kc child Q hchild
    kind code k G hk hc hkey hG h x env cEnv gv hGv
