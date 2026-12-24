/-
Copyright (c) 2026 Project Chora. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Project Chora
-/
module

public import Chora.OrigSyntaxEvalTermTailsF
public import Chora.OrigSyntaxEvalTermConsF

/-!
# Evaluation of the wrapping and indexed constructor bodies

Both proofs use the abstract-child evaluation of the wrapping tail and treat
the child formula only through the `origSyntaxChildEval` interface.
-/
set_option linter.style.longLine false
set_option linter.unusedSimpArgs false
set_option linter.style.multiGoal false
set_option linter.style.numericProjections false
set_option linter.longDeclaration false
@[expose] public section

theorem origSyntaxWrapBodyF_eval_gen (M : UniverseModel.{u})
    (trPred : HigherObj M.Carrier → HigherObj M.Carrier → Prop) {d : ℕ}
    {R : ℕ → Prop} (head : ChoraRel1.{u} R) (kc : ℕ)
    (child : ChoraTerm → ChoraTerm → ChoraFormula) (ck : ℕ)
    (hchild : origSyntaxChildEval M trPred child ck)
    (kind code arity G : ChoraTerm) (hk : WellScopedChoraTerm d kind = true)
    (hc : WellScopedChoraTerm d code = true) (ha : WellScopedChoraTerm d arity = true)
    (hG : WellScopedChoraTerm d G = true)
    (h : WellScopedChora d 0 (origSyntaxWrapBodyF.{u} head kc child kind code arity G) = true)
    (x : HigherObj M.Carrier) (env : Fin d → HigherObj M.Carrier)
    (cEnv : Fin 0 → MetaClass M.Carrier) (gv : HigherObj M.Carrier)
    (hGv : ChoraEvalTerm M G hG x env = gv) :
    ChoraEvalWith M trPred (origSyntaxWrapBodyF.{u} head kc child kind code arity G)
      h x env cEnv ↔
      ∃ kv cv av : ℕ,
        ChoraEvalTerm M kind hk x env = baseObj M (M.natEmbed kv) ∧
        ChoraEvalTerm M code hc x env = baseObj M (M.natEmbed cv) ∧
        ChoraEvalTerm M arity ha x env = baseObj M (M.natEmbed av) ∧
        (kv = kc ∧ av = 0 ∧
          ∃ su sl sr : ℕ, ∃ C : List ℕ,
            R su ∧ OrigSymLpPred sl ∧ OrigSymRpPred sr ∧
            higherMem M (baseObj M (M.natEmbed (code3 ck (origEncode C) 0))) gv ∧
            cv = origEncode ([su] ++ [sl] ++ C ++ [sr])) := by
  have hkind := wf_andF_left h
  have hrest := wf_andF_right h
  have harity := wf_andF_left hrest
  have hrest2 := wf_andF_right hrest
  have hcode := wf_andF_left hrest2
  have hex := wf_andF_right hrest2
  have hex1 := wf_existsF_body hex
  have hbody := wf_existsF_body hex1
  have hstd1 := wf_andF_left hbody
  have hrestA := wf_andF_right hbody
  have hstd0 := wf_andF_left hrestA
  have hrestB := wf_andF_right hrestA
  have hhead := wf_andF_left hrestB
  have hrestC := wf_andF_right hrestB
  have hlp := wf_andF_left hrestC
  have htail := wf_andF_right hrestC
  have hvar1 : WellScopedChoraTerm (d + 2) (var 1) = true :=
    wellScoped_var (d := d + 2) (k := 1) (by omega)
  have hvar0 : WellScopedChoraTerm (d + 2) (var 0) = true :=
    wellScoped_var (d := d + 2) (by omega)
  have hlcode : WellScopedChoraTerm (d + 2) (liftTerm 2 code) = true := wellScoped_liftTerm 2 hc
  have hlG : WellScopedChoraTerm (d + 2) (liftTerm 2 G) = true := wellScoped_liftTerm 2 hG
  unfold origSyntaxWrapBodyF
  rw [andF_eval_canon M trPred _ _ h hkind hrest x env cEnv]
  rw [andF_eval_canon M trPred _ _ hrest harity hrest2 x env cEnv]
  rw [andF_eval_canon M trPred _ _ hrest2 hcode hex x env cEnv]
  rw [existsF_eval_canon M trPred _ hex hex1 x env cEnv]
  constructor
  · rintro ⟨hkE, haE, hcodeE, uw, hbodyE⟩
    rw [existsF_eval_canon M trPred _ hex1 hbody x (choraPushEnv uw env) cEnv] at hbodyE
    rcases hbodyE with ⟨lw, hbodyE⟩
    rw [andF_eval_canon M trPred _ _ hbody hstd1 hrestA x
      (choraPushEnv lw (choraPushEnv uw env)) cEnv] at hbodyE
    rcases hbodyE with ⟨hstd1E, hrestAE⟩
    rw [andF_eval_canon M trPred _ _ hrestA hstd0 hrestB x _ cEnv] at hrestAE
    rcases hrestAE with ⟨hstd0E, hrestBE⟩
    rw [andF_eval_canon M trPred _ _ hrestB hhead hrestC x _ cEnv] at hrestBE
    rcases hrestBE with ⟨hheadE, hrestCE⟩
    rw [andF_eval_canon M trPred _ _ hrestC hlp htail x _ cEnv] at hrestCE
    rcases hrestCE with ⟨hlpE, htailE⟩
    have hkEq := (constNatF_eval M trPred kc kind hkind hk x env cEnv).1 hkE
    have haEq := (constNatF_eval M trPred 0 arity harity ha x env cEnv).1 haE
    rcases (stdNatF_eval M trPred code hcode hc x env cEnv).1 hcodeE with ⟨cv, hcvE⟩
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
    have hheadR := (origSyntaxSymAtF_eval_nat head M trPred (var 1) hvar1 hhead x _ cEnv
      uv huvE).1 hheadE
    have hlpR := (origSyntaxSymAtF_eval_nat origSymLpR M trPred (var 0) hvar0 hlp x _ cEnv
      lv hlvE).1 hlpE
    have hlcE : ChoraEvalTerm M (liftTerm 2 code) hlcode x
        (choraPushEnv lw (choraPushEnv uw env)) = baseObj M (M.natEmbed cv) := by
      rw [eval_lift2 M code hlcode lw uw x env hc, hcvE]
    have hlGE : ChoraEvalTerm M (liftTerm 2 G) hlG x
        (choraPushEnv lw (choraPushEnv uw env)) = gv := by
      rw [eval_lift2 M G hlG lw uw x env hG, hGv]
    have htailR := (origSyntaxWrapTailF_eval_gen M trPred child ck hchild
      (var 1) (var 0) (liftTerm 2 code) (liftTerm 2 G) hvar1 hvar0 hlcode hlG htail
      x _ cEnv uv lv cv huvE hlvE hlcE gv hlGE).1 htailE
    rcases hheadR with ⟨su, hsuR, huvsu⟩
    rcases hlpR with ⟨sl, hslR, hlvs⟩
    rcases htailR with ⟨tv, rv, hchmem, ⟨sr, hsrr, hrv⟩, A, B, C, D, hA, hB, hC, hD, hcv⟩
    have hAe : A = [su] := origEncode_injective (hA.symm.trans huvsu)
    have hBe : B = [sl] := origEncode_injective (hB.symm.trans hlvs)
    have hDe : D = [sr] := origEncode_injective (hD.symm.trans hrv)
    subst hAe; subst hBe; subst hDe
    refine ⟨kc, cv, 0, hkEq, hcvE, haEq, rfl, rfl, su, sl, sr, C, hsuR, hslR, hsrr,
      by rw [← hC]; exact hchmem, by rw [hcv]⟩
  · rintro ⟨kv, cv, av, hkE, hcE, haE, hkv, hav, su, sl, sr, C, hsuR, hslR, hsrr, hchmem, hcv⟩
    let ucode : ℕ := origEncode [su]
    let lcode : ℕ := origEncode [sl]
    let rcode : ℕ := origEncode [sr]
    let envR : Fin (d + 2) → HigherObj M.Carrier :=
      choraPushEnv (baseObj M (M.natEmbed lcode))
        (choraPushEnv (baseObj M (M.natEmbed ucode)) env)
    refine ⟨?_, ?_, ?_, baseObj M (M.natEmbed ucode), ?_⟩
    · exact (constNatF_eval M trPred kc kind hkind hk x env cEnv).2 (by rw [← hkv]; exact hkE)
    · exact (constNatF_eval M trPred 0 arity harity ha x env cEnv).2 (by rw [← hav]; exact haE)
    · exact (stdNatF_eval M trPred code hcode hc x env cEnv).2 ⟨cv, hcE⟩
    · rw [existsF_eval_canon M trPred _ hex1 hbody x (choraPushEnv (baseObj M (M.natEmbed ucode)) env) cEnv]
      refine ⟨baseObj M (M.natEmbed lcode), ?_⟩
      rw [andF_eval_canon M trPred _ _ hbody hstd1 hrestA x _ cEnv]
      constructor
      · exact (stdNatF_eval M trPred (var 1) hstd1 hvar1 x _ cEnv).2 ⟨ucode, by
          rw [choraEvalTerm_var_succ_auto M (baseObj M (M.natEmbed lcode)) x
            (choraPushEnv (baseObj M (M.natEmbed ucode)) env) hvar1]
          exact choraEvalTerm_var_zero M _ x env _⟩
      rw [andF_eval_canon M trPred _ _ hrestA hstd0 hrestB x _ cEnv]
      constructor
      · exact (stdNatF_eval M trPred (var 0) hstd0 hvar0 x _ cEnv).2
          ⟨lcode, choraEvalTerm_var_zero M _ x _ hvar0⟩
      rw [andF_eval_canon M trPred _ _ hrestB hhead hrestC x _ cEnv]
      constructor
      · have huvE : ChoraEvalTerm M (var 1) hvar1 x envR = baseObj M (M.natEmbed ucode) := by
          dsimp only [envR, ucode]
          rw [choraEvalTerm_var_succ_auto M _ x _ hvar1]
          exact choraEvalTerm_var_zero M _ x env _
        exact (origSyntaxSymAtF_eval_nat head M trPred (var 1) hvar1 hhead x envR cEnv
          ucode huvE).2 ⟨su, hsuR, rfl⟩
      rw [andF_eval_canon M trPred _ _ hrestC hlp htail x _ cEnv]
      constructor
      · have hlvE : ChoraEvalTerm M (var 0) hvar0 x envR = baseObj M (M.natEmbed lcode) :=
          choraEvalTerm_var_zero M _ x _ hvar0
        exact (origSyntaxSymAtF_eval_nat origSymLpR M trPred (var 0) hvar0 hlp x envR cEnv
          lcode hlvE).2 ⟨sl, hslR, rfl⟩
      · have huvE : ChoraEvalTerm M (var 1) hvar1 x envR = baseObj M (M.natEmbed ucode) := by
          dsimp only [envR, ucode]
          rw [choraEvalTerm_var_succ_auto M _ x _ hvar1]
          exact choraEvalTerm_var_zero M _ x env _
        have hlvE : ChoraEvalTerm M (var 0) hvar0 x envR = baseObj M (M.natEmbed lcode) :=
          choraEvalTerm_var_zero M _ x _ hvar0
        have hlcE : ChoraEvalTerm M (liftTerm 2 code) hlcode x envR = baseObj M (M.natEmbed cv) := by
          dsimp only [envR, ucode, lcode]
          rw [eval_lift2 M code hlcode _ _ x env hc, hcE]
        have hlGE : ChoraEvalTerm M (liftTerm 2 G) hlG x envR = gv := by
          dsimp only [envR, ucode, lcode]
          rw [eval_lift2 M G hlG _ _ x env hG, hGv]
        refine (origSyntaxWrapTailF_eval_gen M trPred child ck hchild
          (var 1) (var 0) (liftTerm 2 code) (liftTerm 2 G) hvar1 hvar0 hlcode hlG htail
          x envR cEnv ucode lcode cv huvE hlvE hlcE gv hlGE).2 ?_
        refine ⟨origEncode C, rcode, ?_, ⟨sr, hsrr, rfl⟩, [su], [sl], C, [sr], rfl, rfl, rfl, rfl, ?_⟩
        · exact hchmem
        · rw [hcv]

theorem origSyntaxIdx3BodyF_eval_gen {R : ℕ → ℕ → ℕ → Prop} (r : ChoraRel3.{u} R)
    (M : UniverseModel.{u})
    (trPred : HigherObj M.Carrier → HigherObj M.Carrier → Prop) {d : ℕ}
    (kc : ℕ) (kind code arity G : ChoraTerm) (hk : WellScopedChoraTerm d kind = true)
    (hc : WellScopedChoraTerm d code = true) (ha : WellScopedChoraTerm d arity = true)
    (hG : WellScopedChoraTerm d G = true)
    (h : WellScopedChora d 0 (origSyntaxIdx3BodyF.{u} r kc kind code arity G) = true)
    (x : HigherObj M.Carrier) (env : Fin d → HigherObj M.Carrier)
    (cEnv : Fin 0 → MetaClass M.Carrier) (gv : HigherObj M.Carrier)
    (hGv : ChoraEvalTerm M G hG x env = gv) :
    ChoraEvalWith M trPred (origSyntaxIdx3BodyF.{u} r kc kind code arity G) h x env cEnv ↔
      ∃ kv cv av : ℕ,
        ChoraEvalTerm M kind hk x env = baseObj M (M.natEmbed kv) ∧
        ChoraEvalTerm M code hc x env = baseObj M (M.natEmbed cv) ∧
        ChoraEvalTerm M arity ha x env = baseObj M (M.natEmbed av) ∧
        (kv = kc ∧ av = 0 ∧
          ∃ iv lv sv : ℕ, ∃ argsC : List ℕ,
            R iv lv sv ∧
            higherMem M (baseObj M (M.natEmbed (code3 1 (origEncode argsC) lv))) gv ∧
            cv = origEncode ([sv] ++ argsC)) := by
  have hkind := wf_andF_left h
  have hrest := wf_andF_right h
  have harity := wf_andF_left hrest
  have hrest2 := wf_andF_right hrest
  have hcode := wf_andF_left hrest2
  have hex := wf_andF_right hrest2
  have hex1 := wf_existsF_body hex
  have hbody := wf_existsF_body hex1
  have hstd1 := wf_andF_left hbody
  have hrestA := wf_andF_right hbody
  have hstd0 := wf_andF_left hrestA
  have htail := wf_andF_right hrestA
  have hvar1 : WellScopedChoraTerm (d + 2) (var 1) = true :=
    wellScoped_var (d := d + 2) (k := 1) (by omega)
  have hvar0 : WellScopedChoraTerm (d + 2) (var 0) = true :=
    wellScoped_var (d := d + 2) (by omega)
  have hlcode : WellScopedChoraTerm (d + 2) (liftTerm 2 code) = true := wellScoped_liftTerm 2 hc
  have hlG : WellScopedChoraTerm (d + 2) (liftTerm 2 G) = true := wellScoped_liftTerm 2 hG
  unfold origSyntaxIdx3BodyF
  rw [andF_eval_canon M trPred _ _ h hkind hrest x env cEnv]
  rw [andF_eval_canon M trPred _ _ hrest harity hrest2 x env cEnv]
  rw [andF_eval_canon M trPred _ _ hrest2 hcode hex x env cEnv]
  rw [existsF_eval_canon M trPred _ hex hex1 x env cEnv]
  constructor
  · rintro ⟨hkE, haE, hcodeE, iw, hbodyE⟩
    rw [existsF_eval_canon M trPred _ hex1 hbody x (choraPushEnv iw env) cEnv] at hbodyE
    rcases hbodyE with ⟨lw, hbodyE⟩
    rw [andF_eval_canon M trPred _ _ hbody hstd1 hrestA x
      (choraPushEnv lw (choraPushEnv iw env)) cEnv] at hbodyE
    rcases hbodyE with ⟨hstd1E, hrestAE⟩
    rw [andF_eval_canon M trPred _ _ hrestA hstd0 htail x _ cEnv] at hrestAE
    rcases hrestAE with ⟨hstd0E, htailE⟩
    have hkEq := (constNatF_eval M trPred kc kind hkind hk x env cEnv).1 hkE
    have haEq := (constNatF_eval M trPred 0 arity harity ha x env cEnv).1 haE
    rcases (stdNatF_eval M trPred code hcode hc x env cEnv).1 hcodeE with ⟨cv, hcvE⟩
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
      rw [eval_lift2 M code hlcode lw iw x env hc, hcvE]
    have hlGE : ChoraEvalTerm M (liftTerm 2 G) hlG x
        (choraPushEnv lw (choraPushEnv iw env)) = gv := by
      rw [eval_lift2 M G hlG lw iw x env hG, hGv]
    have htailR := (origSyntaxIdx3TailF_eval_gen r M trPred (var 1) (var 0)
      (liftTerm 2 code) (liftTerm 2 G) hvar1 hvar0 hlcode hlG htail x _ cEnv
      iv lv cv hivE hlvE hlcE gv hlGE).1 htailE
    rcases htailR with ⟨sv, argsC, hR, hlistmem, hcv⟩
    refine ⟨kc, cv, 0, hkEq, hcvE, haEq, rfl, rfl, iv, lv, sv, argsC, hR, hlistmem, hcv⟩
  · rintro ⟨kv, cv, av, hkE, hcE, haE, hkv, hav, iv, lv, sv, argsC, hR, hlistmem, hcv⟩
    let icode : ℕ := iv
    let lcode : ℕ := lv
    let envR : Fin (d + 2) → HigherObj M.Carrier :=
      choraPushEnv (baseObj M (M.natEmbed lcode))
        (choraPushEnv (baseObj M (M.natEmbed icode)) env)
    refine ⟨?_, ?_, ?_, baseObj M (M.natEmbed icode), ?_⟩
    · exact (constNatF_eval M trPred kc kind hkind hk x env cEnv).2 (by rw [← hkv]; exact hkE)
    · exact (constNatF_eval M trPred 0 arity harity ha x env cEnv).2 (by rw [← hav]; exact haE)
    · exact (stdNatF_eval M trPred code hcode hc x env cEnv).2 ⟨cv, hcE⟩
    · rw [existsF_eval_canon M trPred _ hex1 hbody x (choraPushEnv (baseObj M (M.natEmbed icode)) env) cEnv]
      refine ⟨baseObj M (M.natEmbed lcode), ?_⟩
      rw [andF_eval_canon M trPred _ _ hbody hstd1 hrestA x _ cEnv]
      constructor
      · exact (stdNatF_eval M trPred (var 1) hstd1 hvar1 x _ cEnv).2 ⟨icode, by
          rw [choraEvalTerm_var_succ_auto M (baseObj M (M.natEmbed lcode)) x
            (choraPushEnv (baseObj M (M.natEmbed icode)) env) hvar1]
          exact choraEvalTerm_var_zero M _ x env _⟩
      rw [andF_eval_canon M trPred _ _ hrestA hstd0 htail x _ cEnv]
      constructor
      · exact (stdNatF_eval M trPred (var 0) hstd0 hvar0 x _ cEnv).2
          ⟨lcode, choraEvalTerm_var_zero M _ x _ hvar0⟩
      · have hivE : ChoraEvalTerm M (var 1) hvar1 x envR = baseObj M (M.natEmbed icode) := by
          dsimp only [envR, icode]
          rw [choraEvalTerm_var_succ_auto M _ x _ hvar1]
          exact choraEvalTerm_var_zero M _ x env _
        have hlvE : ChoraEvalTerm M (var 0) hvar0 x envR = baseObj M (M.natEmbed lcode) :=
          choraEvalTerm_var_zero M _ x _ hvar0
        have hlcE : ChoraEvalTerm M (liftTerm 2 code) hlcode x envR = baseObj M (M.natEmbed cv) := by
          dsimp only [envR, icode, lcode]
          rw [eval_lift2 M code hlcode _ _ x env hc, hcE]
        have hlGE : ChoraEvalTerm M (liftTerm 2 G) hlG x envR = gv := by
          dsimp only [envR, icode, lcode]
          rw [eval_lift2 M G hlG _ _ x env hG, hGv]
        exact (origSyntaxIdx3TailF_eval_gen r M trPred (var 1) (var 0)
          (liftTerm 2 code) (liftTerm 2 G) hvar1 hvar0 hlcode hlG htail x envR cEnv
          iv lv cv hivE hlvE hlcE gv hlGE).2 ⟨sv, argsC, hR, hlistmem, hcv⟩
