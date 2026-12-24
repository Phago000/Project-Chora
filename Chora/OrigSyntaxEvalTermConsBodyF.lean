/-
Copyright (c) 2026 Project Chora. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Project Chora
-/
module

public import Chora.OrigSyntaxEvalTermWrapF

/-!
# Evaluation of the cons term-list body
-/
set_option linter.style.longLine false
set_option linter.unusedSimpArgs false
set_option linter.style.multiGoal false
set_option linter.style.numericProjections false
set_option linter.longDeclaration false
@[expose] public section

theorem origSyntaxConsBodyF_eval_gen (M : UniverseModel.{u})
    (trPred : HigherObj M.Carrier → HigherObj M.Carrier → Prop) {d : ℕ}
    (kind code arity G : ChoraTerm) (hk : WellScopedChoraTerm d kind = true)
    (hc : WellScopedChoraTerm d code = true) (ha : WellScopedChoraTerm d arity = true)
    (hG : WellScopedChoraTerm d G = true)
    (h : WellScopedChora d 0 (origSyntaxConsBodyF.{u} kind code arity G) = true)
    (x : HigherObj M.Carrier) (env : Fin d → HigherObj M.Carrier)
    (cEnv : Fin 0 → MetaClass M.Carrier) (gv : HigherObj M.Carrier)
    (hGv : ChoraEvalTerm M G hG x env = gv) :
    ChoraEvalWith M trPred (origSyntaxConsBodyF.{u} kind code arity G) h x env cEnv ↔
      ∃ kv cv av : ℕ,
        ChoraEvalTerm M kind hk x env = baseObj M (M.natEmbed kv) ∧
        ChoraEvalTerm M code hc x env = baseObj M (M.natEmbed cv) ∧
        ChoraEvalTerm M arity ha x env = baseObj M (M.natEmbed av) ∧
        (kv = 1 ∧ ∃ sl sr tv tsv ℓ : ℕ, ∃ T tsC : List ℕ,
          OrigSymLpPred sl ∧ OrigSymRpPred sr ∧
          higherMem M (baseObj M (M.natEmbed (code3 0 tv 0))) gv ∧
          higherMem M (baseObj M (M.natEmbed (code3 1 tsv ℓ))) gv ∧
          av = ℓ + 1 ∧ cv = origEncode ([sl] ++ T ++ [sr] ++ tsC) ∧
          tv = origEncode T ∧ tsv = origEncode tsC) := by
  have hkind := wf_andF_left h
  have hrest := wf_andF_right h
  have hcode := wf_andF_left hrest
  have hrest2 := wf_andF_right hrest
  have harity := wf_andF_left hrest2
  have hex := wf_andF_right hrest2
  have hex1 := wf_existsF_body hex
  have hbody := wf_existsF_body hex1
  have hstd1 := wf_andF_left hbody
  have hrestA := wf_andF_right hbody
  have hstd0 := wf_andF_left hrestA
  have hrestB := wf_andF_right hrestA
  have hlp := wf_andF_left hrestB
  have hrestC := wf_andF_right hrestB
  have hch := wf_andF_left hrestC
  have htail := wf_andF_right hrestC
  have hvar1 : WellScopedChoraTerm (d + 2) (var 1) = true :=
    wellScoped_var (d := d + 2) (k := 1) (by omega)
  have hvar0 : WellScopedChoraTerm (d + 2) (var 0) = true :=
    wellScoped_var (d := d + 2) (by omega)
  have hlcode : WellScopedChoraTerm (d + 2) (liftTerm 2 code) = true := wellScoped_liftTerm 2 hc
  have hla : WellScopedChoraTerm (d + 2) (liftTerm 2 arity) = true := wellScoped_liftTerm 2 ha
  have hlG : WellScopedChoraTerm (d + 2) (liftTerm 2 G) = true := wellScoped_liftTerm 2 hG
  unfold origSyntaxConsBodyF
  rw [andF_eval_canon M trPred _ _ h hkind hrest x env cEnv]
  rw [andF_eval_canon M trPred _ _ hrest hcode hrest2 x env cEnv]
  rw [andF_eval_canon M trPred _ _ hrest2 harity hex x env cEnv]
  rw [existsF_eval_canon M trPred _ hex hex1 x env cEnv]
  constructor
  · rintro ⟨hkE, hcodeE, harE, lw, hbodyE⟩
    rw [existsF_eval_canon M trPred _ hex1 hbody x (choraPushEnv lw env) cEnv] at hbodyE
    rcases hbodyE with ⟨tw, hbodyE⟩
    rw [andF_eval_canon M trPred _ _ hbody hstd1 hrestA x
      (choraPushEnv tw (choraPushEnv lw env)) cEnv] at hbodyE
    rcases hbodyE with ⟨hstd1E, hrestAE⟩
    rw [andF_eval_canon M trPred _ _ hrestA hstd0 hrestB x _ cEnv] at hrestAE
    rcases hrestAE with ⟨hstd0E, hrestBE⟩
    rw [andF_eval_canon M trPred _ _ hrestB hlp hrestC x _ cEnv] at hrestBE
    rcases hrestBE with ⟨hlpE, hrestCE⟩
    rw [andF_eval_canon M trPred _ _ hrestC hch htail x _ cEnv] at hrestCE
    rcases hrestCE with ⟨hchE, htailE⟩
    have hkEq := (constNatF_eval M trPred 1 kind hkind hk x env cEnv).1 hkE
    rcases (stdNatF_eval M trPred code hcode hc x env cEnv).1 hcodeE with ⟨cv, hcvE⟩
    rcases (stdNatF_eval M trPred arity harity ha x env cEnv).1 harE with ⟨av, havE⟩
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
    have hlpR := (origSyntaxSymAtF_eval_nat origSymLpR M trPred (var 1) hvar1 hlp x _ cEnv
      lv hlvE).1 hlpE
    have hlGE : ChoraEvalTerm M (liftTerm 2 G) hlG x
        (choraPushEnv tw (choraPushEnv lw env)) = gv := by
      rw [eval_lift2 M G hlG tw lw x env hG, hGv]
    have hchR := (origSyntaxTermChildF_eval_nat M trPred (var 0) (liftTerm 2 G) hvar0 hlG
      hch x _ cEnv tv htvE gv hlGE).1 hchE
    have hlcE : ChoraEvalTerm M (liftTerm 2 code) hlcode x
        (choraPushEnv tw (choraPushEnv lw env)) = baseObj M (M.natEmbed cv) := by
      rw [eval_lift2 M code hlcode tw lw x env hc, hcvE]
    have hlaE : ChoraEvalTerm M (liftTerm 2 arity) hla x
        (choraPushEnv tw (choraPushEnv lw env)) = baseObj M (M.natEmbed av) := by
      rw [eval_lift2 M arity hla tw lw x env ha, havE]
    have htailR := (origSyntaxConsTailF_eval_gen M trPred (var 1) (var 0)
      (liftTerm 2 code) (liftTerm 2 arity) (liftTerm 2 G) hvar1 hvar0 hlcode hla hlG
      htail x _ cEnv lv tv cv av hlvE htvE hlcE hlaE gv hlGE).1 htailE
    rcases hlpR with ⟨sl, hsl, hlvs⟩
    rcases htailR with ⟨rv, tsv, pre, ⟨sr, hsrr, hrvs⟩, hpremem, hav, A, B, C, D,
      hA, hB, hC, hD, hcv⟩
    have hAe : A = [sl] := origEncode_injective (hA.symm.trans hlvs)
    have hCe : C = [sr] := origEncode_injective (hC.symm.trans hrvs)
    subst hAe; subst hCe
    refine ⟨1, cv, av, hkEq, hcvE, havE, rfl, sl, sr, tv, tsv, pre, B, D,
      hsl, hsrr, hchR, hpremem, hav, hcv, hB, hD⟩
  · rintro ⟨kv, cv, av, hkE, hcE, haE, hkv, sl, sr, tv, tsv, ℓ, T, tsC,
      hsl, hsrr, hchmem, hpremem, hav, hcv, htv, htsv⟩
    let lw : HigherObj M.Carrier := baseObj M (M.natEmbed (origEncode [sl]))
    let tw : HigherObj M.Carrier := baseObj M (M.natEmbed (origEncode T))
    let envR : Fin (d + 2) → HigherObj M.Carrier :=
      choraPushEnv tw (choraPushEnv lw env)
    refine ⟨?_, ?_, ?_, lw, ?_⟩
    · exact (constNatF_eval M trPred 1 kind hkind hk x env cEnv).2 (by rw [← hkv]; exact hkE)
    · exact (stdNatF_eval M trPred code hcode hc x env cEnv).2 ⟨cv, hcE⟩
    · exact (stdNatF_eval M trPred arity harity ha x env cEnv).2 ⟨av, haE⟩
    · rw [existsF_eval_canon M trPred _ hex1 hbody x (choraPushEnv lw env) cEnv]
      refine ⟨tw, ?_⟩
      rw [andF_eval_canon M trPred _ _ hbody hstd1 hrestA x _ cEnv]
      constructor
      · exact (stdNatF_eval M trPred (var 1) hstd1 hvar1 x _ cEnv).2 ⟨origEncode [sl], by
          dsimp only [lw, tw, envR]
          rw [choraEvalTerm_var_succ_auto M _ x _ hvar1]
          exact choraEvalTerm_var_zero M _ x env _⟩
      rw [andF_eval_canon M trPred _ _ hrestA hstd0 hrestB x _ cEnv]
      constructor
      · exact (stdNatF_eval M trPred (var 0) hstd0 hvar0 x _ cEnv).2
          ⟨origEncode T, choraEvalTerm_var_zero M _ x _ hvar0⟩
      rw [andF_eval_canon M trPred _ _ hrestB hlp hrestC x _ cEnv]
      constructor
      · have hlvE : ChoraEvalTerm M (var 1) hvar1 x envR = baseObj M (M.natEmbed (origEncode [sl])) := by
          dsimp only [envR, lw, tw]
          rw [choraEvalTerm_var_succ_auto M _ x _ hvar1]
          exact choraEvalTerm_var_zero M _ x env _
        exact (origSyntaxSymAtF_eval_nat origSymLpR M trPred (var 1) hvar1 hlp x envR cEnv
          (origEncode [sl]) hlvE).2 ⟨sl, hsl, rfl⟩
      rw [andF_eval_canon M trPred _ _ hrestC hch htail x _ cEnv]
      constructor
      · have htvE : ChoraEvalTerm M (var 0) hvar0 x envR = baseObj M (M.natEmbed (origEncode T)) := by
          dsimp only [envR, lw, tw]
          exact choraEvalTerm_var_zero M _ x _ hvar0
        have hlGE : ChoraEvalTerm M (liftTerm 2 G) hlG x envR = gv := by
          dsimp only [envR, lw, tw]
          rw [eval_lift2 M G hlG _ _ x env hG, hGv]
        exact (origSyntaxTermChildF_eval_nat M trPred (var 0) (liftTerm 2 G) hvar0 hlG
          hch x envR cEnv (origEncode T) htvE gv hlGE).2 (by rw [← htv]; exact hchmem)
      · have hlvE : ChoraEvalTerm M (var 1) hvar1 x envR = baseObj M (M.natEmbed (origEncode [sl])) := by
          dsimp only [envR, lw, tw]
          rw [choraEvalTerm_var_succ_auto M _ x _ hvar1]
          exact choraEvalTerm_var_zero M _ x env _
        have htvE : ChoraEvalTerm M (var 0) hvar0 x envR = baseObj M (M.natEmbed (origEncode T)) := by
          dsimp only [envR, lw, tw]
          exact choraEvalTerm_var_zero M _ x _ hvar0
        have hlcE : ChoraEvalTerm M (liftTerm 2 code) hlcode x envR = baseObj M (M.natEmbed cv) := by
          dsimp only [envR, lw, tw]
          rw [eval_lift2 M code hlcode _ _ x env hc, hcE]
        have hlaE : ChoraEvalTerm M (liftTerm 2 arity) hla x envR = baseObj M (M.natEmbed av) := by
          dsimp only [envR, lw, tw]
          rw [eval_lift2 M arity hla _ _ x env ha, haE]
        have hlGE : ChoraEvalTerm M (liftTerm 2 G) hlG x envR = gv := by
          dsimp only [envR, lw, tw]
          rw [eval_lift2 M G hlG _ _ x env hG, hGv]
        exact (origSyntaxConsTailF_eval_gen M trPred (var 1) (var 0)
          (liftTerm 2 code) (liftTerm 2 arity) (liftTerm 2 G) hvar1 hvar0 hlcode hla hlG
          htail x envR cEnv (origEncode [sl]) (origEncode T) cv av
          hlvE htvE hlcE hlaE gv hlGE).2
          ⟨origEncode [sr], origEncode tsC, ℓ, ⟨sr, hsrr, rfl⟩,
            by rw [← htsv]; exact hpremem, hav, [sl], T, [sr], tsC,
            rfl, rfl, rfl, rfl, hcv⟩
