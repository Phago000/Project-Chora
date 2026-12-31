/-
Copyright (c) 2026 Project Chora. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Project Chora
-/
module

public import Chora.OrigSyntaxEvalFormTailsF
public import Chora.OrigSyntaxEvalFormExTailF

/-!
# Evaluation of the formula-constructor bodies
-/
set_option linter.style.longLine false
set_option linter.unusedSimpArgs false
set_option linter.style.multiGoal false
set_option linter.style.numericProjections false
set_option linter.longDeclaration false
@[expose] public section

theorem origSyntaxBotBodyF_eval_gen (M : UniverseModel.{u})
    (trPred : HigherObj M.Carrier → HigherObj M.Carrier → Prop) {d : ℕ}
    (kind code arity G : ChoraTerm) (hk : WellScopedChoraTerm d kind = true)
    (hc : WellScopedChoraTerm d code = true) (ha : WellScopedChoraTerm d arity = true)
    (_hG : WellScopedChoraTerm d G = true)
    (h : WellScopedChora d 0 (origSyntaxBotBodyF.{u} kind code arity G) = true)
    (x : HigherObj M.Carrier) (env : Fin d → HigherObj M.Carrier)
    (cEnv : Fin 0 → MetaClass M.Carrier) (_gv : HigherObj M.Carrier)
    (_hGv : ChoraEvalTerm M G _hG x env = _gv) :
    ChoraEvalWith M trPred (origSyntaxBotBodyF.{u} kind code arity G) h x env cEnv ↔
      ∃ kv cv av : ℕ,
        ChoraEvalTerm M kind hk x env = baseObj M (M.natEmbed kv) ∧
        ChoraEvalTerm M code hc x env = baseObj M (M.natEmbed cv) ∧
        ChoraEvalTerm M arity ha x env = baseObj M (M.natEmbed av) ∧
        (kv = 2 ∧ av = 0 ∧ ∃ sv : ℕ, OrigSymBotPred sv ∧ cv = origEncode [sv]) := by
  have hkind := wf_andF_left h
  have hrest := wf_andF_right h
  have harity := wf_andF_left hrest
  have hrest2 := wf_andF_right hrest
  have hcode := wf_andF_left hrest2
  have hsym := wf_andF_right hrest2
  unfold origSyntaxBotBodyF
  rw [andF_eval_canon M trPred _ _ h hkind hrest x env cEnv]
  rw [andF_eval_canon M trPred _ _ hrest harity hrest2 x env cEnv]
  rw [andF_eval_canon M trPred _ _ hrest2 hcode hsym x env cEnv]
  constructor
  · rintro ⟨hkE, haE, hcodeE, hsymE⟩
    have hkEq := (constNatF_eval M trPred 2 kind hkind hk x env cEnv).1 hkE
    have haEq := (constNatF_eval M trPred 0 arity harity ha x env cEnv).1 haE
    rcases (stdNatF_eval M trPred code hcode hc x env cEnv).1 hcodeE with ⟨cv, hcvE⟩
    have hsymR := (origSyntaxSymAtF_eval_nat origSymBotR M trPred code hc hsym x env cEnv
      cv hcvE).1 hsymE
    rcases hsymR with ⟨sv, hsv, hcvsv⟩
    exact ⟨2, cv, 0, hkEq, hcvE, haEq, rfl, rfl, sv, hsv, hcvsv⟩
  · rintro ⟨kv, cv, av, hkE, hcE, haE, rfl, rfl, sv, hsv, hcv⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · exact (constNatF_eval M trPred 2 kind hkind hk x env cEnv).2 hkE
    · exact (constNatF_eval M trPred 0 arity harity ha x env cEnv).2 haE
    · exact (stdNatF_eval M trPred code hcode hc x env cEnv).2 ⟨cv, hcE⟩
    · exact (origSyntaxSymAtF_eval_nat origSymBotR M trPred code hc hsym x env cEnv
        cv hcE).2 ⟨sv, hsv, hcv⟩

theorem origSyntaxBinBodyF_eval_gen (M : UniverseModel.{u})
    (trPred : HigherObj M.Carrier → HigherObj M.Carrier → Prop) {d : ℕ}
    {R : ℕ → Prop} (mid : ChoraRel1.{u} R)
    (child : ChoraTerm → ChoraTerm → ChoraFormula) (ck : ℕ)
    (hchild : origSyntaxChildEval M trPred child ck)
    (kind code arity G : ChoraTerm) (hk : WellScopedChoraTerm d kind = true)
    (hc : WellScopedChoraTerm d code = true) (ha : WellScopedChoraTerm d arity = true)
    (hG : WellScopedChoraTerm d G = true)
    (h : WellScopedChora d 0 (origSyntaxBinBodyF.{u} mid child kind code arity G) = true)
    (x : HigherObj M.Carrier) (env : Fin d → HigherObj M.Carrier)
    (cEnv : Fin 0 → MetaClass M.Carrier) (gv : HigherObj M.Carrier)
    (hGv : ChoraEvalTerm M G hG x env = gv) :
    ChoraEvalWith M trPred (origSyntaxBinBodyF.{u} mid child kind code arity G) h x env cEnv ↔
      ∃ kv cv av : ℕ,
        ChoraEvalTerm M kind hk x env = baseObj M (M.natEmbed kv) ∧
        ChoraEvalTerm M code hc x env = baseObj M (M.natEmbed cv) ∧
        ChoraEvalTerm M arity ha x env = baseObj M (M.natEmbed av) ∧
        (kv = 2 ∧ av = 0 ∧
          ∃ sl sm sr t1v t2v : ℕ, ∃ T1 T2 : List ℕ,
            OrigSymLpPred sl ∧ R sm ∧ OrigSymRpPred sr ∧
            higherMem M (baseObj M (M.natEmbed (code3 ck t1v 0))) gv ∧
            higherMem M (baseObj M (M.natEmbed (code3 ck t2v 0))) gv ∧
            t1v = origEncode T1 ∧ t2v = origEncode T2 ∧
            cv = origEncode ([sl] ++ T1 ++ [sm] ++ T2 ++ [sr])) := by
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
  have hlp := wf_andF_left hrestB
  have hrestC := wf_andF_right hrestB
  have hch := wf_andF_left hrestC
  have htail := wf_andF_right hrestC
  have hvar1 : WellScopedChoraTerm (d + 2) (var 1) = true :=
    wellScoped_var (d := d + 2) (k := 1) (by omega)
  have hvar0 : WellScopedChoraTerm (d + 2) (var 0) = true :=
    wellScoped_var (d := d + 2) (by omega)
  have hlcode : WellScopedChoraTerm (d + 2) (liftTerm 2 code) = true := wellScoped_liftTerm 2 hc
  have hlG : WellScopedChoraTerm (d + 2) (liftTerm 2 G) = true := wellScoped_liftTerm 2 hG
  unfold origSyntaxBinBodyF
  rw [andF_eval_canon M trPred _ _ h hkind hrest x env cEnv]
  rw [andF_eval_canon M trPred _ _ hrest harity hrest2 x env cEnv]
  rw [andF_eval_canon M trPred _ _ hrest2 hcode hex x env cEnv]
  rw [existsF_eval_canon M trPred _ hex hex1 x env cEnv]
  constructor
  · rintro ⟨hkE, haE, hcodeE, lw, hbodyE⟩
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
    have hkEq := (constNatF_eval M trPred 2 kind hkind hk x env cEnv).1 hkE
    have haEq := (constNatF_eval M trPred 0 arity harity ha x env cEnv).1 haE
    rcases (stdNatF_eval M trPred code hcode hc x env cEnv).1 hcodeE with ⟨cv, hcvE⟩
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
    have hlpR := (origSyntaxSymAtF_eval_nat origSymLpR M trPred (var 1) hvar1 hlp x _ cEnv
      lv hlvE).1 hlpE
    have hlGE : ChoraEvalTerm M (liftTerm 2 G) hlG x
        (choraPushEnv tw (choraPushEnv lw env)) = gv := by
      rw [eval_lift2 M G hlG tw lw x env hG, hGv]
    have hchR := (hchild (var 0) (liftTerm 2 G) hvar0 hlG hch x _ cEnv t1v ht1vE gv hlGE).1 hchE
    have hlcE : ChoraEvalTerm M (liftTerm 2 code) hlcode x
        (choraPushEnv tw (choraPushEnv lw env)) = baseObj M (M.natEmbed cv) := by
      rw [eval_lift2 M code hlcode tw lw x env hc, hcvE]
    have htailR := (origSyntaxBinTailF_eval_gen M trPred mid child ck hchild
      (var 1) (var 0) (liftTerm 2 code) (liftTerm 2 G) hvar1 hvar0 hlcode hlG htail x _ cEnv
      lv t1v cv hlvE ht1vE hlcE gv hlGE).1 htailE
    rcases hlpR with ⟨sl, hsl, hlvs⟩
    rcases htailR with ⟨mv, t2v, A, B, C, D, E, ⟨sm, hsm, hmvs⟩, hmem2, ⟨sr, hsr, hE⟩,
      hA, hB, hC, hD, hcv⟩
    have hAe : A = [sl] := origEncode_injective (hA.symm.trans hlvs)
    have hCe : C = [sm] := origEncode_injective (hC.symm.trans hmvs)
    have hEe : E = [sr] := hE
    subst hAe; subst hCe; subst hEe
    exact ⟨2, cv, 0, hkEq, hcvE, haEq, rfl, rfl, sl, sm, sr, t1v, t2v, B, D,
      hsl, hsm, hsr, hchR, hmem2, hB, hD, hcv⟩
  · rintro ⟨kv, cv, av, hkE, hcE, haE, rfl, rfl, sl, sm, sr, t1v, t2v, T1, T2,
      hsl, hsm, hsr, hm1, hm2, ht1, ht2, hcv⟩
    let lw : HigherObj M.Carrier := baseObj M (M.natEmbed (origEncode [sl]))
    let tw : HigherObj M.Carrier := baseObj M (M.natEmbed t1v)
    let envR : Fin (d + 2) → HigherObj M.Carrier :=
      choraPushEnv tw (choraPushEnv lw env)
    refine ⟨?_, ?_, ?_, lw, ?_⟩
    · exact (constNatF_eval M trPred 2 kind hkind hk x env cEnv).2 hkE
    · exact (constNatF_eval M trPred 0 arity harity ha x env cEnv).2 haE
    · exact (stdNatF_eval M trPred code hcode hc x env cEnv).2 ⟨cv, hcE⟩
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
      rw [andF_eval_canon M trPred _ _ hrestB hlp hrestC x _ cEnv]
      constructor
      · have hlvE : ChoraEvalTerm M (var 1) hvar1 x envR =
            baseObj M (M.natEmbed (origEncode [sl])) := by
          dsimp only [envR, lw, tw]
          rw [choraEvalTerm_var_succ_auto M _ x _ hvar1]
          exact choraEvalTerm_var_zero M _ x env _
        exact (origSyntaxSymAtF_eval_nat origSymLpR M trPred (var 1) hvar1 hlp x envR cEnv
          (origEncode [sl]) hlvE).2 ⟨sl, hsl, rfl⟩
      rw [andF_eval_canon M trPred _ _ hrestC hch htail x _ cEnv]
      constructor
      · have ht1vE : ChoraEvalTerm M (var 0) hvar0 x envR = baseObj M (M.natEmbed t1v) :=
          choraEvalTerm_var_zero M _ x _ hvar0
        have hlGE : ChoraEvalTerm M (liftTerm 2 G) hlG x envR = gv := by
          dsimp only [envR, lw, tw]
          rw [eval_lift2 M G hlG _ _ x env hG, hGv]
        exact (hchild (var 0) (liftTerm 2 G) hvar0 hlG hch x envR cEnv t1v ht1vE gv hlGE).2 hm1
      · have hlvE : ChoraEvalTerm M (var 1) hvar1 x envR =
            baseObj M (M.natEmbed (origEncode [sl])) := by
          dsimp only [envR, lw, tw]
          rw [choraEvalTerm_var_succ_auto M _ x _ hvar1]
          exact choraEvalTerm_var_zero M _ x env _
        have ht1vE : ChoraEvalTerm M (var 0) hvar0 x envR = baseObj M (M.natEmbed t1v) :=
          choraEvalTerm_var_zero M _ x _ hvar0
        have hlcE : ChoraEvalTerm M (liftTerm 2 code) hlcode x envR =
            baseObj M (M.natEmbed cv) := by
          dsimp only [envR, lw, tw]
          rw [eval_lift2 M code hlcode _ _ x env hc, hcE]
        have hlGE : ChoraEvalTerm M (liftTerm 2 G) hlG x envR = gv := by
          dsimp only [envR, lw, tw]
          rw [eval_lift2 M G hlG _ _ x env hG, hGv]
        exact (origSyntaxBinTailF_eval_gen M trPred mid child ck hchild
          (var 1) (var 0) (liftTerm 2 code) (liftTerm 2 G) hvar1 hvar0 hlcode hlG htail x envR cEnv
          (origEncode [sl]) t1v cv hlvE ht1vE hlcE gv hlGE).2
          ⟨origEncode [sm], t2v, [sl], T1, [sm], T2, [sr],
            ⟨sm, hsm, rfl⟩, hm2, ⟨sr, hsr, rfl⟩,
            rfl, ht1, rfl, ht2, hcv⟩

theorem origSyntaxInfixBodyF_eval_gen (M : UniverseModel.{u})
    (trPred : HigherObj M.Carrier → HigherObj M.Carrier → Prop) {d : ℕ}
    {R : ℕ → Prop} (mid : ChoraRel1.{u} R)
    (child : ChoraTerm → ChoraTerm → ChoraFormula) (ck : ℕ)
    (hchild : origSyntaxChildEval M trPred child ck)
    (kind code arity G : ChoraTerm) (hk : WellScopedChoraTerm d kind = true)
    (hc : WellScopedChoraTerm d code = true) (ha : WellScopedChoraTerm d arity = true)
    (hG : WellScopedChoraTerm d G = true)
    (h : WellScopedChora d 0 (origSyntaxInfixBodyF.{u} mid child kind code arity G) = true)
    (x : HigherObj M.Carrier) (env : Fin d → HigherObj M.Carrier)
    (cEnv : Fin 0 → MetaClass M.Carrier) (gv : HigherObj M.Carrier)
    (hGv : ChoraEvalTerm M G hG x env = gv) :
    ChoraEvalWith M trPred (origSyntaxInfixBodyF.{u} mid child kind code arity G) h x env cEnv ↔
      ∃ kv cv av : ℕ,
        ChoraEvalTerm M kind hk x env = baseObj M (M.natEmbed kv) ∧
        ChoraEvalTerm M code hc x env = baseObj M (M.natEmbed cv) ∧
        ChoraEvalTerm M arity ha x env = baseObj M (M.natEmbed av) ∧
        (kv = 2 ∧ av = 0 ∧
          ∃ sm t1v t2v : ℕ, ∃ T1 T2 : List ℕ,
            R sm ∧
            higherMem M (baseObj M (M.natEmbed (code3 ck t1v 0))) gv ∧
            higherMem M (baseObj M (M.natEmbed (code3 ck t2v 0))) gv ∧
            t1v = origEncode T1 ∧ t2v = origEncode T2 ∧
            cv = origEncode (T1 ++ [sm] ++ T2)) := by
  have hkind := wf_andF_left h
  have hrest := wf_andF_right h
  have harity := wf_andF_left hrest
  have hrest2 := wf_andF_right hrest
  have hcode := wf_andF_left hrest2
  have hex := wf_andF_right hrest2
  have hbody := wf_existsF_body hex
  have hstd0 := wf_andF_left hbody
  have hrestC := wf_andF_right hbody
  have hch := wf_andF_left hrestC
  have htail := wf_andF_right hrestC
  have hvar0 : WellScopedChoraTerm (d + 1) (var 0) = true :=
    wellScoped_var (d := d + 1) (by omega)
  have hlcode : WellScopedChoraTerm (d + 1) (liftTerm 1 code) = true := wellScoped_liftTerm 1 hc
  have hlG : WellScopedChoraTerm (d + 1) (liftTerm 1 G) = true := wellScoped_liftTerm 1 hG
  unfold origSyntaxInfixBodyF
  rw [andF_eval_canon M trPred _ _ h hkind hrest x env cEnv]
  rw [andF_eval_canon M trPred _ _ hrest harity hrest2 x env cEnv]
  rw [andF_eval_canon M trPred _ _ hrest2 hcode hex x env cEnv]
  rw [existsF_eval_canon M trPred _ hex hbody x env cEnv]
  constructor
  · rintro ⟨hkE, haE, hcodeE, tw, hbodyE⟩
    rw [andF_eval_canon M trPred _ _ hbody hstd0 hrestC x (choraPushEnv tw env) cEnv] at hbodyE
    rcases hbodyE with ⟨hstd0E, hrestCE⟩
    rw [andF_eval_canon M trPred _ _ hrestC hch htail x _ cEnv] at hrestCE
    rcases hrestCE with ⟨hchE, htailE⟩
    have hkEq := (constNatF_eval M trPred 2 kind hkind hk x env cEnv).1 hkE
    have haEq := (constNatF_eval M trPred 0 arity harity ha x env cEnv).1 haE
    rcases (stdNatF_eval M trPred code hcode hc x env cEnv).1 hcodeE with ⟨cv, hcvE⟩
    rcases (stdNatF_eval M trPred (var 0) hstd0 hvar0 x _ cEnv).1 hstd0E with ⟨t1v, ht1v⟩
    have hvar0e : ChoraEvalTerm M (var 0) hvar0 x (choraPushEnv tw env) = tw :=
      choraEvalTerm_var_zero M tw x env hvar0
    have ht1vE : ChoraEvalTerm M (var 0) hvar0 x (choraPushEnv tw env) =
        baseObj M (M.natEmbed t1v) := by
      rw [hvar0e]; rw [← hvar0e]; exact ht1v
    have hlGE : ChoraEvalTerm M (liftTerm 1 G) hlG x (choraPushEnv tw env) = gv := by
      rw [eval_lift1 M G hlG tw x env hG, hGv]
    have hchR := (hchild (var 0) (liftTerm 1 G) hvar0 hlG hch x _ cEnv t1v ht1vE gv hlGE).1 hchE
    have hlcE : ChoraEvalTerm M (liftTerm 1 code) hlcode x (choraPushEnv tw env) =
        baseObj M (M.natEmbed cv) := by
      rw [eval_lift1 M code hlcode tw x env hc, hcvE]
    have htailR := (origSyntaxInfixTailF_eval_gen M trPred mid child ck hchild
      (var 0) (liftTerm 1 code) (liftTerm 1 G) hvar0 hlcode hlG htail x _ cEnv
      t1v cv ht1vE hlcE gv hlGE).1 htailE
    rcases htailR with ⟨mv, t2v, B, C, D, ⟨sm, hsm, hmvs⟩, hmem2, hB, hC, hD, hcv⟩
    have hCe : C = [sm] := origEncode_injective (hC.symm.trans hmvs)
    subst hCe
    exact ⟨2, cv, 0, hkEq, hcvE, haEq, rfl, rfl, sm, t1v, t2v, B, D,
      hsm, hchR, hmem2, hB, hD, hcv⟩
  · rintro ⟨kv, cv, av, hkE, hcE, haE, rfl, rfl, sm, t1v, t2v, T1, T2,
      hsm, hm1, hm2, ht1, ht2, hcv⟩
    let tw : HigherObj M.Carrier := baseObj M (M.natEmbed t1v)
    let envR : Fin (d + 1) → HigherObj M.Carrier := choraPushEnv tw env
    refine ⟨?_, ?_, ?_, tw, ?_⟩
    · exact (constNatF_eval M trPred 2 kind hkind hk x env cEnv).2 hkE
    · exact (constNatF_eval M trPred 0 arity harity ha x env cEnv).2 haE
    · exact (stdNatF_eval M trPred code hcode hc x env cEnv).2 ⟨cv, hcE⟩
    · rw [andF_eval_canon M trPred _ _ hbody hstd0 hrestC x envR cEnv]
      constructor
      · exact (stdNatF_eval M trPred (var 0) hstd0 hvar0 x envR cEnv).2
          ⟨t1v, choraEvalTerm_var_zero M _ x env hvar0⟩
      rw [andF_eval_canon M trPred _ _ hrestC hch htail x envR cEnv]
      constructor
      · have ht1vE : ChoraEvalTerm M (var 0) hvar0 x envR = baseObj M (M.natEmbed t1v) :=
          choraEvalTerm_var_zero M _ x env hvar0
        have hlGE : ChoraEvalTerm M (liftTerm 1 G) hlG x envR = gv := by
          dsimp only [envR, tw]; rw [eval_lift1 M G hlG _ x env hG, hGv]
        exact (hchild (var 0) (liftTerm 1 G) hvar0 hlG hch x envR cEnv t1v ht1vE gv hlGE).2 hm1
      · have ht1vE : ChoraEvalTerm M (var 0) hvar0 x envR = baseObj M (M.natEmbed t1v) :=
          choraEvalTerm_var_zero M _ x env hvar0
        have hlcE : ChoraEvalTerm M (liftTerm 1 code) hlcode x envR =
            baseObj M (M.natEmbed cv) := by
          dsimp only [envR, tw]; rw [eval_lift1 M code hlcode _ x env hc, hcE]
        have hlGE : ChoraEvalTerm M (liftTerm 1 G) hlG x envR = gv := by
          dsimp only [envR, tw]; rw [eval_lift1 M G hlG _ x env hG, hGv]
        exact (origSyntaxInfixTailF_eval_gen M trPred mid child ck hchild
          (var 0) (liftTerm 1 code) (liftTerm 1 G) hvar0 hlcode hlG htail x envR cEnv
          t1v cv ht1vE hlcE gv hlGE).2
          ⟨origEncode [sm], t2v, T1, [sm], T2,
            ⟨sm, hsm, rfl⟩, hm2, ht1, rfl, ht2, hcv⟩

theorem origSyntaxExBodyF_eval_gen (M : UniverseModel.{u})
    (trPred : HigherObj M.Carrier → HigherObj M.Carrier → Prop) {d : ℕ}
    (kind code arity G : ChoraTerm) (hk : WellScopedChoraTerm d kind = true)
    (hc : WellScopedChoraTerm d code = true) (ha : WellScopedChoraTerm d arity = true)
    (hG : WellScopedChoraTerm d G = true)
    (h : WellScopedChora d 0 (origSyntaxExBodyF.{u} kind code arity G) = true)
    (x : HigherObj M.Carrier) (env : Fin d → HigherObj M.Carrier)
    (cEnv : Fin 0 → MetaClass M.Carrier) (gv : HigherObj M.Carrier)
    (hGv : ChoraEvalTerm M G hG x env = gv) :
    ChoraEvalWith M trPred (origSyntaxExBodyF.{u} kind code arity G) h x env cEnv ↔
      ∃ kv cv av : ℕ,
        ChoraEvalTerm M kind hk x env = baseObj M (M.natEmbed kv) ∧
        ChoraEvalTerm M code hc x env = baseObj M (M.natEmbed cv) ∧
        ChoraEvalTerm M arity ha x env = baseObj M (M.natEmbed av) ∧
        (kv = 2 ∧ av = 0 ∧
          ∃ se sv sl sr Pv : ℕ, ∃ C : List ℕ,
            OrigSymExPred se ∧ (∃ iv : ℕ, OrigSymVarPred iv sv) ∧
            OrigSymLpPred sl ∧ OrigSymRpPred sr ∧
            higherMem M (baseObj M (M.natEmbed (code3 2 Pv 0))) gv ∧
            Pv = origEncode C ∧ cv = origEncode ([se] ++ [sv] ++ [sl] ++ C ++ [sr])) := by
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
  have hexs := wf_andF_left hrestB
  have hrestC := wf_andF_right hrestB
  have hany := wf_andF_left hrestC
  have htail := wf_andF_right hrestC
  have hvar1 : WellScopedChoraTerm (d + 2) (var 1) = true :=
    wellScoped_var (d := d + 2) (k := 1) (by omega)
  have hvar0 : WellScopedChoraTerm (d + 2) (var 0) = true :=
    wellScoped_var (d := d + 2) (by omega)
  have hlcode : WellScopedChoraTerm (d + 2) (liftTerm 2 code) = true := wellScoped_liftTerm 2 hc
  have hlG : WellScopedChoraTerm (d + 2) (liftTerm 2 G) = true := wellScoped_liftTerm 2 hG
  unfold origSyntaxExBodyF
  rw [andF_eval_canon M trPred _ _ h hkind hrest x env cEnv]
  rw [andF_eval_canon M trPred _ _ hrest harity hrest2 x env cEnv]
  rw [andF_eval_canon M trPred _ _ hrest2 hcode hex x env cEnv]
  rw [existsF_eval_canon M trPred _ hex hex1 x env cEnv]
  constructor
  · rintro ⟨hkE, haE, hcodeE, exw, hbodyE⟩
    rw [existsF_eval_canon M trPred _ hex1 hbody x (choraPushEnv exw env) cEnv] at hbodyE
    rcases hbodyE with ⟨varw, hbodyE⟩
    rw [andF_eval_canon M trPred _ _ hbody hstd1 hrestA x
      (choraPushEnv varw (choraPushEnv exw env)) cEnv] at hbodyE
    rcases hbodyE with ⟨hstd1E, hrestAE⟩
    rw [andF_eval_canon M trPred _ _ hrestA hstd0 hrestB x _ cEnv] at hrestAE
    rcases hrestAE with ⟨hstd0E, hrestBE⟩
    rw [andF_eval_canon M trPred _ _ hrestB hexs hrestC x _ cEnv] at hrestBE
    rcases hrestBE with ⟨hexsE, hrestCE⟩
    rw [andF_eval_canon M trPred _ _ hrestC hany htail x _ cEnv] at hrestCE
    rcases hrestCE with ⟨hanyE, htailE⟩
    have hkEq := (constNatF_eval M trPred 2 kind hkind hk x env cEnv).1 hkE
    have haEq := (constNatF_eval M trPred 0 arity harity ha x env cEnv).1 haE
    rcases (stdNatF_eval M trPred code hcode hc x env cEnv).1 hcodeE with ⟨cv, hcvE⟩
    rcases (stdNatF_eval M trPred (var 1) hstd1 hvar1 x _ cEnv).1 hstd1E with ⟨exv, hexv⟩
    rcases (stdNatF_eval M trPred (var 0) hstd0 hvar0 x _ cEnv).1 hstd0E with ⟨varv, hvarv⟩
    have hvar1e : ChoraEvalTerm M (var 1) hvar1 x
        (choraPushEnv varw (choraPushEnv exw env)) = exw := by
      rw [choraEvalTerm_var_succ_auto M varw x (choraPushEnv exw env) hvar1]
      exact choraEvalTerm_var_zero M exw x env _
    have hvar0e : ChoraEvalTerm M (var 0) hvar0 x
        (choraPushEnv varw (choraPushEnv exw env)) = varw :=
      choraEvalTerm_var_zero M varw x (choraPushEnv exw env) hvar0
    have hexwEq : exw = baseObj M (M.natEmbed exv) := by rw [← hvar1e]; exact hexv
    have hvarwEq : varw = baseObj M (M.natEmbed varv) := by rw [← hvar0e]; exact hvarv
    have hexvE : ChoraEvalTerm M (var 1) hvar1 x
        (choraPushEnv varw (choraPushEnv exw env)) = baseObj M (M.natEmbed exv) := by
      rw [hvar1e]; exact hexwEq
    have hvarvE : ChoraEvalTerm M (var 0) hvar0 x
        (choraPushEnv varw (choraPushEnv exw env)) = baseObj M (M.natEmbed varv) := by
      rw [hvar0e]; exact hvarwEq
    have hexR := (origSyntaxSymAtF_eval_nat origSymExR M trPred (var 1) hvar1 hexs x _ cEnv
      exv hexvE).1 hexsE
    have hanyR := (origSyntaxAnyVarF_eval_nat M trPred (var 0) hvar0 hany x _ cEnv
      varv hvarvE).1 hanyE
    have hlGE : ChoraEvalTerm M (liftTerm 2 G) hlG x
        (choraPushEnv varw (choraPushEnv exw env)) = gv := by
      rw [eval_lift2 M G hlG varw exw x env hG, hGv]
    have hlcE : ChoraEvalTerm M (liftTerm 2 code) hlcode x
        (choraPushEnv varw (choraPushEnv exw env)) = baseObj M (M.natEmbed cv) := by
      rw [eval_lift2 M code hlcode varw exw x env hc, hcvE]
    have htailR := (origSyntaxExTailF_eval_gen M trPred (var 1) (var 0)
      (liftTerm 2 code) (liftTerm 2 G) hvar1 hvar0 hlcode hlG htail x _ cEnv
      exv varv cv hexvE hvarvE hlcE gv hlGE).1 htailE
    rcases hexR with ⟨se, hse, hexse⟩
    rcases hanyR with ⟨iv, sv, hsv, hvarvsv⟩
    rcases htailR with ⟨lpv, Pv, A, B, C, D, E, ⟨sl, hsl, hlpvsl⟩, hPmem,
      ⟨sr, hsr, hEsr⟩, hA, hB, hC, hD, hcv⟩
    have hAe : A = [se] := origEncode_injective (hA.symm.trans hexse)
    have hBe : B = [sv] := origEncode_injective (hB.symm.trans hvarvsv)
    have hCe : C = [sl] := origEncode_injective (hC.symm.trans hlpvsl)
    have hEe : E = [sr] := hEsr
    subst hAe; subst hBe; subst hCe; subst hEe
    exact ⟨2, cv, 0, hkEq, hcvE, haEq, rfl, rfl, se, sv, sl, sr, Pv, D,
      hse, ⟨iv, hsv⟩, hsl, hsr, hPmem, hD, hcv⟩
  · rintro ⟨kv, cv, av, hkE, hcE, haE, rfl, rfl, se, sv, sl, sr, Pv, C,
      hse, ⟨iv₁, hsv⟩, hsl, hsr, hPmem, hPvC, hcv⟩
    let exw : HigherObj M.Carrier := baseObj M (M.natEmbed (origEncode [se]))
    let varw : HigherObj M.Carrier := baseObj M (M.natEmbed (origEncode [sv]))
    let envR : Fin (d + 2) → HigherObj M.Carrier :=
      choraPushEnv varw (choraPushEnv exw env)
    refine ⟨?_, ?_, ?_, exw, ?_⟩
    · exact (constNatF_eval M trPred 2 kind hkind hk x env cEnv).2 hkE
    · exact (constNatF_eval M trPred 0 arity harity ha x env cEnv).2 haE
    · exact (stdNatF_eval M trPred code hcode hc x env cEnv).2 ⟨cv, hcE⟩
    · rw [existsF_eval_canon M trPred _ hex1 hbody x (choraPushEnv exw env) cEnv]
      refine ⟨varw, ?_⟩
      rw [andF_eval_canon M trPred _ _ hbody hstd1 hrestA x _ cEnv]
      constructor
      · exact (stdNatF_eval M trPred (var 1) hstd1 hvar1 x _ cEnv).2 ⟨origEncode [se], by
          dsimp only [envR, exw, varw]
          rw [choraEvalTerm_var_succ_auto M _ x _ hvar1]
          exact choraEvalTerm_var_zero M _ x env _⟩
      rw [andF_eval_canon M trPred _ _ hrestA hstd0 hrestB x _ cEnv]
      constructor
      · exact (stdNatF_eval M trPred (var 0) hstd0 hvar0 x _ cEnv).2
          ⟨origEncode [sv], choraEvalTerm_var_zero M _ x _ hvar0⟩
      rw [andF_eval_canon M trPred _ _ hrestB hexs hrestC x _ cEnv]
      constructor
      · have hexvE : ChoraEvalTerm M (var 1) hvar1 x envR =
            baseObj M (M.natEmbed (origEncode [se])) := by
          dsimp only [envR, exw, varw]
          rw [choraEvalTerm_var_succ_auto M _ x _ hvar1]
          exact choraEvalTerm_var_zero M _ x env _
        exact (origSyntaxSymAtF_eval_nat origSymExR M trPred (var 1) hvar1 hexs x envR cEnv
          (origEncode [se]) hexvE).2 ⟨se, hse, rfl⟩
      rw [andF_eval_canon M trPred _ _ hrestC hany htail x _ cEnv]
      constructor
      · have hvarvE : ChoraEvalTerm M (var 0) hvar0 x envR =
            baseObj M (M.natEmbed (origEncode [sv])) :=
          choraEvalTerm_var_zero M _ x _ hvar0
        exact (origSyntaxAnyVarF_eval_nat M trPred (var 0) hvar0 hany x envR cEnv
          (origEncode [sv]) hvarvE).2 ⟨iv₁, sv, hsv, rfl⟩
      · have hexvE : ChoraEvalTerm M (var 1) hvar1 x envR =
            baseObj M (M.natEmbed (origEncode [se])) := by
          dsimp only [envR, exw, varw]
          rw [choraEvalTerm_var_succ_auto M _ x _ hvar1]
          exact choraEvalTerm_var_zero M _ x env _
        have hvarvE : ChoraEvalTerm M (var 0) hvar0 x envR =
            baseObj M (M.natEmbed (origEncode [sv])) :=
          choraEvalTerm_var_zero M _ x _ hvar0
        have hlcE : ChoraEvalTerm M (liftTerm 2 code) hlcode x envR =
            baseObj M (M.natEmbed cv) := by
          dsimp only [envR, exw, varw]
          rw [eval_lift2 M code hlcode _ _ x env hc, hcE]
        have hlGE : ChoraEvalTerm M (liftTerm 2 G) hlG x envR = gv := by
          dsimp only [envR, exw, varw]
          rw [eval_lift2 M G hlG _ _ x env hG, hGv]
        exact (origSyntaxExTailF_eval_gen M trPred (var 1) (var 0)
          (liftTerm 2 code) (liftTerm 2 G) hvar1 hvar0 hlcode hlG htail x envR cEnv
          (origEncode [se]) (origEncode [sv]) cv hexvE hvarvE hlcE gv hlGE).2
          ⟨origEncode [sl], Pv, [se], [sv], [sl], C, [sr],
            ⟨sl, hsl, rfl⟩, hPmem, ⟨sr, hsr, rfl⟩, rfl, rfl, rfl, hPvC, hcv⟩
