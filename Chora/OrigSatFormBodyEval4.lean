/-
Copyright (c) 2026 Project Chora. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Project Chora
-/
module
public import Chora.OrigSatFormBodyEval3
/-!
# Semantic evaluation of the negation clause extension and the remaining code shapes

Continues `OrigSatFormBodyEval3` with the guarded code-shape evaluations for
negation, existential quantification and relation application.
-/
set_option linter.style.longLine false
set_option linter.unusedSimpArgs false
set_option linter.style.multiGoal false
set_option linter.style.numericProjections false
set_option linter.longDeclaration false
set_option linter.unusedVariables false
@[expose] public section

universe u

theorem origSatFormNegExtraF_eval (M : UniverseModel.{u})
    (trPred : HigherObj M.Carrier → HigherObj M.Carrier → Prop) {cd : ℕ}
    (useTheta : Bool) (A B C D E F : HigherObj M.Carrier) (dv fv : ℕ)
    (hD : D = baseObj M (M.natEmbed dv))
    (hF : F = baseObj M (M.natEmbed fv))
    (h : WellScopedChora 6 cd (origSatFormNegExtraF.{u} useTheta (var 5) (var 4) (var 3) (var 2) (var 1) (var 0)) = true)
    (x : HigherObj M.Carrier) (cEnv : Fin cd → MetaClass M.Carrier) :
    ChoraEvalWith M trPred (origSatFormNegExtraF.{u} useTheta (var 5) (var 4) (var 3) (var 2) (var 1) (var 0)) h x
        (origRuleEnv A B C D E F Fin.elim0) cEnv ↔
      FormSyntaxChildCode useTheta 2 dv ∧
        FormNegCode OrigSymNegPred OrigSymLpPred OrigSymRpPred dv fv := by
  have hvar2 : WellScopedChoraTerm 6 (var 2) = true := wellScoped_var (d := 6) (k := 2) (by omega)
  have hvar0 : WellScopedChoraTerm 6 (var 0) = true := wellScoped_var (d := 6) (by omega)
  have hdv : ChoraEvalTerm M (var 2) hvar2 x (origRuleEnv A B C D E F Fin.elim0) =
      baseObj M (M.natEmbed dv) := by
    rw [formEval_var2_ruleEnv]; exact hD
  have hfv : ChoraEvalTerm M (var 0) hvar0 x (origRuleEnv A B C D E F Fin.elim0) =
      baseObj M (M.natEmbed fv) := by
    rw [formEval_var0_ruleEnv]; exact hF
  unfold origSatFormNegExtraF at h ⊢
  have hleft := wf_andF_left h
  have hright := wf_andF_right h
  rw [andF_eval_canon M trPred _ _ h hleft hright x (origRuleEnv A B C D E F Fin.elim0) cEnv]
  constructor
  · rintro ⟨hch, hneg⟩
    exact ⟨(formSyntaxChildF_eval M trPred useTheta 2 (var 2) hvar2 hleft x _ cEnv dv hdv).1 hch,
      (formCodeWrapSymF_eval origSymNegR origSymLpR origSymRpR M trPred (var 2) (var 0)
        hvar2 hvar0 hright x _ cEnv dv fv hdv hfv).1 hneg⟩
  · rintro ⟨hch, hneg⟩
    constructor
    · exact (formSyntaxChildF_eval M trPred useTheta 2 (var 2) hvar2 hleft x _ cEnv dv hdv).2 hch
    exact (formCodeWrapSymF_eval origSymNegR origSymLpR origSymRpR M trPred (var 2) (var 0)
      hvar2 hvar0 hright x _ cEnv dv fv hdv hfv).2 hneg

private theorem origEncode_singleton_inj {x : ℕ} {A : List ℕ}
    (h : origEncode [x] = origEncode A) : A = [x] := (origEncode_injective h).symm

private theorem formCodeSymAt_eval {R : ℕ → Prop} (r : ChoraRel1.{u} R) (M : UniverseModel.{u})
    (trPred : HigherObj M.Carrier → HigherObj M.Carrier → Prop) {d cd : ℕ} (c : ChoraTerm)
    (hc : WellScopedChoraTerm d c = true)
    (h : WellScopedChora d cd (origSyntaxSymAtF.{u} r c) = true)
    (x : HigherObj M.Carrier) (env : Fin d → HigherObj M.Carrier)
    (cEnv : Fin cd → MetaClass M.Carrier) (cv : ℕ)
    (hce : ChoraEvalTerm M c hc x env = baseObj M (M.natEmbed cv)) :
    ChoraEvalWith M trPred (origSyntaxSymAtF.{u} r c) h x env cEnv ↔
      FormSymCode R cv := by
  rw [choraEvalWith_cd_drop M trPred _ (origSyntaxSymAtF_wellScoped r hc) h x env cEnv]
  exact origSyntaxSymAtF_eval_nat r M trPred c hc (origSyntaxSymAtF_wellScoped r hc) x env
    Fin.elim0 cv hce

private theorem formCodeExF_eval (M : UniverseModel.{u})
    (trPred : HigherObj M.Carrier → HigherObj M.Carrier → Prop) {d cd : ℕ}
    (i pCode code : ChoraTerm)
    (hi : WellScopedChoraTerm d i = true) (hp : WellScopedChoraTerm d pCode = true)
    (hc : WellScopedChoraTerm d code = true)
    (h : WellScopedChora d cd (origCodeExF.{u} i pCode code) = true)
    (x : HigherObj M.Carrier) (env : Fin d → HigherObj M.Carrier)
    (cEnv : Fin cd → MetaClass M.Carrier) (iv pv cv : ℕ)
    (hie : ChoraEvalTerm M i hi x env = baseObj M (M.natEmbed iv))
    (hpe : ChoraEvalTerm M pCode hp x env = baseObj M (M.natEmbed pv))
    (hce : ChoraEvalTerm M code hc x env = baseObj M (M.natEmbed cv)) :
    ChoraEvalWith M trPred (origCodeExF.{u} i pCode code) h x env cEnv ↔
      FormExCode OrigSymExPred OrigSymLpPred OrigSymRpPred OrigSymVarPred iv pv cv := by
  have h0 := origCodeExF_wellScoped hi hp hc
  rw [choraEvalWith_cd_drop M trPred _ h0 h x env cEnv]
  unfold origCodeExF origCodeExHeadF origCodeExHeadVarF at h0 ⊢
  have hb := wf_existsF_body h0
  have hb2 := wf_existsF_body hb
  have hstd1W := wf_andF_left hb2
  have hr1 := wf_andF_right hb2
  have hstd0W := wf_andF_left hr1
  have hr2 := wf_andF_right hr1
  have hheadW := wf_andF_left hr2
  have hr3 := wf_andF_right hr2
  have hrpW := wf_andF_left hr3
  have hcatW := wf_andF_right hr3
  have hvar1 : WellScopedChoraTerm (d + 2) (var 1) = true :=
    wellScoped_var (d := d + 2) (k := 1) (by omega)
  have hvar0 : WellScopedChoraTerm (d + 2) (var 0) = true :=
    wellScoped_var (d := d + 2) (by omega)
  have hl2p : WellScopedChoraTerm (d + 2) (liftTerm 2 pCode) = true := wellScoped_liftTerm 2 hp
  have hl2c : WellScopedChoraTerm (d + 2) (liftTerm 2 code) = true := wellScoped_liftTerm 2 hc
  rw [existsF_eval_canon M trPred _ h0 hb x env Fin.elim0]
  constructor
  · rintro ⟨y1, hy1⟩
    rw [existsF_eval_canon M trPred _ hb hb2 x (choraPushEnv y1 env) Fin.elim0] at hy1
    rcases hy1 with ⟨y0, hy0⟩
    let env2 : Fin (d + 2) → HigherObj M.Carrier := choraPushEnv y0 (choraPushEnv y1 env)
    have henv2 : env2 = choraPushEnv y0 (choraPushEnv y1 env) := rfl
    rw [← henv2] at hy0
    rw [andF_eval_canon M trPred _ _ hb2 hstd1W hr1 x env2 Fin.elim0] at hy0
    rcases hy0 with ⟨hstd1E, hr1E⟩
    rw [andF_eval_canon M trPred _ _ hr1 hstd0W hr2 x env2 Fin.elim0] at hr1E
    rcases hr1E with ⟨hstd0E, hr2E⟩
    rw [andF_eval_canon M trPred _ _ hr2 hheadW hr3 x env2 Fin.elim0] at hr2E
    rcases hr2E with ⟨hheadE, hr3E⟩
    rw [andF_eval_canon M trPred _ _ hr3 hrpW hcatW x env2 Fin.elim0] at hr3E
    rcases hr3E with ⟨hrpE, hcatE⟩
    have hvar1e2 : ChoraEvalTerm M (var 1) hvar1 x env2 = y1 := by
      dsimp only [env2]
      rw [choraEvalTerm_var_succ_auto M y0 x (choraPushEnv y1 env) hvar1]
      exact choraEvalTerm_var_zero M y1 x env _
    have hvar0e2 : ChoraEvalTerm M (var 0) hvar0 x env2 = y0 :=
      choraEvalTerm_var_zero M y0 x _ hvar0
    rcases (stdNatF_eval M trPred (var 1) hstd1W hvar1 x env2 Fin.elim0).1 hstd1E with
      ⟨n1, hn1⟩
    have hy1n : y1 = baseObj M (M.natEmbed n1) := by rw [← hvar1e2]; exact hn1
    rcases (stdNatF_eval M trPred (var 0) hstd0W hvar0 x env2 Fin.elim0).1 hstd0E with
      ⟨n0, hn0⟩
    have hy0n : y0 = baseObj M (M.natEmbed n0) := by rw [← hvar0e2]; exact hn0
    have hhb := wf_existsF_body hheadW
    have hhstdW := wf_andF_left hhb
    have hhr := wf_andF_right hhb
    have hhsymW := wf_andF_left hhr
    have hhtailW := wf_andF_right hhr
    rw [existsF_eval_canon M trPred _ hheadW hhb x env2 Fin.elim0] at hheadE
    rcases hheadE with ⟨w, hw0⟩
    let env3 : Fin (d + 3) → HigherObj M.Carrier := choraPushEnv w env2
    have henv3 : env3 = choraPushEnv w env2 := rfl
    rw [← henv3] at hw0
    rw [andF_eval_canon M trPred _ _ hhb hhstdW hhr x env3 Fin.elim0] at hw0
    rcases hw0 with ⟨hwstdE, hwrE⟩
    rw [andF_eval_canon M trPred _ _ hhr hhsymW hhtailW x env3 Fin.elim0] at hwrE
    rcases hwrE with ⟨hwsymE, hwtailE⟩
    have hvar0_3 : WellScopedChoraTerm (d + 3) (var 0) = true :=
      wellScoped_var (d := d + 3) (by omega)
    have hvar0e3 : ChoraEvalTerm M (var 0) hvar0_3 x env3 = w :=
      choraEvalTerm_var_zero M w x _ hvar0_3
    rcases (stdNatF_eval M trPred (var 0) hhstdW hvar0_3 x env3 Fin.elim0).1 hwstdE with
      ⟨nw, hnw⟩
    have hwEq : w = baseObj M (M.natEmbed nw) := by rw [← hvar0e3]; exact hnw
    have hl2i : WellScopedChoraTerm (d + 2) (liftTerm 2 i) = true :=
      wellScoped_liftTerm 2 hi
    have hli : WellScopedChoraTerm (d + 3) (liftTerm 1 (liftTerm 2 i)) = true :=
      wellScoped_liftTerm 1 hl2i
    have hlie : ChoraEvalTerm M (liftTerm 1 (liftTerm 2 i)) hli x env3 = baseObj M (M.natEmbed iv) := by
      rw [eval_lift1 M (liftTerm 2 i) hli w x env2 hl2i]
      dsimp only [env2]
      rw [eval_lift2 M i hl2i y0 y1 x env hi, hie]
    have hsv := (origSyntaxSymIdxF_eval_nat origSymVarR M trPred (liftTerm 1 (liftTerm 2 i))
      (var 0) hli hvar0_3 hhsymW x env3 Fin.elim0 iv nw hlie
      (by rw [hvar0e3]; exact hwEq)).1 hwsymE
    rcases hsv with ⟨sv, hsvR, hsvv⟩
    have hvb := wf_existsF_body hhtailW
    have hvb2 := wf_existsF_body hvb
    have hvstd1W := wf_andF_left hvb2
    have hvr1 := wf_andF_right hvb2
    have hvstd0W := wf_andF_left hvr1
    have hvr2 := wf_andF_right hvr1
    have hvsym1W := wf_andF_left hvr2
    have hvr3 := wf_andF_right hvr2
    have hvsym2W := wf_andF_left hvr3
    have hvcatW := wf_andF_right hvr3
    rw [existsF_eval_canon M trPred _ hhtailW hvb x env3 Fin.elim0] at hwtailE
    rcases hwtailE with ⟨a1, ha1⟩
    rw [existsF_eval_canon M trPred _ hvb hvb2 x (choraPushEnv a1 env3) Fin.elim0] at ha1
    rcases ha1 with ⟨a0, ha0⟩
    let env5 : Fin (d + 5) → HigherObj M.Carrier := choraPushEnv a0 (choraPushEnv a1 env3)
    have henv5 : env5 = choraPushEnv a0 (choraPushEnv a1 env3) := rfl
    rw [← henv5] at ha0
    rw [andF_eval_canon M trPred _ _ hvb2 hvstd1W hvr1 x env5 Fin.elim0] at ha0
    rcases ha0 with ⟨hva1E, hvr1E⟩
    rw [andF_eval_canon M trPred _ _ hvr1 hvstd0W hvr2 x env5 Fin.elim0] at hvr1E
    rcases hvr1E with ⟨hva0E, hvr2E⟩
    rw [andF_eval_canon M trPred _ _ hvr2 hvsym1W hvr3 x env5 Fin.elim0] at hvr2E
    rcases hvr2E with ⟨hvsym1E, hvr3E⟩
    rw [andF_eval_canon M trPred _ _ hvr3 hvsym2W hvcatW x env5 Fin.elim0] at hvr3E
    rcases hvr3E with ⟨hvsym2E, hvcatE⟩
    have hvar1_5 : WellScopedChoraTerm (d + 5) (var 1) = true :=
      wellScoped_var (d := d + 5) (k := 1) (by omega)
    have hvar0_5 : WellScopedChoraTerm (d + 5) (var 0) = true :=
      wellScoped_var (d := d + 5) (by omega)
    have ha1e : ChoraEvalTerm M (var 1) hvar1_5 x env5 = a1 := by
      dsimp only [env5]
      rw [choraEvalTerm_var_succ_auto M a0 x (choraPushEnv a1 env3) hvar1_5]
      exact choraEvalTerm_var_zero M a1 x env3 _
    have ha0e : ChoraEvalTerm M (var 0) hvar0_5 x env5 = a0 :=
      choraEvalTerm_var_zero M a0 x _ hvar0_5
    rcases (stdNatF_eval M trPred (var 1) hvstd1W hvar1_5 x env5 Fin.elim0).1 hva1E with
      ⟨na1, hna1⟩
    have ha1Eq : a1 = baseObj M (M.natEmbed na1) := by rw [← ha1e]; exact hna1
    rcases (stdNatF_eval M trPred (var 0) hvstd0W hvar0_5 x env5 Fin.elim0).1 hva0E with
      ⟨na0, hna0⟩
    have ha0Eq : a0 = baseObj M (M.natEmbed na0) := by rw [← ha0e]; exact hna0
    have hsex := (formCodeSymAt_eval origSymExR M trPred (var 1) hvar1_5 hvsym1W x env5 Fin.elim0
      na1 (by rw [ha1e]; exact ha1Eq)).1 hvsym1E
    rcases hsex with ⟨sex, hsexR, hsexv⟩
    have hslp := (formCodeSymAt_eval origSymLpR M trPred (var 0) hvar0_5 hvsym2W x env5 Fin.elim0
      na0 (by rw [ha0e]; exact ha0Eq)).1 hvsym2E
    rcases hslp with ⟨slp, hslpR, hslpv⟩
    have hbterm : WellScopedChoraTerm (d + 5) (liftTerm 2 (var 0)) = true :=
      wellScoped_liftTerm 2 hvar0_3
    have hhead1 : WellScopedChoraTerm (d + 3) (liftTerm 1 (var 1)) = true :=
      wellScoped_liftTerm 1 hvar1
    have hresterm : WellScopedChoraTerm (d + 5) (liftTerm 2 (liftTerm 1 (var 1))) = true :=
      wellScoped_liftTerm 2 hhead1
    have hbE : ChoraEvalTerm M (liftTerm 2 (var 0)) hbterm x env5 = baseObj M (M.natEmbed nw) := by
      rw [eval_lift2 M (var 0) hbterm a0 a1 x env3 hvar0_3]
      rw [hvar0e3]; exact hwEq
    have hresE : ChoraEvalTerm M (liftTerm 2 (liftTerm 1 (var 1))) hresterm x env5 =
        baseObj M (M.natEmbed n1) := by
      rw [eval_lift2 M (liftTerm 1 (var 1)) hresterm a0 a1 x env3 hhead1]
      rw [eval_lift1 M (var 1) hhead1 w x env2 hvar1]
      exact hvar1e2.symm.trans hy1n
    have hcatv := (origSeqConcat3F_eval_nat M trPred (var 1) (liftTerm 2 (var 0)) (var 0)
      (liftTerm 2 (liftTerm 1 (var 1))) hvar1_5 hbterm hvar0_5 hresterm hvcatW x env5 Fin.elim0
      na1 nw na0 n1 (by rw [ha1e]; exact ha1Eq) hbE (by rw [ha0e]; exact ha0Eq) hresE).1 hvcatE
    rcases hcatv with ⟨A1, B1, C1, hA1, hB1, hC1, hres⟩
    have hA1' : A1 = [sex] := origEncode_singleton_inj (hsexv.symm.trans hA1)
    have hB1' : B1 = [sv] := origEncode_singleton_inj (hsvv.symm.trans hB1)
    have hC1' : C1 = [slp] := origEncode_singleton_inj (hslpv.symm.trans hC1)
    rw [hA1', hB1', hC1'] at hres
    have hn1eq : n1 = origEncode ([sex] ++ [sv] ++ [slp]) := hres
    have hsrp := (formCodeSymAt_eval origSymRpR M trPred (var 0) hvar0 hrpW x env2 Fin.elim0
      n0 (by rw [hvar0e2]; exact hy0n)).1 hrpE
    rcases hsrp with ⟨srp, hsrpR, hsrpv⟩
    have hpE : ChoraEvalTerm M (liftTerm 2 pCode) hl2p x env2 = baseObj M (M.natEmbed pv) := by
      rw [eval_lift2 M pCode hl2p y0 y1 x env hp, hpe]
    have hcE : ChoraEvalTerm M (liftTerm 2 code) hl2c x env2 = baseObj M (M.natEmbed cv) := by
      rw [eval_lift2 M code hl2c y0 y1 x env hc, hce]
    have hcat2 := (origSeqConcat3F_eval_nat M trPred (var 1) (liftTerm 2 pCode) (var 0)
      (liftTerm 2 code) hvar1 hl2p hvar0 hl2c hcatW x env2 Fin.elim0 n1 pv n0 cv
      (by rw [hvar1e2]; exact hy1n) hpE (by rw [hvar0e2]; exact hy0n) hcE).1 hcatE
    rcases hcat2 with ⟨A2, P, C2, hA2, hP2, hC2, hcv⟩
    have hA2' : A2 = [sex] ++ [sv] ++ [slp] :=
      (origEncode_injective (hn1eq.symm.trans hA2)).symm
    have hC2' : C2 = [srp] := origEncode_singleton_inj (hsrpv.symm.trans hC2)
    subst hA2'; subst hC2'
    exact ⟨sex, sv, slp, srp, hsexR, hslpR, hsrpR, hsvR, P, hP2, hcv⟩
  · rintro ⟨sex, sv, slp, srp, hsexR, hslpR, hsrpR, hsvR, P, hP2, hcv⟩
    let y1 : HigherObj M.Carrier := baseObj M (M.natEmbed (origEncode ([sex] ++ [sv] ++ [slp])))
    let y0 : HigherObj M.Carrier := baseObj M (M.natEmbed (origEncode [srp]))
    let w : HigherObj M.Carrier := baseObj M (M.natEmbed (origEncode [sv]))
    let a1 : HigherObj M.Carrier := baseObj M (M.natEmbed (origEncode [sex]))
    let a0 : HigherObj M.Carrier := baseObj M (M.natEmbed (origEncode [slp]))
    refine ⟨y1, ?_⟩
    rw [existsF_eval_canon M trPred _ hb hb2 x (choraPushEnv y1 env) Fin.elim0]
    refine ⟨y0, ?_⟩
    let env2 : Fin (d + 2) → HigherObj M.Carrier := choraPushEnv y0 (choraPushEnv y1 env)
    have henv2 : env2 = choraPushEnv y0 (choraPushEnv y1 env) := rfl
    have hvar1e2 : ChoraEvalTerm M (var 1) hvar1 x env2 = y1 := by
      dsimp only [env2]
      rw [choraEvalTerm_var_succ_auto M y0 x (choraPushEnv y1 env) hvar1]
      exact choraEvalTerm_var_zero M y1 x env _
    have hvar0e2 : ChoraEvalTerm M (var 0) hvar0 x env2 = y0 :=
      choraEvalTerm_var_zero M y0 x _ hvar0
    change ChoraEvalWith M trPred _ hb2 x env2 Fin.elim0
    rw [andF_eval_canon M trPred _ _ hb2 hstd1W hr1 x env2 Fin.elim0]
    constructor
    · exact (stdNatF_eval M trPred (var 1) hstd1W hvar1 x env2 Fin.elim0).2
        ⟨origEncode ([sex] ++ [sv] ++ [slp]), by rw [hvar1e2]⟩
    rw [andF_eval_canon M trPred _ _ hr1 hstd0W hr2 x env2 Fin.elim0]
    constructor
    · exact (stdNatF_eval M trPred (var 0) hstd0W hvar0 x env2 Fin.elim0).2
        ⟨origEncode [srp], by rw [hvar0e2]⟩
    rw [andF_eval_canon M trPred _ _ hr2 hheadW hr3 x env2 Fin.elim0]
    constructor
    · have hhb := wf_existsF_body hheadW
      have hhstdW := wf_andF_left hhb
      have hhr := wf_andF_right hhb
      have hhsymW := wf_andF_left hhr
      have hhtailW := wf_andF_right hhr
      rw [existsF_eval_canon M trPred _ hheadW hhb x env2 Fin.elim0]
      refine ⟨w, ?_⟩
      let env3 : Fin (d + 3) → HigherObj M.Carrier := choraPushEnv w env2
      have henv3 : env3 = choraPushEnv w env2 := rfl
      change ChoraEvalWith M trPred _ hhb x env3 Fin.elim0
      have hvar0_3 : WellScopedChoraTerm (d + 3) (var 0) = true :=
        wellScoped_var (d := d + 3) (by omega)
      have hvar0e3 : ChoraEvalTerm M (var 0) hvar0_3 x env3 = w :=
        choraEvalTerm_var_zero M w x _ hvar0_3
      rw [andF_eval_canon M trPred _ _ hhb hhstdW hhr x env3 Fin.elim0]
      constructor
      · exact (stdNatF_eval M trPred (var 0) hhstdW hvar0_3 x env3 Fin.elim0).2
          ⟨origEncode [sv], by rw [hvar0e3]⟩
      rw [andF_eval_canon M trPred _ _ hhr hhsymW hhtailW x env3 Fin.elim0]
      constructor
      · have hl2i : WellScopedChoraTerm (d + 2) (liftTerm 2 i) = true :=
          wellScoped_liftTerm 2 hi
        have hli : WellScopedChoraTerm (d + 3) (liftTerm 1 (liftTerm 2 i)) = true :=
          wellScoped_liftTerm 1 hl2i
        have hlie : ChoraEvalTerm M (liftTerm 1 (liftTerm 2 i)) hli x env3 =
            baseObj M (M.natEmbed iv) := by
          rw [eval_lift1 M (liftTerm 2 i) hli w x env2 hl2i]
          dsimp only [env2]
          rw [eval_lift2 M i hl2i y0 y1 x env hi, hie]
        exact (origSyntaxSymIdxF_eval_nat origSymVarR M trPred (liftTerm 1 (liftTerm 2 i))
          (var 0) hli hvar0_3 hhsymW x env3 Fin.elim0 iv (origEncode [sv]) hlie
          (by rw [hvar0e3])).2 ⟨sv, hsvR, rfl⟩
      · have hvb := wf_existsF_body hhtailW
        have hvb2 := wf_existsF_body hvb
        have hvstd1W := wf_andF_left hvb2
        have hvr1 := wf_andF_right hvb2
        have hvstd0W := wf_andF_left hvr1
        have hvr2 := wf_andF_right hvr1
        have hvsym1W := wf_andF_left hvr2
        have hvr3 := wf_andF_right hvr2
        have hvsym2W := wf_andF_left hvr3
        have hvcatW := wf_andF_right hvr3
        rw [existsF_eval_canon M trPred _ hhtailW hvb x env3 Fin.elim0]
        refine ⟨a1, ?_⟩
        rw [existsF_eval_canon M trPred _ hvb hvb2 x (choraPushEnv a1 env3) Fin.elim0]
        refine ⟨a0, ?_⟩
        let env5 : Fin (d + 5) → HigherObj M.Carrier := choraPushEnv a0 (choraPushEnv a1 env3)
        have henv5 : env5 = choraPushEnv a0 (choraPushEnv a1 env3) := rfl
        change ChoraEvalWith M trPred _ hvb2 x env5 Fin.elim0
        have hvar1_5 : WellScopedChoraTerm (d + 5) (var 1) = true :=
          wellScoped_var (d := d + 5) (k := 1) (by omega)
        have hvar0_5 : WellScopedChoraTerm (d + 5) (var 0) = true :=
          wellScoped_var (d := d + 5) (by omega)
        have ha1e : ChoraEvalTerm M (var 1) hvar1_5 x env5 = a1 := by
          dsimp only [env5]
          rw [choraEvalTerm_var_succ_auto M a0 x (choraPushEnv a1 env3) hvar1_5]
          exact choraEvalTerm_var_zero M a1 x env3 _
        have ha0e : ChoraEvalTerm M (var 0) hvar0_5 x env5 = a0 :=
          choraEvalTerm_var_zero M a0 x _ hvar0_5
        rw [andF_eval_canon M trPred _ _ hvb2 hvstd1W hvr1 x env5 Fin.elim0]
        constructor
        · exact (stdNatF_eval M trPred (var 1) hvstd1W hvar1_5 x env5 Fin.elim0).2
            ⟨origEncode [sex], by rw [ha1e]⟩
        rw [andF_eval_canon M trPred _ _ hvr1 hvstd0W hvr2 x env5 Fin.elim0]
        constructor
        · exact (stdNatF_eval M trPred (var 0) hvstd0W hvar0_5 x env5 Fin.elim0).2
            ⟨origEncode [slp], by rw [ha0e]⟩
        rw [andF_eval_canon M trPred _ _ hvr2 hvsym1W hvr3 x env5 Fin.elim0]
        constructor
        · exact (formCodeSymAt_eval origSymExR M trPred (var 1) hvar1_5 hvsym1W x env5 Fin.elim0
            (origEncode [sex]) (by rw [ha1e])).2 ⟨sex, hsexR, rfl⟩
        rw [andF_eval_canon M trPred _ _ hvr3 hvsym2W hvcatW x env5 Fin.elim0]
        constructor
        · exact (formCodeSymAt_eval origSymLpR M trPred (var 0) hvar0_5 hvsym2W x env5 Fin.elim0
            (origEncode [slp]) (by rw [ha0e])).2 ⟨slp, hslpR, rfl⟩
        · have hvar0_3 : WellScopedChoraTerm (d + 3) (var 0) = true :=
            wellScoped_var (d := d + 3) (by omega)
          have hbterm : WellScopedChoraTerm (d + 5) (liftTerm 2 (var 0)) = true :=
            wellScoped_liftTerm 2 hvar0_3
          have hhead1 : WellScopedChoraTerm (d + 3) (liftTerm 1 (var 1)) = true :=
            wellScoped_liftTerm 1 hvar1
          have hresterm : WellScopedChoraTerm (d + 5) (liftTerm 2 (liftTerm 1 (var 1))) = true :=
            wellScoped_liftTerm 2 hhead1
          have hbE : ChoraEvalTerm M (liftTerm 2 (var 0)) hbterm x env5 =
              baseObj M (M.natEmbed (origEncode [sv])) := by
            rw [eval_lift2 M (var 0) hbterm a0 a1 x env3 hvar0_3]
            dsimp only [env3, w]
            rw [choraEvalTerm_var_zero M w x env2 hvar0_3]
          have hresE : ChoraEvalTerm M (liftTerm 2 (liftTerm 1 (var 1))) hresterm x env5 =
              baseObj M (M.natEmbed (origEncode ([sex] ++ [sv] ++ [slp]))) := by
            rw [eval_lift2 M (liftTerm 1 (var 1)) hresterm a0 a1 x env3 hhead1]
            rw [eval_lift1 M (var 1) hhead1 w x env2 hvar1]
            dsimp only [env2]
            rw [choraEvalTerm_var_succ_auto M y0 x (choraPushEnv y1 env) hvar1]
            exact choraEvalTerm_var_zero M y1 x env _
          exact (origSeqConcat3F_eval_nat M trPred (var 1) (liftTerm 2 (var 0)) (var 0)
            (liftTerm 2 (liftTerm 1 (var 1))) hvar1_5 hbterm hvar0_5 hresterm hvcatW
            x env5 Fin.elim0 (origEncode [sex]) (origEncode [sv]) (origEncode [slp])
            (origEncode ([sex] ++ [sv] ++ [slp]))
            (by rw [ha1e]) hbE (by rw [ha0e]) hresE).2
            ⟨[sex], [sv], [slp], rfl, rfl, rfl, rfl⟩
    rw [andF_eval_canon M trPred _ _ hr3 hrpW hcatW x env2 Fin.elim0]
    constructor
    · exact (formCodeSymAt_eval origSymRpR M trPred (var 0) hvar0 hrpW x env2 Fin.elim0
        (origEncode [srp]) (by rw [hvar0e2])).2 ⟨srp, hsrpR, rfl⟩
    · have hl2p : WellScopedChoraTerm (d + 2) (liftTerm 2 pCode) = true := wellScoped_liftTerm 2 hp
      have hl2c : WellScopedChoraTerm (d + 2) (liftTerm 2 code) = true := wellScoped_liftTerm 2 hc
      have hpE : ChoraEvalTerm M (liftTerm 2 pCode) hl2p x env2 =
          baseObj M (M.natEmbed (origEncode P)) := by
        rw [eval_lift2 M pCode hl2p y0 y1 x env hp, hpe, hP2]
      have hcE : ChoraEvalTerm M (liftTerm 2 code) hl2c x env2 =
          baseObj M (M.natEmbed (origEncode ([sex] ++ [sv] ++ [slp] ++ P ++ [srp]))) := by
        rw [eval_lift2 M code hl2c y0 y1 x env hc, hce, hcv]
      exact (origSeqConcat3F_eval_nat M trPred (var 1) (liftTerm 2 pCode) (var 0)
        (liftTerm 2 code) hvar1 hl2p hvar0 hl2c hcatW x env2 Fin.elim0
        (origEncode ([sex] ++ [sv] ++ [slp])) (origEncode P) (origEncode [srp])
        (origEncode ([sex] ++ [sv] ++ [slp] ++ P ++ [srp]))
        (by rw [hvar1e2]) hpE (by rw [hvar0e2]) hcE).2
        ⟨[sex] ++ [sv] ++ [slp], P, [srp], rfl, rfl, rfl, rfl⟩
theorem origSatFormExExtraF_eval (M : UniverseModel.{u})
    (trPred : HigherObj M.Carrier → HigherObj M.Carrier → Prop) {cd : ℕ}
    (useTheta : Bool) (A B C D E F : HigherObj M.Carrier) (dv ev fv : ℕ)
    (hD : D = baseObj M (M.natEmbed dv))
    (hE : E = baseObj M (M.natEmbed ev))
    (hF : F = baseObj M (M.natEmbed fv))
    (h : WellScopedChora 6 cd (origSatFormExExtraF.{u} useTheta (var 5) (var 4) (var 3) (var 2) (var 1) (var 0)) = true)
    (x : HigherObj M.Carrier) (cEnv : Fin cd → MetaClass M.Carrier) :
    ChoraEvalWith M trPred (origSatFormExExtraF.{u} useTheta (var 5) (var 4) (var 3) (var 2) (var 1) (var 0)) h x
        (origRuleEnv A B C D E F Fin.elim0) cEnv ↔
      FormSyntaxChildCode useTheta 2 ev ∧
        FormExCode OrigSymExPred OrigSymLpPred OrigSymRpPred OrigSymVarPred dv ev fv := by
  have hvar2 : WellScopedChoraTerm 6 (var 2) = true := wellScoped_var (d := 6) (k := 2) (by omega)
  have hvar1 : WellScopedChoraTerm 6 (var 1) = true := wellScoped_var (d := 6) (k := 1) (by omega)
  have hvar0 : WellScopedChoraTerm 6 (var 0) = true := wellScoped_var (d := 6) (by omega)
  have hdv : ChoraEvalTerm M (var 2) hvar2 x (origRuleEnv A B C D E F Fin.elim0) =
      baseObj M (M.natEmbed dv) := by
    rw [formEval_var2_ruleEnv]; exact hD
  have hev : ChoraEvalTerm M (var 1) hvar1 x (origRuleEnv A B C D E F Fin.elim0) =
      baseObj M (M.natEmbed ev) := by
    rw [formEval_var1_ruleEnv]; exact hE
  have hfv : ChoraEvalTerm M (var 0) hvar0 x (origRuleEnv A B C D E F Fin.elim0) =
      baseObj M (M.natEmbed fv) := by
    rw [formEval_var0_ruleEnv]; exact hF
  unfold origSatFormExExtraF at h ⊢
  have hleft := wf_andF_left h
  have hright := wf_andF_right h
  have hright1 := wf_andF_left hright
  have hright2 := wf_andF_right hright
  rw [andF_eval_canon M trPred _ _ h hleft hright x (origRuleEnv A B C D E F Fin.elim0) cEnv]
  constructor
  · rintro ⟨hstdE, hrest⟩
    rw [andF_eval_canon M trPred _ _ hright hright1 hright2 x _ cEnv] at hrest
    rcases hrest with ⟨hch, hex⟩
    exact ⟨(formSyntaxChildF_eval M trPred useTheta 2 (var 1) hvar1 hright1 x _ cEnv ev hev).1 hch,
      (formCodeExF_eval M trPred (var 2) (var 1) (var 0) hvar2 hvar1 hvar0 hright2 x _ cEnv
        dv ev fv hdv hev hfv).1 hex⟩
  · rintro ⟨hch, hex⟩
    constructor
    · rw [choraEvalWith_cd_drop M trPred _ (stdNatF_wellScoped hvar2) hleft x
        (origRuleEnv A B C D E F Fin.elim0) cEnv]
      exact (stdNatF_eval M trPred (var 2) (stdNatF_wellScoped hvar2) hvar2 x
        (origRuleEnv A B C D E F Fin.elim0) Fin.elim0).2 ⟨dv, hdv⟩
    rw [andF_eval_canon M trPred _ _ hright hright1 hright2 x _ cEnv]
    exact ⟨(formSyntaxChildF_eval M trPred useTheta 2 (var 1) hvar1 hright1 x _ cEnv ev hev).2 hch,
      (formCodeExF_eval M trPred (var 2) (var 1) (var 0) hvar2 hvar1 hvar0 hright2 x _ cEnv
        dv ev fv hdv hev hfv).2 hex⟩
