/-
Copyright (c) 2026 Project Chora. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Project Chora
-/
module
public import Chora.OrigSatTermBodyEval
public import Chora.OrigSyntaxEvalFormMainF
public import Chora.OrigSyntaxEvalFormCodesF
public import Chora.OrigHenkinAtFMain
/-!
# Evaluation of the term code-shape gadgets

The guarded code-shape formulas `origCodePre2F`, `origCodeWrapSymF`,
`origCodeHeadConcatF`, `origCodeFuncShapeF`, `origCodeUnivF`,
`origCodeThetaF` and `origSyntaxChildF` are evaluated down to the
corresponding natural-number code predicates.  All witnesses are numeric
because of the `stdNatF` guards inside the definitions.
-/
set_option linter.style.longLine false
set_option linter.unusedSimpArgs false
set_option linter.style.multiGoal false
set_option linter.style.numericProjections false
set_option linter.longDeclaration false
set_option linter.unusedVariables false
@[expose] public section

universe u

/-! ## Token-symbol child codes -/

/-- A syntax child of kind 0 (a term) or kind 2 (a formula), with its code. -/
theorem origSyntaxChildF_eval_cd (M : UniverseModel.{u})
    (trPred : HigherObj M.Carrier → HigherObj M.Carrier → Prop) (useTheta : Bool) (kc : ℕ)
    (hkc : kc = 0 ∨ kc = 2)
    {d cd : ℕ} (c : ChoraTerm) (hc : WellScopedChoraTerm d c = true)
    (h : WellScopedChora d cd (origSyntaxChildF.{u} kc useTheta c) = true)
    (x : HigherObj M.Carrier) (env : Fin d → HigherObj M.Carrier)
    (cEnv : Fin cd → MetaClass M.Carrier) (cv : ℕ)
    (hce : ChoraEvalTerm M c hc x env = baseObj M (M.natEmbed cv)) :
    ChoraEvalWith M trPred (origSyntaxChildF.{u} kc useTheta c) h x env cEnv ↔
      (kc = 0 ∧ ∃ t : OrigTerm, (useTheta = false → hasThetaTerm t = false) ∧
        cv = origTermCode t) ∨
      (kc = 2 ∧ ∃ P : OrigFormula, (useTheta = false → hasTheta P = false) ∧
        cv = origMetaCode P) := by
  have h0 := origSyntaxChildF_wellScoped (kc := kc) (useTheta := useTheta) hc
  rw [choraEvalWith_cd_drop M trPred _ h0 h x env cEnv]
  unfold origSyntaxChildF
  have hbody := wf_existsF_body h0
  have hbody2 := wf_existsF_body hbody
  have hkindW := wf_andF_left hbody2
  have hrest := wf_andF_right hbody2
  have harityW := wf_andF_left hrest
  have hgenW := wf_andF_right hrest
  have hvar1 : WellScopedChoraTerm (d + 2) (var 1) = true :=
    wellScoped_var (d := d + 2) (k := 1) (by omega)
  have hvar0 : WellScopedChoraTerm (d + 2) (var 0) = true :=
    wellScoped_var (d := d + 2) (by omega)
  have hlc : WellScopedChoraTerm (d + 2) (liftTerm 2 c) = true := wellScoped_liftTerm 2 hc
  rw [existsF_eval_canon M trPred _ h0 hbody x env Fin.elim0]
  constructor
  · rintro ⟨y1, hy1⟩
    rw [existsF_eval_canon M trPred _ hbody hbody2 x (choraPushEnv y1 env) Fin.elim0] at hy1
    rcases hy1 with ⟨y0, hy0⟩
    rw [andF_eval_canon M trPred _ _ hbody2 hkindW hrest x
      (choraPushEnv y0 (choraPushEnv y1 env)) Fin.elim0] at hy0
    rcases hy0 with ⟨hkE, hrestE⟩
    rw [andF_eval_canon M trPred _ _ hrest harityW hgenW x _ Fin.elim0] at hrestE
    rcases hrestE with ⟨haE, hgenE⟩
    have hk1 := (constNatF_eval M trPred kc (var 1) hkindW hvar1 x _ Fin.elim0).1 hkE
    have hk0 := (constNatF_eval M trPred 0 (var 0) harityW hvar0 x _ Fin.elim0).1 haE
    have h1e : ChoraEvalTerm M (var 1) hvar1 x
        (choraPushEnv y0 (choraPushEnv y1 env)) = y1 := by
      rw [choraEvalTerm_var_succ_auto M y0 x (choraPushEnv y1 env) hvar1]
      exact choraEvalTerm_var_zero M y1 x env _
    have h0e : ChoraEvalTerm M (var 0) hvar0 x
        (choraPushEnv y0 (choraPushEnv y1 env)) = y0 :=
      choraEvalTerm_var_zero M y0 x _ hvar0
    have hkev : ChoraEvalTerm M (var 1) hvar1 x
        (choraPushEnv y0 (choraPushEnv y1 env)) = baseObj M (M.natEmbed kc) :=
      h1e.trans hk1
    have h0ev : ChoraEvalTerm M (var 0) hvar0 x
        (choraPushEnv y0 (choraPushEnv y1 env)) = baseObj M (M.natEmbed 0) :=
      h0e.trans hk0
    have hcev : ChoraEvalTerm M (liftTerm 2 c) hlc x
        (choraPushEnv y0 (choraPushEnv y1 env)) = baseObj M (M.natEmbed cv) := by
      rw [eval_lift2 M c hlc y0 y1 x env hc, hce]
    have hgen := (origSyntaxGenF_eval_nat M trPred useTheta (var 1) (liftTerm 2 c) (var 0)
      hvar1 hlc hvar0 hgenW x _ Fin.elim0 kc cv 0 hkev hcev h0ev).1 hgenE
    rcases hgen with ⟨hk, _, t, ht, hcv⟩ | ⟨hk, ts, hts, hcv, hlen⟩ | ⟨hk, _, P, hP, hcv⟩
    · exact Or.inl ⟨hk, t, ht, hcv⟩
    · exfalso; rcases hkc with h0 | h2 <;> omega
    · exact Or.inr ⟨hk, P, hP, hcv⟩
  · intro hcode
    let y1 : HigherObj M.Carrier := baseObj M (M.natEmbed kc)
    let y0 : HigherObj M.Carrier := baseObj M (M.natEmbed 0)
    refine ⟨y1, ?_⟩
    rw [existsF_eval_canon M trPred _ hbody hbody2 x (choraPushEnv y1 env) Fin.elim0]
    refine ⟨y0, ?_⟩
    rw [andF_eval_canon M trPred _ _ hbody2 hkindW hrest x
      (choraPushEnv y0 (choraPushEnv y1 env)) Fin.elim0]
    constructor
    · exact (constNatF_eval M trPred kc (var 1) hkindW hvar1 x _ Fin.elim0).2 (by
        rw [choraEvalTerm_var_succ_auto M y0 x (choraPushEnv y1 env) hvar1]
        exact choraEvalTerm_var_zero M y1 x env _)
    rw [andF_eval_canon M trPred _ _ hrest harityW hgenW x _ Fin.elim0]
    constructor
    · exact (constNatF_eval M trPred 0 (var 0) harityW hvar0 x _ Fin.elim0).2
        (choraEvalTerm_var_zero M y0 x _ hvar0)
    · have h1e : ChoraEvalTerm M (var 1) hvar1 x
          (choraPushEnv y0 (choraPushEnv y1 env)) = baseObj M (M.natEmbed kc) := by
        rw [choraEvalTerm_var_succ_auto M y0 x (choraPushEnv y1 env) hvar1]
        exact choraEvalTerm_var_zero M y1 x env _
      have h0e : ChoraEvalTerm M (var 0) hvar0 x
          (choraPushEnv y0 (choraPushEnv y1 env)) = baseObj M (M.natEmbed 0) :=
        choraEvalTerm_var_zero M y0 x _ hvar0
      have hcev : ChoraEvalTerm M (liftTerm 2 c) hlc x
          (choraPushEnv y0 (choraPushEnv y1 env)) = baseObj M (M.natEmbed cv) := by
        rw [eval_lift2 M c hlc y0 y1 x env hc, hce]
      refine (origSyntaxGenF_eval_nat M trPred useTheta (var 1) (liftTerm 2 c) (var 0)
        hvar1 hlc hvar0 hgenW x _ Fin.elim0 kc cv 0 h1e hcev h0e).2 ?_
      rcases hcode with ⟨hk, t, ht, hcv⟩ | ⟨hk, P, hP, hcv⟩
      · exact Or.inl ⟨hk, rfl, t, ht, hcv⟩
      · exact Or.inr (Or.inr ⟨hk, rfl, P, hP, hcv⟩)

/-! ## Two fixed leading symbols followed by a code -/

theorem origCodePre2F_eval_cd {R₁ R₂ : ℕ → Prop}
    (r₁ : ChoraRel1.{u} R₁) (r₂ : ChoraRel1.{u} R₂) (M : UniverseModel.{u})
    (trPred : HigherObj M.Carrier → HigherObj M.Carrier → Prop) {d cd : ℕ}
    (pre : ChoraTerm) (hpre : WellScopedChoraTerm d pre = true)
    (h : WellScopedChora d cd (origCodePre2F.{u} r₁ r₂ pre) = true)
    (x : HigherObj M.Carrier) (env : Fin d → HigherObj M.Carrier)
    (cEnv : Fin cd → MetaClass M.Carrier) (pv : ℕ)
    (hpreE : ChoraEvalTerm M pre hpre x env = baseObj M (M.natEmbed pv)) :
    ChoraEvalWith M trPred (origCodePre2F.{u} r₁ r₂ pre) h x env cEnv ↔
      ∃ s₁ s₂ : ℕ, R₁ s₁ ∧ R₂ s₂ ∧ pv = origEncode ([s₁] ++ [s₂]) := by
  have h0 := origCodePre2F_wellScoped r₁ r₂ hpre
  rw [choraEvalWith_cd_drop M trPred _ h0 h x env cEnv]
  unfold origCodePre2F
  have hbody := wf_existsF_body h0
  have hbody2 := wf_existsF_body hbody
  have hstd1 := wf_andF_left hbody2
  have hrest := wf_andF_right hbody2
  have hstd0 := wf_andF_left hrest
  have hrest2 := wf_andF_right hrest
  have hs1 := wf_andF_left hrest2
  have hrest3 := wf_andF_right hrest2
  have hs2 := wf_andF_left hrest3
  have hcat := wf_andF_right hrest3
  have hvar1 : WellScopedChoraTerm (d + 2) (var 1) = true :=
    wellScoped_var (d := d + 2) (k := 1) (by omega)
  have hvar0 : WellScopedChoraTerm (d + 2) (var 0) = true :=
    wellScoped_var (d := d + 2) (by omega)
  have hlc : WellScopedChoraTerm (d + 2) (liftTerm 2 pre) = true := wellScoped_liftTerm 2 hpre
  rw [existsF_eval_canon M trPred _ h0 hbody x env Fin.elim0]
  constructor
  · rintro ⟨y1, hy1⟩
    rw [existsF_eval_canon M trPred _ hbody hbody2 x (choraPushEnv y1 env) Fin.elim0] at hy1
    rcases hy1 with ⟨y0, hy0⟩
    let env8 : Fin (d + 2) → HigherObj M.Carrier := choraPushEnv y0 (choraPushEnv y1 env)
    rw [andF_eval_canon M trPred _ _ hbody2 hstd1 hrest x env8 Fin.elim0] at hy0
    rcases hy0 with ⟨hstd1E, hy0⟩
    rw [andF_eval_canon M trPred _ _ hrest hstd0 hrest2 x env8 Fin.elim0] at hy0
    rcases hy0 with ⟨hstd0E, hy0⟩
    rw [andF_eval_canon M trPred _ _ hrest2 hs1 hrest3 x env8 Fin.elim0] at hy0
    rcases hy0 with ⟨hs1E, hy0⟩
    rw [andF_eval_canon M trPred _ _ hrest3 hs2 hcat x env8 Fin.elim0] at hy0
    rcases hy0 with ⟨hs2E, hcatE⟩
    have h1v : ChoraEvalTerm M (var 1) hvar1 x env8 = y1 := by
      rw [choraEvalTerm_var_succ_auto M y0 x (choraPushEnv y1 env) hvar1]
      exact choraEvalTerm_var_zero M y1 x env _
    have h0v : ChoraEvalTerm M (var 0) hvar0 x env8 = y0 :=
      choraEvalTerm_var_zero M y0 x _ hvar0
    rcases (stdNatF_eval M trPred (var 1) hstd1 hvar1 x env8 Fin.elim0).1 hstd1E with
      ⟨k1, hk1⟩
    rcases (stdNatF_eval M trPred (var 0) hstd0 hvar0 x env8 Fin.elim0).1 hstd0E with
      ⟨k0, hk0⟩
    have hk1e : ChoraEvalTerm M (var 1) hvar1 x env8 = baseObj M (M.natEmbed k1) := by
      rw [h1v]; exact hk1
    have hk0e : ChoraEvalTerm M (var 0) hvar0 x env8 = baseObj M (M.natEmbed k0) := by
      rw [h0v]; exact hk0
    rcases (origSyntaxSymAtF_eval_nat r₁ M trPred (var 1) hvar1 hs1 x env8 Fin.elim0
      k1 hk1e).1 hs1E with ⟨s₁, hR1, hk1s⟩
    rcases (origSyntaxSymAtF_eval_nat r₂ M trPred (var 0) hvar0 hs2 x env8 Fin.elim0
      k0 hk0e).1 hs2E with ⟨s₂, hR2, hk0s⟩
    have hpev : ChoraEvalTerm M (liftTerm 2 pre) hlc x env8 = baseObj M (M.natEmbed pv) := by
      rw [eval_lift2 M pre hlc y0 y1 x env hpre, hpreE]
    rcases (origSeqConcatF_eval_nat M trPred (var 1) (var 0) (liftTerm 2 pre)
      hvar1 hvar0 hlc hcat x env8 Fin.elim0 k1 k0 pv hk1e hk0e hpev).1 hcatE with
      ⟨A, B, hA, hB, hpvAB⟩
    have hA' : A = [s₁] := origEncode_injective (hA.symm.trans hk1s)
    have hB' : B = [s₂] := origEncode_injective (hB.symm.trans hk0s)
    rw [hA', hB'] at hpvAB
    exact ⟨s₁, s₂, hR1, hR2, hpvAB⟩
  · rintro ⟨s₁, s₂, hR1, hR2, hpv⟩
    let y1 : HigherObj M.Carrier := baseObj M (M.natEmbed (origEncode [s₁]))
    let y0 : HigherObj M.Carrier := baseObj M (M.natEmbed (origEncode [s₂]))
    refine ⟨y1, ?_⟩
    rw [existsF_eval_canon M trPred _ hbody hbody2 x (choraPushEnv y1 env) Fin.elim0]
    refine ⟨y0, ?_⟩
    let env8 : Fin (d + 2) → HigherObj M.Carrier := choraPushEnv y0 (choraPushEnv y1 env)
    rw [andF_eval_canon M trPred _ _ hbody2 hstd1 hrest x env8 Fin.elim0]
    constructor
    · exact (stdNatF_eval M trPred (var 1) hstd1 hvar1 x env8 Fin.elim0).2
        ⟨origEncode [s₁], by
          rw [choraEvalTerm_var_succ_auto M y0 x (choraPushEnv y1 env) hvar1]
          exact choraEvalTerm_var_zero M y1 x env _⟩
    rw [andF_eval_canon M trPred _ _ hrest hstd0 hrest2 x env8 Fin.elim0]
    constructor
    · exact (stdNatF_eval M trPred (var 0) hstd0 hvar0 x env8 Fin.elim0).2
        ⟨origEncode [s₂], choraEvalTerm_var_zero M y0 x _ hvar0⟩
    rw [andF_eval_canon M trPred _ _ hrest2 hs1 hrest3 x env8 Fin.elim0]
    constructor
    · refine (origSyntaxSymAtF_eval_nat r₁ M trPred (var 1) hvar1 hs1 x env8 Fin.elim0
        (origEncode [s₁]) ?_).2 ⟨s₁, hR1, rfl⟩
      rw [choraEvalTerm_var_succ_auto M y0 x (choraPushEnv y1 env) hvar1]
      exact choraEvalTerm_var_zero M y1 x env _
    rw [andF_eval_canon M trPred _ _ hrest3 hs2 hcat x env8 Fin.elim0]
    constructor
    · refine (origSyntaxSymAtF_eval_nat r₂ M trPred (var 0) hvar0 hs2 x env8 Fin.elim0
        (origEncode [s₂]) ?_).2 ⟨s₂, hR2, rfl⟩
      exact choraEvalTerm_var_zero M y0 x _ hvar0
    · refine (origSeqConcatF_eval_nat M trPred (var 1) (var 0) (liftTerm 2 pre)
        hvar1 hvar0 hlc hcat x env8 Fin.elim0 (origEncode [s₁]) (origEncode [s₂]) pv
        ?_ ?_ ?_).2 ⟨[s₁], [s₂], rfl, rfl, by simpa [List.append_assoc] using hpv⟩
      · rw [choraEvalTerm_var_succ_auto M y0 x (choraPushEnv y1 env) hvar1]
        exact choraEvalTerm_var_zero M y1 x env _
      · exact choraEvalTerm_var_zero M y0 x _ hvar0
      · rw [eval_lift2 M pre hlc y0 y1 x env hpre, hpreE]

/-! ## Wrapped codes `pre ++ t ++ post` -/

theorem origCodeWrapSymF_eval_cd {R₁ R₂ R₃ : ℕ → Prop}
    (r₁ : ChoraRel1.{u} R₁) (r₂ : ChoraRel1.{u} R₂) (r₃ : ChoraRel1.{u} R₃)
    (M : UniverseModel.{u}) (trPred : HigherObj M.Carrier → HigherObj M.Carrier → Prop)
    {d cd : ℕ} (t code : ChoraTerm)
    (ht : WellScopedChoraTerm d t = true) (hcode : WellScopedChoraTerm d code = true)
    (h : WellScopedChora d cd (origCodeWrapSymF.{u} r₁ r₂ r₃ t code) = true)
    (x : HigherObj M.Carrier) (env : Fin d → HigherObj M.Carrier)
    (cEnv : Fin cd → MetaClass M.Carrier) (tv cv : ℕ)
    (hte : ChoraEvalTerm M t ht x env = baseObj M (M.natEmbed tv))
    (hcoe : ChoraEvalTerm M code hcode x env = baseObj M (M.natEmbed cv)) :
    ChoraEvalWith M trPred (origCodeWrapSymF.{u} r₁ r₂ r₃ t code) h x env cEnv ↔
      ∃ s₁ s₂ s₃ : ℕ, ∃ T : List ℕ, R₁ s₁ ∧ R₂ s₂ ∧ R₃ s₃ ∧
        tv = origEncode T ∧ cv = origEncode ([s₁] ++ [s₂] ++ T ++ [s₃]) := by
  have h0 := origCodeWrapSymF_wellScoped r₁ r₂ r₃ ht hcode
  rw [choraEvalWith_cd_drop M trPred _ h0 h x env cEnv]
  unfold origCodeWrapSymF
  have hbody := wf_existsF_body h0
  have hbody2 := wf_existsF_body hbody
  have hstd1 := wf_andF_left hbody2
  have hrest := wf_andF_right hbody2
  have hstd0 := wf_andF_left hrest
  have hrest2 := wf_andF_right hrest
  have hpre2 := wf_andF_left hrest2
  have hrest3 := wf_andF_right hrest2
  have hs3 := wf_andF_left hrest3
  have hcat := wf_andF_right hrest3
  have hvar1 : WellScopedChoraTerm (d + 2) (var 1) = true :=
    wellScoped_var (d := d + 2) (k := 1) (by omega)
  have hvar0 : WellScopedChoraTerm (d + 2) (var 0) = true :=
    wellScoped_var (d := d + 2) (by omega)
  have hlt : WellScopedChoraTerm (d + 2) (liftTerm 2 t) = true := wellScoped_liftTerm 2 ht
  have hlc : WellScopedChoraTerm (d + 2) (liftTerm 2 code) = true :=
    wellScoped_liftTerm 2 hcode
  rw [existsF_eval_canon M trPred _ h0 hbody x env Fin.elim0]
  constructor
  · rintro ⟨y1, hy1⟩
    rw [existsF_eval_canon M trPred _ hbody hbody2 x (choraPushEnv y1 env) Fin.elim0] at hy1
    rcases hy1 with ⟨y0, hy0⟩
    let env8 : Fin (d + 2) → HigherObj M.Carrier := choraPushEnv y0 (choraPushEnv y1 env)
    rw [andF_eval_canon M trPred _ _ hbody2 hstd1 hrest x env8 Fin.elim0] at hy0
    rcases hy0 with ⟨hstd1E, hy0⟩
    rw [andF_eval_canon M trPred _ _ hrest hstd0 hrest2 x env8 Fin.elim0] at hy0
    rcases hy0 with ⟨hstd0E, hy0⟩
    rw [andF_eval_canon M trPred _ _ hrest2 hpre2 hrest3 x env8 Fin.elim0] at hy0
    rcases hy0 with ⟨hpre2E, hy0⟩
    rw [andF_eval_canon M trPred _ _ hrest3 hs3 hcat x env8 Fin.elim0] at hy0
    rcases hy0 with ⟨hs3E, hcatE⟩
    have h1v : ChoraEvalTerm M (var 1) hvar1 x env8 = y1 := by
      rw [choraEvalTerm_var_succ_auto M y0 x (choraPushEnv y1 env) hvar1]
      exact choraEvalTerm_var_zero M y1 x env _
    have h0v : ChoraEvalTerm M (var 0) hvar0 x env8 = y0 :=
      choraEvalTerm_var_zero M y0 x _ hvar0
    rcases (stdNatF_eval M trPred (var 1) hstd1 hvar1 x env8 Fin.elim0).1 hstd1E with
      ⟨k1, hk1⟩
    rcases (stdNatF_eval M trPred (var 0) hstd0 hvar0 x env8 Fin.elim0).1 hstd0E with
      ⟨k0, hk0⟩
    have hk1e : ChoraEvalTerm M (var 1) hvar1 x env8 = baseObj M (M.natEmbed k1) := by
      rw [h1v]; exact hk1
    have hk0e : ChoraEvalTerm M (var 0) hvar0 x env8 = baseObj M (M.natEmbed k0) := by
      rw [h0v]; exact hk0
    rcases (origCodePre2F_eval_cd r₁ r₂ M trPred (var 1) hvar1 hpre2 x env8 Fin.elim0 k1 hk1e).1
      hpre2E with ⟨s₁, s₂, hR1, hR2, hk1s⟩
    rcases (origSyntaxSymAtF_eval_nat r₃ M trPred (var 0) hvar0 hs3 x env8 Fin.elim0
      k0 hk0e).1 hs3E with ⟨s₃, hR3, hk0s⟩
    have hte' : ChoraEvalTerm M (liftTerm 2 t) hlt x env8 = baseObj M (M.natEmbed tv) := by
      rw [eval_lift2 M t hlt y0 y1 x env ht, hte]
    have hce' : ChoraEvalTerm M (liftTerm 2 code) hlc x env8 = baseObj M (M.natEmbed cv) := by
      rw [eval_lift2 M code hlc y0 y1 x env hcode, hcoe]
    rcases (origSeqConcat3F_eval_nat M trPred (var 1) (liftTerm 2 t) (var 0) (liftTerm 2 code)
      hvar1 hlt hvar0 hlc hcat x env8 Fin.elim0 k1 tv k0 cv hk1e hte' hk0e hce').1 hcatE with
      ⟨A, B, C, hA, hB, hC, hcv⟩
    have hA' : A = [s₁] ++ [s₂] := origEncode_injective (hA.symm.trans hk1s)
    have hC' : C = [s₃] := origEncode_injective (hC.symm.trans hk0s)
    rw [hA', hC'] at hcv
    exact ⟨s₁, s₂, s₃, B, hR1, hR2, hR3, hB, by simpa [List.append_assoc] using hcv⟩
  · rintro ⟨s₁, s₂, s₃, T, hR1, hR2, hR3, htv, hcv⟩
    let y1 : HigherObj M.Carrier := baseObj M (M.natEmbed (origEncode ([s₁] ++ [s₂])))
    let y0 : HigherObj M.Carrier := baseObj M (M.natEmbed (origEncode [s₃]))
    refine ⟨y1, ?_⟩
    rw [existsF_eval_canon M trPred _ hbody hbody2 x (choraPushEnv y1 env) Fin.elim0]
    refine ⟨y0, ?_⟩
    let env8 : Fin (d + 2) → HigherObj M.Carrier := choraPushEnv y0 (choraPushEnv y1 env)
    rw [andF_eval_canon M trPred _ _ hbody2 hstd1 hrest x env8 Fin.elim0]
    constructor
    · exact (stdNatF_eval M trPred (var 1) hstd1 hvar1 x env8 Fin.elim0).2
        ⟨origEncode ([s₁] ++ [s₂]), by
          rw [choraEvalTerm_var_succ_auto M y0 x (choraPushEnv y1 env) hvar1]
          exact choraEvalTerm_var_zero M y1 x env _⟩
    rw [andF_eval_canon M trPred _ _ hrest hstd0 hrest2 x env8 Fin.elim0]
    constructor
    · exact (stdNatF_eval M trPred (var 0) hstd0 hvar0 x env8 Fin.elim0).2
        ⟨origEncode [s₃], choraEvalTerm_var_zero M y0 x _ hvar0⟩
    rw [andF_eval_canon M trPred _ _ hrest2 hpre2 hrest3 x env8 Fin.elim0]
    constructor
    · refine (origCodePre2F_eval_cd r₁ r₂ M trPred (var 1) hvar1 hpre2 x env8 Fin.elim0
        (origEncode ([s₁] ++ [s₂])) ?_).2 ⟨s₁, s₂, hR1, hR2, rfl⟩
      rw [choraEvalTerm_var_succ_auto M y0 x (choraPushEnv y1 env) hvar1]
      exact choraEvalTerm_var_zero M y1 x env _
    rw [andF_eval_canon M trPred _ _ hrest3 hs3 hcat x env8 Fin.elim0]
    constructor
    · refine (origSyntaxSymAtF_eval_nat r₃ M trPred (var 0) hvar0 hs3 x env8 Fin.elim0
        (origEncode [s₃]) ?_).2 ⟨s₃, hR3, rfl⟩
      exact choraEvalTerm_var_zero M y0 x _ hvar0
    · refine (origSeqConcat3F_eval_nat M trPred (var 1) (liftTerm 2 t) (var 0)
        (liftTerm 2 code) hvar1 hlt hvar0 hlc hcat x env8 Fin.elim0
        (origEncode ([s₁] ++ [s₂])) tv (origEncode [s₃]) cv ?_ ?_ ?_ ?_).2
        ⟨[s₁] ++ [s₂], T, [s₃], rfl, htv, rfl, by simpa [List.append_assoc] using hcv⟩
      · rw [choraEvalTerm_var_succ_auto M y0 x (choraPushEnv y1 env) hvar1]
        exact choraEvalTerm_var_zero M y1 x env _
      · rw [eval_lift2 M t hlt y0 y1 x env ht, hte]
      · exact choraEvalTerm_var_zero M y0 x _ hvar0
      · rw [eval_lift2 M code hlc y0 y1 x env hcode, hcoe]

/-! ## Function-symbol head concatenation -/

theorem origCodeHeadConcatF_eval_cd {R : ℕ → ℕ → ℕ → Prop} (r : ChoraRel3.{u} R)
    (M : UniverseModel.{u}) (trPred : HigherObj M.Carrier → HigherObj M.Carrier → Prop)
    {d cd : ℕ} (i a argsCode code : ChoraTerm)
    (hi : WellScopedChoraTerm d i = true) (ha : WellScopedChoraTerm d a = true)
    (hargs : WellScopedChoraTerm d argsCode = true)
    (hcode : WellScopedChoraTerm d code = true)
    (h : WellScopedChora d cd (origCodeHeadConcatF.{u} r i a argsCode code) = true)
    (x : HigherObj M.Carrier) (env : Fin d → HigherObj M.Carrier)
    (cEnv : Fin cd → MetaClass M.Carrier) (iv av argsv cv : ℕ)
    (hie : ChoraEvalTerm M i hi x env = baseObj M (M.natEmbed iv))
    (hae : ChoraEvalTerm M a ha x env = baseObj M (M.natEmbed av))
    (hargse : ChoraEvalTerm M argsCode hargs x env = baseObj M (M.natEmbed argsv))
    (hcoe : ChoraEvalTerm M code hcode x env = baseObj M (M.natEmbed cv)) :
    ChoraEvalWith M trPred (origCodeHeadConcatF.{u} r i a argsCode code) h x env cEnv ↔
      ∃ (sv : ℕ) (B : List ℕ), R iv av sv ∧ argsv = origEncode B ∧
        cv = origEncode ([sv] ++ B) := by
  have h0 := origCodeHeadConcatF_wellScoped r hi ha hargs hcode
  rw [choraEvalWith_cd_drop M trPred _ h0 h x env cEnv]
  unfold origCodeHeadConcatF
  have hbody := wf_existsF_body h0
  have hS1 := wf_andF_left hbody
  have hrest := wf_andF_right hbody
  have hS2 := wf_andF_left hrest
  have hrest2 := wf_andF_right hrest
  have hS3 := wf_andF_left hrest2
  have hrest3 := wf_andF_right hrest2
  have hsym := wf_andF_left hrest3
  have hcat := wf_andF_right hrest3
  have hli : WellScopedChoraTerm (d + 1) (liftTerm 1 i) = true := wellScoped_liftTerm 1 hi
  have hla : WellScopedChoraTerm (d + 1) (liftTerm 1 a) = true := wellScoped_liftTerm 1 ha
  have hvar0 : WellScopedChoraTerm (d + 1) (var 0) = true :=
    wellScoped_var (d := d + 1) (by omega)
  have hlarg : WellScopedChoraTerm (d + 1) (liftTerm 1 argsCode) = true :=
    wellScoped_liftTerm 1 hargs
  have hlcod : WellScopedChoraTerm (d + 1) (liftTerm 1 code) = true :=
    wellScoped_liftTerm 1 hcode
  rw [existsF_eval_canon M trPred _ h0 hbody x env Fin.elim0]
  constructor
  · rintro ⟨y, hy⟩
    let env1 : Fin (d + 1) → HigherObj M.Carrier := choraPushEnv y env
    rw [andF_eval_canon M trPred _ _ hbody hS1 hrest x env1 Fin.elim0] at hy
    rcases hy with ⟨hS1E, hy⟩
    rw [andF_eval_canon M trPred _ _ hrest hS2 hrest2 x env1 Fin.elim0] at hy
    rcases hy with ⟨hS2E, hy⟩
    rw [andF_eval_canon M trPred _ _ hrest2 hS3 hrest3 x env1 Fin.elim0] at hy
    rcases hy with ⟨hS3E, hy⟩
    rw [andF_eval_canon M trPred _ _ hrest3 hsym hcat x env1 Fin.elim0] at hy
    rcases hy with ⟨hsymE, hcatE⟩
    rcases (stdNatF_eval M trPred (var 0) hS3 hvar0 x env1 Fin.elim0).1 hS3E with
      ⟨kv, hkv⟩
    have hkive : ChoraEvalTerm M (liftTerm 1 i) hli x env1 = baseObj M (M.natEmbed iv) := by
      rw [eval_lift1 M i hli y x env hi, hie]
    have hkave : ChoraEvalTerm M (liftTerm 1 a) hla x env1 = baseObj M (M.natEmbed av) := by
      rw [eval_lift1 M a hla y x env ha, hae]
    have hkve : ChoraEvalTerm M (var 0) hvar0 x env1 = baseObj M (M.natEmbed kv) := hkv
    rcases (origSyntaxSymIdx2F_eval_nat r M trPred (liftTerm 1 i) (liftTerm 1 a) (var 0)
      hli hla hvar0 hsym x env1 Fin.elim0 iv av kv hkive hkave hkve).1 hsymE with
      ⟨sv, hR, hkvs⟩
    have hlarge : ChoraEvalTerm M (liftTerm 1 argsCode) hlarg x env1 =
        baseObj M (M.natEmbed argsv) := by
      rw [eval_lift1 M argsCode hlarg y x env hargs, hargse]
    have hlcoe : ChoraEvalTerm M (liftTerm 1 code) hlcod x env1 =
        baseObj M (M.natEmbed cv) := by
      rw [eval_lift1 M code hlcod y x env hcode, hcoe]
    rcases (origSeqConcatF_eval_nat M trPred (var 0) (liftTerm 1 argsCode) (liftTerm 1 code)
      hvar0 hlarg hlcod hcat x env1 Fin.elim0 kv argsv cv hkve hlarge hlcoe).1 hcatE with
      ⟨A, B, hA, hB, hcv⟩
    have hA' : A = [sv] := origEncode_injective (hA.symm.trans hkvs)
    rw [hA'] at hcv
    exact ⟨sv, B, hR, hB, hcv⟩
  · rintro ⟨sv, B, hR, hargsv, hcv⟩
    let y : HigherObj M.Carrier := baseObj M (M.natEmbed (origEncode [sv]))
    refine ⟨y, ?_⟩
    let env1 : Fin (d + 1) → HigherObj M.Carrier := choraPushEnv y env
    rw [andF_eval_canon M trPred _ _ hbody hS1 hrest x env1 Fin.elim0]
    constructor
    · exact (stdNatF_eval M trPred (liftTerm 1 i) hS1 hli x env1 Fin.elim0).2
        ⟨iv, by rw [eval_lift1 M i hli y x env hi, hie]⟩
    rw [andF_eval_canon M trPred _ _ hrest hS2 hrest2 x env1 Fin.elim0]
    constructor
    · exact (stdNatF_eval M trPred (liftTerm 1 a) hS2 hla x env1 Fin.elim0).2
        ⟨av, by rw [eval_lift1 M a hla y x env ha, hae]⟩
    rw [andF_eval_canon M trPred _ _ hrest2 hS3 hrest3 x env1 Fin.elim0]
    constructor
    · exact (stdNatF_eval M trPred (var 0) hS3 hvar0 x env1 Fin.elim0).2
        ⟨origEncode [sv], choraEvalTerm_var_zero M y x env hvar0⟩
    rw [andF_eval_canon M trPred _ _ hrest3 hsym hcat x env1 Fin.elim0]
    constructor
    · refine (origSyntaxSymIdx2F_eval_nat r M trPred (liftTerm 1 i) (liftTerm 1 a) (var 0)
        hli hla hvar0 hsym x env1 Fin.elim0 iv av (origEncode [sv]) ?_ ?_ ?_).2
        ⟨sv, hR, rfl⟩
      · rw [eval_lift1 M i hli y x env hi, hie]
      · rw [eval_lift1 M a hla y x env ha, hae]
      · exact choraEvalTerm_var_zero M y x env hvar0
    · refine (origSeqConcatF_eval_nat M trPred (var 0) (liftTerm 1 argsCode) (liftTerm 1 code)
        hvar0 hlarg hlcod hcat x env1 Fin.elim0 (origEncode [sv]) argsv cv ?_ ?_ ?_).2
        ⟨[sv], B, rfl, hargsv, hcv⟩
      · exact choraEvalTerm_var_zero M y x env hvar0
      · rw [eval_lift1 M argsCode hlarg y x env hargs, hargse]
      · rw [eval_lift1 M code hlcod y x env hcode, hcoe]

/-- Evaluation of a head-concatenation code forces its index term to be numeric. -/
theorem origCodeHeadConcatF_eval_index {R : ℕ → ℕ → ℕ → Prop} (r : ChoraRel3.{u} R)
    (M : UniverseModel.{u}) (trPred : HigherObj M.Carrier → HigherObj M.Carrier → Prop)
    {d : ℕ} (i a argsCode code : ChoraTerm)
    (hi : WellScopedChoraTerm d i = true) (ha : WellScopedChoraTerm d a = true)
    (hargs : WellScopedChoraTerm d argsCode = true)
    (hcode : WellScopedChoraTerm d code = true)
    (h : WellScopedChora d 0 (origCodeHeadConcatF.{u} r i a argsCode code) = true)
    (x : HigherObj M.Carrier) (env : Fin d → HigherObj M.Carrier)
    (cEnv : Fin 0 → MetaClass M.Carrier)
    (hE : ChoraEvalWith M trPred (origCodeHeadConcatF.{u} r i a argsCode code) h x env cEnv) :
    ∃ iv : ℕ, ChoraEvalTerm M i hi x env = baseObj M (M.natEmbed iv) := by
  unfold origCodeHeadConcatF at hE
  have hbody := wf_existsF_body h
  have hS1 := wf_andF_left hbody
  have hrest := wf_andF_right hbody
  have hli : WellScopedChoraTerm (d + 1) (liftTerm 1 i) = true := wellScoped_liftTerm 1 hi
  rw [existsF_eval_canon M trPred _ h hbody x env cEnv] at hE
  rcases hE with ⟨y, hy⟩
  rw [andF_eval_canon M trPred _ _ hbody hS1 hrest x (choraPushEnv y env) cEnv] at hy
  rcases hy with ⟨hS1E, _⟩
  rcases (stdNatF_eval M trPred (liftTerm 1 i) hS1 hli x (choraPushEnv y env) cEnv).1 hS1E with
    ⟨iv, hiv⟩
  exact ⟨iv, (eval_lift1 M i hli y x env hi).symm.trans hiv⟩

/-! ## Function-shape codes -/

theorem origCodeFuncShapeKindF_eval_cd (useTheta : Bool) (M : UniverseModel.{u})
    (trPred : HigherObj M.Carrier → HigherObj M.Carrier → Prop) {d cd : ℕ}
    (kind argsCode code : ChoraTerm)
    (hk : WellScopedChoraTerm d kind = true)
    (hargs : WellScopedChoraTerm d argsCode = true)
    (hcode : WellScopedChoraTerm d code = true)
    (h : WellScopedChora d cd (origCodeFuncShapeKindF.{u} useTheta kind argsCode code) = true)
    (x : HigherObj M.Carrier) (env : Fin d → HigherObj M.Carrier)
    (cEnv : Fin cd → MetaClass M.Carrier) (kv av cv : ℕ)
    (hke : ChoraEvalTerm M kind hk x env = baseObj M (M.natEmbed kv))
    (hae : ChoraEvalTerm M argsCode hargs x env = baseObj M (M.natEmbed av))
    (hcoe : ChoraEvalTerm M code hcode x env = baseObj M (M.natEmbed cv))
    (hkv : kv = 1) :
    ChoraEvalWith M trPred (origCodeFuncShapeKindF.{u} useTheta kind argsCode code) h x env cEnv ↔
      ∃ (idx : ℕ) (ts : OrigTermList),
        (useTheta = false → hasThetaTermList ts = false) ∧
        av = origSyntaxListCode ts ∧ cv = origTermCode (.func idx ts) := by
  have h0 := origCodeFuncShapeKindF_wellScoped (useTheta := useTheta) hk hargs hcode
  rw [choraEvalWith_cd_drop M trPred _ h0 h x env cEnv]
  unfold origCodeFuncShapeKindF
  have hbody := wf_existsF_body h0
  have hbody2 := wf_existsF_body hbody
  have hstd := wf_andF_left hbody2
  have hrest := wf_andF_right hbody2
  have hgen := wf_andF_left hrest
  have hfunc := wf_andF_right hrest
  have hk2 : WellScopedChoraTerm (d + 2) (liftTerm 2 kind) = true := wellScoped_liftTerm 2 hk
  have ha2 : WellScopedChoraTerm (d + 2) (liftTerm 2 argsCode) = true :=
    wellScoped_liftTerm 2 hargs
  have hc2 : WellScopedChoraTerm (d + 2) (liftTerm 2 code) = true := wellScoped_liftTerm 2 hcode
  have hvar1 : WellScopedChoraTerm (d + 2) (var 1) = true :=
    wellScoped_var (d := d + 2) (k := 1) (by omega)
  have hvar0 : WellScopedChoraTerm (d + 2) (var 0) = true :=
    wellScoped_var (d := d + 2) (by omega)
  rw [existsF_eval_canon M trPred _ h0 hbody x env Fin.elim0]
  constructor
  · rintro ⟨y1, hy1⟩
    rw [existsF_eval_canon M trPred _ hbody hbody2 x (choraPushEnv y1 env) Fin.elim0] at hy1
    rcases hy1 with ⟨y0, hy0⟩
    let env8 : Fin (d + 2) → HigherObj M.Carrier := choraPushEnv y0 (choraPushEnv y1 env)
    rw [andF_eval_canon M trPred _ _ hbody2 hstd hrest x env8 Fin.elim0] at hy0
    rcases hy0 with ⟨hstdE, hy0⟩
    rw [andF_eval_canon M trPred _ _ hrest hgen hfunc x env8 Fin.elim0] at hy0
    rcases hy0 with ⟨hgenE, hfuncE⟩
    have h1v : ChoraEvalTerm M (var 1) hvar1 x env8 = y1 := by
      rw [choraEvalTerm_var_succ_auto M y0 x (choraPushEnv y1 env) hvar1]
      exact choraEvalTerm_var_zero M y1 x env _
    rcases (stdNatF_eval M trPred (var 1) hstd hvar1 x env8 Fin.elim0).1 hstdE with
      ⟨ar, har⟩
    have hare : ChoraEvalTerm M (var 1) hvar1 x env8 = baseObj M (M.natEmbed ar) := by
      rw [h1v]; exact har
    have hkev : ChoraEvalTerm M (liftTerm 2 kind) hk2 x env8 = baseObj M (M.natEmbed kv) := by
      rw [eval_lift2 M kind hk2 y0 y1 x env hk, hke]
    have haev : ChoraEvalTerm M (liftTerm 2 argsCode) ha2 x env8 = baseObj M (M.natEmbed av) := by
      rw [eval_lift2 M argsCode ha2 y0 y1 x env hargs, hae]
    have hgenV := (origSyntaxGenF_eval_nat M trPred useTheta (liftTerm 2 kind)
      (liftTerm 2 argsCode) (var 1) hk2 ha2 hvar1 hgen x env8 Fin.elim0 kv av ar
      hkev haev hare).1 hgenE
    rcases hgenV with ⟨hk0, _, _⟩ | ⟨hk1, ts, hts, hArgs, hLen⟩ | ⟨hk2', _, _⟩
    · omega
    · have hidx := origCodeHeadConcatF_eval_index origSymFuncR M trPred (var 0) (var 1)
        (liftTerm 2 argsCode) (liftTerm 2 code) hvar0 hvar1 ha2 hc2 hfunc x env8 Fin.elim0 hfuncE
      rcases hidx with ⟨idx, hidxE⟩
      have hcoe' : ChoraEvalTerm M (liftTerm 2 code) hc2 x env8 = baseObj M (M.natEmbed cv) := by
        rw [eval_lift2 M code hc2 y0 y1 x env hcode, hcoe]
      rcases (origCodeHeadConcatF_eval_cd origSymFuncR M trPred (var 0) (var 1)
        (liftTerm 2 argsCode) (liftTerm 2 code) hvar0 hvar1 ha2 hc2 hfunc x env8 Fin.elim0
        idx ar av cv hidxE hare haev hcoe').1 hfuncE with
        ⟨sv, B, hR, hB, hcv⟩
      have hsv : sv = symCode (.func ar idx) := (origSymFuncPred_iff_symCode idx ar sv).1 hR
      rw [hsv] at hcv
      have hB' : B = (toTokensTermList ts).map symCode := by
        apply origEncode_injective
        rw [← hB]
        simpa [origSyntaxListCode] using hArgs
      rw [hB', hLen] at hcv
      exact ⟨idx, ts, hts, hArgs, by simpa [origTermCode, toTokensTerm, List.map_append] using hcv⟩
    · omega
  · rintro ⟨idx, ts, hts, hArgs, hcv⟩
    let y1 : HigherObj M.Carrier := baseObj M (M.natEmbed ts.len)
    let y0 : HigherObj M.Carrier := baseObj M (M.natEmbed idx)
    refine ⟨y1, ?_⟩
    rw [existsF_eval_canon M trPred _ hbody hbody2 x (choraPushEnv y1 env) Fin.elim0]
    refine ⟨y0, ?_⟩
    let env8 : Fin (d + 2) → HigherObj M.Carrier := choraPushEnv y0 (choraPushEnv y1 env)
    rw [andF_eval_canon M trPred _ _ hbody2 hstd hrest x env8 Fin.elim0]
    constructor
    · exact (stdNatF_eval M trPred (var 1) hstd hvar1 x env8 Fin.elim0).2
        ⟨ts.len, by
          rw [choraEvalTerm_var_succ_auto M y0 x (choraPushEnv y1 env) hvar1]
          exact choraEvalTerm_var_zero M y1 x env _⟩
    rw [andF_eval_canon M trPred _ _ hrest hgen hfunc x env8 Fin.elim0]
    constructor
    · refine (origSyntaxGenF_eval_nat M trPred useTheta (liftTerm 2 kind)
        (liftTerm 2 argsCode) (var 1) hk2 ha2 hvar1 hgen x env8 Fin.elim0 kv av ts.len
        ?_ ?_ ?_).2 ?_
      · rw [eval_lift2 M kind hk2 y0 y1 x env hk, hke]
      · rw [eval_lift2 M argsCode ha2 y0 y1 x env hargs, hae]
      · rw [choraEvalTerm_var_succ_auto M y0 x (choraPushEnv y1 env) hvar1]
        exact choraEvalTerm_var_zero M y1 x env _
      · exact Or.inr (Or.inl ⟨hkv, ts, hts, hArgs, rfl⟩)
    · refine (origCodeHeadConcatF_eval_cd origSymFuncR M trPred (var 0) (var 1)
        (liftTerm 2 argsCode) (liftTerm 2 code) hvar0 hvar1 ha2 hc2 hfunc x env8 Fin.elim0
        idx ts.len av cv ?_ ?_ ?_ ?_).2
        ⟨symCode (.func ts.len idx), (toTokensTermList ts).map symCode,
          (origSymFuncPred_iff_symCode idx ts.len _).2 rfl,
          by simpa [origSyntaxListCode] using hArgs, ?_⟩
      · exact choraEvalTerm_var_zero M y0 x _ hvar0
      · rw [choraEvalTerm_var_succ_auto M y0 x (choraPushEnv y1 env) hvar1]
        exact choraEvalTerm_var_zero M y1 x env _
      · rw [eval_lift2 M argsCode ha2 y0 y1 x env hargs, hae]
      · rw [eval_lift2 M code hc2 y0 y1 x env hcode, hcoe]
      · rw [hcv]
        simp [origTermCode, toTokensTerm, List.map_append]

theorem origCodeFuncShapeF_eval_cd (useTheta : Bool) (M : UniverseModel.{u})
    (trPred : HigherObj M.Carrier → HigherObj M.Carrier → Prop) {d cd : ℕ}
    (argsCode code : ChoraTerm)
    (hargs : WellScopedChoraTerm d argsCode = true)
    (hcode : WellScopedChoraTerm d code = true)
    (h : WellScopedChora d cd (origCodeFuncShapeF.{u} useTheta argsCode code) = true)
    (x : HigherObj M.Carrier) (env : Fin d → HigherObj M.Carrier)
    (cEnv : Fin cd → MetaClass M.Carrier) (av cv : ℕ)
    (hae : ChoraEvalTerm M argsCode hargs x env = baseObj M (M.natEmbed av))
    (hcoe : ChoraEvalTerm M code hcode x env = baseObj M (M.natEmbed cv)) :
    ChoraEvalWith M trPred (origCodeFuncShapeF.{u} useTheta argsCode code) h x env cEnv ↔
      ∃ (idx : ℕ) (ts : OrigTermList),
        (useTheta = false → hasThetaTermList ts = false) ∧
        av = origSyntaxListCode ts ∧ cv = origTermCode (.func idx ts) := by
  have h0 := origCodeFuncShapeF_wellScoped (useTheta := useTheta) hargs hcode
  rw [choraEvalWith_cd_drop M trPred _ h0 h x env cEnv]
  unfold origCodeFuncShapeF
  have hbody := wf_existsF_body h0
  have hconst := wf_andF_left hbody
  have hkind := wf_andF_right hbody
  have hvar0 : WellScopedChoraTerm (d + 1) (var 0) = true :=
    wellScoped_var (d := d + 1) (by omega)
  have hla : WellScopedChoraTerm (d + 1) (liftTerm 1 argsCode) = true :=
    wellScoped_liftTerm 1 hargs
  have hlc : WellScopedChoraTerm (d + 1) (liftTerm 1 code) = true :=
    wellScoped_liftTerm 1 hcode
  rw [existsF_eval_canon M trPred _ h0 hbody x env Fin.elim0]
  constructor
  · rintro ⟨y, hy⟩
    let env1 : Fin (d + 1) → HigherObj M.Carrier := choraPushEnv y env
    rw [andF_eval_canon M trPred _ _ hbody hconst hkind x env1 Fin.elim0] at hy
    rcases hy with ⟨hconstE, hkindE⟩
    have h1 := (constNatF_eval M trPred 1 (var 0) hconst hvar0 x env1 Fin.elim0).1 hconstE
    have hyEq : y = baseObj M (M.natEmbed 1) :=
      (choraEvalTerm_var_zero M y x env hvar0).symm.trans h1
    have hke : ChoraEvalTerm M (var 0) hvar0 x env1 = baseObj M (M.natEmbed 1) := by
      rw [choraEvalTerm_var_zero M y x env hvar0]; exact hyEq
    have hae' : ChoraEvalTerm M (liftTerm 1 argsCode) hla x env1 =
        baseObj M (M.natEmbed av) := by
      rw [eval_lift1 M argsCode hla y x env hargs, hae]
    have hcoe' : ChoraEvalTerm M (liftTerm 1 code) hlc x env1 =
        baseObj M (M.natEmbed cv) := by
      rw [eval_lift1 M code hlc y x env hcode, hcoe]
    exact (origCodeFuncShapeKindF_eval_cd useTheta M trPred (var 0) (liftTerm 1 argsCode)
      (liftTerm 1 code) hvar0 hla hlc hkind x env1 Fin.elim0 1 av cv hke hae' hcoe' rfl).1
      hkindE
  · rintro ⟨idx, ts, hts, hArgs, hcv⟩
    let y : HigherObj M.Carrier := baseObj M (M.natEmbed 1)
    refine ⟨y, ?_⟩
    let env1 : Fin (d + 1) → HigherObj M.Carrier := choraPushEnv y env
    rw [andF_eval_canon M trPred _ _ hbody hconst hkind x env1 Fin.elim0]
    constructor
    · exact (constNatF_eval M trPred 1 (var 0) hconst hvar0 x env1 Fin.elim0).2
        (choraEvalTerm_var_zero M y x env hvar0)
    · have hke : ChoraEvalTerm M (var 0) hvar0 x env1 = baseObj M (M.natEmbed 1) :=
        choraEvalTerm_var_zero M y x env hvar0
      have hae' : ChoraEvalTerm M (liftTerm 1 argsCode) hla x env1 =
          baseObj M (M.natEmbed av) := by
        rw [eval_lift1 M argsCode hla y x env hargs, hae]
      have hcoe' : ChoraEvalTerm M (liftTerm 1 code) hlc x env1 =
          baseObj M (M.natEmbed cv) := by
        rw [eval_lift1 M code hlc y x env hcode, hcoe]
      exact (origCodeFuncShapeKindF_eval_cd useTheta M trPred (var 0) (liftTerm 1 argsCode)
        (liftTerm 1 code) hvar0 hla hlc hkind x env1 Fin.elim0 1 av cv hke hae' hcoe' rfl).2
        ⟨idx, ts, hts, hArgs, hcv⟩

/-! ## Semantic code predicates for the term clauses -/

/-- `e` is the code of an argument list `ts` and `v` the code of the function term
`.func i ts`. -/
def TermFuncCode (useTheta : Bool) (e v : ℕ) : Prop :=
  ∃ (i : ℕ) (ts : OrigTermList),
    (useTheta = false → hasThetaTermList ts = false) ∧
      e = origSyntaxListCode ts ∧ v = origTermCode (.func i ts)

/-- `e` is the code of a term `s` and `v` the code of its universe shift. -/
def TermUnivCode (useTheta : Bool) (e v : ℕ) : Prop :=
  ∃ s : OrigTerm, (useTheta = false → hasThetaTerm s = false) ∧
    e = origTermCode s ∧ v = origTermCode (.univ s)

/-- `e` is the code of a term `s` and `v` the code of its theta shift. -/
def TermThetaCode (e v : ℕ) : Prop :=
  ∃ s : OrigTerm, e = origTermCode s ∧ v = origTermCode (.theta s)
