/-
Copyright (c) 2026 Project Chora. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Project Chora
-/
module

public import Chora.OrigSyntaxEvalFormClosureF

/-!
# Evaluation of the original-syntax closure formula
-/
set_option linter.style.longLine false
set_option linter.unusedSimpArgs false
set_option linter.style.multiGoal false
set_option linter.style.numericProjections false
set_option linter.longDeclaration false
@[expose] public section

theorem origSyntaxGenF_eval_nat (M : UniverseModel.{u})
    (trPred : HigherObj M.Carrier → HigherObj M.Carrier → Prop)
    (allowTheta : Bool) {d : ℕ} (kind code arity : ChoraTerm)
    (hk : WellScopedChoraTerm d kind = true) (hc : WellScopedChoraTerm d code = true)
    (ha : WellScopedChoraTerm d arity = true)
    (h : WellScopedChora d 0 (origSyntaxGenF.{u} allowTheta kind code arity) = true)
    (x : HigherObj M.Carrier) (env : Fin d → HigherObj M.Carrier)
    (cEnv : Fin 0 → MetaClass M.Carrier) (kv cv av : ℕ)
    (hke : ChoraEvalTerm M kind hk x env = baseObj M (M.natEmbed kv))
    (hce : ChoraEvalTerm M code hc x env = baseObj M (M.natEmbed cv))
    (hae : ChoraEvalTerm M arity ha x env = baseObj M (M.natEmbed av)) :
    ChoraEvalWith M trPred (origSyntaxGenF.{u} allowTheta kind code arity) h x env cEnv ↔
      (kv = 0 ∧ av = 0 ∧ ∃ t : OrigTerm,
        (allowTheta = false → hasThetaTerm t = false) ∧ cv = origSyntaxTermCode t) ∨
      (kv = 1 ∧ ∃ ts : OrigTermList,
        (allowTheta = false → hasThetaTermList ts = false) ∧
          cv = origSyntaxListCode ts ∧ av = ts.len) ∨
      (kv = 2 ∧ av = 0 ∧ ∃ P : OrigFormula,
        (allowTheta = false → hasTheta P = false) ∧ cv = origMetaCode P) := by
  unfold origSyntaxGenF at h ⊢
  have hkind := wf_andF_left h
  have hrest := wf_andF_right h
  have hcode := wf_andF_left hrest
  have hrest2 := wf_andF_right hrest
  have harity := wf_andF_left hrest2
  have hforall := wf_andF_right hrest2
  have hImp := wf_forallF_body hforall
  have hClosedWs := wf_impF_left hImp
  have hMemWs := wf_impF_right hImp
  rw [andF_eval_canon M trPred _ _ h hkind hrest x env cEnv]
  rw [andF_eval_canon M trPred _ _ hrest hcode hrest2 x env cEnv]
  rw [andF_eval_canon M trPred _ _ hrest2 harity hforall x env cEnv]
  constructor
  · rintro ⟨_, _, _, hforallE⟩
    have hImpE := (forallF_eval_canon M trPred _ hforall hImp x env cEnv).1 hforallE
    have hImpApp := hImpE (origSyntaxGoodG M allowTheta)
    have hImpF := (impF_eval_canon M trPred _ _ hImp hClosedWs hMemWs x
      (choraPushEnv (origSyntaxGoodG M allowTheta) env) cEnv).1 hImpApp
    have hClosedAt := (choraEvalWith_proof_irrel M trPred
      (origSyntaxClosedF.{u} allowTheta (var 0)) hClosedWs
      (origSyntaxClosedF_wellScoped (d := d + 1)
        (wellScoped_var (d := d + 1) (by omega)))
      x (choraPushEnv (origSyntaxGoodG M allowTheta) env) cEnv).2
      (origSyntaxGoodG_closed M trPred allowTheta x env cEnv)
    have hMemE := hImpF hClosedAt
    have hvalid : OrigSyntaxValid allowTheta kv cv av := by
      apply (origSyntaxGoodG_mem_iff M allowTheta kv cv av).1
      have hvar0 : WellScopedChoraTerm (d + 1) (var 0) = true :=
        wellScoped_var (d := d + 1) (by omega)
      have hlk := wellScoped_liftTerm 1 hk
      have hlc := wellScoped_liftTerm 1 hc
      have hla := wellScoped_liftTerm 1 ha
      have hkEv : ChoraEvalTerm M (liftTerm 1 kind) hlk x
          (choraPushEnv (origSyntaxGoodG M allowTheta) env) = baseObj M (M.natEmbed kv) := by
        rw [eval_lift1 M kind hlk _ x env hk, hke]
      have hcEv : ChoraEvalTerm M (liftTerm 1 code) hlc x
          (choraPushEnv (origSyntaxGoodG M allowTheta) env) = baseObj M (M.natEmbed cv) := by
        rw [eval_lift1 M code hlc _ x env hc, hce]
      have haEv : ChoraEvalTerm M (liftTerm 1 arity) hla x
          (choraPushEnv (origSyntaxGoodG M allowTheta) env) = baseObj M (M.natEmbed av) := by
        rw [eval_lift1 M arity hla _ x env ha, hae]
      have hmem := (origSyntaxMemF_eval_nat M trPred (liftTerm 1 kind) (liftTerm 1 code)
        (liftTerm 1 arity) (var 0) hlk hlc hla hvar0 hMemWs x
        (choraPushEnv (origSyntaxGoodG M allowTheta) env) cEnv kv cv av
        hkEv hcEv haEv).1 hMemE
      rwa [choraEvalTerm_var_zero M (origSyntaxGoodG M allowTheta) x env hvar0] at hmem
    exact hvalid
  · intro hV
    refine ⟨?_, ?_, ?_, ?_⟩
    · exact (stdNatF_eval M trPred kind hkind hk x env cEnv).2 ⟨kv, hke⟩
    · exact (stdNatF_eval M trPred code hcode hc x env cEnv).2 ⟨cv, hce⟩
    · exact (stdNatF_eval M trPred arity harity ha x env cEnv).2 ⟨av, hae⟩
    · rw [forallF_eval_canon M trPred _ hforall hImp x env cEnv]
      intro G
      rw [impF_eval_canon M trPred _ _ hImp hClosedWs hMemWs x
        (choraPushEnv G env) cEnv]
      intro hClosedE
      have hGterm : WellScopedChoraTerm (d + 1) (var 0) = true :=
        wellScoped_var (d := d + 1) (by omega)
      have rulesG := origSyntaxClosedF_ruleEvals M trPred allowTheta (var 0) hGterm
        hClosedWs x (choraPushEnv G env) cEnv hClosedE
      have hmem := origSyntaxValid_closed_mem M trPred allowTheta (var 0) hGterm x
        (choraPushEnv G env) cEnv rulesG hV
      have hlk := wellScoped_liftTerm 1 hk
      have hlc := wellScoped_liftTerm 1 hc
      have hla := wellScoped_liftTerm 1 ha
      have hkEv : ChoraEvalTerm M (liftTerm 1 kind) hlk x (choraPushEnv G env) =
          baseObj M (M.natEmbed kv) := by
        rw [eval_lift1 M kind hlk G x env hk, hke]
      have hcEv : ChoraEvalTerm M (liftTerm 1 code) hlc x (choraPushEnv G env) =
          baseObj M (M.natEmbed cv) := by
        rw [eval_lift1 M code hlc G x env hc, hce]
      have haEv : ChoraEvalTerm M (liftTerm 1 arity) hla x (choraPushEnv G env) =
          baseObj M (M.natEmbed av) := by
        rw [eval_lift1 M arity hla G x env ha, hae]
      exact (origSyntaxMemF_eval_nat M trPred (liftTerm 1 kind) (liftTerm 1 code)
        (liftTerm 1 arity) (var 0) hlk hlc hla hGterm hMemWs x
        (choraPushEnv G env) cEnv kv cv av hkEv hcEv haEv).2 hmem

theorem origSyntaxF_eval_nat (M : UniverseModel.{u})
    (trPred : HigherObj M.Carrier → HigherObj M.Carrier → Prop) {d : ℕ}
    (kind code arity : ChoraTerm)
    (hk : WellScopedChoraTerm d kind = true) (hc : WellScopedChoraTerm d code = true)
    (ha : WellScopedChoraTerm d arity = true)
    (h : WellScopedChora d 0 (origSyntaxF.{u} kind code arity) = true)
    (x : HigherObj M.Carrier) (env : Fin d → HigherObj M.Carrier)
    (cEnv : Fin 0 → MetaClass M.Carrier) (kv cv av : ℕ)
    (hke : ChoraEvalTerm M kind hk x env = baseObj M (M.natEmbed kv))
    (hce : ChoraEvalTerm M code hc x env = baseObj M (M.natEmbed cv))
    (hae : ChoraEvalTerm M arity ha x env = baseObj M (M.natEmbed av)) :
    ChoraEvalWith M trPred (origSyntaxF.{u} kind code arity) h x env cEnv ↔
      (kv = 0 ∧ av = 0 ∧ ∃ t : OrigTerm, cv = origSyntaxTermCode t) ∨
      (kv = 1 ∧ ∃ ts : OrigTermList, cv = origSyntaxListCode ts ∧ av = ts.len) ∨
      (kv = 2 ∧ av = 0 ∧ ∃ P : OrigFormula, cv = origMetaCode P) := by
  have hmain := origSyntaxGenF_eval_nat M trPred true kind code arity hk hc ha h x env cEnv
    kv cv av hke hce hae
  simpa [origSyntaxF] using hmain

theorem origNoThetaSyntaxF_eval_nat (M : UniverseModel.{u})
    (trPred : HigherObj M.Carrier → HigherObj M.Carrier → Prop) {d : ℕ}
    (kind code arity : ChoraTerm)
    (hk : WellScopedChoraTerm d kind = true) (hc : WellScopedChoraTerm d code = true)
    (ha : WellScopedChoraTerm d arity = true)
    (h : WellScopedChora d 0 (origNoThetaSyntaxF.{u} kind code arity) = true)
    (x : HigherObj M.Carrier) (env : Fin d → HigherObj M.Carrier)
    (cEnv : Fin 0 → MetaClass M.Carrier) (kv cv av : ℕ)
    (hke : ChoraEvalTerm M kind hk x env = baseObj M (M.natEmbed kv))
    (hce : ChoraEvalTerm M code hc x env = baseObj M (M.natEmbed cv))
    (hae : ChoraEvalTerm M arity ha x env = baseObj M (M.natEmbed av)) :
    ChoraEvalWith M trPred (origNoThetaSyntaxF.{u} kind code arity) h x env cEnv ↔
      (kv = 0 ∧ av = 0 ∧ ∃ t : OrigTerm,
        hasThetaTerm t = false ∧ cv = origSyntaxTermCode t) ∨
      (kv = 1 ∧ ∃ ts : OrigTermList,
        hasThetaTermList ts = false ∧ cv = origSyntaxListCode ts ∧ av = ts.len) ∨
      (kv = 2 ∧ av = 0 ∧ ∃ P : OrigFormula,
        hasTheta P = false ∧ cv = origMetaCode P) := by
  have hmain := origSyntaxGenF_eval_nat M trPred false kind code arity hk hc ha h x env cEnv
    kv cv av hke hce hae
  simpa [origNoThetaSyntaxF] using hmain

theorem origNoThetaFormF_eval_nat (M : UniverseModel.{u})
    (trPred : HigherObj M.Carrier → HigherObj M.Carrier → Prop) {d : ℕ}
    (c : ChoraTerm) (hc : WellScopedChoraTerm d c = true)
    (h : WellScopedChora d 0 (origNoThetaFormF.{u} c) = true)
    (x : HigherObj M.Carrier) (env : Fin d → HigherObj M.Carrier)
    (cEnv : Fin 0 → MetaClass M.Carrier) (cv : ℕ)
    (hce : ChoraEvalTerm M c hc x env = baseObj M (M.natEmbed cv)) :
    ChoraEvalWith M trPred (origNoThetaFormF.{u} c) h x env cEnv ↔
      ∃ P : OrigFormula, hasTheta P = false ∧ cv = origMetaCode P := by
  have hbody := wf_existsF_body (wf_existsF_body h)
  have hkind := wf_andF_left hbody
  have hrest := wf_andF_right hbody
  have harity := wf_andF_left hrest
  have hsyn := wf_andF_right hrest
  have hvar1 : WellScopedChoraTerm (d + 2) (var 1) = true :=
    wellScoped_var (d := d + 2) (k := 1) (by omega)
  have hvar0 : WellScopedChoraTerm (d + 2) (var 0) = true :=
    wellScoped_var (d := d + 2) (by omega)
  have hl2c : WellScopedChoraTerm (d + 2) (liftTerm 2 c) = true := wellScoped_liftTerm 2 hc
  unfold origNoThetaFormF
  rw [existsF_eval_canon M trPred _ h (wf_existsF_body h) x env cEnv]
  constructor
  · rintro ⟨kw, hy⟩
    rw [existsF_eval_canon M trPred _ (wf_existsF_body h) hbody x
      (choraPushEnv kw env) cEnv] at hy
    rcases hy with ⟨aw, hy⟩
    rw [andF_eval_canon M trPred _ _ hbody hkind hrest x
      (choraPushEnv aw (choraPushEnv kw env)) cEnv] at hy
    rcases hy with ⟨hkindE, hrestE⟩
    rw [andF_eval_canon M trPred _ _ hrest harity hsyn x _ cEnv] at hrestE
    rcases hrestE with ⟨harityE, hsynE⟩
    rcases (constNatF_eval M trPred 2 (var 1) hkind hvar1 x _ cEnv).1 hkindE with h2v
    rcases (constNatF_eval M trPred 0 (var 0) harity hvar0 x _ cEnv).1 harityE with h0v
    have hvar1e : ChoraEvalTerm M (var 1) hvar1 x
        (choraPushEnv aw (choraPushEnv kw env)) = kw := by
      rw [choraEvalTerm_var_succ_auto M aw x (choraPushEnv kw env) hvar1]
      exact choraEvalTerm_var_zero M kw x env _
    have hvar0e : ChoraEvalTerm M (var 0) hvar0 x
        (choraPushEnv aw (choraPushEnv kw env)) = aw :=
      choraEvalTerm_var_zero M aw x (choraPushEnv kw env) hvar0
    have hkwEq : kw = baseObj M (M.natEmbed 2) := by rw [← hvar1e]; exact h2v
    have hawEq : aw = baseObj M (M.natEmbed 0) := by rw [← hvar0e]; exact h0v
    have h1E : ChoraEvalTerm M (var 1) hvar1 x
        (choraPushEnv aw (choraPushEnv kw env)) = baseObj M (M.natEmbed 2) := by
      rw [hvar1e]; exact hkwEq
    have h0E : ChoraEvalTerm M (var 0) hvar0 x
        (choraPushEnv aw (choraPushEnv kw env)) = baseObj M (M.natEmbed 0) := by
      rw [hvar0e]; exact hawEq
    have hcE : ChoraEvalTerm M (liftTerm 2 c) hl2c x
        (choraPushEnv aw (choraPushEnv kw env)) = baseObj M (M.natEmbed cv) := by
      rw [eval_lift2 M c hl2c aw kw x env hc, hce]
    have hsynV := (origNoThetaSyntaxF_eval_nat M trPred (var 1) (liftTerm 2 c) (var 0)
      hvar1 hl2c hvar0 hsyn x (choraPushEnv aw (choraPushEnv kw env)) cEnv 2 cv 0
      h1E hcE h0E).1 hsynE
    rcases hsynV with h0 | h1 | h2
    · exact absurd h0.1 (by decide)
    · exact absurd h1.1 (by decide)
    · exact h2.2.2
  · rintro ⟨P, hθ, hcv⟩
    refine ⟨baseObj M (M.natEmbed 2), ?_⟩
    rw [existsF_eval_canon M trPred _ (wf_existsF_body h) hbody x _ cEnv]
    refine ⟨baseObj M (M.natEmbed 0), ?_⟩
    rw [andF_eval_canon M trPred _ _ hbody hkind hrest x _ cEnv]
    constructor
    · exact (constNatF_eval M trPred 2 (var 1) hkind hvar1 x _ cEnv).2 (by
        rw [choraEvalTerm_var_succ_auto M _ x _ hvar1]
        exact choraEvalTerm_var_zero M _ x env _)
    rw [andF_eval_canon M trPred _ _ hrest harity hsyn x _ cEnv]
    constructor
    · exact (constNatF_eval M trPred 0 (var 0) harity hvar0 x _ cEnv).2
        (choraEvalTerm_var_zero M _ x _ hvar0)
    · exact (origNoThetaSyntaxF_eval_nat M trPred (var 1) (liftTerm 2 c) (var 0)
        hvar1 hl2c hvar0 hsyn x _ cEnv 2 cv 0
        (by rw [choraEvalTerm_var_succ_auto M _ x _ hvar1]; exact choraEvalTerm_var_zero M _ x env _)
        (by rw [eval_lift2 M c hl2c _ _ x env hc, hce])
        (choraEvalTerm_var_zero M _ x _ hvar0)).2
        (Or.inr (Or.inr ⟨rfl, rfl, P, hθ, hcv⟩))
