/-
Copyright (c) 2026 Project Chora. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Project Chora
-/
module

public import Chora.OrigSyntaxEvalTermBaseF

/-!
# Evaluation of the atomic gadgets of the formula constructors

This module evaluates the formula child gadget, the five-fold concatenation
gadget and the any-variable gadget, and exposes the generic child interface for
`origSyntaxFormChildF`.
-/
set_option linter.style.longLine false
set_option linter.unusedSimpArgs false
set_option linter.style.multiGoal false
set_option linter.style.numericProjections false
set_option linter.longDeclaration false
@[expose] public section

theorem origSyntaxFormChildF_eval_nat (M : UniverseModel.{u})
    (trPred : HigherObj M.Carrier → HigherObj M.Carrier → Prop) {d : ℕ}
    (c G : ChoraTerm) (hc : WellScopedChoraTerm d c = true)
    (hG : WellScopedChoraTerm d G = true)
    (h : WellScopedChora d 0 (origSyntaxFormChildF c G) = true)
    (x : HigherObj M.Carrier) (env : Fin d → HigherObj M.Carrier)
    (cEnv : Fin 0 → MetaClass M.Carrier) (cv : ℕ)
    (hce : ChoraEvalTerm M c hc x env = baseObj M (M.natEmbed cv))
    (gv : HigherObj M.Carrier) (hGv : ChoraEvalTerm M G hG x env = gv) :
    ChoraEvalWith M trPred (origSyntaxFormChildF c G) h x env cEnv ↔
      higherMem M (baseObj M (M.natEmbed (code3 2 cv 0))) gv := by
  have h1 : WellScopedChora (d + 1) 0
      (existsF (andF (constNatF 2 (var 1)) (andF (constNatF 0 (var 0))
        (origSyntaxMemF (var 1) (liftTerm 2 c) (var 0) (liftTerm 2 G))))) = true :=
    wf_existsF_body h
  have hbody : WellScopedChora (d + 2) 0
      (andF (constNatF 2 (var 1)) (andF (constNatF 0 (var 0))
        (origSyntaxMemF (var 1) (liftTerm 2 c) (var 0) (liftTerm 2 G)))) = true :=
    wf_existsF_body h1
  have hc2 := wf_andF_left hbody
  have hrest := wf_andF_right hbody
  have hc0 := wf_andF_left hrest
  have hmem := wf_andF_right hrest
  have hvar1 : WellScopedChoraTerm (d + 2) (var 1) = true :=
    wellScoped_var (d := d + 2) (k := 1) (by omega)
  have hvar0 : WellScopedChoraTerm (d + 2) (var 0) = true :=
    wellScoped_var (d := d + 2) (by omega)
  have hlc : WellScopedChoraTerm (d + 2) (liftTerm 2 c) = true := wellScoped_liftTerm 2 hc
  have hlG : WellScopedChoraTerm (d + 2) (liftTerm 2 G) = true := wellScoped_liftTerm 2 hG
  unfold origSyntaxFormChildF
  rw [existsF_eval_canon M trPred _ h h1 x env cEnv]
  constructor
  · rintro ⟨y1, hy⟩
    rw [existsF_eval_canon M trPred _ h1 hbody x (choraPushEnv y1 env) cEnv] at hy
    rcases hy with ⟨y0, hy⟩
    rw [andF_eval_canon M trPred _ _ hbody hc2 hrest x
      (choraPushEnv y0 (choraPushEnv y1 env)) cEnv] at hy
    rcases hy with ⟨hc2E, hrestE⟩
    rw [andF_eval_canon M trPred _ _ hrest hc0 hmem x _ cEnv] at hrestE
    rcases hrestE with ⟨hc0E, hmemE⟩
    have hc2Eq := (constNatF_eval M trPred 2 (var 1) hc2 hvar1 x _ cEnv).1 hc2E
    have hc0Eq := (constNatF_eval M trPred 0 (var 0) hc0 hvar0 x _ cEnv).1 hc0E
    have hv1 : ChoraEvalTerm M (var 1) hvar1 x
        (choraPushEnv y0 (choraPushEnv y1 env)) = y1 := by
      rw [choraEvalTerm_var_succ_auto M y0 x (choraPushEnv y1 env) hvar1]
      exact choraEvalTerm_var_zero M y1 x env _
    have hv0 : ChoraEvalTerm M (var 0) hvar0 x
        (choraPushEnv y0 (choraPushEnv y1 env)) = y0 :=
      choraEvalTerm_var_zero M y0 x (choraPushEnv y1 env) hvar0
    have hy1 : y1 = baseObj M (M.natEmbed 2) := by rw [← hv1]; exact hc2Eq
    have hy0 : y0 = baseObj M (M.natEmbed 0) := by rw [← hv0]; exact hc0Eq
    have hv1E : ChoraEvalTerm M (var 1) hvar1 x
        (choraPushEnv y0 (choraPushEnv y1 env))
        = baseObj M (M.natEmbed 2) := by rw [hv1]; exact hy1
    have hv0E : ChoraEvalTerm M (var 0) hvar0 x
        (choraPushEnv y0 (choraPushEnv y1 env))
        = baseObj M (M.natEmbed 0) := by rw [hv0]; exact hy0
    have hcE : ChoraEvalTerm M (liftTerm 2 c) hlc x
        (choraPushEnv y0 (choraPushEnv y1 env)) = baseObj M (M.natEmbed cv) := by
      rw [eval_lift2 M c hlc y0 y1 x env hc, hce]
    have hGE : ChoraEvalTerm M (liftTerm 2 G) hlG x
        (choraPushEnv y0 (choraPushEnv y1 env)) = gv := by
      rw [eval_lift2 M G hlG y0 y1 x env hG, hGv]
    have hm := (origSyntaxMemF_eval_nat M trPred (var 1) (liftTerm 2 c) (var 0) (liftTerm 2 G)
      hvar1 hlc hvar0 hlG hmem x (choraPushEnv y0 (choraPushEnv y1 env)) cEnv 2 cv 0
      hv1E hcE hv0E).1 hmemE
    rwa [hGE] at hm
  · intro hmemv
    refine ⟨baseObj M (M.natEmbed 2), ?_⟩
    rw [existsF_eval_canon M trPred _ h1 hbody x _ cEnv]
    refine ⟨baseObj M (M.natEmbed 0), ?_⟩
    rw [andF_eval_canon M trPred _ _ hbody hc2 hrest x _ cEnv]
    constructor
    · exact (constNatF_eval M trPred 2 (var 1) hc2 hvar1 x _ cEnv).2 (by
        rw [choraEvalTerm_var_succ_auto M _ x _ hvar1]
        exact choraEvalTerm_var_zero M _ x env _)
    rw [andF_eval_canon M trPred _ _ hrest hc0 hmem x _ cEnv]
    constructor
    · exact (constNatF_eval M trPred 0 (var 0) hc0 hvar0 x _ cEnv).2
        (choraEvalTerm_var_zero M _ x _ hvar0)
    · exact (origSyntaxMemF_eval_nat M trPred (var 1) (liftTerm 2 c) (var 0) (liftTerm 2 G)
        hvar1 hlc hvar0 hlG hmem x _ cEnv 2 cv 0
        (by rw [choraEvalTerm_var_succ_auto M _ x _ hvar1]; exact choraEvalTerm_var_zero M _ x env _)
        (by rw [eval_lift2 M c hlc _ _ x env hc, hce])
        (choraEvalTerm_var_zero M _ x _ hvar0)).2 (by
          rw [eval_lift2 M G hlG _ _ x env hG, hGv]; exact hmemv)

theorem origSyntaxFormChildF_childEval (M : UniverseModel.{u})
    (trPred : HigherObj M.Carrier → HigherObj M.Carrier → Prop) :
    origSyntaxChildEval M trPred origSyntaxFormChildF 2 := by
  intro e t g ht hg hws x env cEnv tv htv gv hgv
  exact origSyntaxFormChildF_eval_nat M trPred t g ht hg hws x env cEnv tv htv gv hgv

/-- Evaluation of the five-fold concatenation gadget. -/
theorem origSyntaxCat5F_eval_gen (M : UniverseModel.{u})
    (trPred : HigherObj M.Carrier → HigherObj M.Carrier → Prop) {d : ℕ}
    (a b c d' e res : ChoraTerm) (ha : WellScopedChoraTerm d a = true)
    (hb : WellScopedChoraTerm d b = true) (hc : WellScopedChoraTerm d c = true)
    (hd : WellScopedChoraTerm d d' = true) (he : WellScopedChoraTerm d e = true)
    (hr : WellScopedChoraTerm d res = true)
    (h : WellScopedChora d 0 (origSyntaxCat5F.{u} a b c d' e res) = true)
    (x : HigherObj M.Carrier) (env : Fin d → HigherObj M.Carrier)
    (cEnv : Fin 0 → MetaClass M.Carrier) (av bv cv dv ev rv : ℕ)
    (hae : ChoraEvalTerm M a ha x env = baseObj M (M.natEmbed av))
    (hbe : ChoraEvalTerm M b hb x env = baseObj M (M.natEmbed bv))
    (hce : ChoraEvalTerm M c hc x env = baseObj M (M.natEmbed cv))
    (hde : ChoraEvalTerm M d' hd x env = baseObj M (M.natEmbed dv))
    (hee : ChoraEvalTerm M e he x env = baseObj M (M.natEmbed ev))
    (hre : ChoraEvalTerm M res hr x env = baseObj M (M.natEmbed rv)) :
    ChoraEvalWith M trPred (origSyntaxCat5F.{u} a b c d' e res) h x env cEnv ↔
      ∃ A B C D E : List ℕ, av = origEncode A ∧ bv = origEncode B ∧
        cv = origEncode C ∧ dv = origEncode D ∧ ev = origEncode E ∧
        rv = origEncode (A ++ B ++ C ++ D ++ E) := by
  have hbody : WellScopedChora (d + 1) 0
      (andF (stdNatF (var 0))
        (andF (origSeqConcat4F.{u} (liftTerm 1 a) (liftTerm 1 b) (liftTerm 1 c)
            (liftTerm 1 d') (var 0))
          (origSeqConcatF.{u} (var 0) (liftTerm 1 e) (liftTerm 1 res)))) = true :=
    wf_existsF_body h
  have hstd := wf_andF_left hbody
  have hrest := wf_andF_right hbody
  have h4 := wf_andF_left hrest
  have h2 := wf_andF_right hrest
  have hvar : WellScopedChoraTerm (d + 1) (var 0) = true :=
    wellScoped_var (d := d + 1) (by omega)
  have hla := wellScoped_liftTerm 1 ha
  have hlb := wellScoped_liftTerm 1 hb
  have hlc := wellScoped_liftTerm 1 hc
  have hld := wellScoped_liftTerm 1 hd
  have hle := wellScoped_liftTerm 1 he
  have hlr := wellScoped_liftTerm 1 hr
  unfold origSyntaxCat5F
  rw [existsF_eval_canon M trPred _ h hbody x env cEnv]
  constructor
  · rintro ⟨w, hw⟩
    rw [andF_eval_canon M trPred _ _ hbody hstd hrest x (choraPushEnv w env) cEnv] at hw
    rcases hw with ⟨hstdE, hrestE⟩
    rw [andF_eval_canon M trPred _ _ hrest h4 h2 x (choraPushEnv w env) cEnv] at hrestE
    rcases hrestE with ⟨h4E, h2E⟩
    rcases (stdNatF_eval M trPred (var 0) hstd hvar x (choraPushEnv w env) cEnv).1 hstdE with
      ⟨wv, hwv⟩
    have hwvE : ChoraEvalTerm M (var 0) hvar x (choraPushEnv w env) =
        baseObj M (M.natEmbed wv) := hwv
    have hlaE : ChoraEvalTerm M (liftTerm 1 a) hla x (choraPushEnv w env) =
        baseObj M (M.natEmbed av) := by rw [eval_lift1 M a hla w x env ha, hae]
    have hlbE : ChoraEvalTerm M (liftTerm 1 b) hlb x (choraPushEnv w env) =
        baseObj M (M.natEmbed bv) := by rw [eval_lift1 M b hlb w x env hb, hbe]
    have hlcE : ChoraEvalTerm M (liftTerm 1 c) hlc x (choraPushEnv w env) =
        baseObj M (M.natEmbed cv) := by rw [eval_lift1 M c hlc w x env hc, hce]
    have hldE : ChoraEvalTerm M (liftTerm 1 d') hld x (choraPushEnv w env) =
        baseObj M (M.natEmbed dv) := by rw [eval_lift1 M d' hld w x env hd, hde]
    have hleE : ChoraEvalTerm M (liftTerm 1 e) hle x (choraPushEnv w env) =
        baseObj M (M.natEmbed ev) := by rw [eval_lift1 M e hle w x env he, hee]
    have hlrE : ChoraEvalTerm M (liftTerm 1 res) hlr x (choraPushEnv w env) =
        baseObj M (M.natEmbed rv) := by rw [eval_lift1 M res hlr w x env hr, hre]
    have h4R := (origSeqConcat4F_eval_nat M trPred (liftTerm 1 a) (liftTerm 1 b)
      (liftTerm 1 c) (liftTerm 1 d') (var 0) hla hlb hlc hld hvar h4
      x (choraPushEnv w env) cEnv av bv cv dv wv hlaE hlbE hlcE hldE hwvE).1 h4E
    have h2R := (origSeqConcatF_eval_nat M trPred (var 0) (liftTerm 1 e) (liftTerm 1 res)
      hvar hle hlr h2 x (choraPushEnv w env) cEnv wv ev rv hwvE hleE hlrE).1 h2E
    rcases h4R with ⟨A, B, C, D, hA, hB, hC, hD, hwv⟩
    rcases h2R with ⟨W, E, hWW, hE, hrv⟩
    have hW : W = A ++ B ++ C ++ D := origEncode_injective (hWW.symm.trans hwv)
    subst hW
    exact ⟨A, B, C, D, E, hA, hB, hC, hD, hE, hrv⟩
  · rintro ⟨A, B, C, D, E, hA, hB, hC, hD, hE, hrv⟩
    refine ⟨baseObj M (M.natEmbed (origEncode (A ++ B ++ C ++ D))), ?_⟩
    rw [andF_eval_canon M trPred _ _ hbody hstd hrest x _ cEnv]
    constructor
    · exact (stdNatF_eval M trPred (var 0) hstd hvar x _ cEnv).2
        ⟨origEncode (A ++ B ++ C ++ D), choraEvalTerm_var_zero M _ x env hvar⟩
    rw [andF_eval_canon M trPred _ _ hrest h4 h2 x _ cEnv]
    constructor
    · exact (origSeqConcat4F_eval_nat M trPred (liftTerm 1 a) (liftTerm 1 b)
        (liftTerm 1 c) (liftTerm 1 d') (var 0) hla hlb hlc hld hvar h4
        x _ cEnv av bv cv dv (origEncode (A ++ B ++ C ++ D))
        (by rw [eval_lift1 M a hla _ x env ha, hae])
        (by rw [eval_lift1 M b hlb _ x env hb, hbe])
        (by rw [eval_lift1 M c hlc _ x env hc, hce])
        (by rw [eval_lift1 M d' hld _ x env hd, hde])
        (choraEvalTerm_var_zero M _ x env hvar)).2
        ⟨A, B, C, D, hA, hB, hC, hD, rfl⟩
    · exact (origSeqConcatF_eval_nat M trPred (var 0) (liftTerm 1 e) (liftTerm 1 res)
        hvar hle hlr h2 x _ cEnv (origEncode (A ++ B ++ C ++ D)) ev rv
        (choraEvalTerm_var_zero M _ x env hvar)
        (by rw [eval_lift1 M e hle _ x env he, hee])
        (by rw [eval_lift1 M res hlr _ x env hr, hre])).2
        ⟨A ++ B ++ C ++ D, E, rfl, hE, hrv⟩

/-- Evaluation of the any-variable gadget. -/
theorem origSyntaxAnyVarF_eval_nat (M : UniverseModel.{u})
    (trPred : HigherObj M.Carrier → HigherObj M.Carrier → Prop) {d : ℕ}
    (c : ChoraTerm) (hc : WellScopedChoraTerm d c = true)
    (h : WellScopedChora d 0 (origSyntaxAnyVarF.{u} c) = true)
    (x : HigherObj M.Carrier) (env : Fin d → HigherObj M.Carrier)
    (cEnv : Fin 0 → MetaClass M.Carrier) (cv : ℕ)
    (hce : ChoraEvalTerm M c hc x env = baseObj M (M.natEmbed cv)) :
    ChoraEvalWith M trPred (origSyntaxAnyVarF.{u} c) h x env cEnv ↔
      ∃ iv sv : ℕ, OrigSymVarPred iv sv ∧ cv = origEncode [sv] := by
  have hbody : WellScopedChora (d + 1) 0
      (andF (stdNatF (var 0))
        (origSyntaxSymIdxF.{u} origSymVarR (var 0) (liftTerm 1 c))) = true :=
    wf_existsF_body h
  have hstd := wf_andF_left hbody
  have hsym := wf_andF_right hbody
  have hvar : WellScopedChoraTerm (d + 1) (var 0) = true :=
    wellScoped_var (d := d + 1) (by omega)
  have hlc := wellScoped_liftTerm 1 hc
  unfold origSyntaxAnyVarF
  rw [existsF_eval_canon M trPred _ h hbody x env cEnv]
  constructor
  · rintro ⟨y, hy⟩
    rw [andF_eval_canon M trPred _ _ hbody hstd hsym x (choraPushEnv y env) cEnv] at hy
    rcases hy with ⟨hstdE, hsymE⟩
    rcases (stdNatF_eval M trPred (var 0) hstd hvar x (choraPushEnv y env) cEnv).1 hstdE with
      ⟨iv, hiv⟩
    have hivE : ChoraEvalTerm M (var 0) hvar x (choraPushEnv y env) =
        baseObj M (M.natEmbed iv) := by
      rw [choraEvalTerm_var_zero M y x env hvar]; exact hiv
    have hcE : ChoraEvalTerm M (liftTerm 1 c) hlc x (choraPushEnv y env) =
        baseObj M (M.natEmbed cv) := by
      rw [eval_lift1 M c hlc y x env hc, hce]
    have hsymR := (origSyntaxSymIdxF_eval_nat origSymVarR M trPred (var 0) (liftTerm 1 c)
      hvar hlc hsym x (choraPushEnv y env) cEnv iv cv hivE hcE).1 hsymE
    rcases hsymR with ⟨sv, hR, hcv⟩
    exact ⟨iv, sv, hR, hcv⟩
  · rintro ⟨iv, sv, hR, hcv⟩
    refine ⟨baseObj M (M.natEmbed iv), ?_⟩
    rw [andF_eval_canon M trPred _ _ hbody hstd hsym x _ cEnv]
    constructor
    · exact (stdNatF_eval M trPred (var 0) hstd hvar x _ cEnv).2
        ⟨iv, choraEvalTerm_var_zero M _ x env hvar⟩
    · exact (origSyntaxSymIdxF_eval_nat origSymVarR M trPred (var 0) (liftTerm 1 c)
        hvar hlc hsym x _ cEnv iv cv
        (choraEvalTerm_var_zero M _ x env hvar)
        (by rw [eval_lift1 M c hlc _ x env hc, hce])).2 ⟨sv, hR, hcv⟩ 
