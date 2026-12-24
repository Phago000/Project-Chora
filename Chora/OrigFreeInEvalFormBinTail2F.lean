/-
Copyright (c) 2026 Project Chora. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Project Chora
-/
module

public import Chora.OrigFreeInEvalFormBaseF

/-!
# Evaluation of the binary free-in tail (right parenthesis and branches)
-/
set_option linter.style.longLine false
set_option linter.unusedSimpArgs false
set_option linter.style.multiGoal false
set_option linter.style.numericProjections false
set_option linter.longDeclaration false
@[expose] public section

theorem origFreeInBinTail2F_eval_gen (M : UniverseModel.{u})
    (trPred : HigherObj M.Carrier → HigherObj M.Carrier → Prop) {d : ℕ}
    (child : ChoraTerm → ChoraTerm → ChoraTerm → ChoraFormula)
    (Q : ℕ → ℕ → HigherObj M.Carrier → Prop)
    (guard : ChoraTerm → ChoraFormula) (Gv : ℕ → Prop)
    (hchild : OrigFreeInChildEval M trPred child Q)
    (hguard : OrigFreeInGuardEval M trPred guard Gv)
    (hchildws : ∀ {e : ℕ} {t kk gg : ChoraTerm}, WellScopedChoraTerm e t = true →
      WellScopedChoraTerm e kk = true → WellScopedChoraTerm e gg = true →
      WellScopedChora e 0 (child t kk gg) = true)
    (hguardws : ∀ {e : ℕ} {t : ChoraTerm}, WellScopedChoraTerm e t = true →
      WellScopedChora e 0 (guard t) = true)
    (l t1 m t2 code k G : ChoraTerm)
    (hl : WellScopedChoraTerm d l = true) (ht1 : WellScopedChoraTerm d t1 = true)
    (hm : WellScopedChoraTerm d m = true) (ht2 : WellScopedChoraTerm d t2 = true)
    (hc : WellScopedChoraTerm d code = true) (hk : WellScopedChoraTerm d k = true)
    (hG : WellScopedChoraTerm d G = true)
    (h : WellScopedChora d 0
      (origFreeInBinTail2F.{u} child guard l t1 m t2 code k G) = true)
    (x : HigherObj M.Carrier) (env : Fin d → HigherObj M.Carrier)
    (cEnv : Fin 0 → MetaClass M.Carrier)
    (lv t1v mv t2v cv kv : ℕ)
    (hle : ChoraEvalTerm M l hl x env = baseObj M (M.natEmbed lv))
    (ht1e : ChoraEvalTerm M t1 ht1 x env = baseObj M (M.natEmbed t1v))
    (hme : ChoraEvalTerm M m hm x env = baseObj M (M.natEmbed mv))
    (ht2e : ChoraEvalTerm M t2 ht2 x env = baseObj M (M.natEmbed t2v))
    (hce : ChoraEvalTerm M code hc x env = baseObj M (M.natEmbed cv))
    (hke : ChoraEvalTerm M k hk x env = baseObj M (M.natEmbed kv))
    (gv : HigherObj M.Carrier) (hGv : ChoraEvalTerm M G hG x env = gv) :
    ChoraEvalWith M trPred (origFreeInBinTail2F.{u} child guard l t1 m t2 code k G)
      h x env cEnv ↔
      ∃ rv : ℕ, (∃ sr : ℕ, OrigSymRpPred sr ∧ rv = origEncode [sr]) ∧
        ∃ A B C D E : List ℕ, lv = origEncode A ∧ t1v = origEncode B ∧
          mv = origEncode C ∧ t2v = origEncode D ∧ rv = origEncode E ∧
          cv = origEncode (A ++ B ++ C ++ D ++ E) ∧
          ((Q t1v kv gv ∧ Gv t2v) ∨ (Q t2v kv gv ∧ Gv t1v)) := by
  have hbody := wf_existsF_body h
  have hstd := wf_andF_left hbody
  have hrest := wf_andF_right hbody
  have hrp := wf_andF_left hrest
  have hrest2 := wf_andF_right hrest
  have hor := wf_andF_left hrest2
  have hcat := wf_andF_right hrest2
  have hvar : WellScopedChoraTerm (d + 1) (var 0) = true :=
    wellScoped_var (d := d + 1) (by omega)
  have hll := wellScoped_liftTerm 1 hl
  have hlt1 := wellScoped_liftTerm 1 ht1
  have hlm := wellScoped_liftTerm 1 hm
  have hlt2 := wellScoped_liftTerm 1 ht2
  have hlc := wellScoped_liftTerm 1 hc
  have hlk := wellScoped_liftTerm 1 hk
  have hlG := wellScoped_liftTerm 1 hG
  have hAws : WellScopedChora (d + 1) 0
      (andF (child (liftTerm 1 t1) (liftTerm 1 k) (liftTerm 1 G))
        (guard (liftTerm 1 t2))) = true :=
    andF_wellScoped (hchildws hlt1 hlk hlG) (hguardws hlt2)
  have hBws : WellScopedChora (d + 1) 0
      (andF (child (liftTerm 1 t2) (liftTerm 1 k) (liftTerm 1 G))
        (guard (liftTerm 1 t1))) = true :=
    andF_wellScoped (hchildws hlt2 hlk hlG) (hguardws hlt1)
  unfold origFreeInBinTail2F
  rw [existsF_eval_canon M trPred _ h hbody x env cEnv]
  constructor
  · rintro ⟨y, hy⟩
    rw [andF_eval_canon M trPred _ _ hbody hstd hrest x (choraPushEnv y env) cEnv] at hy
    rcases hy with ⟨hstdE, hrestE⟩
    rw [andF_eval_canon M trPred _ _ hrest hrp hrest2 x (choraPushEnv y env) cEnv] at hrestE
    rcases hrestE with ⟨hrpE, hrest2E⟩
    rw [andF_eval_canon M trPred _ _ hrest2 hor hcat x (choraPushEnv y env) cEnv] at hrest2E
    rcases hrest2E with ⟨horE, hcatE⟩
    rcases (stdNatF_eval M trPred (var 0) hstd hvar x (choraPushEnv y env) cEnv).1 hstdE with
      ⟨rv, hrv⟩
    have hrvE : ChoraEvalTerm M (var 0) hvar x (choraPushEnv y env) =
        baseObj M (M.natEmbed rv) := by
      rw [choraEvalTerm_var_zero M y x env hvar]; exact hrv
    have hrpR := (origSyntaxSymAtF_eval_nat origSymRpR M trPred (var 0) hvar hrp x
      (choraPushEnv y env) cEnv rv hrvE).1 hrpE
    have hllE : ChoraEvalTerm M (liftTerm 1 l) hll x (choraPushEnv y env) =
        baseObj M (M.natEmbed lv) := by rw [eval_lift1 M l hll y x env hl, hle]
    have hlt1E : ChoraEvalTerm M (liftTerm 1 t1) hlt1 x (choraPushEnv y env) =
        baseObj M (M.natEmbed t1v) := by rw [eval_lift1 M t1 hlt1 y x env ht1, ht1e]
    have hlmE : ChoraEvalTerm M (liftTerm 1 m) hlm x (choraPushEnv y env) =
        baseObj M (M.natEmbed mv) := by rw [eval_lift1 M m hlm y x env hm, hme]
    have hlt2E : ChoraEvalTerm M (liftTerm 1 t2) hlt2 x (choraPushEnv y env) =
        baseObj M (M.natEmbed t2v) := by rw [eval_lift1 M t2 hlt2 y x env ht2, ht2e]
    have hlcE : ChoraEvalTerm M (liftTerm 1 code) hlc x (choraPushEnv y env) =
        baseObj M (M.natEmbed cv) := by rw [eval_lift1 M code hlc y x env hc, hce]
    have hlkE : ChoraEvalTerm M (liftTerm 1 k) hlk x (choraPushEnv y env) =
        baseObj M (M.natEmbed kv) := by rw [eval_lift1 M k hlk y x env hk, hke]
    have hlGE : ChoraEvalTerm M (liftTerm 1 G) hlG x (choraPushEnv y env) = gv := by
      rw [eval_lift1 M G hlG y x env hG, hGv]
    have horR := (orF_eval_canon M trPred
      (andF (child (liftTerm 1 t1) (liftTerm 1 k) (liftTerm 1 G)) (guard (liftTerm 1 t2)))
      (andF (child (liftTerm 1 t2) (liftTerm 1 k) (liftTerm 1 G)) (guard (liftTerm 1 t1)))
      hor hAws hBws x (choraPushEnv y env) cEnv).1 horE
    have hbranch : (Q t1v kv gv ∧ Gv t2v) ∨ (Q t2v kv gv ∧ Gv t1v) := by
      rcases horR with hA | hB
      · rw [andF_eval_canon M trPred _ _ hAws (wf_andF_left hAws) (wf_andF_right hAws)
          x (choraPushEnv y env) cEnv] at hA
        rcases hA with ⟨hchE, hgE⟩
        have hq := (hchild (liftTerm 1 t1) (liftTerm 1 k) (liftTerm 1 G)
          hlt1 hlk hlG (wf_andF_left hAws) x (choraPushEnv y env) cEnv t1v kv
          hlt1E hlkE gv hlGE).1 hchE
        have hg := (hguard (liftTerm 1 t2) hlt2 (wf_andF_right hAws)
          x (choraPushEnv y env) cEnv t2v hlt2E).1 hgE
        exact Or.inl ⟨hq, hg⟩
      · rw [andF_eval_canon M trPred _ _ hBws (wf_andF_left hBws) (wf_andF_right hBws)
          x (choraPushEnv y env) cEnv] at hB
        rcases hB with ⟨hchE, hgE⟩
        have hq := (hchild (liftTerm 1 t2) (liftTerm 1 k) (liftTerm 1 G)
          hlt2 hlk hlG (wf_andF_left hBws) x (choraPushEnv y env) cEnv t2v kv
          hlt2E hlkE gv hlGE).1 hchE
        have hg := (hguard (liftTerm 1 t1) hlt1 (wf_andF_right hBws)
          x (choraPushEnv y env) cEnv t1v hlt1E).1 hgE
        exact Or.inr ⟨hq, hg⟩
    have hcatR := (origSyntaxCat5F_eval_gen M trPred (liftTerm 1 l) (liftTerm 1 t1)
      (liftTerm 1 m) (liftTerm 1 t2) (var 0) (liftTerm 1 code)
      hll hlt1 hlm hlt2 hvar hlc hcat x (choraPushEnv y env) cEnv
      lv t1v mv t2v rv cv hllE hlt1E hlmE hlt2E hrvE hlcE).1 hcatE
    rcases hcatR with ⟨A, B, C, D, E, hA, hB, hC, hD, hE, hcv⟩
    exact ⟨rv, hrpR, A, B, C, D, E, hA, hB, hC, hD, hE, hcv, hbranch⟩
  · rintro ⟨rv, ⟨sr, hsr, hrv⟩, A, B, C, D, E, hA, hB, hC, hD, hE, hcv, hbranch⟩
    let y : HigherObj M.Carrier := baseObj M (M.natEmbed rv)
    refine ⟨y, ?_⟩
    rw [andF_eval_canon M trPred _ _ hbody hstd hrest x (choraPushEnv y env) cEnv]
    constructor
    · exact (stdNatF_eval M trPred (var 0) hstd hvar x (choraPushEnv y env) cEnv).2
        ⟨rv, by
          dsimp only [y]
          exact choraEvalTerm_var_zero M _ x env hvar⟩
    rw [andF_eval_canon M trPred _ _ hrest hrp hrest2 x (choraPushEnv y env) cEnv]
    constructor
    · exact (origSyntaxSymAtF_eval_nat origSymRpR M trPred (var 0) hvar hrp x
        (choraPushEnv y env) cEnv rv (by
          dsimp only [y]; exact choraEvalTerm_var_zero M _ x env hvar)).2 ⟨sr, hsr, hrv⟩
    rw [andF_eval_canon M trPred _ _ hrest2 hor hcat x (choraPushEnv y env) cEnv]
    constructor
    · rcases hbranch with hqg | hqg
      · rcases hqg with ⟨hq, hg⟩
        apply (orF_eval_canon M trPred
          (andF (child (liftTerm 1 t1) (liftTerm 1 k) (liftTerm 1 G)) (guard (liftTerm 1 t2)))
          (andF (child (liftTerm 1 t2) (liftTerm 1 k) (liftTerm 1 G)) (guard (liftTerm 1 t1)))
          hor hAws hBws x (choraPushEnv y env) cEnv).2
        apply Or.inl
        rw [andF_eval_canon M trPred _ _ hAws (wf_andF_left hAws) (wf_andF_right hAws)
          x (choraPushEnv y env) cEnv]
        constructor
        · have hlt1E : ChoraEvalTerm M (liftTerm 1 t1) hlt1 x (choraPushEnv y env) =
              baseObj M (M.natEmbed t1v) := by
            dsimp only [y]; rw [eval_lift1 M t1 hlt1 _ x env ht1, ht1e]
          have hlkE : ChoraEvalTerm M (liftTerm 1 k) hlk x (choraPushEnv y env) =
              baseObj M (M.natEmbed kv) := by
            dsimp only [y]; rw [eval_lift1 M k hlk _ x env hk, hke]
          have hlGE : ChoraEvalTerm M (liftTerm 1 G) hlG x (choraPushEnv y env) = gv := by
            dsimp only [y]; rw [eval_lift1 M G hlG _ x env hG, hGv]
          exact (hchild (liftTerm 1 t1) (liftTerm 1 k) (liftTerm 1 G)
            hlt1 hlk hlG (wf_andF_left hAws) x (choraPushEnv y env) cEnv t1v kv
            hlt1E hlkE gv hlGE).2 hq
        · have hlt2E : ChoraEvalTerm M (liftTerm 1 t2) hlt2 x (choraPushEnv y env) =
              baseObj M (M.natEmbed t2v) := by
            dsimp only [y]; rw [eval_lift1 M t2 hlt2 _ x env ht2, ht2e]
          exact (hguard (liftTerm 1 t2) hlt2 (wf_andF_right hAws)
            x (choraPushEnv y env) cEnv t2v hlt2E).2 hg
      · rcases hqg with ⟨hq, hg⟩
        apply (orF_eval_canon M trPred
          (andF (child (liftTerm 1 t1) (liftTerm 1 k) (liftTerm 1 G)) (guard (liftTerm 1 t2)))
          (andF (child (liftTerm 1 t2) (liftTerm 1 k) (liftTerm 1 G)) (guard (liftTerm 1 t1)))
          hor hAws hBws x (choraPushEnv y env) cEnv).2
        apply Or.inr
        rw [andF_eval_canon M trPred _ _ hBws (wf_andF_left hBws) (wf_andF_right hBws)
          x (choraPushEnv y env) cEnv]
        constructor
        · have hlt2E : ChoraEvalTerm M (liftTerm 1 t2) hlt2 x (choraPushEnv y env) =
              baseObj M (M.natEmbed t2v) := by
            dsimp only [y]; rw [eval_lift1 M t2 hlt2 _ x env ht2, ht2e]
          have hlkE : ChoraEvalTerm M (liftTerm 1 k) hlk x (choraPushEnv y env) =
              baseObj M (M.natEmbed kv) := by
            dsimp only [y]; rw [eval_lift1 M k hlk _ x env hk, hke]
          have hlGE : ChoraEvalTerm M (liftTerm 1 G) hlG x (choraPushEnv y env) = gv := by
            dsimp only [y]; rw [eval_lift1 M G hlG _ x env hG, hGv]
          exact (hchild (liftTerm 1 t2) (liftTerm 1 k) (liftTerm 1 G)
            hlt2 hlk hlG (wf_andF_left hBws) x (choraPushEnv y env) cEnv t2v kv
            hlt2E hlkE gv hlGE).2 hq
        · have hlt1E : ChoraEvalTerm M (liftTerm 1 t1) hlt1 x (choraPushEnv y env) =
              baseObj M (M.natEmbed t1v) := by
            dsimp only [y]; rw [eval_lift1 M t1 hlt1 _ x env ht1, ht1e]
          exact (hguard (liftTerm 1 t1) hlt1 (wf_andF_right hBws)
            x (choraPushEnv y env) cEnv t1v hlt1E).2 hg
    · have hllE : ChoraEvalTerm M (liftTerm 1 l) hll x (choraPushEnv y env) =
          baseObj M (M.natEmbed lv) := by
        dsimp only [y]; rw [eval_lift1 M l hll _ x env hl, hle]
      have hlt1E : ChoraEvalTerm M (liftTerm 1 t1) hlt1 x (choraPushEnv y env) =
          baseObj M (M.natEmbed t1v) := by
        dsimp only [y]; rw [eval_lift1 M t1 hlt1 _ x env ht1, ht1e]
      have hlmE : ChoraEvalTerm M (liftTerm 1 m) hlm x (choraPushEnv y env) =
          baseObj M (M.natEmbed mv) := by
        dsimp only [y]; rw [eval_lift1 M m hlm _ x env hm, hme]
      have hlt2E : ChoraEvalTerm M (liftTerm 1 t2) hlt2 x (choraPushEnv y env) =
          baseObj M (M.natEmbed t2v) := by
        dsimp only [y]; rw [eval_lift1 M t2 hlt2 _ x env ht2, ht2e]
      have hlcE : ChoraEvalTerm M (liftTerm 1 code) hlc x (choraPushEnv y env) =
          baseObj M (M.natEmbed cv) := by
        dsimp only [y]; rw [eval_lift1 M code hlc _ x env hc, hce]
      have hrvE : ChoraEvalTerm M (var 0) hvar x (choraPushEnv y env) =
          baseObj M (M.natEmbed rv) := by
        dsimp only [y]; exact choraEvalTerm_var_zero M _ x env hvar
      exact (origSyntaxCat5F_eval_gen M trPred (liftTerm 1 l) (liftTerm 1 t1)
        (liftTerm 1 m) (liftTerm 1 t2) (var 0) (liftTerm 1 code)
        hll hlt1 hlm hlt2 hvar hlc hcat x (choraPushEnv y env) cEnv
        lv t1v mv t2v rv cv hllE hlt1E hlmE hlt2E hrvE hlcE).2
        ⟨A, B, C, D, E, hA, hB, hC, hD, hE, hcv⟩
