/-
Copyright (c) 2026 Project Chora. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Project Chora
-/
module

public import Chora.OrigFreeInEvalFormBinTail2F

/-!
# Evaluation of the binary free-in tail (middle symbol and second child)
-/
set_option linter.style.longLine false
set_option linter.unusedSimpArgs false
set_option linter.style.multiGoal false
set_option linter.style.numericProjections false
set_option linter.longDeclaration false
@[expose] public section

theorem origFreeInBinTailF_eval_gen {R : ℕ → Prop} (mid : ChoraRel1.{u} R)
    (M : UniverseModel.{u})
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
    (l t1 code k G : ChoraTerm)
    (hl : WellScopedChoraTerm d l = true) (ht1 : WellScopedChoraTerm d t1 = true)
    (hc : WellScopedChoraTerm d code = true) (hk : WellScopedChoraTerm d k = true)
    (hG : WellScopedChoraTerm d G = true)
    (h : WellScopedChora d 0
      (origFreeInBinTailF.{u} mid child guard l t1 code k G) = true)
    (x : HigherObj M.Carrier) (env : Fin d → HigherObj M.Carrier)
    (cEnv : Fin 0 → MetaClass M.Carrier)
    (lv t1v cv kv : ℕ)
    (hle : ChoraEvalTerm M l hl x env = baseObj M (M.natEmbed lv))
    (ht1e : ChoraEvalTerm M t1 ht1 x env = baseObj M (M.natEmbed t1v))
    (hce : ChoraEvalTerm M code hc x env = baseObj M (M.natEmbed cv))
    (hke : ChoraEvalTerm M k hk x env = baseObj M (M.natEmbed kv))
    (gv : HigherObj M.Carrier) (hGv : ChoraEvalTerm M G hG x env = gv) :
    ChoraEvalWith M trPred (origFreeInBinTailF.{u} mid child guard l t1 code k G)
      h x env cEnv ↔
      ∃ mv t2v : ℕ, ∃ A B C D E : List ℕ,
        (∃ sm : ℕ, R sm ∧ mv = origEncode [sm]) ∧
        (∃ sr : ℕ, OrigSymRpPred sr ∧ E = [sr]) ∧
        lv = origEncode A ∧ t1v = origEncode B ∧ mv = origEncode C ∧
        t2v = origEncode D ∧ cv = origEncode (A ++ B ++ C ++ D ++ E) ∧
        ((Q t1v kv gv ∧ Gv t2v) ∨ (Q t2v kv gv ∧ Gv t1v)) := by
  have hbody := wf_existsF_body (wf_existsF_body h)
  have hstd1 := wf_andF_left hbody
  have hrestA := wf_andF_right hbody
  have hstd0 := wf_andF_left hrestA
  have hrestB := wf_andF_right hrestA
  have hmid := wf_andF_left hrestB
  have htail := wf_andF_right hrestB
  have hvar1 : WellScopedChoraTerm (d + 2) (var 1) = true :=
    wellScoped_var (d := d + 2) (k := 1) (by omega)
  have hvar0 : WellScopedChoraTerm (d + 2) (var 0) = true :=
    wellScoped_var (d := d + 2) (by omega)
  have hll := wellScoped_liftTerm 2 hl
  have hlt1 := wellScoped_liftTerm 2 ht1
  have hlc := wellScoped_liftTerm 2 hc
  have hlk := wellScoped_liftTerm 2 hk
  have hlG := wellScoped_liftTerm 2 hG
  unfold origFreeInBinTailF
  rw [existsF_eval_canon M trPred _ h (wf_existsF_body h) x env cEnv]
  constructor
  · rintro ⟨mw, hy⟩
    rw [existsF_eval_canon M trPred _ (wf_existsF_body h) hbody x
      (choraPushEnv mw env) cEnv] at hy
    rcases hy with ⟨tw, hbodyE⟩
    rw [andF_eval_canon M trPred _ _ hbody hstd1 hrestA x _ cEnv] at hbodyE
    rcases hbodyE with ⟨hstd1E, hrestAE⟩
    rw [andF_eval_canon M trPred _ _ hrestA hstd0 hrestB x _ cEnv] at hrestAE
    rcases hrestAE with ⟨hstd0E, hrestBE⟩
    rw [andF_eval_canon M trPred _ _ hrestB hmid htail x _ cEnv] at hrestBE
    rcases hrestBE with ⟨hmidE, htailE⟩
    rcases (stdNatF_eval M trPred (var 1) hstd1 hvar1 x _ cEnv).1 hstd1E with ⟨mv, hmv⟩
    rcases (stdNatF_eval M trPred (var 0) hstd0 hvar0 x _ cEnv).1 hstd0E with ⟨t2v, ht2v⟩
    have hvar1e : ChoraEvalTerm M (var 1) hvar1 x
        (choraPushEnv tw (choraPushEnv mw env)) = mw := by
      rw [choraEvalTerm_var_succ_auto M tw x (choraPushEnv mw env) hvar1]
      exact choraEvalTerm_var_zero M mw x env _
    have hvar0e : ChoraEvalTerm M (var 0) hvar0 x
        (choraPushEnv tw (choraPushEnv mw env)) = tw :=
      choraEvalTerm_var_zero M tw x (choraPushEnv mw env) hvar0
    have hmwEq : mw = baseObj M (M.natEmbed mv) := by rw [← hvar1e]; exact hmv
    have htwEq : tw = baseObj M (M.natEmbed t2v) := by rw [← hvar0e]; exact ht2v
    have hmvE : ChoraEvalTerm M (var 1) hvar1 x
        (choraPushEnv tw (choraPushEnv mw env)) = baseObj M (M.natEmbed mv) := by
      rw [hvar1e]; exact hmwEq
    have ht2vE : ChoraEvalTerm M (var 0) hvar0 x
        (choraPushEnv tw (choraPushEnv mw env)) = baseObj M (M.natEmbed t2v) := by
      rw [hvar0e]; exact htwEq
    have hmidR := (origSyntaxSymAtF_eval_nat mid M trPred (var 1) hvar1 hmid x _ cEnv
      mv hmvE).1 hmidE
    have hllE : ChoraEvalTerm M (liftTerm 2 l) hll x
        (choraPushEnv tw (choraPushEnv mw env)) = baseObj M (M.natEmbed lv) := by
      rw [eval_lift2 M l hll tw mw x env hl, hle]
    have hlt1E : ChoraEvalTerm M (liftTerm 2 t1) hlt1 x
        (choraPushEnv tw (choraPushEnv mw env)) = baseObj M (M.natEmbed t1v) := by
      rw [eval_lift2 M t1 hlt1 tw mw x env ht1, ht1e]
    have hlcE : ChoraEvalTerm M (liftTerm 2 code) hlc x
        (choraPushEnv tw (choraPushEnv mw env)) = baseObj M (M.natEmbed cv) := by
      rw [eval_lift2 M code hlc tw mw x env hc, hce]
    have hlkE : ChoraEvalTerm M (liftTerm 2 k) hlk x
        (choraPushEnv tw (choraPushEnv mw env)) = baseObj M (M.natEmbed kv) := by
      rw [eval_lift2 M k hlk tw mw x env hk, hke]
    have hlGE : ChoraEvalTerm M (liftTerm 2 G) hlG x
        (choraPushEnv tw (choraPushEnv mw env)) = gv := by
      rw [eval_lift2 M G hlG tw mw x env hG, hGv]
    have htailR := (origFreeInBinTail2F_eval_gen M trPred child Q guard Gv
      hchild hguard hchildws hguardws (liftTerm 2 l) (liftTerm 2 t1)
      (var 1) (var 0) (liftTerm 2 code) (liftTerm 2 k) (liftTerm 2 G)
      hll hlt1 hvar1 hvar0 hlc hlk hlG htail x _ cEnv
      lv t1v mv t2v cv kv hllE hlt1E hmvE ht2vE hlcE hlkE gv hlGE).1 htailE
    rcases htailR with ⟨rv, ⟨sr, hsr, hrv⟩, A, B, C, D, E, hA, hB, hC, hD, hE, hcv, hbr⟩
    have hE' : E = [sr] := origEncode_injective (hE.symm.trans hrv)
    exact ⟨mv, t2v, A, B, C, D, E, hmidR, ⟨sr, hsr, hE'⟩,
      hA, hB, hC, hD, hcv, hbr⟩
  · rintro ⟨mv, t2v, A, B, C, D, E, ⟨sm, hsm, hmv⟩, ⟨sr, hsr, hE⟩,
      hA, hB, hC, hD, hcv, hbr⟩
    let mw : HigherObj M.Carrier := baseObj M (M.natEmbed mv)
    let tw : HigherObj M.Carrier := baseObj M (M.natEmbed t2v)
    let envR : Fin (d + 2) → HigherObj M.Carrier :=
      choraPushEnv tw (choraPushEnv mw env)
    refine ⟨mw, ?_⟩
    rw [existsF_eval_canon M trPred _ (wf_existsF_body h) hbody x _ cEnv]
    refine ⟨tw, ?_⟩
    rw [andF_eval_canon M trPred _ _ hbody hstd1 hrestA x _ cEnv]
    constructor
    · exact (stdNatF_eval M trPred (var 1) hstd1 hvar1 x _ cEnv).2 ⟨mv, by
        dsimp only [envR, mw, tw]
        rw [choraEvalTerm_var_succ_auto M _ x _ hvar1]
        exact choraEvalTerm_var_zero M _ x env _⟩
    rw [andF_eval_canon M trPred _ _ hrestA hstd0 hrestB x _ cEnv]
    constructor
    · exact (stdNatF_eval M trPred (var 0) hstd0 hvar0 x _ cEnv).2
        ⟨t2v, choraEvalTerm_var_zero M _ x _ hvar0⟩
    rw [andF_eval_canon M trPred _ _ hrestB hmid htail x _ cEnv]
    constructor
    · have hmvE : ChoraEvalTerm M (var 1) hvar1 x envR = baseObj M (M.natEmbed mv) := by
        dsimp only [envR, mw, tw]
        rw [choraEvalTerm_var_succ_auto M _ x _ hvar1]
        exact choraEvalTerm_var_zero M _ x env _
      exact (origSyntaxSymAtF_eval_nat mid M trPred (var 1) hvar1 hmid x envR cEnv
        mv hmvE).2 ⟨sm, hsm, hmv⟩
    · have hmvE : ChoraEvalTerm M (var 1) hvar1 x envR = baseObj M (M.natEmbed mv) := by
        dsimp only [envR, mw, tw]
        rw [choraEvalTerm_var_succ_auto M _ x _ hvar1]
        exact choraEvalTerm_var_zero M _ x env _
      have ht2vE : ChoraEvalTerm M (var 0) hvar0 x envR = baseObj M (M.natEmbed t2v) := by
        dsimp only [envR, mw, tw]
        exact choraEvalTerm_var_zero M _ x _ hvar0
      have hllE : ChoraEvalTerm M (liftTerm 2 l) hll x envR = baseObj M (M.natEmbed lv) := by
        dsimp only [envR, mw, tw]
        rw [eval_lift2 M l hll _ _ x env hl, hle]
      have hlt1E : ChoraEvalTerm M (liftTerm 2 t1) hlt1 x envR = baseObj M (M.natEmbed t1v) := by
        dsimp only [envR, mw, tw]
        rw [eval_lift2 M t1 hlt1 _ _ x env ht1, ht1e]
      have hlcE : ChoraEvalTerm M (liftTerm 2 code) hlc x envR = baseObj M (M.natEmbed cv) := by
        dsimp only [envR, mw, tw]
        rw [eval_lift2 M code hlc _ _ x env hc, hce]
      have hlkE : ChoraEvalTerm M (liftTerm 2 k) hlk x envR = baseObj M (M.natEmbed kv) := by
        dsimp only [envR, mw, tw]
        rw [eval_lift2 M k hlk _ _ x env hk, hke]
      have hlGE : ChoraEvalTerm M (liftTerm 2 G) hlG x envR = gv := by
        dsimp only [envR, mw, tw]
        rw [eval_lift2 M G hlG _ _ x env hG, hGv]
      refine (origFreeInBinTail2F_eval_gen M trPred child Q guard Gv
        hchild hguard hchildws hguardws (liftTerm 2 l) (liftTerm 2 t1)
        (var 1) (var 0) (liftTerm 2 code) (liftTerm 2 k) (liftTerm 2 G)
        hll hlt1 hvar1 hvar0 hlc hlk hlG htail x envR cEnv
        lv t1v mv t2v cv kv hllE hlt1E hmvE ht2vE hlcE hlkE gv hlGE).2 ?_
      refine ⟨origEncode E, ⟨sr, hsr, by rw [hE]⟩,
        A, B, C, D, E, hA, hB, hC, hD, rfl, hcv, hbr⟩
