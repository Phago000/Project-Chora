/-
Copyright (c) 2026 Project Chora. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Project Chora
-/
module
public import Chora.OrigSatFormBodyEval3
/-!
# Semantic evaluation of the relation-shape extension of the formula clause

Evaluates the guarded relation-shape code formula `origCodeRelShapeF` to the
predicate `FormRelCode OrigSymRelPred`.
-/
set_option linter.style.longLine false
set_option linter.unusedSimpArgs false
set_option linter.style.multiGoal false
set_option linter.style.numericProjections false
set_option linter.longDeclaration false
set_option linter.unusedVariables false
@[expose] public section

universe u

private theorem origEncode_singleton_inj {x : ℕ} {A : List ℕ}
    (h : origEncode [x] = origEncode A) : A = [x] := (origEncode_injective h).symm

private theorem formCodeRelShapeF_eval (M : UniverseModel.{u})
    (trPred : HigherObj M.Carrier → HigherObj M.Carrier → Prop) {d cd : ℕ}
    (useTheta : Bool) (argsCode code : ChoraTerm)
    (hargs : WellScopedChoraTerm d argsCode = true)
    (hcode : WellScopedChoraTerm d code = true)
    (h : WellScopedChora d cd (origCodeRelShapeF.{u} useTheta argsCode code) = true)
    (x : HigherObj M.Carrier) (env : Fin d → HigherObj M.Carrier)
    (cEnv : Fin cd → MetaClass M.Carrier) (av cv : ℕ)
    (hav : ChoraEvalTerm M argsCode hargs x env = baseObj M (M.natEmbed av))
    (hce : ChoraEvalTerm M code hcode x env = baseObj M (M.natEmbed cv)) :
    ChoraEvalWith M trPred (origCodeRelShapeF.{u} useTheta argsCode code) h x env cEnv ↔
      FormRelCode OrigSymRelPred useTheta av cv := by
  have h0 := origCodeRelShapeF_wellScoped (useTheta := useTheta) hargs hcode
  rw [choraEvalWith_cd_drop M trPred _ h0 h x env cEnv]
  unfold origCodeRelShapeF origCodeRelShapeKindF origCodeRelF origCodeHeadConcatF at h0 ⊢
  have hb := wf_existsF_body h0
  have hconstW := wf_andF_left hb
  have hkindW := wf_andF_right hb
  have hvar0_1 : WellScopedChoraTerm (d + 1) (var 0) = true :=
    wellScoped_var (d := d + 1) (by omega)
  have hkind2W := wf_existsF_body hkindW
  have hkind3W := wf_existsF_body hkind2W
  have hkstdW := wf_andF_left hkind3W
  have hkr := wf_andF_right hkind3W
  have hgenW := wf_andF_left hkr
  have hrelW := wf_andF_right hkr
  have hvar1_3 : WellScopedChoraTerm (d + 3) (var 1) = true :=
    wellScoped_var (d := d + 3) (k := 1) (by omega)
  have hvar0_3 : WellScopedChoraTerm (d + 3) (var 0) = true :=
    wellScoped_var (d := d + 3) (by omega)
  have hvar0_4 : WellScopedChoraTerm (d + 4) (var 0) = true :=
    wellScoped_var (d := d + 4) (by omega)
  have hl1args : WellScopedChoraTerm (d + 1) (liftTerm 1 argsCode) = true :=
    wellScoped_liftTerm 1 hargs
  have hl1code : WellScopedChoraTerm (d + 1) (liftTerm 1 code) = true :=
    wellScoped_liftTerm 1 hcode
  have hk2v0 : WellScopedChoraTerm (d + 3) (liftTerm 2 (var 0)) = true :=
    wellScoped_liftTerm 2 hvar0_1
  have hc2args : WellScopedChoraTerm (d + 3) (liftTerm 2 (liftTerm 1 argsCode)) = true :=
    wellScoped_liftTerm 2 hl1args
  have hc2code : WellScopedChoraTerm (d + 3) (liftTerm 2 (liftTerm 1 code)) = true :=
    wellScoped_liftTerm 2 hl1code
  have hl1v0 : WellScopedChoraTerm (d + 4) (liftTerm 1 (var 0)) = true :=
    wellScoped_liftTerm 1 hvar0_3
  have hl1v1 : WellScopedChoraTerm (d + 4) (liftTerm 1 (var 1)) = true :=
    wellScoped_liftTerm 1 hvar1_3
  have hargs10 : WellScopedChoraTerm (d + 4)
      (liftTerm 1 (liftTerm 2 (liftTerm 1 argsCode))) = true :=
    wellScoped_liftTerm 1 hc2args
  have hcode10 : WellScopedChoraTerm (d + 4)
      (liftTerm 1 (liftTerm 2 (liftTerm 1 code))) = true :=
    wellScoped_liftTerm 1 hc2code
  rw [existsF_eval_canon M trPred _ h0 hb x env Fin.elim0]
  constructor
  · rintro ⟨y, hy⟩
    let env7 : Fin (d + 1) → HigherObj M.Carrier := choraPushEnv y env
    have henv7 : env7 = choraPushEnv y env := rfl
    rw [← henv7] at hy
    rw [andF_eval_canon M trPred _ _ hb hconstW hkindW x env7 Fin.elim0] at hy
    rcases hy with ⟨hconstE, hkindE⟩
    have hyEq : y = baseObj M (M.natEmbed 1) := by
      have hc := (constNatF_eval M trPred 1 (var 0) hconstW hvar0_1 x env7 Fin.elim0).1 hconstE
      rw [← choraEvalTerm_var_zero M y x env hvar0_1]; exact hc
    rw [existsF_eval_canon M trPred _ hkindW hkind2W x env7 Fin.elim0] at hkindE
    rcases hkindE with ⟨z1, hz1⟩
    rw [existsF_eval_canon M trPred _ hkind2W hkind3W x (choraPushEnv z1 env7) Fin.elim0] at hz1
    rcases hz1 with ⟨z0, hz0⟩
    let env9 : Fin (d + 3) → HigherObj M.Carrier := choraPushEnv z0 (choraPushEnv z1 env7)
    have henv9 : env9 = choraPushEnv z0 (choraPushEnv z1 env7) := rfl
    rw [← henv9] at hz0
    have hvar1_3e : ChoraEvalTerm M (var 1) hvar1_3 x env9 = z1 := by
      dsimp only [env9]
      rw [choraEvalTerm_var_succ_auto M z0 x (choraPushEnv z1 env7) hvar1_3]
      exact choraEvalTerm_var_zero M z1 x env7 _
    have hvar0_3e : ChoraEvalTerm M (var 0) hvar0_3 x env9 = z0 :=
      choraEvalTerm_var_zero M z0 x _ hvar0_3
    rw [andF_eval_canon M trPred _ _ hkind3W hkstdW hkr x env9 Fin.elim0] at hz0
    rcases hz0 with ⟨hkstdE, hkrE⟩
    rw [andF_eval_canon M trPred _ _ hkr hgenW hrelW x env9 Fin.elim0] at hkrE
    rcases hkrE with ⟨hgenE, hrelE⟩
    rcases (stdNatF_eval M trPred (var 1) hkstdW hvar1_3 x env9 Fin.elim0).1 hkstdE with
      ⟨nar, hnar⟩
    have hz1Eq : z1 = baseObj M (M.natEmbed nar) := by rw [← hvar1_3e]; exact hnar
    have hkindEval : ChoraEvalTerm M (liftTerm 2 (var 0)) hk2v0 x env9 =
        baseObj M (M.natEmbed 1) := by
      rw [eval_lift2 M (var 0) hk2v0 z0 z1 x env7 hvar0_1]
      dsimp only [env7]
      rw [choraEvalTerm_var_zero M y x env hvar0_1]
      exact hyEq
    have hargsEval : ChoraEvalTerm M (liftTerm 2 (liftTerm 1 argsCode)) hc2args x env9 =
        baseObj M (M.natEmbed av) := by
      rw [eval_lift2 M (liftTerm 1 argsCode) hc2args z0 z1 x env7 hl1args]
      rw [eval_lift1 M argsCode hl1args y x env hargs, hav]
    have harityEval : ChoraEvalTerm M (var 1) hvar1_3 x env9 = baseObj M (M.natEmbed nar) :=
      hvar1_3e.trans hz1Eq
    have hgen := (origSyntaxGenF_eval_nat M trPred useTheta (liftTerm 2 (var 0))
      (liftTerm 2 (liftTerm 1 argsCode)) (var 1) hk2v0 hc2args hvar1_3 hgenW x env9 Fin.elim0
      1 av nar hkindEval hargsEval harityEval).1 hgenE
    rcases hgen with ⟨hk, _, t, _⟩ | ⟨hk, ts, hts, hargsCodeEq, hlen⟩ | ⟨hk, _, P, _⟩
    · omega
    · have hrw := wf_existsF_body hrelW
      have hrstdIW := wf_andF_left hrw
      have hrr1 := wf_andF_right hrw
      have hrstdAW := wf_andF_left hrr1
      have hrr2 := wf_andF_right hrr1
      have hrstdWW := wf_andF_left hrr2
      have hrr3 := wf_andF_right hrr2
      have hrsymW := wf_andF_left hrr3
      have hrcatW := wf_andF_right hrr3
      rw [existsF_eval_canon M trPred _ hrelW hrw x env9 Fin.elim0] at hrelE
      rcases hrelE with ⟨w, hwE⟩
      let env10 : Fin (d + 4) → HigherObj M.Carrier := choraPushEnv w env9
      have henv10 : env10 = choraPushEnv w env9 := rfl
      rw [← henv10] at hwE
      rw [andF_eval_canon M trPred _ _ hrw hrstdIW hrr1 x env10 Fin.elim0] at hwE
      rcases hwE with ⟨hstdIE, hr1E⟩
      rw [andF_eval_canon M trPred _ _ hrr1 hrstdAW hrr2 x env10 Fin.elim0] at hr1E
      rcases hr1E with ⟨hstdAE, hr2E⟩
      rw [andF_eval_canon M trPred _ _ hrr2 hrstdWW hrr3 x env10 Fin.elim0] at hr2E
      rcases hr2E with ⟨hstdWE, hr3E⟩
      rw [andF_eval_canon M trPred _ _ hrr3 hrsymW hrcatW x env10 Fin.elim0] at hr3E
      rcases hr3E with ⟨hsymE, hcatE⟩
      have hstdIe0 : ChoraEvalTerm M (liftTerm 1 (var 0)) hl1v0 x env10 = z0 := by
        rw [eval_lift1 M (var 0) hl1v0 w x env9 hvar0_3]
        exact hvar0_3e
      rcases (stdNatF_eval M trPred (liftTerm 1 (var 0)) hrstdIW hl1v0 x env10 Fin.elim0).1
        hstdIE with ⟨nz0, hnz0⟩
      have hz0Eq : z0 = baseObj M (M.natEmbed nz0) := by rw [← hstdIe0]; exact hnz0
      have hstdAe0 : ChoraEvalTerm M (liftTerm 1 (var 1)) hl1v1 x env10 = z1 := by
        rw [eval_lift1 M (var 1) hl1v1 w x env9 hvar1_3]
        exact hvar1_3e
      rcases (stdNatF_eval M trPred (liftTerm 1 (var 1)) hrstdAW hl1v1 x env10 Fin.elim0).1
        hstdAE with ⟨nz1, hnz1⟩
      have hz1Eq' : z1 = baseObj M (M.natEmbed nz1) := by rw [← hstdAe0]; exact hnz1
      have hnarEq : nar = nz1 :=
        M.natEmbed_inj ((baseObj_injective M (hz1Eq.symm.trans hz1Eq')))
      have hvar0_4e : ChoraEvalTerm M (var 0) hvar0_4 x env10 = w :=
        choraEvalTerm_var_zero M w x _ hvar0_4
      rcases (stdNatF_eval M trPred (var 0) hrstdWW hvar0_4 x env10 Fin.elim0).1 hstdWE with
        ⟨nw, hnw⟩
      have hwEq : w = baseObj M (M.natEmbed nw) := by rw [← hvar0_4e]; exact hnw
      have hsym := (origSyntaxSymIdx2F_eval_nat origSymRelR M trPred
        (liftTerm 1 (var 0)) (liftTerm 1 (var 1)) (var 0) hl1v0 hl1v1 hvar0_4 hrsymW
        x env10 Fin.elim0 nz0 nz1 nw (hstdIe0.trans hz0Eq) (hstdAe0.trans hz1Eq')
        (hvar0_4e.trans hwEq)).1 hsymE
      rcases hsym with ⟨sv, hsvR, hsvv⟩
      have hargs10e : ChoraEvalTerm M (liftTerm 1 (liftTerm 2 (liftTerm 1 argsCode)))
          hargs10 x env10 = baseObj M (M.natEmbed av) := by
        rw [eval_lift1 M (liftTerm 2 (liftTerm 1 argsCode)) hargs10 w x env9 hc2args]
        dsimp only [env9]
        rw [eval_lift2 M (liftTerm 1 argsCode) hc2args z0 z1 x env7 hl1args]
        rw [eval_lift1 M argsCode hl1args y x env hargs, hav]
      have hcode10e : ChoraEvalTerm M (liftTerm 1 (liftTerm 2 (liftTerm 1 code)))
          hcode10 x env10 = baseObj M (M.natEmbed cv) := by
        rw [eval_lift1 M (liftTerm 2 (liftTerm 1 code)) hcode10 w x env9 hc2code]
        dsimp only [env9]
        rw [eval_lift2 M (liftTerm 1 code) hc2code z0 z1 x env7 hl1code]
        rw [eval_lift1 M code hl1code y x env hcode, hce]
      have hcat := (origSeqConcatF_eval_nat M trPred (var 0)
        (liftTerm 1 (liftTerm 2 (liftTerm 1 argsCode)))
        (liftTerm 1 (liftTerm 2 (liftTerm 1 code))) hvar0_4 hargs10 hcode10 hrcatW
        x env10 Fin.elim0 nw av cv (hvar0_4e.trans hwEq) hargs10e hcode10e).1 hcatE
      rcases hcat with ⟨A, B, hA, hB, hAB⟩
      have hA' : A = [sv] := origEncode_singleton_inj (hsvv.symm.trans hA)
      rw [hA'] at hAB
      exact ⟨nz0, nz1, ts, sv, B, hts, hargsCodeEq, hnarEq.symm.trans hlen, hsvR, hB, hAB⟩
    · omega
  · rintro ⟨rn, ar, ts, sv, B, hts, hargsEq, hlen, hrelR, hargsB, hcv⟩
    let y : HigherObj M.Carrier := baseObj M (M.natEmbed 1)
    let z1 : HigherObj M.Carrier := baseObj M (M.natEmbed ar)
    let z0 : HigherObj M.Carrier := baseObj M (M.natEmbed rn)
    let w : HigherObj M.Carrier := baseObj M (M.natEmbed (origEncode [sv]))
    let env7 : Fin (d + 1) → HigherObj M.Carrier := choraPushEnv y env
    let env9 : Fin (d + 3) → HigherObj M.Carrier := choraPushEnv z0 (choraPushEnv z1 env7)
    let env10 : Fin (d + 4) → HigherObj M.Carrier := choraPushEnv w env9
    refine ⟨y, ?_⟩
    have henv7 : env7 = choraPushEnv y env := rfl
    change ChoraEvalWith M trPred _ hb x env7 Fin.elim0
    rw [andF_eval_canon M trPred _ _ hb hconstW hkindW x env7 Fin.elim0]
    constructor
    · exact (constNatF_eval M trPred 1 (var 0) hconstW hvar0_1 x env7 Fin.elim0).2
        (choraEvalTerm_var_zero M y x env hvar0_1)
    rw [existsF_eval_canon M trPred _ hkindW hkind2W x env7 Fin.elim0]
    refine ⟨z1, ?_⟩
    rw [existsF_eval_canon M trPred _ hkind2W hkind3W x (choraPushEnv z1 env7) Fin.elim0]
    refine ⟨z0, ?_⟩
    have henv9 : env9 = choraPushEnv z0 (choraPushEnv z1 env7) := rfl
    change ChoraEvalWith M trPred _ hkind3W x env9 Fin.elim0
    have hvar1_3e : ChoraEvalTerm M (var 1) hvar1_3 x env9 = z1 := by
      dsimp only [env9]
      rw [choraEvalTerm_var_succ_auto M z0 x (choraPushEnv z1 env7) hvar1_3]
      exact choraEvalTerm_var_zero M z1 x env7 _
    have hvar0_3e : ChoraEvalTerm M (var 0) hvar0_3 x env9 = z0 :=
      choraEvalTerm_var_zero M z0 x _ hvar0_3
    rw [andF_eval_canon M trPred _ _ hkind3W hkstdW hkr x env9 Fin.elim0]
    constructor
    · exact (stdNatF_eval M trPred (var 1) hkstdW hvar1_3 x env9 Fin.elim0).2
        ⟨ar, by rw [hvar1_3e]⟩
    rw [andF_eval_canon M trPred _ _ hkr hgenW hrelW x env9 Fin.elim0]
    constructor
    · have hkindEval : ChoraEvalTerm M (liftTerm 2 (var 0)) hk2v0 x env9 =
          baseObj M (M.natEmbed 1) := by
        rw [eval_lift2 M (var 0) hk2v0 z0 z1 x env7 hvar0_1]
        dsimp only [env7, y]
        rw [choraEvalTerm_var_zero M y x env hvar0_1]
      have hargsEval : ChoraEvalTerm M (liftTerm 2 (liftTerm 1 argsCode)) hc2args x env9 =
          baseObj M (M.natEmbed av) := by
        rw [eval_lift2 M (liftTerm 1 argsCode) hc2args z0 z1 x env7 hl1args]
        rw [eval_lift1 M argsCode hl1args y x env hargs, hav]
      have harityEval : ChoraEvalTerm M (var 1) hvar1_3 x env9 =
          baseObj M (M.natEmbed ar) := by rw [hvar1_3e]
      exact (origSyntaxGenF_eval_nat M trPred useTheta (liftTerm 2 (var 0))
        (liftTerm 2 (liftTerm 1 argsCode)) (var 1) hk2v0 hc2args hvar1_3 hgenW x env9 Fin.elim0
        1 av ar hkindEval hargsEval harityEval).2
        (Or.inr (Or.inl ⟨rfl, ts, hts, hargsEq, hlen⟩))
    · have hrw := wf_existsF_body hrelW
      have hrstdIW := wf_andF_left hrw
      have hrr1 := wf_andF_right hrw
      have hrstdAW := wf_andF_left hrr1
      have hrr2 := wf_andF_right hrr1
      have hrstdWW := wf_andF_left hrr2
      have hrr3 := wf_andF_right hrr2
      have hrsymW := wf_andF_left hrr3
      have hrcatW := wf_andF_right hrr3
      rw [existsF_eval_canon M trPred _ hrelW hrw x env9 Fin.elim0]
      refine ⟨w, ?_⟩
      change ChoraEvalWith M trPred _ hrw x env10 Fin.elim0
      have hvar0_4e : ChoraEvalTerm M (var 0) hvar0_4 x env10 = w :=
        choraEvalTerm_var_zero M w x _ hvar0_4
      have hstdIe0 : ChoraEvalTerm M (liftTerm 1 (var 0)) hl1v0 x env10 = z0 := by
        rw [eval_lift1 M (var 0) hl1v0 w x env9 hvar0_3]
        exact hvar0_3e
      have hstdAe0 : ChoraEvalTerm M (liftTerm 1 (var 1)) hl1v1 x env10 = z1 := by
        rw [eval_lift1 M (var 1) hl1v1 w x env9 hvar1_3]
        exact hvar1_3e
      rw [andF_eval_canon M trPred _ _ hrw hrstdIW hrr1 x env10 Fin.elim0]
      constructor
      · exact (stdNatF_eval M trPred (liftTerm 1 (var 0)) hrstdIW hl1v0 x env10 Fin.elim0).2
          ⟨rn, by rw [hstdIe0]⟩
      rw [andF_eval_canon M trPred _ _ hrr1 hrstdAW hrr2 x env10 Fin.elim0]
      constructor
      · exact (stdNatF_eval M trPred (liftTerm 1 (var 1)) hrstdAW hl1v1 x env10 Fin.elim0).2
          ⟨ar, by rw [hstdAe0]⟩
      rw [andF_eval_canon M trPred _ _ hrr2 hrstdWW hrr3 x env10 Fin.elim0]
      constructor
      · exact (stdNatF_eval M trPred (var 0) hrstdWW hvar0_4 x env10 Fin.elim0).2
          ⟨origEncode [sv], by rw [hvar0_4e]⟩
      rw [andF_eval_canon M trPred _ _ hrr3 hrsymW hrcatW x env10 Fin.elim0]
      constructor
      · exact (origSyntaxSymIdx2F_eval_nat origSymRelR M trPred
          (liftTerm 1 (var 0)) (liftTerm 1 (var 1)) (var 0) hl1v0 hl1v1 hvar0_4 hrsymW
          x env10 Fin.elim0 rn ar (origEncode [sv])
          (by rw [hstdIe0])
          (by rw [hstdAe0])
          (by rw [hvar0_4e])).2 ⟨sv, hrelR, rfl⟩
      · have hargs10e : ChoraEvalTerm M (liftTerm 1 (liftTerm 2 (liftTerm 1 argsCode)))
            hargs10 x env10 = baseObj M (M.natEmbed av) := by
          rw [eval_lift1 M (liftTerm 2 (liftTerm 1 argsCode)) hargs10 w x env9 hc2args]
          dsimp only [env9]
          rw [eval_lift2 M (liftTerm 1 argsCode) hc2args z0 z1 x env7 hl1args]
          rw [eval_lift1 M argsCode hl1args y x env hargs, hav]
        have hcode10e : ChoraEvalTerm M (liftTerm 1 (liftTerm 2 (liftTerm 1 code)))
            hcode10 x env10 = baseObj M (M.natEmbed cv) := by
          rw [eval_lift1 M (liftTerm 2 (liftTerm 1 code)) hcode10 w x env9 hc2code]
          dsimp only [env9]
          rw [eval_lift2 M (liftTerm 1 code) hc2code z0 z1 x env7 hl1code]
          rw [eval_lift1 M code hl1code y x env hcode, hce]
        exact (origSeqConcatF_eval_nat M trPred (var 0)
          (liftTerm 1 (liftTerm 2 (liftTerm 1 argsCode)))
          (liftTerm 1 (liftTerm 2 (liftTerm 1 code))) hvar0_4 hargs10 hcode10 hrcatW
          x env10 Fin.elim0 (origEncode [sv]) av cv
          (by rw [hvar0_4e]) hargs10e hcode10e).2
          ⟨[sv], B, rfl, hargsB, hcv⟩

theorem origSatFormRelExtraF_eval (M : UniverseModel.{u})
    (trPred : HigherObj M.Carrier → HigherObj M.Carrier → Prop) {cd : ℕ}
    (useTheta : Bool) (A B C D E F : HigherObj M.Carrier) (dv fv : ℕ)
    (hD : D = baseObj M (M.natEmbed dv))
    (hF : F = baseObj M (M.natEmbed fv))
    (h : WellScopedChora 6 cd (origSatFormRelExtraF.{u} useTheta (var 5) (var 4) (var 3) (var 2) (var 1) (var 0)) = true)
    (x : HigherObj M.Carrier) (cEnv : Fin cd → MetaClass M.Carrier) :
    ChoraEvalWith M trPred (origSatFormRelExtraF.{u} useTheta (var 5) (var 4) (var 3) (var 2) (var 1) (var 0)) h x
        (origRuleEnv A B C D E F Fin.elim0) cEnv ↔
      FormRelCode OrigSymRelPred useTheta dv fv := by
  have hvar2 : WellScopedChoraTerm 6 (var 2) = true := wellScoped_var (d := 6) (k := 2) (by omega)
  have hvar0 : WellScopedChoraTerm 6 (var 0) = true := wellScoped_var (d := 6) (by omega)
  have hdv : ChoraEvalTerm M (var 2) hvar2 x (origRuleEnv A B C D E F Fin.elim0) =
      baseObj M (M.natEmbed dv) := by
    rw [formEval_var2_ruleEnv]; exact hD
  have hfv : ChoraEvalTerm M (var 0) hvar0 x (origRuleEnv A B C D E F Fin.elim0) =
      baseObj M (M.natEmbed fv) := by
    rw [formEval_var0_ruleEnv]; exact hF
  unfold origSatFormRelExtraF at h ⊢
  exact formCodeRelShapeF_eval M trPred useTheta (var 2) (var 0) hvar2 hvar0 h x
    (origRuleEnv A B C D E F Fin.elim0) cEnv dv fv hdv hfv
