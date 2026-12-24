/-
Copyright (c) 2026 Project Chora. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Project Chora
-/
module

public import Chora.OrigSymCodeF
public import Chora.OrigSeqConcatF

/-!
# Concatenation helpers for original syntax codes

Three- and four-fold concatenations are expressed through the Wave 0 binary
concatenation relation.  An explicit `stdNat` guard on the intermediate code
makes the natural-number evaluation deterministic.  A singleton wrapper for
symbol codes is also provided.
-/
set_option linter.style.longLine false
set_option linter.unusedSimpArgs false
set_option linter.style.multiGoal false
set_option linter.style.numericProjections false
set_option linter.longDeclaration false
@[expose] public section

/-- Three-fold concatenation of sequence codes. -/
noncomputable def origSeqConcat3F.{u} (a b c res : ChoraTerm) : ChoraFormula :=
  existsF (andF (stdNatF (var 0))
    (andF (origSeqConcatF.{u} (liftTerm 1 a) (liftTerm 1 b) (var 0))
      (origSeqConcatF.{u} (var 0) (liftTerm 1 c) (liftTerm 1 res))))

/-- Four-fold concatenation of sequence codes. -/
noncomputable def origSeqConcat4F.{u} (a b c d res : ChoraTerm) : ChoraFormula :=
  existsF (andF (stdNatF (var 0))
    (andF (origSeqConcat3F.{u} (liftTerm 1 a) (liftTerm 1 b) (liftTerm 1 c) (var 0))
      (origSeqConcatF.{u} (var 0) (liftTerm 1 d) (liftTerm 1 res))))

/-- A singleton code wrapper for one symbol code. -/
noncomputable def origSeq1SymF.{u} (s c : ChoraTerm) : ChoraFormula :=
  origSeq1F.{u}.form s c

theorem origSeqConcat3F_wellScoped {d : ℕ} {a b c res : ChoraTerm}
    (ha : WellScopedChoraTerm d a = true) (hb : WellScopedChoraTerm d b = true)
    (hc : WellScopedChoraTerm d c = true) (hr : WellScopedChoraTerm d res = true) :
    WellScopedChora d 0 (origSeqConcat3F.{u} a b c res) = true := by
  unfold origSeqConcat3F
  apply existsF_wellScoped
  apply andF_wellScoped
  · exact stdNatF_wellScoped (wellScoped_var (d := d + 1) (by omega))
  apply andF_wellScoped
  · exact origSeqConcatF_wellScoped (wellScoped_liftTerm 1 ha)
      (wellScoped_liftTerm 1 hb) (wellScoped_var (d := d + 1) (by omega))
  · exact origSeqConcatF_wellScoped (wellScoped_var (d := d + 1) (by omega))
      (wellScoped_liftTerm 1 hc) (wellScoped_liftTerm 1 hr)

theorem origSeqConcat4F_wellScoped {d : ℕ} {a b c d' res : ChoraTerm}
    (ha : WellScopedChoraTerm d a = true) (hb : WellScopedChoraTerm d b = true)
    (hc : WellScopedChoraTerm d c = true) (hd : WellScopedChoraTerm d d' = true)
    (hr : WellScopedChoraTerm d res = true) :
    WellScopedChora d 0 (origSeqConcat4F.{u} a b c d' res) = true := by
  unfold origSeqConcat4F
  apply existsF_wellScoped
  apply andF_wellScoped
  · exact stdNatF_wellScoped (wellScoped_var (d := d + 1) (by omega))
  apply andF_wellScoped
  · exact origSeqConcat3F_wellScoped (wellScoped_liftTerm 1 ha)
      (wellScoped_liftTerm 1 hb) (wellScoped_liftTerm 1 hc)
      (wellScoped_var (d := d + 1) (by omega))
  · exact origSeqConcatF_wellScoped (wellScoped_var (d := d + 1) (by omega))
      (wellScoped_liftTerm 1 hd) (wellScoped_liftTerm 1 hr)

theorem origSeq1SymF_wellScoped {d : ℕ} {s c : ChoraTerm}
    (hs : WellScopedChoraTerm d s = true) (hc : WellScopedChoraTerm d c = true) :
    WellScopedChora d 0 (origSeq1SymF.{u} s c) = true := by
  unfold origSeq1SymF
  exact origSeq1F.{u}.ws hs hc

theorem origSeqConcat3F_noTr (a b c res : ChoraTerm) :
    noTr (origSeqConcat3F.{u} a b c res) = true := by
  unfold origSeqConcat3F
  apply existsF_noTr; apply andF_noTr
  · exact stdNatF_noTr (var 0)
  apply andF_noTr
  · exact origSeqConcatF_noTr _ _ _
  · exact origSeqConcatF_noTr _ _ _

theorem origSeqConcat4F_noTr (a b c d' res : ChoraTerm) :
    noTr (origSeqConcat4F.{u} a b c d' res) = true := by
  unfold origSeqConcat4F
  apply existsF_noTr; apply andF_noTr
  · exact stdNatF_noTr (var 0)
  apply andF_noTr
  · exact origSeqConcat3F_noTr _ _ _ _
  · exact origSeqConcatF_noTr _ _ _

theorem origSeq1SymF_noTr (s c : ChoraTerm) :
    noTr (origSeq1SymF.{u} s c) = true := by
  unfold origSeq1SymF
  exact origSeq1F.{u}.noTr s c

theorem origSeqConcat3F_len_le (a b c res : ChoraTerm) :
    (origSeqConcat3F.{u} a b c res).len ≤
      2 * (origSeqConcatF.{u} (liftTerm 1 a) (liftTerm 1 b) (var 0)).len +
        2 * (origSeqConcatF.{u} (var 0) (liftTerm 1 c) (liftTerm 1 res)).len +
          10000 := by
  have hstd := stdNatF_len_le (var 0)
  have h0 := var_len 0
  simp only [origSeqConcat3F, existsF_len, andF_len]
  omega

theorem origSeqConcat4F_len_le (a b c d' res : ChoraTerm) :
    (origSeqConcat4F.{u} a b c d' res).len ≤
      4 * (origSeqConcat3F.{u} (liftTerm 1 a) (liftTerm 1 b) (liftTerm 1 c) (var 0)).len +
        4 * (origSeqConcatF.{u} (var 0) (liftTerm 1 d') (liftTerm 1 res)).len +
          10000 := by
  have hstd := stdNatF_len_le (var 0)
  have h0 := var_len 0
  simp only [origSeqConcat4F, existsF_len, andF_len]
  omega

theorem origSeq1SymF_len_le (s c : ChoraTerm) :
    (origSeq1SymF.{u} s c).len ≤
      origSeq1F.{u}.C * ((encodeChoraTerm s).length + (encodeChoraTerm c).length) +
        origSeq1F.{u}.K := by
  unfold origSeq1SymF
  exact origSeq1F.{u}.len s c

/-- Natural-number evaluation of three-fold concatenation. -/
theorem origSeqConcat3F_eval_nat (M : UniverseModel.{u})
    (trPred : HigherObj M.Carrier → HigherObj M.Carrier → Prop) {d : ℕ}
    (a b c res : ChoraTerm) (ha : WellScopedChoraTerm d a = true)
    (hb : WellScopedChoraTerm d b = true) (hc : WellScopedChoraTerm d c = true)
    (hr : WellScopedChoraTerm d res = true)
    (h : WellScopedChora d 0 (origSeqConcat3F.{u} a b c res) = true)
    (x : HigherObj M.Carrier) (env : Fin d → HigherObj M.Carrier)
    (cEnv : Fin 0 → MetaClass M.Carrier) (na nb nc nr : ℕ)
    (hae : ChoraEvalTerm M a ha x env = baseObj M (M.natEmbed na))
    (hbe : ChoraEvalTerm M b hb x env = baseObj M (M.natEmbed nb))
    (hce : ChoraEvalTerm M c hc x env = baseObj M (M.natEmbed nc))
    (hre : ChoraEvalTerm M res hr x env = baseObj M (M.natEmbed nr)) :
    ChoraEvalWith M trPred (origSeqConcat3F.{u} a b c res) h x env cEnv ↔
      ∃ A B C : List ℕ, na = origEncode A ∧ nb = origEncode B ∧ nc = origEncode C ∧
        nr = origEncode (A ++ B ++ C) := by
  have h1 := wf_existsF_body h
  have hstd := wf_andF_left h1
  have hrest := wf_andF_right h1
  have hcat1 := wf_andF_left hrest
  have hcat2 := wf_andF_right hrest
  have hla : WellScopedChoraTerm (d + 1) (liftTerm 1 a) = true := wellScoped_liftTerm 1 ha
  have hlb : WellScopedChoraTerm (d + 1) (liftTerm 1 b) = true := wellScoped_liftTerm 1 hb
  have hlc : WellScopedChoraTerm (d + 1) (liftTerm 1 c) = true := wellScoped_liftTerm 1 hc
  have hlr : WellScopedChoraTerm (d + 1) (liftTerm 1 res) = true := wellScoped_liftTerm 1 hr
  have hv0 : WellScopedChoraTerm (d + 1) (var 0) = true :=
    wellScoped_var (d := d + 1) (by omega)
  unfold origSeqConcat3F
  rw [existsF_eval_canon M trPred _ h h1 x env cEnv]
  constructor
  · rintro ⟨y, hy⟩
    rw [andF_eval_canon M trPred _ _ h1 hstd hrest x (choraPushEnv y env) cEnv] at hy
    rcases hy with ⟨hstdE, hrestE⟩
    rw [andF_eval_canon M trPred _ _ hrest hcat1 hcat2 x (choraPushEnv y env) cEnv] at hrestE
    rcases hrestE with ⟨hcat1E, hcat2E⟩
    rcases (stdNatF_eval M trPred (var 0) hstd hv0 x (choraPushEnv y env) cEnv).1 hstdE with
      ⟨nh, hnh⟩
    have hyv : y = baseObj M (M.natEmbed nh) := by
      rw [← choraEvalTerm_var_zero M y x env hv0]; exact hnh
    have hv0e : ChoraEvalTerm M (var 0) hv0 x (choraPushEnv y env) =
        baseObj M (M.natEmbed nh) := by
      rw [choraEvalTerm_var_zero M y x env hv0]; exact hyv
    have h1e : ChoraEvalTerm M (liftTerm 1 a) hla x (choraPushEnv y env) =
        baseObj M (M.natEmbed na) := by
      rw [eval_lift1 M a hla y x env ha, hae]
    have h2e : ChoraEvalTerm M (liftTerm 1 b) hlb x (choraPushEnv y env) =
        baseObj M (M.natEmbed nb) := by
      rw [eval_lift1 M b hlb y x env hb, hbe]
    rcases (origSeqConcatF_eval_nat M trPred (liftTerm 1 a) (liftTerm 1 b) (var 0)
      hla hlb hv0 hcat1 x (choraPushEnv y env) cEnv na nb nh h1e h2e hv0e).1 hcat1E with
      ⟨A, B, hA, hB, hAB⟩
    have hce' : ChoraEvalTerm M (liftTerm 1 c) hlc x (choraPushEnv y env) =
        baseObj M (M.natEmbed nc) := by
      rw [eval_lift1 M c hlc y x env hc, hce]
    have hre' : ChoraEvalTerm M (liftTerm 1 res) hlr x (choraPushEnv y env) =
        baseObj M (M.natEmbed nr) := by
      rw [eval_lift1 M res hlr y x env hr, hre]
    rcases (origSeqConcatF_eval_nat M trPred (var 0) (liftTerm 1 c) (liftTerm 1 res)
      hv0 hlc hlr hcat2 x (choraPushEnv y env) cEnv nh nc nr hv0e hce' hre').1 hcat2E with
      ⟨T, C, hT, hC, hTC⟩
    have hTeq : T = A ++ B := origEncode_injective (hT.symm.trans hAB)
    subst hTeq
    refine ⟨A, B, C, hA, hB, hC, ?_⟩
    rw [hTC, List.append_assoc]
  · rintro ⟨A, B, C, hA, hB, hC, hnr⟩
    let nh : ℕ := origEncode (A ++ B)
    refine ⟨baseObj M (M.natEmbed nh), ?_⟩
    rw [andF_eval_canon M trPred _ _ h1 hstd hrest x _ cEnv]
    constructor
    · have hv0e : ChoraEvalTerm M (var 0) hv0 x
          (choraPushEnv (baseObj M (M.natEmbed nh)) env) =
          baseObj M (M.natEmbed nh) :=
        choraEvalTerm_var_zero M _ x env hv0
      exact (stdNatF_eval M trPred (var 0) hstd hv0 x _ cEnv).2 ⟨nh, hv0e⟩
    · rw [andF_eval_canon M trPred _ _ hrest hcat1 hcat2 x _ cEnv]
      constructor
      · refine (origSeqConcatF_eval_nat M trPred (liftTerm 1 a) (liftTerm 1 b) (var 0)
          hla hlb hv0 hcat1 x _ cEnv na nb nh ?_ ?_ ?_).2 ⟨A, B, hA, hB, rfl⟩
        · rw [eval_lift1 M a hla _ x env ha, hae]
        · rw [eval_lift1 M b hlb _ x env hb, hbe]
        · exact choraEvalTerm_var_zero M _ x env hv0
      · refine (origSeqConcatF_eval_nat M trPred (var 0) (liftTerm 1 c) (liftTerm 1 res)
          hv0 hlc hlr hcat2 x _ cEnv nh nc nr ?_ ?_ ?_).2 ⟨A ++ B, C, rfl, hC, ?_⟩
        · exact choraEvalTerm_var_zero M _ x env hv0
        · rw [eval_lift1 M c hlc _ x env hc, hce]
        · rw [eval_lift1 M res hlr _ x env hr, hre]
        · exact hnr

/-- Natural-number evaluation of four-fold concatenation. -/
theorem origSeqConcat4F_eval_nat (M : UniverseModel.{u})
    (trPred : HigherObj M.Carrier → HigherObj M.Carrier → Prop) {d : ℕ}
    (a b c d' res : ChoraTerm) (ha : WellScopedChoraTerm d a = true)
    (hb : WellScopedChoraTerm d b = true) (hc : WellScopedChoraTerm d c = true)
    (hd : WellScopedChoraTerm d d' = true) (hr : WellScopedChoraTerm d res = true)
    (h : WellScopedChora d 0 (origSeqConcat4F.{u} a b c d' res) = true)
    (x : HigherObj M.Carrier) (env : Fin d → HigherObj M.Carrier)
    (cEnv : Fin 0 → MetaClass M.Carrier) (na nb nc nd nr : ℕ)
    (hae : ChoraEvalTerm M a ha x env = baseObj M (M.natEmbed na))
    (hbe : ChoraEvalTerm M b hb x env = baseObj M (M.natEmbed nb))
    (hce : ChoraEvalTerm M c hc x env = baseObj M (M.natEmbed nc))
    (hde : ChoraEvalTerm M d' hd x env = baseObj M (M.natEmbed nd))
    (hre : ChoraEvalTerm M res hr x env = baseObj M (M.natEmbed nr)) :
    ChoraEvalWith M trPred (origSeqConcat4F.{u} a b c d' res) h x env cEnv ↔
      ∃ A B C D : List ℕ, na = origEncode A ∧ nb = origEncode B ∧ nc = origEncode C ∧
        nd = origEncode D ∧ nr = origEncode (A ++ B ++ C ++ D) := by
  have h1 := wf_existsF_body h
  have hstd := wf_andF_left h1
  have hrest := wf_andF_right h1
  have hcat3 := wf_andF_left hrest
  have hcat := wf_andF_right hrest
  have hla : WellScopedChoraTerm (d + 1) (liftTerm 1 a) = true := wellScoped_liftTerm 1 ha
  have hlb : WellScopedChoraTerm (d + 1) (liftTerm 1 b) = true := wellScoped_liftTerm 1 hb
  have hlc : WellScopedChoraTerm (d + 1) (liftTerm 1 c) = true := wellScoped_liftTerm 1 hc
  have hld : WellScopedChoraTerm (d + 1) (liftTerm 1 d') = true := wellScoped_liftTerm 1 hd
  have hlr : WellScopedChoraTerm (d + 1) (liftTerm 1 res) = true := wellScoped_liftTerm 1 hr
  have hv0 : WellScopedChoraTerm (d + 1) (var 0) = true :=
    wellScoped_var (d := d + 1) (by omega)
  unfold origSeqConcat4F
  rw [existsF_eval_canon M trPred _ h h1 x env cEnv]
  constructor
  · rintro ⟨y, hy⟩
    rw [andF_eval_canon M trPred _ _ h1 hstd hrest x (choraPushEnv y env) cEnv] at hy
    rcases hy with ⟨hstdE, hrestE⟩
    rw [andF_eval_canon M trPred _ _ hrest hcat3 hcat x (choraPushEnv y env) cEnv] at hrestE
    rcases hrestE with ⟨hcat3E, hcatE⟩
    rcases (stdNatF_eval M trPred (var 0) hstd hv0 x (choraPushEnv y env) cEnv).1 hstdE with
      ⟨nh, hnh⟩
    have hyv : y = baseObj M (M.natEmbed nh) := by
      rw [← choraEvalTerm_var_zero M y x env hv0]; exact hnh
    have hv0e : ChoraEvalTerm M (var 0) hv0 x (choraPushEnv y env) =
        baseObj M (M.natEmbed nh) := by
      rw [choraEvalTerm_var_zero M y x env hv0]; exact hyv
    have h1e : ChoraEvalTerm M (liftTerm 1 a) hla x (choraPushEnv y env) =
        baseObj M (M.natEmbed na) := by
      rw [eval_lift1 M a hla y x env ha, hae]
    have h2e : ChoraEvalTerm M (liftTerm 1 b) hlb x (choraPushEnv y env) =
        baseObj M (M.natEmbed nb) := by
      rw [eval_lift1 M b hlb y x env hb, hbe]
    have h3e : ChoraEvalTerm M (liftTerm 1 c) hlc x (choraPushEnv y env) =
        baseObj M (M.natEmbed nc) := by
      rw [eval_lift1 M c hlc y x env hc, hce]
    rcases (origSeqConcat3F_eval_nat M trPred (liftTerm 1 a) (liftTerm 1 b)
      (liftTerm 1 c) (var 0) hla hlb hlc hv0 hcat3 x (choraPushEnv y env) cEnv
      na nb nc nh h1e h2e h3e hv0e).1 hcat3E with
      ⟨A, B, C, hA, hB, hC, hABC⟩
    have h4e : ChoraEvalTerm M (liftTerm 1 d') hld x (choraPushEnv y env) =
        baseObj M (M.natEmbed nd) := by
      rw [eval_lift1 M d' hld y x env hd, hde]
    have h5e : ChoraEvalTerm M (liftTerm 1 res) hlr x (choraPushEnv y env) =
        baseObj M (M.natEmbed nr) := by
      rw [eval_lift1 M res hlr y x env hr, hre]
    rcases (origSeqConcatF_eval_nat M trPred (var 0) (liftTerm 1 d') (liftTerm 1 res)
      hv0 hld hlr hcat x (choraPushEnv y env) cEnv nh nd nr hv0e h4e h5e).1 hcatE with
      ⟨T, D, hT, hD, hTD⟩
    have hTeq : T = A ++ B ++ C := origEncode_injective (hT.symm.trans hABC)
    subst hTeq
    refine ⟨A, B, C, D, hA, hB, hC, hD, ?_⟩
    rw [hTD, List.append_assoc]
  · rintro ⟨A, B, C, D, hA, hB, hC, hD, hnr⟩
    let nh : ℕ := origEncode (A ++ B ++ C)
    refine ⟨baseObj M (M.natEmbed nh), ?_⟩
    rw [andF_eval_canon M trPred _ _ h1 hstd hrest x _ cEnv]
    constructor
    · have hv0e : ChoraEvalTerm M (var 0) hv0 x
          (choraPushEnv (baseObj M (M.natEmbed nh)) env) =
          baseObj M (M.natEmbed nh) :=
        choraEvalTerm_var_zero M _ x env hv0
      exact (stdNatF_eval M trPred (var 0) hstd hv0 x _ cEnv).2 ⟨nh, hv0e⟩
    · rw [andF_eval_canon M trPred _ _ hrest hcat3 hcat x _ cEnv]
      constructor
      · refine (origSeqConcat3F_eval_nat M trPred (liftTerm 1 a) (liftTerm 1 b)
          (liftTerm 1 c) (var 0) hla hlb hlc hv0 hcat3 x _ cEnv na nb nc nh
          ?_ ?_ ?_ ?_).2 ⟨A, B, C, hA, hB, hC, rfl⟩
        · rw [eval_lift1 M a hla _ x env ha, hae]
        · rw [eval_lift1 M b hlb _ x env hb, hbe]
        · rw [eval_lift1 M c hlc _ x env hc, hce]
        · exact choraEvalTerm_var_zero M _ x env hv0
      · refine (origSeqConcatF_eval_nat M trPred (var 0) (liftTerm 1 d') (liftTerm 1 res)
          hv0 hld hlr hcat x _ cEnv nh nd nr ?_ ?_ ?_).2
          ⟨A ++ B ++ C, D, rfl, hD, ?_⟩
        · exact choraEvalTerm_var_zero M _ x env hv0
        · rw [eval_lift1 M d' hld _ x env hd, hde]
        · rw [eval_lift1 M res hlr _ x env hr, hre]
        · exact hnr

/-- Natural-number evaluation of the singleton symbol wrapper. -/
theorem origSeq1SymF_eval_nat (M : UniverseModel.{u})
    (trPred : HigherObj M.Carrier → HigherObj M.Carrier → Prop) {d : ℕ}
    (s c : ChoraTerm) (hs : WellScopedChoraTerm d s = true)
    (hc : WellScopedChoraTerm d c = true)
    (h : WellScopedChora d 0 (origSeq1SymF.{u} s c) = true)
    (x : HigherObj M.Carrier) (env : Fin d → HigherObj M.Carrier)
    (cEnv : Fin 0 → MetaClass M.Carrier) (ns nc : ℕ)
    (hse : ChoraEvalTerm M s hs x env = baseObj M (M.natEmbed ns))
    (hce : ChoraEvalTerm M c hc x env = baseObj M (M.natEmbed nc)) :
    ChoraEvalWith M trPred (origSeq1SymF.{u} s c) h x env cEnv ↔
      nc = origEncode [ns] := by
  unfold origSeq1SymF
  exact origSeq1F.{u}.eval_cd M trPred s c hs hc x env cEnv ns nc hse hce
