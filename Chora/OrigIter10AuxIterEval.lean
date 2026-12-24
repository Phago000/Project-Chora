/-
Copyright (c) 2026 Project Chora. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Project Chora
-/
module
public import Chora.OrigIter10AuxEval
public import Chora.OrigStepSumEval
/-!
# Evaluation of the ten-step iteration

The binary tree of iterates evaluates to the corresponding iterate of
`OrigStepSum`, and `origIter10FromHyper10SF` evaluates to `OrigLNGN`.
-/
set_option linter.style.longLine false
set_option linter.unusedSimpArgs false
set_option linter.style.multiGoal false
set_option linter.style.numericProjections false
set_option linter.longDeclaration false
@[expose] public section

private theorem origStepAtSF_val_nat.{u} (M : UniverseModel.{u})
    (trPred : HigherObj M.Carrier → HigherObj M.Carrier → Prop) {d cd : ℕ}
    (n s : ChoraTerm) (_hn : WellScopedChoraTerm d n = true)
    (hs : WellScopedChoraTerm d s = true)
    (h : WellScopedChora d cd (origStepAtSF.{u} n s) = true)
    (x : HigherObj M.Carrier) (env : Fin d → HigherObj M.Carrier)
    (cEnv : Fin cd → MetaClass M.Carrier) :
    ChoraEvalWith M trPred (origStepAtSF.{u} n s) h x env cEnv →
      ∃ sv : ℕ, ChoraEvalTerm M s hs x env = baseObj M (M.natEmbed sv) := by
  intro H
  unfold origStepAtSF at h H
  have hnW := wf_andF_left h
  have hr := wf_andF_right h
  have hsW := wf_andF_left hr
  rw [andF_eval_canon M trPred _ _ h hnW hr x env cEnv] at H
  rw [andF_eval_canon M trPred _ _ hr hsW (wf_andF_right hr) x env cEnv] at H
  exact (stdNatF_eval_cd_export M trPred s hsW hs x env cEnv).1 H.2.1

private theorem origIter2_val_nat (M : LNGNAdmissibleModel.{1})
    (hDom : OrigDomModel h M)
    (trPred : HigherObj M.Carrier → HigherObj M.Carrier → Prop) {d cd : ℕ}
    (hcd : 0 < cd) (n s : ChoraTerm)
    (_hn : WellScopedChoraTerm d n = true) (hs : WellScopedChoraTerm d s = true)
    (hw : WellScopedChora d cd (origIter2AtSF.{1} n s) = true)
    (x : HigherObj M.Carrier) (env : Fin d → HigherObj M.Carrier)
    (cEnv : Fin cd → MetaClass M.Carrier) (S_minus : MetaClass M.Carrier)
    (_hS : OrigSatClosedInU hDom true S_minus (cEnv ⟨0, hcd⟩)) :
    ChoraEvalWith M.toUniverseModel trPred (origIter2AtSF.{1} n s) hw x env cEnv →
      ∃ sv : ℕ, ChoraEvalTerm M.toUniverseModel s hs x env =
        baseObj M.toUniverseModel (M.natEmbed sv) := by
  intro H
  unfold origIter2AtSF at hw H
  have hEx := wf_existsF_body hw
  have hS1 := wf_andF_left hEx
  have hS2 := wf_andF_right hEx
  have hs1 : WellScopedChoraTerm (d + 1) (liftTerm 1 s) = true :=
    wellScoped_liftTerm 1 hs
  rw [existsF_eval_canon M.toUniverseModel trPred _ hw hEx x env cEnv] at H
  rcases H with ⟨mid, hmid⟩
  rw [andF_eval_canon M.toUniverseModel trPred _ _ hEx hS1 hS2 x
    (choraPushEnv mid env) cEnv] at hmid
  rcases (origStepAtSF_val_nat M.toUniverseModel trPred (var 0) (liftTerm 1 s)
    (wellScoped_var (d := d + 1) (by omega)) hs1 hS2 x (choraPushEnv mid env) cEnv) hmid.2 with
    ⟨sv, hsv⟩
  refine ⟨sv, ?_⟩
  rw [eval_lift1 M.toUniverseModel s hs1 mid x env hs] at hsv
  exact hsv

private theorem origIter4_val_nat (M : LNGNAdmissibleModel.{1})
    (hDom : OrigDomModel h M)
    (trPred : HigherObj M.Carrier → HigherObj M.Carrier → Prop) {d cd : ℕ}
    (hcd : 0 < cd) (n s : ChoraTerm)
    (_hn : WellScopedChoraTerm d n = true) (hs : WellScopedChoraTerm d s = true)
    (hw : WellScopedChora d cd (origIter4AtSF.{1} n s) = true)
    (x : HigherObj M.Carrier) (env : Fin d → HigherObj M.Carrier)
    (cEnv : Fin cd → MetaClass M.Carrier) (S_minus : MetaClass M.Carrier)
    (hS : OrigSatClosedInU hDom true S_minus (cEnv ⟨0, hcd⟩)) :
    ChoraEvalWith M.toUniverseModel trPred (origIter4AtSF.{1} n s) hw x env cEnv →
      ∃ sv : ℕ, ChoraEvalTerm M.toUniverseModel s hs x env =
        baseObj M.toUniverseModel (M.natEmbed sv) := by
  intro H
  unfold origIter4AtSF at hw H
  have hEx := wf_existsF_body hw
  have hS1 := wf_andF_left hEx
  have hS2 := wf_andF_right hEx
  have hs1 : WellScopedChoraTerm (d + 1) (liftTerm 1 s) = true :=
    wellScoped_liftTerm 1 hs
  rw [existsF_eval_canon M.toUniverseModel trPred _ hw hEx x env cEnv] at H
  rcases H with ⟨mid, hmid⟩
  rw [andF_eval_canon M.toUniverseModel trPred _ _ hEx hS1 hS2 x
    (choraPushEnv mid env) cEnv] at hmid
  rcases (origIter2_val_nat M hDom trPred hcd (var 0) (liftTerm 1 s)
    (wellScoped_var (d := d + 1) (by omega)) hs1 hS2 x (choraPushEnv mid env) cEnv
    S_minus hS) hmid.2 with ⟨sv, hsv⟩
  refine ⟨sv, ?_⟩
  rw [eval_lift1 M.toUniverseModel s hs1 mid x env hs] at hsv
  exact hsv

private theorem origIter5_val_nat (M : LNGNAdmissibleModel.{1})
    (hDom : OrigDomModel h M)
    (trPred : HigherObj M.Carrier → HigherObj M.Carrier → Prop) {d cd : ℕ}
    (hcd : 0 < cd) (n s : ChoraTerm)
    (_hn : WellScopedChoraTerm d n = true) (hs : WellScopedChoraTerm d s = true)
    (hw : WellScopedChora d cd (origIter5AtSF.{1} n s) = true)
    (x : HigherObj M.Carrier) (env : Fin d → HigherObj M.Carrier)
    (cEnv : Fin cd → MetaClass M.Carrier) (S_minus : MetaClass M.Carrier)
    (_hS : OrigSatClosedInU hDom true S_minus (cEnv ⟨0, hcd⟩)) :
    ChoraEvalWith M.toUniverseModel trPred (origIter5AtSF.{1} n s) hw x env cEnv →
      ∃ sv : ℕ, ChoraEvalTerm M.toUniverseModel s hs x env =
        baseObj M.toUniverseModel (M.natEmbed sv) := by
  intro H
  unfold origIter5AtSF at hw H
  have hEx := wf_existsF_body hw
  have hS1 := wf_andF_left hEx
  have hS2 := wf_andF_right hEx
  have hs1 : WellScopedChoraTerm (d + 1) (liftTerm 1 s) = true :=
    wellScoped_liftTerm 1 hs
  rw [existsF_eval_canon M.toUniverseModel trPred _ hw hEx x env cEnv] at H
  rcases H with ⟨mid, hmid⟩
  rw [andF_eval_canon M.toUniverseModel trPred _ _ hEx hS1 hS2 x
    (choraPushEnv mid env) cEnv] at hmid
  rcases (origStepAtSF_val_nat M.toUniverseModel trPred (var 0) (liftTerm 1 s)
    (wellScoped_var (d := d + 1) (by omega)) hs1 hS2 x (choraPushEnv mid env) cEnv) hmid.2 with
    ⟨sv, hsv⟩
  refine ⟨sv, ?_⟩
  rw [eval_lift1 M.toUniverseModel s hs1 mid x env hs] at hsv
  exact hsv

private theorem origIter10_val_nat (M : LNGNAdmissibleModel.{1})
    (hDom : OrigDomModel h M)
    (trPred : HigherObj M.Carrier → HigherObj M.Carrier → Prop) {d cd : ℕ}
    (hcd : 0 < cd) (n s : ChoraTerm)
    (_hn : WellScopedChoraTerm d n = true) (hs : WellScopedChoraTerm d s = true)
    (hw : WellScopedChora d cd (origIter10AtSF.{1} n s) = true)
    (x : HigherObj M.Carrier) (env : Fin d → HigherObj M.Carrier)
    (cEnv : Fin cd → MetaClass M.Carrier) (S_minus : MetaClass M.Carrier)
    (hS : OrigSatClosedInU hDom true S_minus (cEnv ⟨0, hcd⟩)) :
    ChoraEvalWith M.toUniverseModel trPred (origIter10AtSF.{1} n s) hw x env cEnv →
      ∃ sv : ℕ, ChoraEvalTerm M.toUniverseModel s hs x env =
        baseObj M.toUniverseModel (M.natEmbed sv) := by
  intro H
  unfold origIter10AtSF at hw H
  have hEx := wf_existsF_body hw
  have hS1 := wf_andF_left hEx
  have hS2 := wf_andF_right hEx
  have hs1 : WellScopedChoraTerm (d + 1) (liftTerm 1 s) = true :=
    wellScoped_liftTerm 1 hs
  rw [existsF_eval_canon M.toUniverseModel trPred _ hw hEx x env cEnv] at H
  rcases H with ⟨mid, hmid⟩
  rw [andF_eval_canon M.toUniverseModel trPred _ _ hEx hS1 hS2 x
    (choraPushEnv mid env) cEnv] at hmid
  rcases (origIter5_val_nat M hDom trPred hcd (var 0) (liftTerm 1 s)
    (wellScoped_var (d := d + 1) (by omega)) hs1 hS2 x (choraPushEnv mid env) cEnv
    S_minus hS) hmid.2 with ⟨sv, hsv⟩
  refine ⟨sv, ?_⟩
  rw [eval_lift1 M.toUniverseModel s hs1 mid x env hs] at hsv
  exact hsv

theorem origIter2AtSF_eval (M : LNGNAdmissibleModel.{1})
    (hDom : OrigDomModel h M)
    (trPred : HigherObj M.Carrier → HigherObj M.Carrier → Prop) {d cd : ℕ}
    (hcd : 0 < cd) (a b : ChoraTerm)
    (ha : WellScopedChoraTerm d a = true) (hb : WellScopedChoraTerm d b = true)
    (hw : WellScopedChora d cd (origIter2AtSF.{1} a b) = true)
    (x : HigherObj M.Carrier) (env : Fin d → HigherObj M.Carrier)
    (cEnv : Fin cd → MetaClass M.Carrier) (S_minus : MetaClass M.Carrier)
    (hS : OrigSatClosedInU hDom true S_minus (cEnv ⟨0, hcd⟩))
    (av bv : ℕ)
    (hae : ChoraEvalTerm M.toUniverseModel a ha x env =
      baseObj M.toUniverseModel (M.natEmbed av))
    (hbe : ChoraEvalTerm M.toUniverseModel b hb x env =
      baseObj M.toUniverseModel (M.natEmbed bv)) :
    ChoraEvalWith M.toUniverseModel trPred (origIter2AtSF.{1} a b) hw x env cEnv ↔
      bv = (OrigStepSum h)^[2] av := by
  unfold origIter2AtSF at hw ⊢
  have hEx := wf_existsF_body hw
  have hS1 := wf_andF_left hEx
  have hS2 := wf_andF_right hEx
  have hvar0 : WellScopedChoraTerm (d + 1) (var 0) = true :=
    wellScoped_var (d := d + 1) (by omega)
  have ha1 : WellScopedChoraTerm (d + 1) (liftTerm 1 a) = true :=
    wellScoped_liftTerm 1 ha
  have hb1 : WellScopedChoraTerm (d + 1) (liftTerm 1 b) = true :=
    wellScoped_liftTerm 1 hb
  rw [existsF_eval_canon M.toUniverseModel trPred _ hw hEx x env cEnv]
  constructor
  · rintro ⟨xv, hxE⟩
    rw [andF_eval_canon M.toUniverseModel trPred _ _ hEx hS1 hS2 x
      (choraPushEnv xv env) cEnv] at hxE
    rcases hxE with ⟨h1, h2⟩
    rcases (origStepAtSF_val_nat M.toUniverseModel trPred (liftTerm 1 a) (var 0) ha1 hvar0 hS1 x
      (choraPushEnv xv env) cEnv) h1 with ⟨xvn, hxvn⟩
    have hvar0e : ChoraEvalTerm M.toUniverseModel (var 0) hvar0 x
        (choraPushEnv xv env) = baseObj M.toUniverseModel (M.natEmbed xvn) := hxvn
    have h1e := (origStepAtSF_eval_nat M hDom trPred hcd (liftTerm 1 a) (var 0) ha1 hvar0 hS1 x
      (choraPushEnv xv env) cEnv S_minus hS av xvn
      (by rw [eval_lift1 M.toUniverseModel a ha1 xv x env ha]; exact hae) hvar0e).1 h1
    have h2e := (origStepAtSF_eval_nat M hDom trPred hcd (var 0) (liftTerm 1 b) hvar0 hb1 hS2 x
      (choraPushEnv xv env) cEnv S_minus hS xvn bv hvar0e
      (by rw [eval_lift1 M.toUniverseModel b hb1 xv x env hb]; exact hbe)).1 h2
    rw [h2e, h1e]
    rw [show (2 : ℕ) = 1 + 1 from rfl, Function.iterate_add_apply, Function.iterate_one]
  · intro hEq
    have hEq2 : bv = OrigStepSum h (OrigStepSum h av) := by
      rw [hEq]
      rw [show (2 : ℕ) = 1 + 1 from rfl, Function.iterate_add_apply, Function.iterate_one]
    let xv := OrigStepSum h av
    refine ⟨baseObj M.toUniverseModel (M.natEmbed xv), ?_⟩
    rw [andF_eval_canon M.toUniverseModel trPred _ _ hEx hS1 hS2 x
      (choraPushEnv (baseObj M.toUniverseModel (M.natEmbed xv)) env) cEnv]
    have hvar0e : ChoraEvalTerm M.toUniverseModel (var 0) hvar0 x
        (choraPushEnv (baseObj M.toUniverseModel (M.natEmbed xv)) env) =
        baseObj M.toUniverseModel (M.natEmbed xv) :=
      choraEvalTerm_var_zero M.toUniverseModel (baseObj M.toUniverseModel (M.natEmbed xv)) x env hvar0
    constructor
    · refine (origStepAtSF_eval_nat M hDom trPred hcd (liftTerm 1 a) (var 0) ha1 hvar0 hS1 x
        (choraPushEnv (baseObj M.toUniverseModel (M.natEmbed xv)) env) cEnv S_minus hS av xv
        (by rw [eval_lift1 M.toUniverseModel a ha1 _ x env ha]; exact hae) hvar0e).2 ?_
      rfl
    · refine (origStepAtSF_eval_nat M hDom trPred hcd (var 0) (liftTerm 1 b) hvar0 hb1 hS2 x
        (choraPushEnv (baseObj M.toUniverseModel (M.natEmbed xv)) env) cEnv S_minus hS xv bv
        hvar0e (by rw [eval_lift1 M.toUniverseModel b hb1 _ x env hb]; exact hbe)).2 ?_
      exact hEq2

theorem origIter4AtSF_eval (M : LNGNAdmissibleModel.{1})
    (hDom : OrigDomModel h M)
    (trPred : HigherObj M.Carrier → HigherObj M.Carrier → Prop) {d cd : ℕ}
    (hcd : 0 < cd) (a b : ChoraTerm)
    (ha : WellScopedChoraTerm d a = true) (hb : WellScopedChoraTerm d b = true)
    (hw : WellScopedChora d cd (origIter4AtSF.{1} a b) = true)
    (x : HigherObj M.Carrier) (env : Fin d → HigherObj M.Carrier)
    (cEnv : Fin cd → MetaClass M.Carrier) (S_minus : MetaClass M.Carrier)
    (hS : OrigSatClosedInU hDom true S_minus (cEnv ⟨0, hcd⟩))
    (av bv : ℕ)
    (hae : ChoraEvalTerm M.toUniverseModel a ha x env =
      baseObj M.toUniverseModel (M.natEmbed av))
    (hbe : ChoraEvalTerm M.toUniverseModel b hb x env =
      baseObj M.toUniverseModel (M.natEmbed bv)) :
    ChoraEvalWith M.toUniverseModel trPred (origIter4AtSF.{1} a b) hw x env cEnv ↔
      bv = (OrigStepSum h)^[4] av := by
  unfold origIter4AtSF at hw ⊢
  have hEx := wf_existsF_body hw
  have hS1 := wf_andF_left hEx
  have hS2 := wf_andF_right hEx
  have hvar0 : WellScopedChoraTerm (d + 1) (var 0) = true :=
    wellScoped_var (d := d + 1) (by omega)
  have ha1 : WellScopedChoraTerm (d + 1) (liftTerm 1 a) = true :=
    wellScoped_liftTerm 1 ha
  have hb1 : WellScopedChoraTerm (d + 1) (liftTerm 1 b) = true :=
    wellScoped_liftTerm 1 hb
  rw [existsF_eval_canon M.toUniverseModel trPred _ hw hEx x env cEnv]
  constructor
  · rintro ⟨xv, hxE⟩
    rw [andF_eval_canon M.toUniverseModel trPred _ _ hEx hS1 hS2 x
      (choraPushEnv xv env) cEnv] at hxE
    rcases hxE with ⟨h1, h2⟩
    rcases (origIter2_val_nat M hDom trPred hcd (liftTerm 1 a) (var 0) ha1 hvar0 hS1 x
      (choraPushEnv xv env) cEnv S_minus hS) h1 with ⟨xvn, hxvn⟩
    have hvar0e : ChoraEvalTerm M.toUniverseModel (var 0) hvar0 x
        (choraPushEnv xv env) = baseObj M.toUniverseModel (M.natEmbed xvn) := hxvn
    have h1e := (origIter2AtSF_eval M hDom trPred hcd (liftTerm 1 a) (var 0) ha1 hvar0 hS1 x
      (choraPushEnv xv env) cEnv S_minus hS av xvn
      (by rw [eval_lift1 M.toUniverseModel a ha1 xv x env ha]; exact hae) hvar0e).1 h1
    have h2e := (origIter2AtSF_eval M hDom trPred hcd (var 0) (liftTerm 1 b) hvar0 hb1 hS2 x
      (choraPushEnv xv env) cEnv S_minus hS xvn bv hvar0e
      (by rw [eval_lift1 M.toUniverseModel b hb1 xv x env hb]; exact hbe)).1 h2
    rw [h2e, h1e]
    rw [show (4 : ℕ) = 2 + 2 from rfl, Function.iterate_add_apply]
  · intro hEq
    have hEq4 : bv = (OrigStepSum h)^[2] ((OrigStepSum h)^[2] av) := by
      rw [hEq]
      rw [show (4 : ℕ) = 2 + 2 from rfl, Function.iterate_add_apply]
    let xv := (OrigStepSum h)^[2] av
    refine ⟨baseObj M.toUniverseModel (M.natEmbed xv), ?_⟩
    rw [andF_eval_canon M.toUniverseModel trPred _ _ hEx hS1 hS2 x
      (choraPushEnv (baseObj M.toUniverseModel (M.natEmbed xv)) env) cEnv]
    have hvar0e : ChoraEvalTerm M.toUniverseModel (var 0) hvar0 x
        (choraPushEnv (baseObj M.toUniverseModel (M.natEmbed xv)) env) =
        baseObj M.toUniverseModel (M.natEmbed xv) :=
      choraEvalTerm_var_zero M.toUniverseModel (baseObj M.toUniverseModel (M.natEmbed xv)) x env hvar0
    constructor
    · refine (origIter2AtSF_eval M hDom trPred hcd (liftTerm 1 a) (var 0) ha1 hvar0 hS1 x
        (choraPushEnv (baseObj M.toUniverseModel (M.natEmbed xv)) env) cEnv S_minus hS av xv
        (by rw [eval_lift1 M.toUniverseModel a ha1 _ x env ha]; exact hae) hvar0e).2 ?_
      rfl
    · refine (origIter2AtSF_eval M hDom trPred hcd (var 0) (liftTerm 1 b) hvar0 hb1 hS2 x
        (choraPushEnv (baseObj M.toUniverseModel (M.natEmbed xv)) env) cEnv S_minus hS xv bv
        hvar0e (by rw [eval_lift1 M.toUniverseModel b hb1 _ x env hb]; exact hbe)).2 ?_
      exact hEq4

theorem origIter5AtSF_eval (M : LNGNAdmissibleModel.{1})
    (hDom : OrigDomModel h M)
    (trPred : HigherObj M.Carrier → HigherObj M.Carrier → Prop) {d cd : ℕ}
    (hcd : 0 < cd) (a b : ChoraTerm)
    (ha : WellScopedChoraTerm d a = true) (hb : WellScopedChoraTerm d b = true)
    (hw : WellScopedChora d cd (origIter5AtSF.{1} a b) = true)
    (x : HigherObj M.Carrier) (env : Fin d → HigherObj M.Carrier)
    (cEnv : Fin cd → MetaClass M.Carrier) (S_minus : MetaClass M.Carrier)
    (hS : OrigSatClosedInU hDom true S_minus (cEnv ⟨0, hcd⟩))
    (av bv : ℕ)
    (hae : ChoraEvalTerm M.toUniverseModel a ha x env =
      baseObj M.toUniverseModel (M.natEmbed av))
    (hbe : ChoraEvalTerm M.toUniverseModel b hb x env =
      baseObj M.toUniverseModel (M.natEmbed bv)) :
    ChoraEvalWith M.toUniverseModel trPred (origIter5AtSF.{1} a b) hw x env cEnv ↔
      bv = (OrigStepSum h)^[5] av := by
  unfold origIter5AtSF at hw ⊢
  have hEx := wf_existsF_body hw
  have hS1 := wf_andF_left hEx
  have hS2 := wf_andF_right hEx
  have hvar0 : WellScopedChoraTerm (d + 1) (var 0) = true :=
    wellScoped_var (d := d + 1) (by omega)
  have ha1 : WellScopedChoraTerm (d + 1) (liftTerm 1 a) = true :=
    wellScoped_liftTerm 1 ha
  have hb1 : WellScopedChoraTerm (d + 1) (liftTerm 1 b) = true :=
    wellScoped_liftTerm 1 hb
  rw [existsF_eval_canon M.toUniverseModel trPred _ hw hEx x env cEnv]
  constructor
  · rintro ⟨xv, hxE⟩
    rw [andF_eval_canon M.toUniverseModel trPred _ _ hEx hS1 hS2 x
      (choraPushEnv xv env) cEnv] at hxE
    rcases hxE with ⟨h1, h2⟩
    rcases (origIter4_val_nat M hDom trPred hcd (liftTerm 1 a) (var 0) ha1 hvar0 hS1 x
      (choraPushEnv xv env) cEnv S_minus hS) h1 with ⟨xvn, hxvn⟩
    have hvar0e : ChoraEvalTerm M.toUniverseModel (var 0) hvar0 x
        (choraPushEnv xv env) = baseObj M.toUniverseModel (M.natEmbed xvn) := hxvn
    have h1e := (origIter4AtSF_eval M hDom trPred hcd (liftTerm 1 a) (var 0) ha1 hvar0 hS1 x
      (choraPushEnv xv env) cEnv S_minus hS av xvn
      (by rw [eval_lift1 M.toUniverseModel a ha1 xv x env ha]; exact hae) hvar0e).1 h1
    have h2e := (origStepAtSF_eval_nat M hDom trPred hcd (var 0) (liftTerm 1 b) hvar0 hb1 hS2 x
      (choraPushEnv xv env) cEnv S_minus hS xvn bv hvar0e
      (by rw [eval_lift1 M.toUniverseModel b hb1 xv x env hb]; exact hbe)).1 h2
    rw [h2e, h1e]
    rw [show (5 : ℕ) = 1 + 4 from rfl, Function.iterate_add_apply, Function.iterate_one]
  · intro hEq
    have hEq5 : bv = OrigStepSum h ((OrigStepSum h)^[4] av) := by
      rw [hEq]
      rw [show (5 : ℕ) = 1 + 4 from rfl, Function.iterate_add_apply, Function.iterate_one]
    let xv := (OrigStepSum h)^[4] av
    refine ⟨baseObj M.toUniverseModel (M.natEmbed xv), ?_⟩
    rw [andF_eval_canon M.toUniverseModel trPred _ _ hEx hS1 hS2 x
      (choraPushEnv (baseObj M.toUniverseModel (M.natEmbed xv)) env) cEnv]
    have hvar0e : ChoraEvalTerm M.toUniverseModel (var 0) hvar0 x
        (choraPushEnv (baseObj M.toUniverseModel (M.natEmbed xv)) env) =
        baseObj M.toUniverseModel (M.natEmbed xv) :=
      choraEvalTerm_var_zero M.toUniverseModel (baseObj M.toUniverseModel (M.natEmbed xv)) x env hvar0
    constructor
    · refine (origIter4AtSF_eval M hDom trPred hcd (liftTerm 1 a) (var 0) ha1 hvar0 hS1 x
        (choraPushEnv (baseObj M.toUniverseModel (M.natEmbed xv)) env) cEnv S_minus hS av xv
        (by rw [eval_lift1 M.toUniverseModel a ha1 _ x env ha]; exact hae) hvar0e).2 ?_
      rfl
    · refine (origStepAtSF_eval_nat M hDom trPred hcd (var 0) (liftTerm 1 b) hvar0 hb1 hS2 x
        (choraPushEnv (baseObj M.toUniverseModel (M.natEmbed xv)) env) cEnv S_minus hS xv bv
        hvar0e (by rw [eval_lift1 M.toUniverseModel b hb1 _ x env hb]; exact hbe)).2 ?_
      exact hEq5

theorem origIter10AtSF_eval (M : LNGNAdmissibleModel.{1})
    (hDom : OrigDomModel h M)
    (trPred : HigherObj M.Carrier → HigherObj M.Carrier → Prop) {d cd : ℕ}
    (hcd : 0 < cd) (a b : ChoraTerm)
    (ha : WellScopedChoraTerm d a = true) (hb : WellScopedChoraTerm d b = true)
    (hw : WellScopedChora d cd (origIter10AtSF.{1} a b) = true)
    (x : HigherObj M.Carrier) (env : Fin d → HigherObj M.Carrier)
    (cEnv : Fin cd → MetaClass M.Carrier) (S_minus : MetaClass M.Carrier)
    (hS : OrigSatClosedInU hDom true S_minus (cEnv ⟨0, hcd⟩))
    (av bv : ℕ)
    (hae : ChoraEvalTerm M.toUniverseModel a ha x env =
      baseObj M.toUniverseModel (M.natEmbed av))
    (hbe : ChoraEvalTerm M.toUniverseModel b hb x env =
      baseObj M.toUniverseModel (M.natEmbed bv)) :
    ChoraEvalWith M.toUniverseModel trPred (origIter10AtSF.{1} a b) hw x env cEnv ↔
      bv = (OrigStepSum h)^[10] av := by
  unfold origIter10AtSF at hw ⊢
  have hEx := wf_existsF_body hw
  have hS1 := wf_andF_left hEx
  have hS2 := wf_andF_right hEx
  have hvar0 : WellScopedChoraTerm (d + 1) (var 0) = true :=
    wellScoped_var (d := d + 1) (by omega)
  have ha1 : WellScopedChoraTerm (d + 1) (liftTerm 1 a) = true :=
    wellScoped_liftTerm 1 ha
  have hb1 : WellScopedChoraTerm (d + 1) (liftTerm 1 b) = true :=
    wellScoped_liftTerm 1 hb
  rw [existsF_eval_canon M.toUniverseModel trPred _ hw hEx x env cEnv]
  constructor
  · rintro ⟨xv, hxE⟩
    rw [andF_eval_canon M.toUniverseModel trPred _ _ hEx hS1 hS2 x
      (choraPushEnv xv env) cEnv] at hxE
    rcases hxE with ⟨h1, h2⟩
    rcases (origIter5_val_nat M hDom trPred hcd (liftTerm 1 a) (var 0) ha1 hvar0 hS1 x
      (choraPushEnv xv env) cEnv S_minus hS) h1 with ⟨xvn, hxvn⟩
    have hvar0e : ChoraEvalTerm M.toUniverseModel (var 0) hvar0 x
        (choraPushEnv xv env) = baseObj M.toUniverseModel (M.natEmbed xvn) := hxvn
    have h1e := (origIter5AtSF_eval M hDom trPred hcd (liftTerm 1 a) (var 0) ha1 hvar0 hS1 x
      (choraPushEnv xv env) cEnv S_minus hS av xvn
      (by rw [eval_lift1 M.toUniverseModel a ha1 xv x env ha]; exact hae) hvar0e).1 h1
    have h2e := (origIter5AtSF_eval M hDom trPred hcd (var 0) (liftTerm 1 b) hvar0 hb1 hS2 x
      (choraPushEnv xv env) cEnv S_minus hS xvn bv hvar0e
      (by rw [eval_lift1 M.toUniverseModel b hb1 xv x env hb]; exact hbe)).1 h2
    rw [h2e, h1e]
    rw [show (10 : ℕ) = 5 + 5 from rfl, Function.iterate_add_apply]
  · intro hEq
    have hEq10 : bv = (OrigStepSum h)^[5] ((OrigStepSum h)^[5] av) := by
      rw [hEq]
      rw [show (10 : ℕ) = 5 + 5 from rfl, Function.iterate_add_apply]
    let xv := (OrigStepSum h)^[5] av
    refine ⟨baseObj M.toUniverseModel (M.natEmbed xv), ?_⟩
    rw [andF_eval_canon M.toUniverseModel trPred _ _ hEx hS1 hS2 x
      (choraPushEnv (baseObj M.toUniverseModel (M.natEmbed xv)) env) cEnv]
    have hvar0e : ChoraEvalTerm M.toUniverseModel (var 0) hvar0 x
        (choraPushEnv (baseObj M.toUniverseModel (M.natEmbed xv)) env) =
        baseObj M.toUniverseModel (M.natEmbed xv) :=
      choraEvalTerm_var_zero M.toUniverseModel (baseObj M.toUniverseModel (M.natEmbed xv)) x env hvar0
    constructor
    · refine (origIter5AtSF_eval M hDom trPred hcd (liftTerm 1 a) (var 0) ha1 hvar0 hS1 x
        (choraPushEnv (baseObj M.toUniverseModel (M.natEmbed xv)) env) cEnv S_minus hS av xv
        (by rw [eval_lift1 M.toUniverseModel a ha1 _ x env ha]; exact hae) hvar0e).2 ?_
      rfl
    · refine (origIter5AtSF_eval M hDom trPred hcd (var 0) (liftTerm 1 b) hvar0 hb1 hS2 x
        (choraPushEnv (baseObj M.toUniverseModel (M.natEmbed xv)) env) cEnv S_minus hS xv bv
        hvar0e (by rw [eval_lift1 M.toUniverseModel b hb1 _ x env hb]; exact hbe)).2 ?_
      exact hEq10

theorem origIter10FromHyper10SF_eval_nat (M : LNGNAdmissibleModel.{1})
    (hDom : OrigDomModel h M)
    (trPred : HigherObj M.Carrier → HigherObj M.Carrier → Prop) {d cd : ℕ}
    (hcd : 0 < cd) (res : ChoraTerm)
    (hres : WellScopedChoraTerm d res = true)
    (hw : WellScopedChora d cd (origIter10FromHyper10SF.{1} res) = true)
    (x : HigherObj M.Carrier) (env : Fin d → HigherObj M.Carrier)
    (cEnv : Fin cd → MetaClass M.Carrier) (S_minus : MetaClass M.Carrier)
    (hS : OrigSatClosedInU hDom true S_minus (cEnv ⟨0, hcd⟩))
    (rv : ℕ)
    (hrv : ChoraEvalTerm M.toUniverseModel res hres x env =
      baseObj M.toUniverseModel (M.natEmbed rv)) :
    ChoraEvalWith M.toUniverseModel trPred (origIter10FromHyper10SF.{1} res) hw x env cEnv ↔
      rv = OrigLNGN h := by
  unfold origIter10FromHyper10SF at hw ⊢
  have hEx := wf_existsF_body hw
  have hH := wf_andF_left hEx
  have hI := wf_andF_right hEx
  have hvar0 : WellScopedChoraTerm (d + 1) (var 0) = true :=
    wellScoped_var (d := d + 1) (by omega)
  have hres1 : WellScopedChoraTerm (d + 1) (liftTerm 1 res) = true :=
    wellScoped_liftTerm 1 hres
  have hH0 : WellScopedChora (d + 1) 0 (hyper10AtF (var 0)) = true :=
    hyper10AtF_wellScoped (d := d + 1) hvar0
  rw [existsF_eval_canon M.toUniverseModel trPred _ hw hEx x env cEnv]
  constructor
  · rintro ⟨xv, hxE⟩
    rw [andF_eval_canon M.toUniverseModel trPred _ _ hEx hH hI x
      (choraPushEnv xv env) cEnv] at hxE
    rcases hxE with ⟨h1, h2⟩
    have hH0E := (choraEvalWith_cd_drop M.toUniverseModel trPred (hyper10AtF (var 0))
      hH0 hH x (choraPushEnv xv env) cEnv).1 h1
    have hxv := (hyper10AtF_eval M.toUniverseModel trPred (var 0) hvar0 hH0 x
      (choraPushEnv xv env) Fin.elim0).1 hH0E
    rw [choraEvalTerm_var_zero M.toUniverseModel xv x env hvar0] at hxv
    have hxv' : xv = baseObj M.toUniverseModel (M.natEmbed hyper10) := hxv
    have hvar0e : ChoraEvalTerm M.toUniverseModel (var 0) hvar0 x
        (choraPushEnv xv env) = baseObj M.toUniverseModel (M.natEmbed hyper10) := by
      rw [choraEvalTerm_var_zero M.toUniverseModel xv x env hvar0]
      exact hxv'
    have h2e := (origIter10AtSF_eval M hDom trPred hcd (var 0) (liftTerm 1 res) hvar0 hres1 hI x
      (choraPushEnv xv env) cEnv S_minus hS hyper10 rv hvar0e
      (by rw [eval_lift1 M.toUniverseModel res hres1 xv x env hres]; exact hrv)).1 h2
    rw [h2e]
    rfl
  · intro hEq
    have hEq' : rv = (OrigStepSum h)^[10] hyper10 := by
      rw [hEq]
      rfl
    let xv := hyper10
    refine ⟨baseObj M.toUniverseModel (M.natEmbed xv), ?_⟩
    rw [andF_eval_canon M.toUniverseModel trPred _ _ hEx hH hI x
      (choraPushEnv (baseObj M.toUniverseModel (M.natEmbed xv)) env) cEnv]
    have hvar0e : ChoraEvalTerm M.toUniverseModel (var 0) hvar0 x
        (choraPushEnv (baseObj M.toUniverseModel (M.natEmbed xv)) env) =
        baseObj M.toUniverseModel (M.natEmbed xv) :=
      choraEvalTerm_var_zero M.toUniverseModel (baseObj M.toUniverseModel (M.natEmbed xv)) x env hvar0
    constructor
    · have hH0E : ChoraEvalWith M.toUniverseModel trPred (hyper10AtF (var 0)) hH0 x
          (choraPushEnv (baseObj M.toUniverseModel (M.natEmbed xv)) env) Fin.elim0 :=
        (hyper10AtF_eval M.toUniverseModel trPred (var 0) hvar0 hH0 x _ Fin.elim0).2
          (by rw [choraEvalTerm_var_zero M.toUniverseModel _ x env hvar0])
      exact (choraEvalWith_cd_drop M.toUniverseModel trPred (hyper10AtF (var 0)) hH0 hH x
        (choraPushEnv (baseObj M.toUniverseModel (M.natEmbed xv)) env) cEnv).2 hH0E
    · refine (origIter10AtSF_eval M hDom trPred hcd (var 0) (liftTerm 1 res) hvar0 hres1 hI x
        (choraPushEnv (baseObj M.toUniverseModel (M.natEmbed xv)) env) cEnv S_minus hS xv rv
        hvar0e (by rw [eval_lift1 M.toUniverseModel res hres1 _ x env hres]; exact hrv)).2 ?_
      exact hEq'
