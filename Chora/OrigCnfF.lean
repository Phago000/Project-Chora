/-
Copyright (c) 2026 Project Chora. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Project Chora
-/
module

public import Chora.OrigSyntaxCnfMainF
public import Chora.CoherentLNGN
public import Chora.OrigDomModel

/-!
# Semantic evaluation of the original prime-factorisation graph

The formula `origCnfF` from `OrigCnfGraphF` is a least closure over a pairing
code.  Its evaluation theorem is proved in `OrigSyntaxCnfMainF`; this file
re-exports it and defines the formatted unary truth predicate `origUnivAtIF`
together with its evaluation theorem.
-/
set_option linter.style.longLine false
set_option linter.unusedSimpArgs false
set_option linter.style.multiGoal false
set_option linter.style.numericProjections false
set_option linter.longDeclaration false
@[expose] public section

/-- Decoding the code of a Cantor normal form recovers the normal form. -/
theorem cnfOfNat_encode (x : CNFOrd) : cnfOfNat (PreCNF.encode x.val) = x := by
  have hdec := PreCNF.decodeAux_encode x.val (PreCNF.encode x.val) le_rfl
  simp [cnfOfNat, hdec, x.property]
  exact Subtype.ext rfl

/-- The unary truth predicate attached to `origCnf`. -/
noncomputable def origUnivAtIF.{u} (i u : ChoraTerm) : ChoraFormula :=
  existsF (andF (origCnfF.{u} (liftTerm 1 i) (var 0))
    (univCarrierAtF (var 0) (liftTerm 1 u)))

theorem origUnivAtIF_wellScoped {d : ℕ} {i u : ChoraTerm}
    (hi : WellScopedChoraTerm d i = true)
    (hu : WellScopedChoraTerm d u = true) :
    WellScopedChora d 0 (origUnivAtIF.{u} i u) = true := by
  unfold origUnivAtIF
  apply existsF_wellScoped
  apply andF_wellScoped
  · exact origCnfF_wellScoped (d := d + 1) (wellScoped_liftTerm 1 hi)
      (wellScoped_var (d := d + 1) (by omega))
  · exact univCarrierAtF_wellScoped (wellScoped_var (d := d + 1) (by omega))
      (wellScoped_liftTerm 1 hu)

theorem origUnivAtIF_noTr (i u : ChoraTerm) :
    noTr (origUnivAtIF.{u} i u) = true := by
  simp [origUnivAtIF, existsF, andF, noTr, origCnfF_noTr, univCarrierAtF_noTr]

theorem origUnivAtIF_len_le (i u : ChoraTerm) :
    (origUnivAtIF.{u} i u).len ≤
      2000000000000000000000000 * ((encodeChoraTerm i).length +
        (encodeChoraTerm u).length) + 10000000000000000000000000 := by
  have hcnf := origCnfF_len_le (liftTerm 1 i) (var 0)
  have huniv := univCarrierAtF_len_le (var 0) (liftTerm 1 u)
  have hli := liftTerm_len_le 1 i
  have hlu := liftTerm_len_le 1 u
  have h0 := var_len 0
  simp only [origUnivAtIF, existsF_len, andF_len]
  omega

/-- Natural-number evaluation of the formatted unary truth predicate. -/
theorem origUnivAtIF_eval_nat (M : LNGNAdmissibleModel.{u})
    (hM : CoherentLNGNModel M)
    (trPred : HigherObj M.Carrier → HigherObj M.Carrier → Prop) {d : ℕ}
    (i u : ChoraTerm) (hi : WellScopedChoraTerm d i = true)
    (hu : WellScopedChoraTerm d u = true)
    (h : WellScopedChora d 0 (origUnivAtIF.{u} i u) = true)
    (pt : HigherObj M.Carrier) (env : Fin d → HigherObj M.Carrier)
    (cEnv : Fin 0 → MetaClass M.Carrier) (iv : ℕ)
    (hiv : ChoraEvalTerm M.toUniverseModel i hi pt env =
      baseObj M.toUniverseModel (M.natEmbed iv)) :
    ChoraEvalWith M.toUniverseModel trPred (origUnivAtIF.{u} i u) h pt env cEnv ↔
      ChoraEvalTerm M.toUniverseModel u hu pt env =
        baseObj M.toUniverseModel (univCarrier M (origCnf iv)) := by
  have h1 : WellScopedChora (d + 1) 0
      (andF (origCnfF.{u} (liftTerm 1 i) (var 0))
        (univCarrierAtF (var 0) (liftTerm 1 u))) = true :=
    wf_existsF_body h
  have hcnf := wf_andF_left h1
  have huniv := wf_andF_right h1
  have hliftI : WellScopedChoraTerm (d + 1) (liftTerm 1 i) = true :=
    wellScoped_liftTerm 1 hi
  have hvar0 : WellScopedChoraTerm (d + 1) (var 0) = true :=
    wellScoped_var (d := d + 1) (by omega)
  have hliftU : WellScopedChoraTerm (d + 1) (liftTerm 1 u) = true :=
    wellScoped_liftTerm 1 hu
  unfold origUnivAtIF
  rw [existsF_eval_canon M.toUniverseModel trPred _ h h1 pt env cEnv]
  constructor
  · rintro ⟨y, hy⟩
    rw [andF_eval_canon M.toUniverseModel trPred _ _ h1 hcnf huniv pt
      (choraPushEnv y env) cEnv] at hy
    rcases hy with ⟨hcnfE, hunivE⟩
    have hivY : ChoraEvalTerm M.toUniverseModel (liftTerm 1 i) hliftI pt
        (choraPushEnv y env) = baseObj M.toUniverseModel (M.natEmbed iv) := by
      rw [eval_lift1 M.toUniverseModel i hliftI y pt env hi, hiv]
    rcases (origCnfF_eval_gen M.toUniverseModel trPred (liftTerm 1 i) (var 0)
      hliftI hvar0 hcnf pt (choraPushEnv y env) cEnv iv hivY).1 hcnfE with
      ⟨cv, hcv, hval⟩
    have hyv : y = baseObj M.toUniverseModel (M.natEmbed cv) := by
      rw [← choraEvalTerm_var_zero M.toUniverseModel y pt env hvar0]
      exact hcv
    have hunivE' := (univCarrierAtF_eval_nat M hM trPred (var 0) (liftTerm 1 u)
      hvar0 hliftU huniv pt (choraPushEnv y env) cEnv cv ?_).1 hunivE
    · rw [eval_lift1 M.toUniverseModel u hliftU y pt env hu] at hunivE'
      rw [hval, cnfOfNat_encode] at hunivE'
      exact hunivE'
    · rw [choraEvalTerm_var_zero M.toUniverseModel y pt env hvar0]
      exact hyv
  · intro huv
    let y : HigherObj M.Carrier :=
      baseObj M.toUniverseModel (M.natEmbed (PreCNF.encode (origCnf iv).val))
    refine ⟨y, ?_⟩
    rw [andF_eval_canon M.toUniverseModel trPred _ _ h1 hcnf huniv pt
      (choraPushEnv y env) cEnv]
    constructor
    · refine (origCnfF_eval_gen M.toUniverseModel trPred (liftTerm 1 i) (var 0)
        hliftI hvar0 hcnf pt (choraPushEnv y env) cEnv iv ?_).2
        ⟨PreCNF.encode (origCnf iv).val, ?_, rfl⟩
      · rw [eval_lift1 M.toUniverseModel i hliftI y pt env hi, hiv]
      · exact choraEvalTerm_var_zero M.toUniverseModel y pt env hvar0
    · refine (univCarrierAtF_eval_nat M hM trPred (var 0) (liftTerm 1 u)
        hvar0 hliftU huniv pt (choraPushEnv y env) cEnv
        (PreCNF.encode (origCnf iv).val) ?_).2 ?_
      · exact choraEvalTerm_var_zero M.toUniverseModel y pt env hvar0
      · rw [eval_lift1 M.toUniverseModel u hliftU y pt env hu, huv, cnfOfNat_encode]
