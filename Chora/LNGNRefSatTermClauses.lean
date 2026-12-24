/-
Copyright (c) 2026 Project Chora. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Project Chora
-/
module

public import Chora.LNGNRefTermGuard

/-!
# Object-language relative term Tarski clauses

The four term clauses share the guarded universe segment chosen by `iv`.
The two unary constructors use one parameterised formula and the existing
`truncOpAtF` evaluation lemmas, so no unfolding of the truncation operator
is required.
-/

set_option linter.style.longLine false
set_option linter.unusedSimpArgs false
set_option linter.style.multiGoal false
set_option linter.longDeclaration false
@[expose] public section

universe u

/-- Relative Tarski clause for the variable term. -/
def refSatTermXClauseF : ChoraFormula :=
  forallF (forallF (forallF (forallF (forallF (forallF (forallF
    (impF (andF
        (refTermGuardF (var 6) (var 5) (var 1) (var 4) (var 3) (var 2))
        (constNatF 1 (var 0)))
      (iffF (refTermSatF (var 6) (var 0) (var 3) (var 2) (var 1))
        (.e (var 2) (var 3))))))))))

/-- Relative Tarski clause for a bound-variable term. -/
def refSatTermBClauseF : ChoraFormula :=
  forallF (forallF (forallF (forallF (forallF (forallF (forallF (forallF
    (impF (andF
        (refTermGuardF (var 7) (var 6) (var 0) (var 5) (var 2) (var 1))
        (taggedCodeF 1 (var 4) (var 3)))
      (iffF (refTermSatF (var 7) (var 3) (var 2) (var 1) (var 0))
        (envLookupF (var 0) (var 4) (var 1)))))))))))

/-- Existence side of the relative unary term clauses. -/
def refTermUnaryRHSF (useTheta : Bool) : ChoraFormula :=
  existsF (andF (baseF (var 0))
    (andF (.m (var 0) (var 7))
      (andF (refTermSatF (var 8) (var 5) (var 3) (var 0) (var 1))
        (truncOpAtF useTheta (var 7) (var 0) (var 2)))))

/-- Relative Tarski clause for the two unary term constructors. -/
def refSatTermUnaryClauseF (useTheta : Bool) : ChoraFormula :=
  forallF (forallF (forallF (forallF (forallF (forallF (forallF (forallF
    (impF (andF
        (refTermGuardF (var 7) (var 6) (var 0) (var 5) (var 2) (var 1))
        (taggedCodeF (if useTheta then 3 else 2) (var 4) (var 3)))
      (iffF (refTermSatF (var 7) (var 3) (var 2) (var 1) (var 0))
        (refTermUnaryRHSF useTheta))))))))))

/-- The conjunction of the four relative term Tarski clauses. -/
def refSatTermClosedF : ChoraFormula :=
  andF refSatTermXClauseF
    (andF refSatTermBClauseF
      (andF (refSatTermUnaryClauseF false) (refSatTermUnaryClauseF true)))

private theorem refSatTermXClauseF_wellScoped :
    WellScopedChora 0 1 refSatTermXClauseF = true := by
  unfold refSatTermXClauseF
  apply forallF_wellScoped
  apply forallF_wellScoped
  apply forallF_wellScoped
  apply forallF_wellScoped
  apply forallF_wellScoped
  apply forallF_wellScoped
  apply forallF_wellScoped
  apply impF_wellScoped
  · apply andF_wellScoped
    · exact wellScopedChora_mono_cd (Nat.zero_le 1)
        (refTermGuardF_wellScoped
          (wellScoped_var (d := 7) (k := 6) (by omega))
          (wellScoped_var (d := 7) (k := 5) (by omega))
          (wellScoped_var (d := 7) (k := 1) (by omega))
          (wellScoped_var (d := 7) (k := 4) (by omega))
          (wellScoped_var (d := 7) (k := 3) (by omega))
          (wellScoped_var (d := 7) (k := 2) (by omega)))
    · exact wellScopedChora_mono_cd (Nat.zero_le 1)
        (constNatF_wellScoped 1 (wellScoped_var (d := 7) (by omega)))
  · apply iffF_wellScoped
    · exact refTermSatF_wellScoped
        (wellScoped_var (d := 7) (k := 6) (by omega))
        (wellScoped_var (d := 7) (by omega))
        (wellScoped_var (d := 7) (k := 3) (by omega))
        (wellScoped_var (d := 7) (k := 2) (by omega))
        (wellScoped_var (d := 7) (k := 1) (by omega))
    · exact wellScopedChora_mono_cd (Nat.zero_le 1)
        (eqF_wellScoped (wellScoped_var (d := 7) (k := 2) (by omega))
          (wellScoped_var (d := 7) (k := 3) (by omega)))

private theorem refSatTermBClauseF_wellScoped :
    WellScopedChora 0 1 refSatTermBClauseF = true := by
  unfold refSatTermBClauseF
  apply forallF_wellScoped
  apply forallF_wellScoped
  apply forallF_wellScoped
  apply forallF_wellScoped
  apply forallF_wellScoped
  apply forallF_wellScoped
  apply forallF_wellScoped
  apply forallF_wellScoped
  apply impF_wellScoped
  · apply andF_wellScoped
    · exact wellScopedChora_mono_cd (Nat.zero_le 1)
        (refTermGuardF_wellScoped
          (wellScoped_var (d := 8) (k := 7) (by omega))
          (wellScoped_var (d := 8) (k := 6) (by omega))
          (wellScoped_var (d := 8) (by omega))
          (wellScoped_var (d := 8) (k := 5) (by omega))
          (wellScoped_var (d := 8) (k := 2) (by omega))
          (wellScoped_var (d := 8) (k := 1) (by omega)))
    · exact wellScopedChora_mono_cd (Nat.zero_le 1)
        (taggedCodeF_wellScoped (wellScoped_var (d := 8) (k := 4) (by omega))
          (wellScoped_var (d := 8) (k := 3) (by omega)))
  · apply iffF_wellScoped
    · exact refTermSatF_wellScoped
        (wellScoped_var (d := 8) (k := 7) (by omega))
        (wellScoped_var (d := 8) (k := 3) (by omega))
        (wellScoped_var (d := 8) (k := 2) (by omega))
        (wellScoped_var (d := 8) (k := 1) (by omega))
        (wellScoped_var (d := 8) (by omega))
    · exact wellScopedChora_mono_cd (Nat.zero_le 1)
        (envLookupF_wellScoped (wellScoped_var (d := 8) (by omega))
          (wellScoped_var (d := 8) (k := 4) (by omega))
          (wellScoped_var (d := 8) (k := 1) (by omega)))

private theorem refSatTermUnaryClauseF_wellScoped (useTheta : Bool) :
    WellScopedChora 0 1 (refSatTermUnaryClauseF useTheta) = true := by
  unfold refSatTermUnaryClauseF
  apply forallF_wellScoped
  apply forallF_wellScoped
  apply forallF_wellScoped
  apply forallF_wellScoped
  apply forallF_wellScoped
  apply forallF_wellScoped
  apply forallF_wellScoped
  apply forallF_wellScoped
  apply impF_wellScoped
  · apply andF_wellScoped
    · exact wellScopedChora_mono_cd (Nat.zero_le 1)
        (refTermGuardF_wellScoped
          (wellScoped_var (d := 8) (k := 7) (by omega))
          (wellScoped_var (d := 8) (k := 6) (by omega))
          (wellScoped_var (d := 8) (by omega))
          (wellScoped_var (d := 8) (k := 5) (by omega))
          (wellScoped_var (d := 8) (k := 2) (by omega))
          (wellScoped_var (d := 8) (k := 1) (by omega)))
    · exact wellScopedChora_mono_cd (Nat.zero_le 1)
        (taggedCodeF_wellScoped (wellScoped_var (d := 8) (k := 4) (by omega))
          (wellScoped_var (d := 8) (k := 3) (by omega)))
  · apply iffF_wellScoped
    · exact refTermSatF_wellScoped
        (wellScoped_var (d := 8) (k := 7) (by omega))
        (wellScoped_var (d := 8) (k := 3) (by omega))
        (wellScoped_var (d := 8) (k := 2) (by omega))
        (wellScoped_var (d := 8) (k := 1) (by omega))
        (wellScoped_var (d := 8) (by omega))
    · unfold refTermUnaryRHSF
      apply existsF_wellScoped
      apply andF_wellScoped
      · exact wellScopedChora_mono_cd (Nat.zero_le 1)
          (baseF_wellScoped (wellScoped_var (d := 9) (by omega)))
      apply andF_wellScoped
      · exact wellScopedChora_mono_cd (Nat.zero_le 1)
          (memF_wellScoped (wellScoped_var (d := 9) (by omega))
            (wellScoped_var (d := 9) (k := 7) (by omega)))
      apply andF_wellScoped
      · exact refTermSatF_wellScoped
          (wellScoped_var (d := 9) (k := 8) (by omega))
          (wellScoped_var (d := 9) (k := 5) (by omega))
          (wellScoped_var (d := 9) (k := 3) (by omega))
          (wellScoped_var (d := 9) (by omega))
          (wellScoped_var (d := 9) (k := 1) (by omega))
      · exact wellScopedChora_mono_cd (Nat.zero_le 1)
          (truncOpAtF_wellScoped useTheta
            (wellScoped_var (d := 9) (k := 7) (by omega))
            (wellScoped_var (d := 9) (by omega))
            (wellScoped_var (d := 9) (k := 2) (by omega)))

/-- The combined relative term closure formula is well-scoped. -/
theorem refSatTermClosedF_wellScoped :
    WellScopedChora 0 1 refSatTermClosedF = true := by
  unfold refSatTermClosedF
  apply andF_wellScoped
  · exact refSatTermXClauseF_wellScoped
  apply andF_wellScoped
  · exact refSatTermBClauseF_wellScoped
  apply andF_wellScoped
  · exact refSatTermUnaryClauseF_wellScoped false
  · exact refSatTermUnaryClauseF_wellScoped true

/-- The combined relative term closure formula has no external truth atoms. -/
theorem refSatTermClosedF_noTr : noTr refSatTermClosedF = true := by
  simp [refSatTermClosedF, refSatTermXClauseF, refSatTermBClauseF,
    refSatTermUnaryClauseF, forallF, impF, iffF, andF, existsF, noTr,
    refTermGuardF_noTr, constNatF_noTr, refTermSatF_noTr,
    taggedCodeF_noTr, envLookupF_noTr, baseF_noTr, truncOpAtF_noTr,
    refTermUnaryRHSF]

private theorem refSatTermXClauseF_len_le :
    refSatTermXClauseF.len ≤ 100000000000000000 := by
  have hg := refTermGuardF_len_le (var 6) (var 5) (var 1) (var 4) (var 3) (var 2)
  have hc := constNatF_len_le 1 (var 0)
  have hts := refTermSatF_len_le (var 6) (var 0) (var 3) (var 2) (var 1)
  have heq := eqF_len (var 2) (var 3)
  have hv0 := var_len 0
  have hv1 := var_len 1
  have hv2 := var_len 2
  have hv3 := var_len 3
  have hv4 := var_len 4
  have hv5 := var_len 5
  have hv6 := var_len 6
  simp only [refSatTermXClauseF, forallF_len, impF_len, andF_len, iffF_len]
  omega

private theorem refSatTermBClauseF_len_le :
    refSatTermBClauseF.len ≤ 100000000000000000 := by
  have hg := refTermGuardF_len_le (var 7) (var 6) (var 0) (var 5) (var 2) (var 1)
  have htag := taggedCodeF_len_le 1 (var 4) (var 3)
  have hts := refTermSatF_len_le (var 7) (var 3) (var 2) (var 1) (var 0)
  have hlook := envLookupF_len_le (var 0) (var 4) (var 1)
  have hv0 := var_len 0
  have hv1 := var_len 1
  have hv2 := var_len 2
  have hv3 := var_len 3
  have hv4 := var_len 4
  have hv5 := var_len 5
  have hv6 := var_len 6
  have hv7 := var_len 7
  simp only [refSatTermBClauseF, forallF_len, impF_len, andF_len, iffF_len]
  omega

private theorem refSatTermUnaryClauseF_len_le (useTheta : Bool) :
    (refSatTermUnaryClauseF useTheta).len ≤ 100000000000000000 := by
  have htag_le : (if useTheta then 3 else 2) ≤ 3 := by
    split <;> omega
  have hg := refTermGuardF_len_le (var 7) (var 6) (var 0) (var 5) (var 2) (var 1)
  have htag := taggedCodeF_len_le (if useTheta then 3 else 2) (var 4) (var 3)
  have hts := refTermSatF_len_le (var 7) (var 3) (var 2) (var 1) (var 0)
  have hts' := refTermSatF_len_le (var 8) (var 5) (var 3) (var 0) (var 1)
  have hb0 := baseF_len_le (var 0)
  have hm := memF_len (var 0) (var 7)
  have htr := truncOpAtF_len_le useTheta (var 7) (var 0) (var 2)
  have hv0 := var_len 0
  have hv1 := var_len 1
  have hv2 := var_len 2
  have hv3 := var_len 3
  have hv4 := var_len 4
  have hv5 := var_len 5
  have hv6 := var_len 6
  have hv7 := var_len 7
  have hv8 := var_len 8
  simp only [refSatTermUnaryClauseF, refTermUnaryRHSF, forallF_len,
    impF_len, andF_len, iffF_len, existsF_len]
  omega

/-- The combined term closure formula has length far below a googol. -/
theorem refSatTermClosedF_len_le : refSatTermClosedF.len ≤ 10 ^ 18 := by
  have hx := refSatTermXClauseF_len_le
  have hb := refSatTermBClauseF_len_le
  have hu := refSatTermUnaryClauseF_len_le false
  have ht := refSatTermUnaryClauseF_len_le true
  have hpow : (10 : ℕ) ^ 18 = 1000000000000000000 := by norm_num
  rw [hpow]
  simp only [refSatTermClosedF, andF_len]
  omega

private theorem wf_iffF_left {d cd : ℕ} {φ ψ : ChoraFormula}
    (h : WellScopedChora d cd (iffF φ ψ) = true) :
    WellScopedChora d cd φ = true := by
  have hh := h
  simp only [iffF, andF, impF, WellScopedChora, Bool.and_eq_true] at hh
  exact hh.1.1

private theorem wf_iffF_right {d cd : ℕ} {φ ψ : ChoraFormula}
    (h : WellScopedChora d cd (iffF φ ψ) = true) :
    WellScopedChora d cd ψ = true := by
  have hh := h
  simp only [iffF, andF, impF, WellScopedChora, Bool.and_eq_true] at hh
  exact hh.1.2

private theorem iffF_eval_canon (M : UniverseModel.{u})
    (trPred : HigherObj M.Carrier → HigherObj M.Carrier → Prop) {d cd : ℕ}
    (φ ψ : ChoraFormula) (h : WellScopedChora d cd (iffF φ ψ) = true)
    (hφ : WellScopedChora d cd φ = true) (hψ : WellScopedChora d cd ψ = true)
    (x : HigherObj M.Carrier) (env : Fin d → HigherObj M.Carrier)
    (cEnv : Fin cd → MetaClass M.Carrier) :
    ChoraEvalWith M trPred (iffF φ ψ) h x env cEnv ↔
      (ChoraEvalWith M trPred φ hφ x env cEnv ↔
        ChoraEvalWith M trPred ψ hψ x env cEnv) := by
  rw [iffF_eval M trPred]

private theorem eqF_eval_canon (M : UniverseModel.{u})
    (trPred : HigherObj M.Carrier → HigherObj M.Carrier → Prop) {d cd : ℕ}
    (u v : ChoraTerm) (hu : WellScopedChoraTerm d u = true)
    (hv : WellScopedChoraTerm d v = true)
    (h : WellScopedChora d cd (.e u v) = true)
    (x : HigherObj M.Carrier) (env : Fin d → HigherObj M.Carrier)
    (cEnv : Fin cd → MetaClass M.Carrier) :
    ChoraEvalWith M trPred (.e u v) h x env cEnv ↔
      ChoraEvalTerm M u hu x env = ChoraEvalTerm M v hv x env := by
  change ChoraEvalTerm M u ((Bool.and_eq_true _ _).mp h).1 x env =
    ChoraEvalTerm M v ((Bool.and_eq_true _ _).mp h).2 x env ↔ _
  rw [choraEvalTerm_proof_irrel M d u _ hu,
    choraEvalTerm_proof_irrel M d v _ hv]

private theorem truncOpAtF_eval_bool (M : LNGNAdmissibleModel.{u})
    (hM : CoherentLNGNModel M)
    (trPred : HigherObj M.Carrier → HigherObj M.Carrier → Prop) {d : ℕ}
    (useTheta : Bool) (u st yt : ChoraTerm)
    (hu : WellScopedChoraTerm d u = true)
    (hx : WellScopedChoraTerm d st = true)
    (hy : WellScopedChoraTerm d yt = true)
    (h : WellScopedChora d 0 (truncOpAtF useTheta u st yt) = true)
    (pt : HigherObj M.Carrier) (env : Fin d → HigherObj M.Carrier)
    (cEnv : Fin 0 → MetaClass M.Carrier) (α : CNFOrd) (xv : M.Carrier)
    (huV : ChoraEvalTerm M.toUniverseModel u hu pt env =
      baseObj M.toUniverseModel (univCarrier M α))
    (hxV : ChoraEvalTerm M.toUniverseModel st hx pt env =
      baseObj M.toUniverseModel xv)
    (hxmem : M.mem xv (univCarrier M α)) :
    ChoraEvalWith M.toUniverseModel trPred (truncOpAtF useTheta u st yt) h pt env cEnv ↔
      ChoraEvalTerm M.toUniverseModel yt hy pt env =
        baseObj M.toUniverseModel
          (if useTheta then M.thetaFnAt α xv else M.univFnAt α xv) := by
  cases useTheta with
  | false =>
      simpa [truncOpAtF, univAtF] using
        (univAtF_eval_in M hM trPred u st yt hu hx hy
          (by simpa [univAtF] using h) pt env cEnv α xv huV hxV hxmem)
  | true =>
      simpa [truncOpAtF, thetaAtF] using
        (thetaAtF_eval_in M hM trPred u st yt hu hx hy
          (by simpa [thetaAtF] using h) pt env cEnv α xv huV hxV hxmem)

private theorem refSatTermXClauseF_eval (M : LNGNAdmissibleModel.{u})
    (hM : CoherentLNGNModel M)
    (trPred : HigherObj M.Carrier → HigherObj M.Carrier → Prop)
    (h : WellScopedChora 0 1 refSatTermXClauseF = true)
    (x : HigherObj M.Carrier) (cEnv : Fin 1 → MetaClass M.Carrier) :
    ChoraEvalWith M.toUniverseModel trPred refSatTermXClauseF h x Fin.elim0 cEnv ↔
      RefSatTermX M (cEnv 0) := by
  unfold refSatTermXClauseF at h ⊢
  have h1 := wf_forallF_body h
  have h2 := wf_forallF_body h1
  have h3 := wf_forallF_body h2
  have h4 := wf_forallF_body h3
  have h5 := wf_forallF_body h4
  have h6 := wf_forallF_body h5
  have h7 := wf_forallF_body h6
  have hAnt := wf_impF_left h7
  have hCons := wf_impF_right h7
  have hGuard := wf_andF_left hAnt
  have hConst := wf_andF_right hAnt
  have hTL := wf_iffF_left hCons
  have hTR := wf_iffF_right hCons
  rw [forallF_eval_canon M.toUniverseModel trPred _ h h1]
  simp only [forallF_eval_canon M.toUniverseModel trPred _ h1 h2]
  simp only [forallF_eval_canon M.toUniverseModel trPred _ h2 h3]
  simp only [forallF_eval_canon M.toUniverseModel trPred _ h3 h4]
  simp only [forallF_eval_canon M.toUniverseModel trPred _ h4 h5]
  simp only [forallF_eval_canon M.toUniverseModel trPred _ h5 h6]
  simp only [forallF_eval_canon M.toUniverseModel trPred _ h6 h7]
  simp only [impF_eval_canon M.toUniverseModel trPred _ _ h7 hAnt hCons,
    andF_eval_canon M.toUniverseModel trPred _ _ hAnt hGuard hConst,
    iffF_eval_canon M.toUniverseModel trPred _ _ hCons hTL hTR]
  constructor
  · intro H iv d a val E hg
    rcases hg with ⟨hE, hL, hIn, haU⟩
    let iObj : HigherObj M.Carrier := baseObj M.toUniverseModel (M.natEmbed iv)
    let uObj : HigherObj M.Carrier := baseObj M.toUniverseModel (refU M iv)
    let dObj : HigherObj M.Carrier := baseObj M.toUniverseModel (M.natEmbed d)
    let aObj : HigherObj M.Carrier := baseObj M.toUniverseModel a
    let vObj : HigherObj M.Carrier := baseObj M.toUniverseModel val
    let tcObj : HigherObj M.Carrier := baseObj M.toUniverseModel (M.natEmbed 1)
    let env7 : Fin 7 → HigherObj M.Carrier :=
      choraPushEnv tcObj (choraPushEnv E (choraPushEnv vObj
        (choraPushEnv aObj (choraPushEnv dObj (choraPushEnv uObj
          (choraPushEnv iObj Fin.elim0))))))
    have hV0 : WellScopedChoraTerm 7 (var 0) = true :=
      wellScoped_var (d := 7) (by omega)
    have hV1 : WellScopedChoraTerm 7 (var 1) = true :=
      wellScoped_var (d := 7) (k := 1) (by omega)
    have hV2 : WellScopedChoraTerm 7 (var 2) = true :=
      wellScoped_var (d := 7) (k := 2) (by omega)
    have hV3 : WellScopedChoraTerm 7 (var 3) = true :=
      wellScoped_var (d := 7) (k := 3) (by omega)
    have hV4 : WellScopedChoraTerm 7 (var 4) = true :=
      wellScoped_var (d := 7) (k := 4) (by omega)
    have hV5 : WellScopedChoraTerm 7 (var 5) = true :=
      wellScoped_var (d := 7) (k := 5) (by omega)
    have hV6 : WellScopedChoraTerm 7 (var 6) = true :=
      wellScoped_var (d := 7) (k := 6) (by omega)
    have hEval6 : ChoraEvalTerm M.toUniverseModel (var 6) hV6 x env7 = iObj := by
      simp [env7, iObj, choraEvalTerm_var_zero, choraEvalTerm_var_succ_auto]
    have hEval5 : ChoraEvalTerm M.toUniverseModel (var 5) hV5 x env7 = uObj := by
      simp [env7, uObj, choraEvalTerm_var_zero, choraEvalTerm_var_succ_auto]
    have hEval4 : ChoraEvalTerm M.toUniverseModel (var 4) hV4 x env7 = dObj := by
      simp [env7, dObj, choraEvalTerm_var_zero, choraEvalTerm_var_succ_auto]
    have hEval3 : ChoraEvalTerm M.toUniverseModel (var 3) hV3 x env7 = aObj := by
      simp [env7, aObj, choraEvalTerm_var_zero, choraEvalTerm_var_succ_auto]
    have hEval2 : ChoraEvalTerm M.toUniverseModel (var 2) hV2 x env7 = vObj := by
      simp [env7, vObj, choraEvalTerm_var_zero, choraEvalTerm_var_succ_auto]
    have hEval1 : ChoraEvalTerm M.toUniverseModel (var 1) hV1 x env7 = E := by
      simp [env7, choraEvalTerm_var_zero, choraEvalTerm_var_succ_auto]
    have hEval0 : ChoraEvalTerm M.toUniverseModel (var 0) hV0 x env7 = tcObj := by
      simp [env7, tcObj, choraEvalTerm_var_zero]
    have hGuard0 : WellScopedChora 7 0
        (refTermGuardF (var 6) (var 5) (var 1) (var 4) (var 3) (var 2)) = true :=
      refTermGuardF_wellScoped hV6 hV5 hV1 hV4 hV3 hV2
    have hGuardEval : ChoraEvalWith M.toUniverseModel trPred
        (refTermGuardF (var 6) (var 5) (var 1) (var 4) (var 3) (var 2))
        hGuard x env7 cEnv := by
      have hc := choraEvalWith_cd_drop M.toUniverseModel trPred
        (refTermGuardF (var 6) (var 5) (var 1) (var 4) (var 3) (var 2))
        hGuard0 hGuard x env7 cEnv
      apply hc.2
      apply (refTermGuardF_eval M hM trPred
        (var 6) (var 5) (var 1) (var 4) (var 3) (var 2)
        hV6 hV5 hV1 hV4 hV3 hV2 hGuard0 x env7 Fin.elim0
        iv d a val E
        (by simpa [iObj] using hEval6) hEval1
        (by simpa [dObj] using hEval4)
        (by simpa [aObj] using hEval3)
        (by simpa [vObj] using hEval2)).2
      refine ⟨?_, ?_, ?_⟩
      · simpa [uObj] using hEval5
      · simpa [hEval1] using hIn
      · simpa [aObj] using haU
    have hConst0 := constNatF_wellScoped 1 hV0
    have hConstEval : ChoraEvalWith M.toUniverseModel trPred
        (constNatF 1 (var 0)) hConst x env7 cEnv := by
      have hc := choraEvalWith_cd_drop M.toUniverseModel trPred
        (constNatF 1 (var 0)) hConst0 hConst x env7 cEnv
      apply hc.2
      rw [constNatF_eval M.toUniverseModel trPred 1 (var 0) hConst0 hV0
        x env7 Fin.elim0]
      simpa [tcObj] using hEval0
    have hInner := H iObj uObj dObj aObj vObj E tcObj ⟨hGuardEval, hConstEval⟩
    have hSat : ChoraEvalWith M.toUniverseModel trPred
        (refTermSatF (var 6) (var 0) (var 3) (var 2) (var 1))
        hTL x env7 cEnv ↔
        RefTermSatSem M.toUniverseModel (cEnv 0) iv 1 a val E := by
      have h := (refTermSatF_eval_nat M.toUniverseModel trPred
        (var 6) (var 0) (var 3) (var 2) (var 1)
        hV6 hV0 hV3 hV2 hV1 hTL x env7 cEnv iv 1 a val
        (by simpa [iObj] using hEval6)
        (by simpa [tcObj] using hEval0)
        (by simpa [aObj] using hEval3)
        (by simpa [vObj] using hEval2))
      rw [hEval1] at h
      exact h
    have hEq : ChoraEvalWith M.toUniverseModel trPred
        (.e (var 2) (var 3)) hTR x env7 cEnv ↔ val = a := by
      have h := eqF_eval_canon M.toUniverseModel trPred (var 2) (var 3)
        hV2 hV3 hTR x env7 cEnv
      rw [hEval2, hEval3] at h
      have h' : vObj = aObj ↔ val = a := by
        constructor
        · intro hh
          exact baseObj_injective M.toUniverseModel hh
        · intro hh
          simpa [vObj, aObj] using
            congrArg (baseObj M.toUniverseModel) hh
      exact h.trans h'
    exact hSat.symm.trans (hInner.trans hEq)
  · intro Hsem iObj uObj dObj aObj vObj EObj tcObj hAntEval
    rcases hAntEval with ⟨hGuardEval, hConstEval⟩
    have hGuard0 : WellScopedChora 7 0
        (refTermGuardF (var 6) (var 5) (var 1) (var 4) (var 3) (var 2)) = true :=
      refTermGuardF_wellScoped
        (wellScoped_var (d := 7) (k := 6) (by omega))
        (wellScoped_var (d := 7) (k := 5) (by omega))
        (wellScoped_var (d := 7) (k := 1) (by omega))
        (wellScoped_var (d := 7) (k := 4) (by omega))
        (wellScoped_var (d := 7) (k := 3) (by omega))
        (wellScoped_var (d := 7) (k := 2) (by omega))
    have hConst0 : WellScopedChora 7 0 (constNatF 1 (var 0)) = true :=
      constNatF_wellScoped 1 (wellScoped_var (d := 7) (by omega))
    have hGV0 : ChoraEvalWith M.toUniverseModel trPred
        (refTermGuardF (var 6) (var 5) (var 1) (var 4) (var 3) (var 2))
        hGuard0 x
        (choraPushEnv tcObj (choraPushEnv EObj (choraPushEnv vObj
          (choraPushEnv aObj (choraPushEnv dObj (choraPushEnv uObj
            (choraPushEnv iObj Fin.elim0))))))) Fin.elim0 :=
      (choraEvalWith_cd_drop M.toUniverseModel trPred
        (refTermGuardF (var 6) (var 5) (var 1) (var 4) (var 3) (var 2))
        hGuard0 hGuard x _ cEnv).1 hGuardEval
    let env7 : Fin 7 → HigherObj M.Carrier :=
      choraPushEnv tcObj (choraPushEnv EObj (choraPushEnv vObj
        (choraPushEnv aObj (choraPushEnv dObj (choraPushEnv uObj
          (choraPushEnv iObj Fin.elim0))))))
    have hGV0' : ChoraEvalWith M.toUniverseModel trPred
        (refTermGuardF (var 6) (var 5) (var 1) (var 4) (var 3) (var 2))
        hGuard0 x env7 Fin.elim0 := by simpa [env7] using hGV0
    rcases (refTermGuardF_eval_exists M hM trPred
      (var 6) (var 5) (var 1) (var 4) (var 3) (var 2)
      (wellScoped_var (d := 7) (k := 6) (by omega))
      (wellScoped_var (d := 7) (k := 5) (by omega))
      (wellScoped_var (d := 7) (k := 1) (by omega))
      (wellScoped_var (d := 7) (k := 4) (by omega))
      (wellScoped_var (d := 7) (k := 3) (by omega))
      (wellScoped_var (d := 7) (k := 2) (by omega))
      hGuard0 x env7 Fin.elim0).1 hGV0' with
      ⟨iv, av, valv, hiv, huEq, dv, hdv, hav, hvv, hIS, hmem⟩
    have hConstEval0 : ChoraEvalWith M.toUniverseModel trPred
        (constNatF 1 (var 0)) hConst0 x env7 Fin.elim0 :=
      (choraEvalWith_cd_drop M.toUniverseModel trPred
        (constNatF 1 (var 0)) hConst0 hConst x env7 cEnv).1 hConstEval
    have hTcEval : ChoraEvalTerm M.toUniverseModel (var 0)
        (wellScoped_var (d := 7) (by omega)) x env7 =
        baseObj M.toUniverseModel (M.natEmbed 1) :=
      (constNatF_eval M.toUniverseModel trPred 1 (var 0) hConst0
        (wellScoped_var (d := 7) (by omega)) x env7 Fin.elim0).1 hConstEval0
    have hSem : RefTermSatSem M.toUniverseModel (cEnv 0) iv (lngnAstTerm .x)
        av valv (ChoraEvalTerm M.toUniverseModel (var 1)
          (wellScoped_var (d := 7) (k := 1) (by omega)) x env7) ↔
        valv = av := by
      have hg : refGuard M iv dv av
          (ChoraEvalTerm M.toUniverseModel (var 1)
            (wellScoped_var (d := 7) (k := 1) (by omega)) x env7) :=
        ⟨hIS.1.1, hIS.1.2.1, hIS, hmem⟩
      have hs := Hsem iv dv av valv
        (ChoraEvalTerm M.toUniverseModel (var 1)
          (wellScoped_var (d := 7) (k := 1) (by omega)) x env7) hg
      simpa [lngnAstTerm] using hs
    have hSat : ChoraEvalWith M.toUniverseModel trPred
        (refTermSatF (var 6) (var 0) (var 3) (var 2) (var 1))
        hTL x env7 cEnv ↔
        RefTermSatSem M.toUniverseModel (cEnv 0) iv 1 av valv
          (ChoraEvalTerm M.toUniverseModel (var 1)
            (wellScoped_var (d := 7) (k := 1) (by omega)) x env7) :=
      refTermSatF_eval_nat M.toUniverseModel trPred
        (var 6) (var 0) (var 3) (var 2) (var 1)
        (wellScoped_var (d := 7) (k := 6) (by omega))
        (wellScoped_var (d := 7) (by omega))
        (wellScoped_var (d := 7) (k := 3) (by omega))
        (wellScoped_var (d := 7) (k := 2) (by omega))
        (wellScoped_var (d := 7) (k := 1) (by omega))
        hTL x env7 cEnv iv 1 av valv hiv hTcEval hav hvv
    have hEq : ChoraEvalWith M.toUniverseModel trPred
        (.e (var 2) (var 3)) hTR x env7 cEnv ↔ valv = av := by
      have h := eqF_eval_canon M.toUniverseModel trPred (var 2) (var 3)
        (wellScoped_var (d := 7) (k := 2) (by omega))
        (wellScoped_var (d := 7) (k := 3) (by omega)) hTR x env7 cEnv
      rw [hvv, hav] at h
      exact h.trans ⟨fun hh => baseObj_injective M.toUniverseModel hh,
        fun hh => by rw [hh]⟩
    exact hSat.trans (hSem.trans hEq.symm)

private theorem refSatTermBClauseF_eval (M : LNGNAdmissibleModel.{u})
    (hM : CoherentLNGNModel M)
    (trPred : HigherObj M.Carrier → HigherObj M.Carrier → Prop)
    (h : WellScopedChora 0 1 refSatTermBClauseF = true)
    (x : HigherObj M.Carrier) (cEnv : Fin 1 → MetaClass M.Carrier) :
    ChoraEvalWith M.toUniverseModel trPred refSatTermBClauseF h x Fin.elim0 cEnv ↔
      RefSatTermB M (cEnv 0) := by
  unfold refSatTermBClauseF at h ⊢
  have h1 := wf_forallF_body h
  have h2 := wf_forallF_body h1
  have h3 := wf_forallF_body h2
  have h4 := wf_forallF_body h3
  have h5 := wf_forallF_body h4
  have h6 := wf_forallF_body h5
  have h7 := wf_forallF_body h6
  have h8 := wf_forallF_body h7
  have hAnt := wf_impF_left h8
  have hCons := wf_impF_right h8
  have hGuard := wf_andF_left hAnt
  have hTag := wf_andF_right hAnt
  have hTL := wf_iffF_left hCons
  have hTR := wf_iffF_right hCons
  rw [forallF_eval_canon M.toUniverseModel trPred _ h h1]
  simp only [forallF_eval_canon M.toUniverseModel trPred _ h1 h2]
  simp only [forallF_eval_canon M.toUniverseModel trPred _ h2 h3]
  simp only [forallF_eval_canon M.toUniverseModel trPred _ h3 h4]
  simp only [forallF_eval_canon M.toUniverseModel trPred _ h4 h5]
  simp only [forallF_eval_canon M.toUniverseModel trPred _ h5 h6]
  simp only [forallF_eval_canon M.toUniverseModel trPred _ h6 h7]
  simp only [forallF_eval_canon M.toUniverseModel trPred _ h7 h8]
  simp only [impF_eval_canon M.toUniverseModel trPred _ _ h8 hAnt hCons,
    andF_eval_canon M.toUniverseModel trPred _ _ hAnt hGuard hTag,
    iffF_eval_canon M.toUniverseModel trPred _ _ hCons hTL hTR]
  constructor
  · intro H iv d k a val E hg
    rcases hg with ⟨hE, hL, hIn, haU⟩
    let iObj : HigherObj M.Carrier := baseObj M.toUniverseModel (M.natEmbed iv)
    let uObj : HigherObj M.Carrier := baseObj M.toUniverseModel (refU M iv)
    let dObj : HigherObj M.Carrier := baseObj M.toUniverseModel (M.natEmbed d)
    let kObj : HigherObj M.Carrier := baseObj M.toUniverseModel (M.natEmbed k)
    let tcObj : HigherObj M.Carrier :=
      baseObj M.toUniverseModel (M.natEmbed (1 + Nat.pair 1 k))
    let aObj : HigherObj M.Carrier := baseObj M.toUniverseModel a
    let vObj : HigherObj M.Carrier := baseObj M.toUniverseModel val
    let env8 : Fin 8 → HigherObj M.Carrier :=
      choraPushEnv E (choraPushEnv vObj (choraPushEnv aObj
        (choraPushEnv tcObj (choraPushEnv kObj (choraPushEnv dObj
          (choraPushEnv uObj (choraPushEnv iObj Fin.elim0)))))))
    have hV0 : WellScopedChoraTerm 8 (var 0) = true :=
      wellScoped_var (d := 8) (by omega)
    have hV1 : WellScopedChoraTerm 8 (var 1) = true :=
      wellScoped_var (d := 8) (k := 1) (by omega)
    have hV2 : WellScopedChoraTerm 8 (var 2) = true :=
      wellScoped_var (d := 8) (k := 2) (by omega)
    have hV3 : WellScopedChoraTerm 8 (var 3) = true :=
      wellScoped_var (d := 8) (k := 3) (by omega)
    have hV4 : WellScopedChoraTerm 8 (var 4) = true :=
      wellScoped_var (d := 8) (k := 4) (by omega)
    have hV5 : WellScopedChoraTerm 8 (var 5) = true :=
      wellScoped_var (d := 8) (k := 5) (by omega)
    have hV6 : WellScopedChoraTerm 8 (var 6) = true :=
      wellScoped_var (d := 8) (k := 6) (by omega)
    have hV7 : WellScopedChoraTerm 8 (var 7) = true :=
      wellScoped_var (d := 8) (k := 7) (by omega)
    have hEval7 : ChoraEvalTerm M.toUniverseModel (var 7) hV7 x env8 = iObj := by
      simp [env8, iObj, choraEvalTerm_var_zero, choraEvalTerm_var_succ_auto]
    have hEval6 : ChoraEvalTerm M.toUniverseModel (var 6) hV6 x env8 = uObj := by
      simp [env8, uObj, choraEvalTerm_var_zero, choraEvalTerm_var_succ_auto]
    have hEval5 : ChoraEvalTerm M.toUniverseModel (var 5) hV5 x env8 = dObj := by
      simp [env8, dObj, choraEvalTerm_var_zero, choraEvalTerm_var_succ_auto]
    have hEval4 : ChoraEvalTerm M.toUniverseModel (var 4) hV4 x env8 = kObj := by
      simp [env8, kObj, choraEvalTerm_var_zero, choraEvalTerm_var_succ_auto]
    have hEval3 : ChoraEvalTerm M.toUniverseModel (var 3) hV3 x env8 = tcObj := by
      simp [env8, tcObj, choraEvalTerm_var_zero, choraEvalTerm_var_succ_auto]
    have hEval2 : ChoraEvalTerm M.toUniverseModel (var 2) hV2 x env8 = aObj := by
      simp [env8, aObj, choraEvalTerm_var_zero, choraEvalTerm_var_succ_auto]
    have hEval1 : ChoraEvalTerm M.toUniverseModel (var 1) hV1 x env8 = vObj := by
      simp [env8, vObj, choraEvalTerm_var_zero, choraEvalTerm_var_succ_auto]
    have hEval0 : ChoraEvalTerm M.toUniverseModel (var 0) hV0 x env8 = E := by
      simp [env8, choraEvalTerm_var_zero]
    have hGuard0 : WellScopedChora 8 0
        (refTermGuardF (var 7) (var 6) (var 0) (var 5) (var 2) (var 1)) = true :=
      refTermGuardF_wellScoped hV7 hV6 hV0 hV5 hV2 hV1
    have hGuardEval : ChoraEvalWith M.toUniverseModel trPred
        (refTermGuardF (var 7) (var 6) (var 0) (var 5) (var 2) (var 1))
        hGuard x env8 cEnv := by
      have hc := choraEvalWith_cd_drop M.toUniverseModel trPred
        (refTermGuardF (var 7) (var 6) (var 0) (var 5) (var 2) (var 1))
        hGuard0 hGuard x env8 cEnv
      apply hc.2
      apply (refTermGuardF_eval M hM trPred
        (var 7) (var 6) (var 0) (var 5) (var 2) (var 1)
        hV7 hV6 hV0 hV5 hV2 hV1 hGuard0 x env8 Fin.elim0
        iv d a val E
        (by simpa [iObj] using hEval7) hEval0
        (by simpa [dObj] using hEval5)
        (by simpa [aObj] using hEval2)
        (by simpa [vObj] using hEval1)).2
      refine ⟨?_, ?_, ?_⟩
      · simpa [uObj] using hEval6
      · simpa [hEval0] using hIn
      · simpa [aObj] using haU
    have hTag0 : WellScopedChora 8 0 (taggedCodeF 1 (var 4) (var 3)) = true :=
      taggedCodeF_wellScoped hV4 hV3
    have hTagEval : ChoraEvalWith M.toUniverseModel trPred
        (taggedCodeF 1 (var 4) (var 3)) hTag x env8 cEnv := by
      have hc := choraEvalWith_cd_drop M.toUniverseModel trPred
        (taggedCodeF 1 (var 4) (var 3)) hTag0 hTag x env8 cEnv
      apply hc.2
      rw [taggedCodeF_eval M.toUniverseModel trPred 1 (var 4) (var 3)
        hV4 hV3 hTag0 x env8 Fin.elim0]
      exact ⟨k, 1 + Nat.pair 1 k,
        by simpa [kObj] using hEval4,
        by simpa [tcObj] using hEval3, rfl⟩
    have hInner := H iObj uObj dObj kObj tcObj aObj vObj E ⟨hGuardEval, hTagEval⟩
    have hSat : ChoraEvalWith M.toUniverseModel trPred
        (refTermSatF (var 7) (var 3) (var 2) (var 1) (var 0))
        hTL x env8 cEnv ↔
        RefTermSatSem M.toUniverseModel (cEnv 0) iv (1 + Nat.pair 1 k) a val E :=
      refTermSatF_eval_nat M.toUniverseModel trPred
        (var 7) (var 3) (var 2) (var 1) (var 0)
        hV7 hV3 hV2 hV1 hV0 hTL x env8 cEnv iv (1 + Nat.pair 1 k) a val
        (by simpa [iObj] using hEval7) (by simpa [tcObj] using hEval3)
        (by simpa [aObj] using hEval2) (by simpa [vObj] using hEval1)
    have hLook : ChoraEvalWith M.toUniverseModel trPred
        (envLookupF (var 0) (var 4) (var 1)) hTR x env8 cEnv ↔
        EnvLookupSem M.toUniverseModel E k val := by
      have h0 : WellScopedChora 8 0
          (envLookupF (var 0) (var 4) (var 1)) = true :=
        envLookupF_wellScoped hV0 hV4 hV1
      have h := envLookupF_eval M.toUniverseModel trPred (var 0) (var 4) (var 1)
        hV0 hV4 hV1 h0 x env8 Fin.elim0
      constructor
      · intro hh
        have hh0 := (choraEvalWith_cd_drop M.toUniverseModel trPred
          (envLookupF (var 0) (var 4) (var 1)) h0 hTR x env8 cEnv).1 hh
        rcases h.1 hh0 with ⟨kv, yv, hkv, hyv, hsem⟩
        have hkv' : kv = k :=
          M.natEmbed_inj (baseObj_injective M.toUniverseModel
            (hkv.symm.trans (by simpa [kObj] using hEval4)))
        have hyv' : yv = val :=
          baseObj_injective M.toUniverseModel (hyv.symm.trans (by simpa [vObj] using hEval1))
        simpa [hkv', hyv', hEval0] using hsem
      · intro hsem
        exact (choraEvalWith_cd_drop M.toUniverseModel trPred
          (envLookupF (var 0) (var 4) (var 1)) h0 hTR x env8 cEnv).2
          (h.2 ⟨k, val, by simpa [kObj] using hEval4,
            by simpa [vObj] using hEval1, by simpa [hEval0] using hsem⟩)
    exact hSat.symm.trans (hInner.trans hLook)
  · intro Hsem iObj uObj dObj kObj tcObj aObj vObj EObj hAntEval
    rcases hAntEval with ⟨hGuardEval, hTagEval⟩
    let env8 : Fin 8 → HigherObj M.Carrier :=
      choraPushEnv EObj (choraPushEnv vObj (choraPushEnv aObj
        (choraPushEnv tcObj (choraPushEnv kObj (choraPushEnv dObj
          (choraPushEnv uObj (choraPushEnv iObj Fin.elim0)))))))
    have hGuard0 : WellScopedChora 8 0
        (refTermGuardF (var 7) (var 6) (var 0) (var 5) (var 2) (var 1)) = true :=
      refTermGuardF_wellScoped
        (wellScoped_var (d := 8) (k := 7) (by omega))
        (wellScoped_var (d := 8) (k := 6) (by omega))
        (wellScoped_var (d := 8) (by omega))
        (wellScoped_var (d := 8) (k := 5) (by omega))
        (wellScoped_var (d := 8) (k := 2) (by omega))
        (wellScoped_var (d := 8) (k := 1) (by omega))
    have hTag0 : WellScopedChora 8 0 (taggedCodeF 1 (var 4) (var 3)) = true :=
      taggedCodeF_wellScoped
        (wellScoped_var (d := 8) (k := 4) (by omega))
        (wellScoped_var (d := 8) (k := 3) (by omega))
    have hGV0 : ChoraEvalWith M.toUniverseModel trPred
        (refTermGuardF (var 7) (var 6) (var 0) (var 5) (var 2) (var 1))
        hGuard0 x env8 Fin.elim0 :=
      (choraEvalWith_cd_drop M.toUniverseModel trPred
        (refTermGuardF (var 7) (var 6) (var 0) (var 5) (var 2) (var 1))
        hGuard0 hGuard x env8 cEnv).1 hGuardEval
    rcases (refTermGuardF_eval_exists M hM trPred
      (var 7) (var 6) (var 0) (var 5) (var 2) (var 1)
      (wellScoped_var (d := 8) (k := 7) (by omega))
      (wellScoped_var (d := 8) (k := 6) (by omega))
      (wellScoped_var (d := 8) (by omega))
      (wellScoped_var (d := 8) (k := 5) (by omega))
      (wellScoped_var (d := 8) (k := 2) (by omega))
      (wellScoped_var (d := 8) (k := 1) (by omega))
      hGuard0 x env8 Fin.elim0).1 hGV0 with
      ⟨iv, av, valv, hiv, huEq, dv, hdv, hav, hvv, hIS, hmem⟩
    have hTV0 : ChoraEvalWith M.toUniverseModel trPred
        (taggedCodeF 1 (var 4) (var 3)) hTag0 x env8 Fin.elim0 :=
      (choraEvalWith_cd_drop M.toUniverseModel trPred
        (taggedCodeF 1 (var 4) (var 3)) hTag0 hTag x env8 cEnv).1 hTagEval
    rcases (taggedCodeF_eval M.toUniverseModel trPred 1 (var 4) (var 3)
      (wellScoped_var (d := 8) (k := 4) (by omega))
      (wellScoped_var (d := 8) (k := 3) (by omega)) hTag0
      x env8 Fin.elim0).1 hTV0 with
      ⟨pv, rv, hpv, hrv, hcode⟩
    have hg : refGuard M iv dv av
        (ChoraEvalTerm M.toUniverseModel (var 0) (wellScoped_var (d := 8) (by omega))
          x env8) :=
      ⟨hIS.1.1, hIS.1.2.1, hIS, hmem⟩
    have hsem := Hsem iv dv pv av valv
      (ChoraEvalTerm M.toUniverseModel (var 0) (wellScoped_var (d := 8) (by omega))
        x env8) hg
    have hSat : ChoraEvalWith M.toUniverseModel trPred
        (refTermSatF (var 7) (var 3) (var 2) (var 1) (var 0))
        hTL x env8 cEnv ↔
        RefTermSatSem M.toUniverseModel (cEnv 0) iv rv av valv
          (ChoraEvalTerm M.toUniverseModel (var 0) (wellScoped_var (d := 8) (by omega))
            x env8) :=
      refTermSatF_eval_nat M.toUniverseModel trPred
        (var 7) (var 3) (var 2) (var 1) (var 0)
        (wellScoped_var (d := 8) (k := 7) (by omega))
        (wellScoped_var (d := 8) (k := 3) (by omega))
        (wellScoped_var (d := 8) (k := 2) (by omega))
        (wellScoped_var (d := 8) (k := 1) (by omega))
        (wellScoped_var (d := 8) (by omega))
        hTL x env8 cEnv iv rv av valv hiv hrv hav hvv
    have hLook : ChoraEvalWith M.toUniverseModel trPred
        (envLookupF (var 0) (var 4) (var 1)) hTR x env8 cEnv ↔
        EnvLookupSem M.toUniverseModel
          (ChoraEvalTerm M.toUniverseModel (var 0) (wellScoped_var (d := 8) (by omega))
            x env8) pv valv := by
      have h0 : WellScopedChora 8 0
          (envLookupF (var 0) (var 4) (var 1)) = true :=
        envLookupF_wellScoped
          (wellScoped_var (d := 8) (by omega))
          (wellScoped_var (d := 8) (k := 4) (by omega))
          (wellScoped_var (d := 8) (k := 1) (by omega))
      have h := envLookupF_eval M.toUniverseModel trPred (var 0) (var 4) (var 1)
        (wellScoped_var (d := 8) (by omega))
        (wellScoped_var (d := 8) (k := 4) (by omega))
        (wellScoped_var (d := 8) (k := 1) (by omega))
        h0 x env8 Fin.elim0
      constructor
      · intro hh
        have hh0 := (choraEvalWith_cd_drop M.toUniverseModel trPred
          (envLookupF (var 0) (var 4) (var 1)) h0 hTR x env8 cEnv).1 hh
        rcases h.1 hh0 with ⟨kv, yv, hkv, hyv, hsem'⟩
        have hkv' : kv = pv :=
          M.natEmbed_inj (baseObj_injective M.toUniverseModel (hkv.symm.trans hpv))
        have hyv' : yv = valv :=
          baseObj_injective M.toUniverseModel (hyv.symm.trans hvv)
        simpa [hkv', hyv'] using hsem'
      · intro hsem'
        exact (choraEvalWith_cd_drop M.toUniverseModel trPred
          (envLookupF (var 0) (var 4) (var 1)) h0 hTR x env8 cEnv).2
          (h.2 ⟨pv, valv, hpv, hvv, hsem'⟩)
    have hrvCode : rv = 1 + Nat.pair 1 pv := hcode
    have hSemIff : RefTermSatSem M.toUniverseModel (cEnv 0) iv rv av valv
        (ChoraEvalTerm M.toUniverseModel (var 0) (wellScoped_var (d := 8) (by omega))
          x env8) ↔
        EnvLookupSem M.toUniverseModel
          (ChoraEvalTerm M.toUniverseModel (var 0) (wellScoped_var (d := 8) (by omega))
            x env8) pv valv := by
      rw [hrvCode]
      exact hsem
    exact hSat.trans (hSemIff.trans hLook.symm)

private theorem refTermUnaryRHS_eval (M : LNGNAdmissibleModel.{u})
    (hM : CoherentLNGNModel M)
    (trPred : HigherObj M.Carrier → HigherObj M.Carrier → Prop)
    (useTheta : Bool)
    (x : HigherObj M.Carrier) (env : Fin 8 → HigherObj M.Carrier)
    (cEnv : Fin 1 → MetaClass M.Carrier)
    (iv sub : ℕ) (a val : M.Carrier) (E : HigherObj M.Carrier)
    (hR : WellScopedChora 8 1 (refTermUnaryRHSF useTheta) = true)
    (hi : ChoraEvalTerm M.toUniverseModel (var 7)
      (wellScoped_var (d := 8) (k := 7) (by omega)) x env =
      baseObj M.toUniverseModel (M.natEmbed iv))
    (hu : ChoraEvalTerm M.toUniverseModel (var 6)
      (wellScoped_var (d := 8) (k := 6) (by omega)) x env =
      baseObj M.toUniverseModel (refU M iv))
    (hsub : ChoraEvalTerm M.toUniverseModel (var 4)
      (wellScoped_var (d := 8) (k := 4) (by omega)) x env =
      baseObj M.toUniverseModel (M.natEmbed sub))
    (ha : ChoraEvalTerm M.toUniverseModel (var 2)
      (wellScoped_var (d := 8) (k := 2) (by omega)) x env =
      baseObj M.toUniverseModel a)
    (hval : ChoraEvalTerm M.toUniverseModel (var 1)
      (wellScoped_var (d := 8) (k := 1) (by omega)) x env =
      baseObj M.toUniverseModel val)
    (hEE : ChoraEvalTerm M.toUniverseModel (var 0)
      (wellScoped_var (d := 8) (by omega)) x env = E) :
    ChoraEvalWith M.toUniverseModel trPred (refTermUnaryRHSF useTheta)
        hR x env cEnv ↔
      ∃ v : M.Carrier, M.mem v (refU M iv) ∧
        RefTermSatSem M.toUniverseModel (cEnv 0) iv sub a v E ∧
          val = (if useTheta then M.thetaFnAt (cnfOfNat iv) v
            else M.univFnAt (cnfOfNat iv) v) := by
  unfold refTermUnaryRHSF at hR ⊢
  have hBody := wf_existsF_body hR
  have hBase := wf_andF_left hBody
  have hRest1 := wf_andF_right hBody
  have hMem := wf_andF_left hRest1
  have hRest2 := wf_andF_right hRest1
  have hTerm := wf_andF_left hRest2
  have hTrunc := wf_andF_right hRest2
  have h9_0 : WellScopedChoraTerm 9 (var 0) = true :=
    wellScoped_var (d := 9) (by omega)
  have h9_1 : WellScopedChoraTerm 9 (var 1) = true :=
    wellScoped_var (d := 9) (k := 1) (by omega)
  have h9_2 : WellScopedChoraTerm 9 (var 2) = true :=
    wellScoped_var (d := 9) (k := 2) (by omega)
  have h9_3 : WellScopedChoraTerm 9 (var 3) = true :=
    wellScoped_var (d := 9) (k := 3) (by omega)
  have h9_5 : WellScopedChoraTerm 9 (var 5) = true :=
    wellScoped_var (d := 9) (k := 5) (by omega)
  have h9_7 : WellScopedChoraTerm 9 (var 7) = true :=
    wellScoped_var (d := 9) (k := 7) (by omega)
  have h9_8 : WellScopedChoraTerm 9 (var 8) = true :=
    wellScoped_var (d := 9) (k := 8) (by omega)
  have hBase0 := baseF_wellScoped h9_0
  have hMem0 := memF_wellScoped (cd := 1) h9_0 h9_7
  have hTerm0 := refTermSatF_wellScoped h9_8 h9_5 h9_3 h9_0 h9_1
  have hTrunc0 := truncOpAtF_wellScoped useTheta h9_7 h9_0 h9_2
  rw [existsF_eval_canon M.toUniverseModel trPred _ hR hBody]
  constructor
  · rintro ⟨y, hy⟩
    rw [andF_eval_canon M.toUniverseModel trPred _ _ hBody hBase hRest1] at hy
    rw [andF_eval_canon M.toUniverseModel trPred _ _ hRest1 hMem hRest2] at hy
    rw [andF_eval_canon M.toUniverseModel trPred _ _ hRest2 hTerm hTrunc] at hy
    rcases hy with ⟨hBaseE, hMemE, hTermE, hTruncE⟩
    let env9 := choraPushEnv y env
    have hBaseE0 : ChoraEvalWith M.toUniverseModel trPred (baseF (var 0))
        hBase0 x env9 Fin.elim0 :=
      (choraEvalWith_cd_drop M.toUniverseModel trPred (baseF (var 0))
        hBase0 hBase x env9 cEnv).1 hBaseE
    have hy0 : y.1 = 0 := by
      have hb := (baseF_eval M.toUniverseModel trPred (var 0)
        hBase0 h9_0 x env9 Fin.elim0).1 hBaseE0
      simpa [env9, choraEvalTerm_var_zero] using hb
    rcases exists_baseObj_of_zero hy0 with ⟨vC, rfl⟩
    have hu9 : ChoraEvalTerm M.toUniverseModel (var 7) h9_7 x env9 =
        baseObj M.toUniverseModel (refU M iv) := by
      simpa [env9, choraEvalTerm_var_succ_auto] using hu
    have hi9 : ChoraEvalTerm M.toUniverseModel (var 8) h9_8 x env9 =
        baseObj M.toUniverseModel (M.natEmbed iv) := by
      simpa [env9, choraEvalTerm_var_succ_auto] using hi
    have hsub9 : ChoraEvalTerm M.toUniverseModel (var 5) h9_5 x env9 =
        baseObj M.toUniverseModel (M.natEmbed sub) := by
      simpa [env9, choraEvalTerm_var_succ_auto] using hsub
    have ha9 : ChoraEvalTerm M.toUniverseModel (var 3) h9_3 x env9 =
        baseObj M.toUniverseModel a := by
      simpa [env9, choraEvalTerm_var_succ_auto] using ha
    have hval9 : ChoraEvalTerm M.toUniverseModel (var 2) h9_2 x env9 =
        baseObj M.toUniverseModel val := by
      simpa [env9, choraEvalTerm_var_succ_auto] using hval
    have hE9 : ChoraEvalTerm M.toUniverseModel (var 1) h9_1 x env9 = E := by
      simpa [env9, choraEvalTerm_var_succ_auto] using hEE
    have hv09 : ChoraEvalTerm M.toUniverseModel (var 0) h9_0 x env9 =
        baseObj M.toUniverseModel vC := by
      simp [env9, choraEvalTerm_var_zero]
    have hmv : M.mem vC (refU M iv) := by
      have hm : higherMem M.toUniverseModel
          (ChoraEvalTerm M.toUniverseModel (var 0) h9_0 x env9)
          (ChoraEvalTerm M.toUniverseModel (var 7) h9_7 x env9) := hMemE
      rw [hv09, hu9, baseObj, baseObj, higherMem_base] at hm
      exact hm
    have hTermIff : ChoraEvalWith M.toUniverseModel trPred
        (refTermSatF (var 8) (var 5) (var 3) (var 0) (var 1))
        hTerm x env9 cEnv ↔
        RefTermSatSem M.toUniverseModel (cEnv 0) iv sub a vC E := by
      have h := refTermSatF_eval_nat M.toUniverseModel trPred
        (var 8) (var 5) (var 3) (var 0) (var 1)
        h9_8 h9_5 h9_3 h9_0 h9_1 hTerm x env9 cEnv
        iv sub a vC hi9 hsub9 ha9 hv09
      rw [hE9] at h
      exact h
    have hTruncIff : ChoraEvalWith M.toUniverseModel trPred
        (truncOpAtF useTheta (var 7) (var 0) (var 2))
        hTrunc x env9 cEnv ↔
        val = (if useTheta then M.thetaFnAt (cnfOfNat iv) vC
          else M.univFnAt (cnfOfNat iv) vC) := by
      have h0 : ChoraEvalWith M.toUniverseModel trPred
          (truncOpAtF useTheta (var 7) (var 0) (var 2))
          hTrunc0 x env9 Fin.elim0 :=
        (choraEvalWith_cd_drop M.toUniverseModel trPred
          (truncOpAtF useTheta (var 7) (var 0) (var 2))
          hTrunc0 hTrunc x env9 cEnv).1 hTruncE
      have h := truncOpAtF_eval_bool M hM trPred useTheta
        (var 7) (var 0) (var 2) h9_7 h9_0 h9_2 hTrunc0
        x env9 Fin.elim0 (cnfOfNat iv) vC hu9 hv09 hmv
      constructor
      · intro htr
        have := h.1 ((choraEvalWith_cd_drop M.toUniverseModel trPred
          (truncOpAtF useTheta (var 7) (var 0) (var 2))
          hTrunc0 hTrunc x env9 cEnv).1 htr)
        rw [hval9] at this
        exact baseObj_injective M.toUniverseModel this
      · intro hvOp
        have hv2 : ChoraEvalTerm M.toUniverseModel (var 2) h9_2 x env9 =
            baseObj M.toUniverseModel (if useTheta then
              M.thetaFnAt (cnfOfNat iv) vC else M.univFnAt (cnfOfNat iv) vC) := by
          rw [hval9, hvOp]
        exact (choraEvalWith_cd_drop M.toUniverseModel trPred
          (truncOpAtF useTheta (var 7) (var 0) (var 2))
          hTrunc0 hTrunc x env9 cEnv).2 (h.2 hv2)
    refine ⟨vC, hmv, hTermIff.1 hTermE, hTruncIff.1 hTruncE⟩
  · rintro ⟨v, hvMem, hSem, hvalOp⟩
    let y := baseObj M.toUniverseModel v
    let env9 := choraPushEnv y env
    have hu9 : ChoraEvalTerm M.toUniverseModel (var 7) h9_7 x env9 =
        baseObj M.toUniverseModel (refU M iv) := by
      simpa [env9, y, choraEvalTerm_var_succ_auto] using hu
    have hi9 : ChoraEvalTerm M.toUniverseModel (var 8) h9_8 x env9 =
        baseObj M.toUniverseModel (M.natEmbed iv) := by
      simpa [env9, y, choraEvalTerm_var_succ_auto] using hi
    have hsub9 : ChoraEvalTerm M.toUniverseModel (var 5) h9_5 x env9 =
        baseObj M.toUniverseModel (M.natEmbed sub) := by
      simpa [env9, y, choraEvalTerm_var_succ_auto] using hsub
    have ha9 : ChoraEvalTerm M.toUniverseModel (var 3) h9_3 x env9 =
        baseObj M.toUniverseModel a := by
      simpa [env9, y, choraEvalTerm_var_succ_auto] using ha
    have hval9 : ChoraEvalTerm M.toUniverseModel (var 2) h9_2 x env9 =
        baseObj M.toUniverseModel val := by
      simpa [env9, y, choraEvalTerm_var_succ_auto] using hval
    have hE9 : ChoraEvalTerm M.toUniverseModel (var 1) h9_1 x env9 = E := by
      simpa [env9, y, choraEvalTerm_var_succ_auto] using hEE
    have hv09 : ChoraEvalTerm M.toUniverseModel (var 0) h9_0 x env9 =
        baseObj M.toUniverseModel v := by
      simp [env9, y, choraEvalTerm_var_zero]
    have hTermIff : ChoraEvalWith M.toUniverseModel trPred
        (refTermSatF (var 8) (var 5) (var 3) (var 0) (var 1))
        hTerm x env9 cEnv ↔
        RefTermSatSem M.toUniverseModel (cEnv 0) iv sub a v E := by
      have h := refTermSatF_eval_nat M.toUniverseModel trPred
        (var 8) (var 5) (var 3) (var 0) (var 1)
        h9_8 h9_5 h9_3 h9_0 h9_1 hTerm x env9 cEnv
        iv sub a v hi9 hsub9 ha9 hv09
      rw [hE9] at h
      exact h
    have hTruncIff : ChoraEvalWith M.toUniverseModel trPred
        (truncOpAtF useTheta (var 7) (var 0) (var 2))
        hTrunc x env9 cEnv ↔
        ChoraEvalTerm M.toUniverseModel (var 2) h9_2 x env9 =
          baseObj M.toUniverseModel (if useTheta then
            M.thetaFnAt (cnfOfNat iv) v else M.univFnAt (cnfOfNat iv) v) := by
      have h0 := truncOpAtF_eval_bool M hM trPred useTheta
        (var 7) (var 0) (var 2) h9_7 h9_0 h9_2 hTrunc0
        x env9 Fin.elim0 (cnfOfNat iv) v hu9 hv09 hvMem
      constructor
      · intro htr
        exact h0.1 ((choraEvalWith_cd_drop M.toUniverseModel trPred
          (truncOpAtF useTheta (var 7) (var 0) (var 2))
          hTrunc0 hTrunc x env9 cEnv).1 htr)
      · intro hv2
        exact (choraEvalWith_cd_drop M.toUniverseModel trPred
          (truncOpAtF useTheta (var 7) (var 0) (var 2))
          hTrunc0 hTrunc x env9 cEnv).2 (h0.2 hv2)
    refine ⟨y, ?_⟩
    rw [andF_eval_canon M.toUniverseModel trPred _ _ hBody hBase hRest1]
    refine ⟨?_, ?_⟩
    · apply (baseF_eval M.toUniverseModel trPred (var 0)
        hBase0 h9_0 x env9 Fin.elim0).2
      rfl
    rw [andF_eval_canon M.toUniverseModel trPred _ _ hRest1 hMem hRest2]
    refine ⟨?_, ?_⟩
    · change higherMem M.toUniverseModel
          (ChoraEvalTerm M.toUniverseModel (var 0) h9_0 x env9)
          (ChoraEvalTerm M.toUniverseModel (var 7) h9_7 x env9)
      rw [hv09, hu9, baseObj, baseObj, higherMem_base]
      exact hvMem
    rw [andF_eval_canon M.toUniverseModel trPred _ _ hRest2 hTerm hTrunc]
    refine ⟨hTermIff.2 hSem, ?_⟩
    apply hTruncIff.2
    rw [hval9, hvalOp]

private theorem refSatTermUnaryClauseF_eval (useTheta : Bool)
    (M : LNGNAdmissibleModel.{u})
    (hM : CoherentLNGNModel M)
    (trPred : HigherObj M.Carrier → HigherObj M.Carrier → Prop)
    (h : WellScopedChora 0 1 (refSatTermUnaryClauseF useTheta) = true)
    (x : HigherObj M.Carrier) (cEnv : Fin 1 → MetaClass M.Carrier) :
    ChoraEvalWith M.toUniverseModel trPred (refSatTermUnaryClauseF useTheta)
        h x Fin.elim0 cEnv ↔
      (∀ (iv d sub : ℕ) (a val : M.Carrier) (E : HigherObj M.Carrier),
        refGuard M iv d a E →
          (RefTermSatSem M.toUniverseModel (cEnv 0) iv
              (1 + Nat.pair (if useTheta then 3 else 2) sub) a val E ↔
            ∃ v : M.Carrier, M.mem v (refU M iv) ∧
              RefTermSatSem M.toUniverseModel (cEnv 0) iv sub a v E ∧
                val = (if useTheta then M.thetaFnAt (cnfOfNat iv) v
                  else M.univFnAt (cnfOfNat iv) v))) := by
  unfold refSatTermUnaryClauseF at h ⊢
  have h1 := wf_forallF_body h
  have h2 := wf_forallF_body h1
  have h3 := wf_forallF_body h2
  have h4 := wf_forallF_body h3
  have h5 := wf_forallF_body h4
  have h6 := wf_forallF_body h5
  have h7 := wf_forallF_body h6
  have h8 := wf_forallF_body h7
  have hAnt := wf_impF_left h8
  have hCons := wf_impF_right h8
  have hGuard := wf_andF_left hAnt
  have hTag := wf_andF_right hAnt
  have hTL := wf_iffF_left hCons
  have hTR := wf_iffF_right hCons
  rw [forallF_eval_canon M.toUniverseModel trPred _ h h1]
  simp only [forallF_eval_canon M.toUniverseModel trPred _ h1 h2]
  simp only [forallF_eval_canon M.toUniverseModel trPred _ h2 h3]
  simp only [forallF_eval_canon M.toUniverseModel trPred _ h3 h4]
  simp only [forallF_eval_canon M.toUniverseModel trPred _ h4 h5]
  simp only [forallF_eval_canon M.toUniverseModel trPred _ h5 h6]
  simp only [forallF_eval_canon M.toUniverseModel trPred _ h6 h7]
  simp only [forallF_eval_canon M.toUniverseModel trPred _ h7 h8]
  simp only [impF_eval_canon M.toUniverseModel trPred _ _ h8 hAnt hCons,
    andF_eval_canon M.toUniverseModel trPred _ _ hAnt hGuard hTag,
    iffF_eval_canon M.toUniverseModel trPred _ _ hCons hTL hTR]
  constructor
  · intro H iv d sub a val E hg
    rcases hg with ⟨hE, hL, hIn, haU⟩
    let tag := if useTheta then 3 else 2
    let iObj : HigherObj M.Carrier := baseObj M.toUniverseModel (M.natEmbed iv)
    let uObj : HigherObj M.Carrier := baseObj M.toUniverseModel (refU M iv)
    let dObj : HigherObj M.Carrier := baseObj M.toUniverseModel (M.natEmbed d)
    let subObj : HigherObj M.Carrier := baseObj M.toUniverseModel (M.natEmbed sub)
    let tcObj : HigherObj M.Carrier :=
      baseObj M.toUniverseModel (M.natEmbed (1 + Nat.pair tag sub))
    let aObj : HigherObj M.Carrier := baseObj M.toUniverseModel a
    let vObj : HigherObj M.Carrier := baseObj M.toUniverseModel val
    let env8 : Fin 8 → HigherObj M.Carrier :=
      choraPushEnv E (choraPushEnv vObj (choraPushEnv aObj
        (choraPushEnv tcObj (choraPushEnv subObj (choraPushEnv dObj
          (choraPushEnv uObj (choraPushEnv iObj Fin.elim0)))))))
    have hV0 : WellScopedChoraTerm 8 (var 0) = true :=
      wellScoped_var (d := 8) (by omega)
    have hV1 : WellScopedChoraTerm 8 (var 1) = true :=
      wellScoped_var (d := 8) (k := 1) (by omega)
    have hV2 : WellScopedChoraTerm 8 (var 2) = true :=
      wellScoped_var (d := 8) (k := 2) (by omega)
    have hV3 : WellScopedChoraTerm 8 (var 3) = true :=
      wellScoped_var (d := 8) (k := 3) (by omega)
    have hV4 : WellScopedChoraTerm 8 (var 4) = true :=
      wellScoped_var (d := 8) (k := 4) (by omega)
    have hV5 : WellScopedChoraTerm 8 (var 5) = true :=
      wellScoped_var (d := 8) (k := 5) (by omega)
    have hV6 : WellScopedChoraTerm 8 (var 6) = true :=
      wellScoped_var (d := 8) (k := 6) (by omega)
    have hV7 : WellScopedChoraTerm 8 (var 7) = true :=
      wellScoped_var (d := 8) (k := 7) (by omega)
    have hEval7 : ChoraEvalTerm M.toUniverseModel (var 7) hV7 x env8 = iObj := by
      simp [env8, iObj, choraEvalTerm_var_zero, choraEvalTerm_var_succ_auto]
    have hEval6 : ChoraEvalTerm M.toUniverseModel (var 6) hV6 x env8 = uObj := by
      simp [env8, uObj, choraEvalTerm_var_zero, choraEvalTerm_var_succ_auto]
    have hEval5 : ChoraEvalTerm M.toUniverseModel (var 5) hV5 x env8 = dObj := by
      simp [env8, dObj, choraEvalTerm_var_zero, choraEvalTerm_var_succ_auto]
    have hEval4 : ChoraEvalTerm M.toUniverseModel (var 4) hV4 x env8 = subObj := by
      simp [env8, subObj, choraEvalTerm_var_zero, choraEvalTerm_var_succ_auto]
    have hEval3 : ChoraEvalTerm M.toUniverseModel (var 3) hV3 x env8 = tcObj := by
      simp [env8, tcObj, choraEvalTerm_var_zero, choraEvalTerm_var_succ_auto]
    have hEval2 : ChoraEvalTerm M.toUniverseModel (var 2) hV2 x env8 = aObj := by
      simp [env8, aObj, choraEvalTerm_var_zero, choraEvalTerm_var_succ_auto]
    have hEval1 : ChoraEvalTerm M.toUniverseModel (var 1) hV1 x env8 = vObj := by
      simp [env8, vObj, choraEvalTerm_var_zero, choraEvalTerm_var_succ_auto]
    have hEval0 : ChoraEvalTerm M.toUniverseModel (var 0) hV0 x env8 = E := by
      simp [env8, choraEvalTerm_var_zero]
    have hGuard0 : WellScopedChora 8 0
        (refTermGuardF (var 7) (var 6) (var 0) (var 5) (var 2) (var 1)) = true :=
      refTermGuardF_wellScoped hV7 hV6 hV0 hV5 hV2 hV1
    have hGuardEval : ChoraEvalWith M.toUniverseModel trPred
        (refTermGuardF (var 7) (var 6) (var 0) (var 5) (var 2) (var 1))
        hGuard x env8 cEnv := by
      have hc := choraEvalWith_cd_drop M.toUniverseModel trPred
        (refTermGuardF (var 7) (var 6) (var 0) (var 5) (var 2) (var 1))
        hGuard0 hGuard x env8 cEnv
      apply hc.2
      apply (refTermGuardF_eval M hM trPred
        (var 7) (var 6) (var 0) (var 5) (var 2) (var 1)
        hV7 hV6 hV0 hV5 hV2 hV1 hGuard0 x env8 Fin.elim0
        iv d a val E
        (by simpa [iObj] using hEval7) hEval0
        (by simpa [dObj] using hEval5)
        (by simpa [aObj] using hEval2)
        (by simpa [vObj] using hEval1)).2
      refine ⟨?_, ?_, ?_⟩
      · simpa [uObj] using hEval6
      · simpa [hEval0] using hIn
      · simpa [aObj] using haU
    have hTag0 : WellScopedChora 8 0
        (taggedCodeF tag (var 4) (var 3)) = true :=
      taggedCodeF_wellScoped hV4 hV3
    have hTagEval : ChoraEvalWith M.toUniverseModel trPred
        (taggedCodeF tag (var 4) (var 3)) hTag x env8 cEnv := by
      have hc := choraEvalWith_cd_drop M.toUniverseModel trPred
        (taggedCodeF tag (var 4) (var 3)) hTag0 hTag x env8 cEnv
      apply hc.2
      rw [taggedCodeF_eval M.toUniverseModel trPred tag (var 4) (var 3)
        hV4 hV3 hTag0 x env8 Fin.elim0]
      exact ⟨sub, 1 + Nat.pair tag sub,
        by simpa [subObj] using hEval4,
        by simpa [tcObj, tag] using hEval3, rfl⟩
    have hInner := H iObj uObj dObj subObj tcObj aObj vObj E ⟨hGuardEval, hTagEval⟩
    have hSat : ChoraEvalWith M.toUniverseModel trPred
        (refTermSatF (var 7) (var 3) (var 2) (var 1) (var 0))
        hTL x env8 cEnv ↔
        RefTermSatSem M.toUniverseModel (cEnv 0) iv (1 + Nat.pair tag sub) a val E :=
      refTermSatF_eval_nat M.toUniverseModel trPred
        (var 7) (var 3) (var 2) (var 1) (var 0)
        hV7 hV3 hV2 hV1 hV0 hTL x env8 cEnv iv (1 + Nat.pair tag sub) a val
        (by simpa [iObj] using hEval7) (by simpa [tcObj] using hEval3)
        (by simpa [aObj] using hEval2) (by simpa [vObj] using hEval1)
    have hRHS := (refTermUnaryRHS_eval M hM trPred useTheta x env8 cEnv
      iv sub a val E hTR
      (by simpa [iObj] using hEval7)
      (by simpa [uObj] using hEval6)
      (by simpa [subObj] using hEval4)
      (by simpa [aObj] using hEval2)
      (by simpa [vObj] using hEval1)
      hEval0)
    change RefTermSatSem M.toUniverseModel (cEnv 0) iv
        (1 + Nat.pair (if useTheta then 3 else 2) sub) a val E ↔ _
    exact hSat.symm.trans (hInner.trans hRHS)
  · intro Hsem iObj uObj dObj subObj tcObj aObj vObj EObj hAntEval
    rcases hAntEval with ⟨hGuardEval, hTagEval⟩
    let tag := if useTheta then 3 else 2
    let env8 : Fin 8 → HigherObj M.Carrier :=
      choraPushEnv EObj (choraPushEnv vObj (choraPushEnv aObj
        (choraPushEnv tcObj (choraPushEnv subObj (choraPushEnv dObj
          (choraPushEnv uObj (choraPushEnv iObj Fin.elim0)))))))
    have hGuard0 : WellScopedChora 8 0
        (refTermGuardF (var 7) (var 6) (var 0) (var 5) (var 2) (var 1)) = true :=
      refTermGuardF_wellScoped
        (wellScoped_var (d := 8) (k := 7) (by omega))
        (wellScoped_var (d := 8) (k := 6) (by omega))
        (wellScoped_var (d := 8) (by omega))
        (wellScoped_var (d := 8) (k := 5) (by omega))
        (wellScoped_var (d := 8) (k := 2) (by omega))
        (wellScoped_var (d := 8) (k := 1) (by omega))
    have hTag0 : WellScopedChora 8 0
        (taggedCodeF tag (var 4) (var 3)) = true :=
      taggedCodeF_wellScoped
        (wellScoped_var (d := 8) (k := 4) (by omega))
        (wellScoped_var (d := 8) (k := 3) (by omega))
    have hGV0 : ChoraEvalWith M.toUniverseModel trPred
        (refTermGuardF (var 7) (var 6) (var 0) (var 5) (var 2) (var 1))
        hGuard0 x env8 Fin.elim0 :=
      (choraEvalWith_cd_drop M.toUniverseModel trPred
        (refTermGuardF (var 7) (var 6) (var 0) (var 5) (var 2) (var 1))
        hGuard0 hGuard x env8 cEnv).1 hGuardEval
    rcases (refTermGuardF_eval_exists M hM trPred
      (var 7) (var 6) (var 0) (var 5) (var 2) (var 1)
      (wellScoped_var (d := 8) (k := 7) (by omega))
      (wellScoped_var (d := 8) (k := 6) (by omega))
      (wellScoped_var (d := 8) (by omega))
      (wellScoped_var (d := 8) (k := 5) (by omega))
      (wellScoped_var (d := 8) (k := 2) (by omega))
      (wellScoped_var (d := 8) (k := 1) (by omega))
      hGuard0 x env8 Fin.elim0).1 hGV0 with
      ⟨iv, av, valv, hiv, huEq, dv, hdv, hav, hvv, hIS, hmem⟩
    have hTV0 : ChoraEvalWith M.toUniverseModel trPred
        (taggedCodeF tag (var 4) (var 3)) hTag0 x env8 Fin.elim0 :=
      (choraEvalWith_cd_drop M.toUniverseModel trPred
        (taggedCodeF tag (var 4) (var 3)) hTag0 hTag x env8 cEnv).1 hTagEval
    rcases (taggedCodeF_eval M.toUniverseModel trPred tag (var 4) (var 3)
      (wellScoped_var (d := 8) (k := 4) (by omega))
      (wellScoped_var (d := 8) (k := 3) (by omega)) hTag0
      x env8 Fin.elim0).1 hTV0 with
      ⟨pv, rv, hpv, hrv, hcode⟩
    have hg : refGuard M iv dv av
        (ChoraEvalTerm M.toUniverseModel (var 0) (wellScoped_var (d := 8) (by omega))
          x env8) :=
      ⟨hIS.1.1, hIS.1.2.1, hIS, hmem⟩
    have hsem := Hsem iv dv pv av valv
      (ChoraEvalTerm M.toUniverseModel (var 0) (wellScoped_var (d := 8) (by omega))
        x env8) hg
    have hSat : ChoraEvalWith M.toUniverseModel trPred
        (refTermSatF (var 7) (var 3) (var 2) (var 1) (var 0))
        hTL x env8 cEnv ↔
        RefTermSatSem M.toUniverseModel (cEnv 0) iv rv av valv
          (ChoraEvalTerm M.toUniverseModel (var 0) (wellScoped_var (d := 8) (by omega))
            x env8) :=
      refTermSatF_eval_nat M.toUniverseModel trPred
        (var 7) (var 3) (var 2) (var 1) (var 0)
        (wellScoped_var (d := 8) (k := 7) (by omega))
        (wellScoped_var (d := 8) (k := 3) (by omega))
        (wellScoped_var (d := 8) (k := 2) (by omega))
        (wellScoped_var (d := 8) (k := 1) (by omega))
        (wellScoped_var (d := 8) (by omega))
        hTL x env8 cEnv iv rv av valv hiv hrv hav hvv
    have hRHS := (refTermUnaryRHS_eval M hM trPred useTheta x env8 cEnv
      iv pv av valv
      (ChoraEvalTerm M.toUniverseModel (var 0) (wellScoped_var (d := 8) (by omega))
        x env8) hTR
      hiv huEq hpv hav hvv
      (by simp [env8, choraEvalTerm_var_zero]))
    have hEE : ChoraEvalTerm M.toUniverseModel (var 0)
        (wellScoped_var (d := 8) (by omega)) x env8 =
        ChoraEvalTerm M.toUniverseModel (var 0) (wellScoped_var (d := 8) (by omega))
          x env8 := rfl
    have hcode' : rv = 1 + Nat.pair (if useTheta then 3 else 2) pv := hcode
    have hSemIff : RefTermSatSem M.toUniverseModel (cEnv 0) iv
        rv av valv
        (ChoraEvalTerm M.toUniverseModel (var 0) (wellScoped_var (d := 8) (by omega))
          x env8) ↔
        ∃ v : M.Carrier, M.mem v (refU M iv) ∧
          RefTermSatSem M.toUniverseModel (cEnv 0) iv pv av v
            (ChoraEvalTerm M.toUniverseModel (var 0) (wellScoped_var (d := 8) (by omega))
              x env8) ∧
          valv = (if useTheta then M.thetaFnAt (cnfOfNat iv) v
            else M.univFnAt (cnfOfNat iv) v) := by
      rw [hcode']
      exact hsem
    exact hSat.trans (hSemIff.trans hRHS.symm)

/-- Evaluation of the unary `u` term clause. -/
private theorem refSatTermUnaryFalseClauseF_eval (M : LNGNAdmissibleModel.{u})
    (hM : CoherentLNGNModel M)
    (trPred : HigherObj M.Carrier → HigherObj M.Carrier → Prop)
    (h : WellScopedChora 0 1 (refSatTermUnaryClauseF false) = true)
    (x : HigherObj M.Carrier) (cEnv : Fin 1 → MetaClass M.Carrier) :
    ChoraEvalWith M.toUniverseModel trPred (refSatTermUnaryClauseF false)
        h x Fin.elim0 cEnv ↔ RefSatTermU M (cEnv 0) := by
  simpa [RefSatTermU] using
    refSatTermUnaryClauseF_eval false M hM trPred h x cEnv

/-- Evaluation of the unary `theta` term clause. -/
private theorem refSatTermUnaryThetaClauseF_eval (M : LNGNAdmissibleModel.{u})
    (hM : CoherentLNGNModel M)
    (trPred : HigherObj M.Carrier → HigherObj M.Carrier → Prop)
    (h : WellScopedChora 0 1 (refSatTermUnaryClauseF true) = true)
    (x : HigherObj M.Carrier) (cEnv : Fin 1 → MetaClass M.Carrier) :
    ChoraEvalWith M.toUniverseModel trPred (refSatTermUnaryClauseF true)
        h x Fin.elim0 cEnv ↔ RefSatTermTheta M (cEnv 0) := by
  simpa [RefSatTermTheta] using
    refSatTermUnaryClauseF_eval true M hM trPred h x cEnv

/-- Exact evaluation of the combined relative term Tarski closure formula. -/
theorem refSatTermClosedF_eval (M : LNGNAdmissibleModel.{u})
    (hM : CoherentLNGNModel M)
    (trPred : HigherObj M.Carrier → HigherObj M.Carrier → Prop)
    (x : HigherObj M.Carrier) (cEnv : Fin 1 → MetaClass M.Carrier) :
    ChoraEvalWith M.toUniverseModel trPred refSatTermClosedF
        refSatTermClosedF_wellScoped x Fin.elim0 cEnv ↔
      RefSatTermClosed M (cEnv 0) := by
  unfold refSatTermClosedF RefSatTermClosed at *
  have hC := refSatTermClosedF_wellScoped
  unfold refSatTermClosedF at hC
  have hRest1 := wf_andF_right hC
  have hRest2 := wf_andF_right hRest1
  rw [andF_eval_canon M.toUniverseModel trPred _ _ hC
    refSatTermXClauseF_wellScoped hRest1]
  rw [andF_eval_canon M.toUniverseModel trPred _ _ hRest1
    refSatTermBClauseF_wellScoped hRest2]
  rw [andF_eval_canon M.toUniverseModel trPred _ _ hRest2
    (refSatTermUnaryClauseF_wellScoped false)
    (refSatTermUnaryClauseF_wellScoped true)]
  simp only [refSatTermXClauseF_eval M hM trPred
      refSatTermXClauseF_wellScoped x cEnv,
    refSatTermBClauseF_eval M hM trPred
      refSatTermBClauseF_wellScoped x cEnv,
    refSatTermUnaryFalseClauseF_eval M hM trPred
      (refSatTermUnaryClauseF_wellScoped false) x cEnv,
    refSatTermUnaryThetaClauseF_eval M hM trPred
      (refSatTermUnaryClauseF_wellScoped true) x cEnv]

end
