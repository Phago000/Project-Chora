/-
Copyright (c) 2026 Project Chora. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Project Chora
-/
module

public import Chora.OrigFreeInEvalMainF

/-!
# The unary theta-free formula reconstruction
-/
set_option linter.style.longLine false
set_option linter.unusedSimpArgs false
set_option linter.style.multiGoal false
set_option linter.style.numericProjections false
set_option linter.longDeclaration false
@[expose] public section

/-- Free-in of formula kind 2 with the kind component fixed to `2` by `constNatF`.
Chora terms have no numeral literal, so the fixed kind is bound and guarded. -/
noncomputable def origUnaryNoThetaInF.{u} (code k : ChoraTerm) : ChoraFormula :=
  existsF (andF (constNatF 2 (var 0))
    (origFreeInF.{u} (var 0) (liftTerm 1 code) (liftTerm 1 k)))

theorem origUnaryNoThetaInF_wellScoped {d : ℕ} {code k : ChoraTerm}
    (hc : WellScopedChoraTerm d code = true) (hk : WellScopedChoraTerm d k = true) :
    WellScopedChora d 0 (origUnaryNoThetaInF.{u} code k) = true := by
  unfold origUnaryNoThetaInF
  apply existsF_wellScoped
  apply andF_wellScoped
  · exact constNatF_wellScoped 2 (wellScoped_var (d := d + 1) (by omega))
  · exact origFreeInF_wellScoped (wellScoped_var (d := d + 1) (by omega))
      (wellScoped_liftTerm 1 hc) (wellScoped_liftTerm 1 hk)

theorem origUnaryNoThetaInF_noTr (code k : ChoraTerm) :
    noTr (origUnaryNoThetaInF.{u} code k) = true := by
  unfold origUnaryNoThetaInF
  simp [existsF, andF, noTr, constNatF_noTr, origFreeInF_noTr]

theorem origUnaryNoThetaInF_len_le (code k : ChoraTerm) :
    (origUnaryNoThetaInF.{u} code k).len ≤
      (constNatF 2 (var 0)).len +
        (origFreeInF.{u} (var 0) (liftTerm 1 code) (liftTerm 1 k)).len + 10 := by
  unfold origUnaryNoThetaInF
  simp only [existsF_len, andF_len]
  omega

/-- Body of the universal uniqueness clause of `origUnaryNoThetaF`. -/
noncomputable def origUnaryNoThetaBodyF.{u} (c i : ChoraTerm) : ChoraFormula :=
  impF (andF (stdNatF (var 0)) (origUnaryNoThetaInF.{u} c (var 0)))
    (.e (var 0) i)

theorem origUnaryNoThetaBodyF_wellScoped {d : ℕ} {c i : ChoraTerm}
    (hc : WellScopedChoraTerm d c = true) (hi : WellScopedChoraTerm d i = true)
    (hvar0 : WellScopedChoraTerm d (var 0) = true) :
    WellScopedChora d 0 (origUnaryNoThetaBodyF.{u} c i) = true := by
  unfold origUnaryNoThetaBodyF
  apply impF_wellScoped
  · apply andF_wellScoped
    · exact stdNatF_wellScoped hvar0
    · exact origUnaryNoThetaInF_wellScoped hc hvar0
  · exact eqF_wellScoped hvar0 hi

theorem origUnaryNoThetaBodyF_noTr (c i : ChoraTerm) :
    noTr (origUnaryNoThetaBodyF.{u} c i) = true := by
  unfold origUnaryNoThetaBodyF
  apply impF_noTr
  · apply andF_noTr
    · exact stdNatF_noTr _
    · exact origUnaryNoThetaInF_noTr c (var 0)
  · unfold noTr
    rfl

theorem origUnaryNoThetaBodyF_len_le (c i : ChoraTerm) :
    (origUnaryNoThetaBodyF.{u} c i).len ≤
      (stdNatF (var 0)).len +
        (origUnaryNoThetaInF.{u} c (var 0)).len +
        (ChoraFormula.e (var 0) i).len + 30 := by
  unfold origUnaryNoThetaBodyF
  simp only [andF_len, impF_len]
  omega

/-- The unary theta-free formula reconstruction work-order formula. -/
noncomputable def origUnaryNoThetaF.{u} (c i : ChoraTerm) : ChoraFormula :=
  andF (stdNatF c) (andF (stdNatF i) (andF (origNoThetaFormF.{u} c)
    (andF (origUnaryNoThetaInF.{u} c i)
      (forallF (origUnaryNoThetaBodyF.{u} (liftTerm 1 c) (liftTerm 1 i))))))

theorem origUnaryNoThetaF_wellScoped {d : ℕ} {c i : ChoraTerm}
    (hc : WellScopedChoraTerm d c = true) (hi : WellScopedChoraTerm d i = true) :
    WellScopedChora d 0 (origUnaryNoThetaF.{u} c i) = true := by
  unfold origUnaryNoThetaF
  apply andF_wellScoped
  · exact stdNatF_wellScoped hc
  apply andF_wellScoped
  · exact stdNatF_wellScoped hi
  apply andF_wellScoped
  · exact origNoThetaFormF_wellScoped hc
  apply andF_wellScoped
  · exact origUnaryNoThetaInF_wellScoped hc hi
  · apply forallF_wellScoped
    exact origUnaryNoThetaBodyF_wellScoped (wellScoped_liftTerm 1 hc)
      (wellScoped_liftTerm 1 hi) (wellScoped_var (d := d + 1) (by omega))

theorem origUnaryNoThetaF_noTr (c i : ChoraTerm) :
    noTr (origUnaryNoThetaF.{u} c i) = true := by
  unfold origUnaryNoThetaF
  simp [andF, forallF, noTr, stdNatF_noTr, origNoThetaFormF_noTr,
    origUnaryNoThetaInF_noTr, origUnaryNoThetaBodyF_noTr]

theorem origUnaryNoThetaF_len_le (c i : ChoraTerm) :
    (origUnaryNoThetaF.{u} c i).len ≤
      (stdNatF c).len + (stdNatF i).len + (origNoThetaFormF.{u} c).len +
        (origUnaryNoThetaInF.{u} c i).len +
        (origUnaryNoThetaBodyF.{u} (liftTerm 1 c) (liftTerm 1 i)).len + 60 := by
  unfold origUnaryNoThetaF
  simp only [andF_len, forallF_len]
  omega

theorem origUnaryNoThetaInF_eval_nat (M : UniverseModel.{u})
    (trPred : HigherObj M.Carrier → HigherObj M.Carrier → Prop) {d : ℕ}
    (code k : ChoraTerm) (hc : WellScopedChoraTerm d code = true)
    (hk : WellScopedChoraTerm d k = true)
    (h : WellScopedChora d 0 (origUnaryNoThetaInF.{u} code k) = true)
    (x : HigherObj M.Carrier) (env : Fin d → HigherObj M.Carrier)
    (cEnv : Fin 0 → MetaClass M.Carrier) (nc kk : ℕ)
    (hce : ChoraEvalTerm M code hc x env = baseObj M (M.natEmbed nc))
    (hke : ChoraEvalTerm M k hk x env = baseObj M (M.natEmbed kk)) :
    ChoraEvalWith M trPred (origUnaryNoThetaInF.{u} code k) h x env cEnv ↔
      ∃ P : OrigFormula, nc = origMetaCode P ∧ kk ∈ freeVars P := by
  have hbody := wf_existsF_body h
  have hconst := wf_andF_left hbody
  have hfreeF := wf_andF_right hbody
  have hvar0 : WellScopedChoraTerm (d + 1) (var 0) = true :=
    wellScoped_var (d := d + 1) (by omega)
  have hlc := wellScoped_liftTerm 1 hc
  have hlk := wellScoped_liftTerm 1 hk
  unfold origUnaryNoThetaInF
  rw [existsF_eval_canon M trPred _ h hbody x env cEnv]
  constructor
  · rintro ⟨y, hy⟩
    rw [andF_eval_canon M trPred _ _ hbody hconst hfreeF x (choraPushEnv y env) cEnv] at hy
    rcases hy with ⟨hconstE, hfreeE⟩
    have hvE := (constNatF_eval M trPred 2 (var 0) hconst hvar0 x
      (choraPushEnv y env) cEnv).1 hconstE
    have hy2 : y = baseObj M (M.natEmbed 2) := by
      rw [← choraEvalTerm_var_zero M y x env hvar0]
      exact hvE
    have hcodeE : ChoraEvalTerm M (liftTerm 1 code) hlc x (choraPushEnv y env) =
        baseObj M (M.natEmbed nc) := by
      rw [eval_lift1 M code hlc y x env hc, hce]
    have hkeyE : ChoraEvalTerm M (liftTerm 1 k) hlk x (choraPushEnv y env) =
        baseObj M (M.natEmbed kk) := by
      rw [eval_lift1 M k hlk y x env hk, hke]
    have hfreeR := (origFreeInF_eval_nat M trPred (var 0) (liftTerm 1 code)
      (liftTerm 1 k) hvar0 hlc hlk hfreeF x (choraPushEnv y env) cEnv 2 nc kk
      hvE hcodeE hkeyE).1 hfreeE
    rcases hfreeR with h0 | h1 | h2
    · exact absurd h0.1 (by decide)
    · exact absurd h1.1 (by decide)
    · exact h2.2
  · rintro ⟨P, hPcode, hfree⟩
    let y : HigherObj M.Carrier := baseObj M (M.natEmbed 2)
    refine ⟨y, ?_⟩
    rw [andF_eval_canon M trPred _ _ hbody hconst hfreeF x (choraPushEnv y env) cEnv]
    constructor
    · exact (constNatF_eval M trPred 2 (var 0) hconst hvar0 x
        (choraPushEnv y env) cEnv).2 (by
          dsimp only [y]
          exact choraEvalTerm_var_zero M _ x env hvar0)
    · have hcodeE : ChoraEvalTerm M (liftTerm 1 code) hlc x (choraPushEnv y env) =
          baseObj M (M.natEmbed nc) := by
        dsimp only [y]
        rw [eval_lift1 M code hlc _ x env hc, hce]
      have hkeyE : ChoraEvalTerm M (liftTerm 1 k) hlk x (choraPushEnv y env) =
          baseObj M (M.natEmbed kk) := by
        dsimp only [y]
        rw [eval_lift1 M k hlk _ x env hk, hke]
      exact (origFreeInF_eval_nat M trPred (var 0) (liftTerm 1 code) (liftTerm 1 k)
        hvar0 hlc hlk hfreeF x (choraPushEnv y env) cEnv 2 nc kk
        (by dsimp only [y]; exact choraEvalTerm_var_zero M _ x env hvar0)
        hcodeE hkeyE).2 (Or.inr (Or.inr ⟨rfl, P, hPcode, hfree⟩))

theorem origUnaryNoThetaBodyF_eval_nat (M : UniverseModel.{u})
    (trPred : HigherObj M.Carrier → HigherObj M.Carrier → Prop) {d : ℕ}
    (c i : ChoraTerm) (hc : WellScopedChoraTerm d c = true)
    (hi : WellScopedChoraTerm d i = true)
    (hvar0 : WellScopedChoraTerm d (var 0) = true)
    (h : WellScopedChora d 0 (origUnaryNoThetaBodyF.{u} c i) = true)
    (x : HigherObj M.Carrier) (env : Fin d → HigherObj M.Carrier)
    (cEnv : Fin 0 → MetaClass M.Carrier) (nc ni : ℕ)
    (hce : ChoraEvalTerm M c hc x env = baseObj M (M.natEmbed nc))
    (hie : ChoraEvalTerm M i hi x env = baseObj M (M.natEmbed ni))
    (y : HigherObj M.Carrier) (hy : ChoraEvalTerm M (var 0) hvar0 x env = y) :
    ChoraEvalWith M trPred (origUnaryNoThetaBodyF.{u} c i) h x env cEnv ↔
      ∀ kv : ℕ, y = baseObj M (M.natEmbed kv) →
        (∃ P : OrigFormula, nc = origMetaCode P ∧ kv ∈ freeVars P) → kv = ni := by
  have hA := wf_impF_left h
  have hE := wf_impF_right h
  have hStd := wf_andF_left hA
  have hIn := wf_andF_right hA
  unfold origUnaryNoThetaBodyF
  constructor
  · intro hbodyE kv hyEq hfreeP
    rw [impF_eval_canon M trPred _ _ h hA hE x env cEnv] at hbodyE
    have hvarKE : ChoraEvalTerm M (var 0) hvar0 x env =
        baseObj M (M.natEmbed kv) := by
      rw [hy, hyEq]
    have hstdE := (stdNatF_eval M trPred (var 0) hStd hvar0 x env cEnv).2 ⟨kv, hvarKE⟩
    have hinE := (origUnaryNoThetaInF_eval_nat M trPred c (var 0) hc hvar0 hIn x env cEnv
      nc kv hce hvarKE).2 hfreeP
    have hAnte := (andF_eval_canon M trPred _ _ hA hStd hIn x env cEnv).2 ⟨hstdE, hinE⟩
    have hEqE := hbodyE hAnte
    exact (origFreeInEvalFormEqF_eval_nat M trPred (var 0) i hvar0 hi hE x env cEnv kv ni
      hvarKE hie).1 hEqE
  · intro hProp
    rw [impF_eval_canon M trPred _ _ h hA hE x env cEnv]
    intro hAnte
    rw [andF_eval_canon M trPred _ _ hA hStd hIn x env cEnv] at hAnte
    rcases hAnte with ⟨hstdE, hinE⟩
    rcases (stdNatF_eval M trPred (var 0) hStd hvar0 x env cEnv).1 hstdE with ⟨kv, hkv⟩
    have hfreeP := (origUnaryNoThetaInF_eval_nat M trPred c (var 0) hc hvar0 hIn x env cEnv
      nc kv hce hkv).1 hinE
    have hyEq : y = baseObj M (M.natEmbed kv) := by
      rw [← hy, hkv]
    have hkEq := hProp kv hyEq hfreeP
    exact (origFreeInEvalFormEqF_eval_nat M trPred (var 0) i hvar0 hi hE x env cEnv kv ni
      hkv hie).2 hkEq

theorem origUnaryNoThetaF_eval_nat (M : UniverseModel.{u})
    (trPred : HigherObj M.Carrier → HigherObj M.Carrier → Prop) {d : ℕ}
    (c i : ChoraTerm) (hc : WellScopedChoraTerm d c = true)
    (hi : WellScopedChoraTerm d i = true)
    (h : WellScopedChora d 0 (origUnaryNoThetaF.{u} c i) = true)
    (x : HigherObj M.Carrier) (env : Fin d → HigherObj M.Carrier)
    (cEnv : Fin 0 → MetaClass M.Carrier) (nc ni : ℕ)
    (hce : ChoraEvalTerm M c hc x env = baseObj M (M.natEmbed nc))
    (hie : ChoraEvalTerm M i hi x env = baseObj M (M.natEmbed ni)) :
    ChoraEvalWith M trPred (origUnaryNoThetaF.{u} c i) h x env cEnv ↔
      ∃ φ : OrigFormula, hasTheta φ = false ∧ nc = origMetaCode φ ∧
        ∀ k : ℕ, k ∈ freeVars φ ↔ k = ni := by
  unfold origUnaryNoThetaF at h ⊢
  have hstdc := wf_andF_left h
  have hr1 := wf_andF_right h
  have hstdi := wf_andF_left hr1
  have hr2 := wf_andF_right hr1
  have hnoth := wf_andF_left hr2
  have hr3 := wf_andF_right hr2
  have hin := wf_andF_left hr3
  have hforall := wf_andF_right hr3
  rw [andF_eval_canon M trPred _ _ h hstdc hr1 x env cEnv]
  rw [andF_eval_canon M trPred _ _ hr1 hstdi hr2 x env cEnv]
  rw [andF_eval_canon M trPred _ _ hr2 hnoth hr3 x env cEnv]
  rw [andF_eval_canon M trPred _ _ hr3 hin hforall x env cEnv]
  constructor
  · rintro ⟨_, _, hnothE, hinE, hforallE⟩
    have hno := (origNoThetaFormF_eval_nat M trPred c hc hnoth x env cEnv nc hce).1 hnothE
    rcases hno with ⟨φ, hθ, hcode⟩
    have hniMem : ni ∈ freeVars φ := by
      have hInR := (origUnaryNoThetaInF_eval_nat M trPred c i hc hi hin x env cEnv nc ni
        hce hie).1 hinE
      rcases hInR with ⟨P, hPcode, hfree⟩
      have hPeq : P = φ := origMetaCode_injective (hPcode.symm.trans hcode)
      simpa [hPeq] using hfree
    have hfreeAll : ∀ k : ℕ, k ∈ freeVars φ → k = ni := by
      intro k hk
      have hfreeP : ∃ P : OrigFormula, nc = origMetaCode P ∧ k ∈ freeVars P :=
        ⟨φ, hcode, hk⟩
      let yk : HigherObj M.Carrier := baseObj M (M.natEmbed k)
      have hbodyws := wf_forallF_body hforall
      have hbodyE := (forallF_eval_canon M trPred _ hforall hbodyws x env cEnv).1
        hforallE yk
      have hlc := wellScoped_liftTerm 1 hc
      have hli := wellScoped_liftTerm 1 hi
      have hvar0 : WellScopedChoraTerm (d + 1) (var 0) = true :=
        wellScoped_var (d := d + 1) (by omega)
      have hce' : ChoraEvalTerm M (liftTerm 1 c) hlc x (choraPushEnv yk env) =
          baseObj M (M.natEmbed nc) := by
        dsimp only [yk]
        rw [eval_lift1 M c hlc _ x env hc, hce]
      have hie' : ChoraEvalTerm M (liftTerm 1 i) hli x (choraPushEnv yk env) =
          baseObj M (M.natEmbed ni) := by
        dsimp only [yk]
        rw [eval_lift1 M i hli _ x env hi, hie]
      have hbodyR := (origUnaryNoThetaBodyF_eval_nat M trPred (liftTerm 1 c)
        (liftTerm 1 i) hlc hli hvar0 hbodyws x (choraPushEnv yk env) cEnv nc ni
        hce' hie' yk (by
          dsimp only [yk]
          exact choraEvalTerm_var_zero M _ x env hvar0)).1 hbodyE
      exact hbodyR k (by dsimp only [yk]) hfreeP
    refine ⟨φ, hθ, hcode, fun k => ⟨hfreeAll k, ?_⟩⟩
    intro hk
    rw [hk]
    exact hniMem
  · rintro ⟨φ, hθ, hcode, hfreeIff⟩
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · exact (stdNatF_eval M trPred c hstdc hc x env cEnv).2 ⟨nc, hce⟩
    · exact (stdNatF_eval M trPred i hstdi hi x env cEnv).2 ⟨ni, hie⟩
    · exact (origNoThetaFormF_eval_nat M trPred c hc hnoth x env cEnv nc hce).2
        ⟨φ, hθ, hcode⟩
    · exact (origUnaryNoThetaInF_eval_nat M trPred c i hc hi hin x env cEnv nc ni
        hce hie).2 ⟨φ, hcode, (hfreeIff ni).2 rfl⟩
    · rw [forallF_eval_canon M trPred _ hforall (wf_forallF_body hforall) x env cEnv]
      intro y
      have hbodyws := wf_forallF_body hforall
      have hlc := wellScoped_liftTerm 1 hc
      have hli := wellScoped_liftTerm 1 hi
      have hvar0 : WellScopedChoraTerm (d + 1) (var 0) = true :=
        wellScoped_var (d := d + 1) (by omega)
      have hce' : ChoraEvalTerm M (liftTerm 1 c) hlc x (choraPushEnv y env) =
          baseObj M (M.natEmbed nc) := by
        rw [eval_lift1 M c hlc y x env hc, hce]
      have hie' : ChoraEvalTerm M (liftTerm 1 i) hli x (choraPushEnv y env) =
          baseObj M (M.natEmbed ni) := by
        rw [eval_lift1 M i hli y x env hi, hie]
      rw [origUnaryNoThetaBodyF_eval_nat M trPred (liftTerm 1 c) (liftTerm 1 i)
        hlc hli hvar0 hbodyws x (choraPushEnv y env) cEnv nc ni hce' hie' y
        (choraEvalTerm_var_zero M y x env hvar0)]
      intro kv hyEq hfreeP
      rcases hfreeP with ⟨P, hPcode, hfreeK⟩
      have hPeq : P = φ := origMetaCode_injective (hPcode.symm.trans hcode)
      have hfreeK' : kv ∈ freeVars φ := by simpa [hPeq] using hfreeK
      exact (hfreeIff kv).1 hfreeK'

theorem origUnaryNoThetaF_eval (M : UniverseModel.{u})
    (trPred : HigherObj M.Carrier → HigherObj M.Carrier → Prop) {d : ℕ}
    (c i : ChoraTerm) (hc : WellScopedChoraTerm d c = true)
    (hi : WellScopedChoraTerm d i = true)
    (h : WellScopedChora d 0 (origUnaryNoThetaF.{u} c i) = true)
    (x : HigherObj M.Carrier) (env : Fin d → HigherObj M.Carrier)
    (cEnv : Fin 0 → MetaClass M.Carrier) (nc ni : ℕ)
    (hce : ChoraEvalTerm M c hc x env = baseObj M (M.natEmbed nc))
    (hie : ChoraEvalTerm M i hi x env = baseObj M (M.natEmbed ni)) :
    ChoraEvalWith M trPred (origUnaryNoThetaF.{u} c i) h x env cEnv ↔
      ∃ φ : OrigFormula, hasTheta φ = false ∧ nc = origMetaCode φ ∧
        ∀ k : ℕ, k ∈ freeVars φ ↔ k = ni :=
  origUnaryNoThetaF_eval_nat M trPred c i hc hi h x env cEnv nc ni hce hie
