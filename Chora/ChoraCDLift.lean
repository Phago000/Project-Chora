/-
Copyright (c) 2026 Project Chora. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Project Chora
-/
module

public import Chora.Block2Record
public import Chora.LNGNWellFormDef

/-!
# Lifting Chora truth across class-variable depths

This module removes the `cd = 0` restriction of the Stage 3B-1 evaluation
lemmas and supplies the exact semantic characterization of finite environments.
-/

set_option linter.style.longLine false
set_option linter.unusedSimpArgs false
set_option linter.style.multiGoal false
@[expose] public section

universe u

/-- Well-scopedness at a larger class-variable depth. -/
theorem wellScopedChora_mono_cd {d cd₁ cd₂ : ℕ} (hcd : cd₁ ≤ cd₂)
    {φ : ChoraFormula} (h : WellScopedChora d cd₁ φ = true) :
    WellScopedChora d cd₂ φ = true := by
  induction φ generalizing d cd₁ cd₂ with
  | e t₁ t₂ | m t₁ t₂ | u t₁ t₂ | h t₁ t₂ | tr t₁ t₂ => exact h
  | cMem i t =>
      have hh := (Bool.and_eq_true _ _).mp h
      simp only [WellScopedChora, Bool.and_eq_true]
      refine ⟨?_, hh.2⟩
      have hi : i.toNat < cd₁ := of_decide_eq_true hh.1
      exact decide_eq_true (lt_of_lt_of_le hi hcd)
  | n φ ih => exact ih hcd h
  | c φ ψ ihφ ihψ =>
      have hh := (Bool.and_eq_true _ _).mp h
      exact (Bool.and_eq_true _ _).mpr ⟨ihφ hcd hh.1, ihψ hcd hh.2⟩
  | q φ ih => exact ih hcd h
  | qClass φ ih => exact ih (Nat.succ_le_succ hcd) h

/-- The canonical evaluation equation for a class-variable membership atom. -/
def cMemF (i : ChoraIndex) (t : ChoraTerm) : ChoraFormula := .cMem i t

/-- Canonical evaluation of a `cd`-polymorphic `cMemF` atom. -/
theorem cMemF_eval_canon (M : UniverseModel.{u})
    (trPred : HigherObj M.Carrier → HigherObj M.Carrier → Prop) {d cd : ℕ}
    (i : ChoraIndex) (t : ChoraTerm)
    (ht : WellScopedChoraTerm d t = true)
    (h : WellScopedChora d cd (cMemF i t) = true)
    (a : HigherObj M.Carrier) (env : Fin d → HigherObj M.Carrier)
    (cEnv : Fin cd → MetaClass M.Carrier) :
    ChoraEvalWith M trPred (cMemF i t) h a env cEnv ↔
      cEnv ⟨i.toNat, of_decide_eq_true ((Bool.and_eq_true _ _).mp h).1⟩
        (ChoraEvalTerm M t ht a env) := by
  rfl

/-- Scope body of a class existential. -/
theorem wf_existsClassF_body {d cd : ℕ} {φ : ChoraFormula}
    (h : WellScopedChora d cd (existsClassF φ) = true) :
    WellScopedChora d (cd + 1) φ = true := h

/-- Canonical evaluation of a class existential. -/
theorem existsClassF_eval_canon (M : UniverseModel.{u})
    (trPred : HigherObj M.Carrier → HigherObj M.Carrier → Prop) {d cd : ℕ}
    (φ : ChoraFormula) (h : WellScopedChora d cd (existsClassF φ) = true)
    (hφ : WellScopedChora d (cd + 1) φ = true)
    (a : HigherObj M.Carrier) (env : Fin d → HigherObj M.Carrier)
    (cEnv : Fin cd → MetaClass M.Carrier) :
    ChoraEvalWith M trPred (existsClassF φ) h a env cEnv ↔
      ∃ S : MetaClass M.Carrier,
        ChoraEvalWith M trPred φ hφ a env (choraPushEnv S cEnv) := by
  rw [existsClassF_eval M trPred]

private theorem choraEvalTerm_cd_agree (M : UniverseModel.{u}) (d : ℕ)
    (t : ChoraTerm) (h₁ h₂ : WellScopedChoraTerm d t = true)
    (a : HigherObj M.Carrier) (env : Fin d → HigherObj M.Carrier) :
    ChoraEvalTerm M t h₁ a env = ChoraEvalTerm M t h₂ a env :=
  choraEvalTerm_proof_irrel M d t h₁ h₂ a env

/-- Agreement below a smaller class-variable depth gives equal evaluation. -/
theorem choraEvalWith_cEnv_agree (M : UniverseModel.{u})
    (trPred : HigherObj M.Carrier → HigherObj M.Carrier → Prop)
    {d cd₁ cd₂ : ℕ} (hcd : cd₁ ≤ cd₂) (φ : ChoraFormula)
    (h₁ : WellScopedChora d cd₁ φ = true)
    (h₂ : WellScopedChora d cd₂ φ = true)
    (a : HigherObj M.Carrier) (env : Fin d → HigherObj M.Carrier)
    (cEnv₁ : Fin cd₁ → MetaClass M.Carrier)
    (cEnv₂ : Fin cd₂ → MetaClass M.Carrier)
    (hagree : ∀ i : Fin cd₁, cEnv₂ (Fin.castLE hcd i) = cEnv₁ i) :
    ChoraEvalWith M trPred φ h₁ a env cEnv₁ ↔
      ChoraEvalWith M trPred φ h₂ a env cEnv₂ := by
  induction φ generalizing d cd₁ cd₂ with
  | e t₁ t₂ | m t₁ t₂ | u t₁ t₂ | h t₁ t₂ | tr t₁ t₂ =>
      have hh₁ := (Bool.and_eq_true _ _).mp h₁
      have hh₂ := (Bool.and_eq_true _ _).mp h₂
      simp only [ChoraEvalWith]
  | cMem i t =>
      have hh₁ := (Bool.and_eq_true _ _).mp h₁
      have hh₂ := (Bool.and_eq_true _ _).mp h₂
      simp only [ChoraEvalWith]
      let i₁ : Fin cd₁ := ⟨i.toNat, of_decide_eq_true hh₁.1⟩
      let i₂ : Fin cd₂ := ⟨i.toNat, of_decide_eq_true hh₂.1⟩
      have hicast : Fin.castLE hcd i₁ = i₂ := by
        apply Fin.ext
        rfl
      rw [← hagree i₁, hicast]
  | n φ ih =>
      simp only [ChoraEvalWith]
      exact not_congr (ih (hcd := hcd) (h₁ := h₁) (h₂ := h₂)
        (env := env) (cEnv₁ := cEnv₁) (cEnv₂ := cEnv₂) (hagree := hagree))
  | c φ ψ ihφ ihψ =>
      have hh₁ := (Bool.and_eq_true _ _).mp h₁
      have hh₂ := (Bool.and_eq_true _ _).mp h₂
      simp only [ChoraEvalWith]
      exact and_congr
        (ihφ (hcd := hcd) (h₁ := hh₁.1) (h₂ := hh₂.1) (env := env)
          (cEnv₁ := cEnv₁) (cEnv₂ := cEnv₂) (hagree := hagree))
        (ihψ (hcd := hcd) (h₁ := hh₁.2) (h₂ := hh₂.2) (env := env)
          (cEnv₁ := cEnv₁) (cEnv₂ := cEnv₂) (hagree := hagree))
  | q φ ih =>
      simp only [ChoraEvalWith]
      exact exists_congr (fun y =>
        ih (hcd := hcd) (h₁ := h₁) (h₂ := h₂)
          (env := choraPushEnv y env) (cEnv₁ := cEnv₁) (cEnv₂ := cEnv₂) (hagree := hagree))
  | qClass φ ih =>
      simp only [ChoraEvalWith]
      refine exists_congr (fun S => ?_)
      have hpush : ∀ i : Fin (cd₁ + 1),
          choraPushEnv S cEnv₂ (Fin.castLE (Nat.succ_le_succ hcd) i) =
            choraPushEnv S cEnv₁ i := by
        intro i
        refine Fin.cases ?_ ?_ i
        · rfl
        · intro j
          simpa [choraPushEnv, Fin.castLE] using hagree j
      exact ih (hcd := Nat.succ_le_succ hcd) (h₁ := h₁) (h₂ := h₂)
        (env := env) (cEnv₁ := choraPushEnv S cEnv₁) (cEnv₂ := choraPushEnv S cEnv₂)
        (hagree := hpush)

/-- A formula well-scoped with zero class variables evaluates independently of the class environment. -/
theorem choraEvalWith_cd_drop (M : UniverseModel.{u})
    (trPred : HigherObj M.Carrier → HigherObj M.Carrier → Prop)
    {d cd : ℕ} (φ : ChoraFormula)
    (h0 : WellScopedChora d 0 φ = true) (h : WellScopedChora d cd φ = true)
    (a : HigherObj M.Carrier) (env : Fin d → HigherObj M.Carrier)
    (cEnv : Fin cd → MetaClass M.Carrier) :
    ChoraEvalWith M trPred φ h a env cEnv ↔
      ChoraEvalWith M trPred φ h0 a env Fin.elim0 := by
  exact (choraEvalWith_cEnv_agree M trPred (Nat.zero_le cd) φ h0 h a env Fin.elim0 cEnv
    (fun i => Fin.elim0 i)).symm

/-! ## Exact finite environments and their depth -/

def envDepthTotalF (E depth : ChoraTerm) : ChoraFormula :=
  forallF (impF
    (andF (stdNatF (var 0)) (natLtF (var 0) (liftTerm 1 depth)))
    (existsF (andF (baseF (var 0))
      (envLookupF (liftTerm 2 E) (var 1) (var 0)))))

def envDepthBoundF (E depth : ChoraTerm) : ChoraFormula :=
  forallF (forallF (impF
    (andF (stdNatF (var 1))
      (andF (baseF (var 0)) (envLookupF (liftTerm 2 E) (var 1) (var 0))))
    (natLtF (var 1) (liftTerm 2 depth))))

def envDepthUniqueF (E : ChoraTerm) : ChoraFormula :=
  forallF (forallF (forallF (impF
    (andF (stdNatF (var 2))
      (andF (baseF (var 1))
        (andF (baseF (var 0))
          (andF (envLookupF (liftTerm 3 E) (var 2) (var 1))
            (envLookupF (liftTerm 3 E) (var 2) (var 0))))))
    (.e (var 1) (var 0)))))

/-- The object-language description of an environment of exact finite depth `d`. -/
def isEnvOfDepthF (E depth : ChoraTerm) : ChoraFormula :=
  andF (isBlock1F E)
    (andF (isLayer12LikeF E)
      (andF (stdNatF depth)
        (andF (envDepthTotalF E depth)
          (andF (envDepthBoundF E depth) (envDepthUniqueF E)))))

/-- Semantic predicate: a layer-(1,2) environment with exactly `d` finite slots. -/
def IsEnvOfDepthSem (M : UniverseModel.{u}) (E : HigherObj M.Carrier) (d : ℕ) : Prop :=
  E.1 = 1 ∧ IsLayer12Like M E ∧
    (∀ i : ℕ, i < d → ∃ y : M.Carrier, EnvLookupSem M E i y) ∧
    (∀ i : ℕ, ∀ y : M.Carrier, EnvLookupSem M E i y → i < d) ∧
    (∀ i : ℕ, ∀ y₁ y₂ : M.Carrier,
      EnvLookupSem M E i y₁ → EnvLookupSem M E i y₂ → y₁ = y₂)

private theorem envDepthTotalF_wellScoped {d : ℕ} {E depth : ChoraTerm}
    (hE : WellScopedChoraTerm d E = true)
    (hd : WellScopedChoraTerm d depth = true) :
    WellScopedChora d 0 (envDepthTotalF E depth) = true := by
  unfold envDepthTotalF
  apply forallF_wellScoped
  apply impF_wellScoped
  · apply andF_wellScoped
    · exact stdNatF_wellScoped (wellScoped_var (d := d + 1) (by omega))
    · exact natLtF_wellScoped (wellScoped_var (d := d + 1) (by omega))
        (wellScoped_liftTerm 1 hd)
  · apply existsF_wellScoped
    apply andF_wellScoped
    · exact baseF_wellScoped (wellScoped_var (d := d + 2) (by omega))
    · exact envLookupF_wellScoped (wellScoped_liftTerm 2 hE)
        (wellScoped_var (d := d + 2) (k := 1) (by omega))
        (wellScoped_var (d := d + 2) (by omega))

private theorem envDepthBoundF_wellScoped {d : ℕ} {E depth : ChoraTerm}
    (hE : WellScopedChoraTerm d E = true)
    (hd : WellScopedChoraTerm d depth = true) :
    WellScopedChora d 0 (envDepthBoundF E depth) = true := by
  unfold envDepthBoundF
  apply forallF_wellScoped
  apply forallF_wellScoped
  apply impF_wellScoped
  · apply andF_wellScoped
    · exact stdNatF_wellScoped (wellScoped_var (d := d + 2) (k := 1) (by omega))
    · apply andF_wellScoped
      · exact baseF_wellScoped (wellScoped_var (d := d + 2) (by omega))
      · exact envLookupF_wellScoped (wellScoped_liftTerm 2 hE)
          (wellScoped_var (d := d + 2) (k := 1) (by omega))
          (wellScoped_var (d := d + 2) (by omega))
  · exact natLtF_wellScoped (wellScoped_var (d := d + 2) (k := 1) (by omega))
      (wellScoped_liftTerm 2 hd)

private theorem envDepthUniqueF_wellScoped {d : ℕ} {E : ChoraTerm}
    (hE : WellScopedChoraTerm d E = true) :
    WellScopedChora d 0 (envDepthUniqueF E) = true := by
  unfold envDepthUniqueF
  apply forallF_wellScoped
  apply forallF_wellScoped
  apply forallF_wellScoped
  apply impF_wellScoped
  · apply andF_wellScoped
    · exact stdNatF_wellScoped (wellScoped_var (d := d + 3) (k := 2) (by omega))
    · apply andF_wellScoped
      · exact baseF_wellScoped (wellScoped_var (d := d + 3) (k := 1) (by omega))
      · apply andF_wellScoped
        · exact baseF_wellScoped (wellScoped_var (d := d + 3) (by omega))
        · apply andF_wellScoped
          · exact envLookupF_wellScoped (wellScoped_liftTerm 3 hE)
              (wellScoped_var (d := d + 3) (k := 2) (by omega))
              (wellScoped_var (d := d + 3) (k := 1) (by omega))
          · exact envLookupF_wellScoped (wellScoped_liftTerm 3 hE)
              (wellScoped_var (d := d + 3) (k := 2) (by omega))
              (wellScoped_var (d := d + 3) (by omega))
  · exact eqF_wellScoped (wellScoped_var (d := d + 3) (k := 1) (by omega))
      (wellScoped_var (d := d + 3) (by omega))

theorem isEnvOfDepthF_wellScoped {d : ℕ} {E depth : ChoraTerm}
    (hE : WellScopedChoraTerm d E = true)
    (hd : WellScopedChoraTerm d depth = true) :
    WellScopedChora d 0 (isEnvOfDepthF E depth) = true := by
  unfold isEnvOfDepthF
  apply andF_wellScoped
  · exact isBlock1F_wellScoped hE
  apply andF_wellScoped
  · exact isLayer12LikeF_wellScoped hE
  apply andF_wellScoped
  · exact stdNatF_wellScoped hd
  apply andF_wellScoped
  · exact envDepthTotalF_wellScoped hE hd
  apply andF_wellScoped
  · exact envDepthBoundF_wellScoped hE hd
  · exact envDepthUniqueF_wellScoped hE

theorem envDepthTotalF_noTr (E depth : ChoraTerm) : noTr (envDepthTotalF E depth) = true := by
  simp [envDepthTotalF, forallF, existsF, impF, andF, noTr, stdNatF_noTr, natLtF_noTr,
    baseF_noTr, envLookupF_noTr]

theorem envDepthBoundF_noTr (E depth : ChoraTerm) : noTr (envDepthBoundF E depth) = true := by
  simp [envDepthBoundF, forallF, existsF, impF, andF, noTr, stdNatF_noTr, natLtF_noTr,
    baseF_noTr, envLookupF_noTr]

theorem envDepthUniqueF_noTr (E : ChoraTerm) : noTr (envDepthUniqueF E) = true := by
  simp [envDepthUniqueF, forallF, existsF, impF, andF, noTr, stdNatF_noTr, baseF_noTr,
    envLookupF_noTr]

theorem isEnvOfDepthF_noTr (E depth : ChoraTerm) : noTr (isEnvOfDepthF E depth) = true := by
  simp [isEnvOfDepthF, andF, noTr, isBlock1F_noTr, isLayer12LikeF_noTr, stdNatF_noTr,
    envDepthTotalF_noTr, envDepthBoundF_noTr, envDepthUniqueF_noTr]

private theorem envDepthTotalF_len_le (E depth : ChoraTerm) :
    (envDepthTotalF E depth).len ≤ 1000000 *
      ((encodeChoraTerm E).length + (encodeChoraTerm depth).length) + 100000000 := by
  have hE := liftTerm_len_le 2 E
  have hd := liftTerm_len_le 1 depth
  have hstd0 := stdNatF_len_le (var 0)
  have hlt := natLtF_len (var 0) (liftTerm 1 depth)
  have hle := envLookupF_len_le (liftTerm 2 E) (var 1) (var 0)
  have hb := baseF_len_le (var 0)
  have h0 := var_len 0
  have h1 := var_len 1
  simp only [envDepthTotalF, forallF_len, impF_len, andF_len, existsF_len]
  omega

private theorem envDepthBoundF_len_le (E depth : ChoraTerm) :
    (envDepthBoundF E depth).len ≤ 1000000 *
      ((encodeChoraTerm E).length + (encodeChoraTerm depth).length) + 100000000 := by
  have hE := liftTerm_len_le 2 E
  have hd := liftTerm_len_le 2 depth
  have hstd1 := stdNatF_len_le (var 1)
  have hlt := natLtF_len (var 1) (liftTerm 2 depth)
  have hle := envLookupF_len_le (liftTerm 2 E) (var 1) (var 0)
  have hb := baseF_len_le (var 0)
  have h0 := var_len 0
  have h1 := var_len 1
  simp only [envDepthBoundF, forallF_len, impF_len, andF_len]
  omega

private theorem envDepthUniqueF_len_le (E : ChoraTerm) :
    (envDepthUniqueF E).len ≤ 1000000 * (encodeChoraTerm E).length + 100000000 := by
  have hE := liftTerm_len_le 3 E
  have hstd2 := stdNatF_len_le (var 2)
  have hb1 := baseF_len_le (var 1)
  have hb0 := baseF_len_le (var 0)
  have hle1 := envLookupF_len_le (liftTerm 3 E) (var 2) (var 1)
  have hle0 := envLookupF_len_le (liftTerm 3 E) (var 2) (var 0)
  have heq := eqF_len (var 1) (var 0)
  have h0 := var_len 0
  have h1 := var_len 1
  have h2 := var_len 2
  simp only [envDepthUniqueF, forallF_len, impF_len, andF_len]
  omega

theorem isEnvOfDepthF_len_le (E depth : ChoraTerm) :
    (isEnvOfDepthF E depth).len ≤ 10000000 *
      ((encodeChoraTerm E).length + (encodeChoraTerm depth).length) + 1000000000 := by
  have hb := isBlock1F_len_le E
  have hl := isLayer12LikeF_len_le E
  have hs := stdNatF_len_le depth
  have ht := envDepthTotalF_len_le E depth
  have hd := envDepthBoundF_len_le E depth
  have hu := envDepthUniqueF_len_le E
  simp only [isEnvOfDepthF, andF_len]
  omega

private theorem envDepthTotalF_eval (M : UniverseModel.{u})
    (trPred : HigherObj M.Carrier → HigherObj M.Carrier → Prop) {d : ℕ}
    (E depth : ChoraTerm) (hE : WellScopedChoraTerm d E = true)
    (hd : WellScopedChoraTerm d depth = true)
    (h : WellScopedChora d 0 (envDepthTotalF E depth) = true)
    (x : HigherObj M.Carrier) (env : Fin d → HigherObj M.Carrier)
    (cEnv : Fin 0 → MetaClass M.Carrier) (dv : ℕ)
    (hdv : ChoraEvalTerm M depth hd x env = baseObj M (M.natEmbed dv)) :
    ChoraEvalWith M trPred (envDepthTotalF E depth) h x env cEnv ↔
      ∀ i : ℕ, i < dv → ∃ y : M.Carrier,
        EnvLookupSem M (ChoraEvalTerm M E hE x env) i y := by
  let body : ChoraFormula := impF
    (andF (stdNatF (var 0)) (natLtF (var 0) (liftTerm 1 depth)))
    (existsF (andF (baseF (var 0)) (envLookupF (liftTerm 2 E) (var 1) (var 0))))
  let hBody : WellScopedChora (d + 1) 0 body = true := wf_forallF_body h
  have hAnt : WellScopedChora (d + 1) 0
      (andF (stdNatF (var 0)) (natLtF (var 0) (liftTerm 1 depth))) = true :=
    wf_impF_left hBody
  have hCons : WellScopedChora (d + 1) 0
      (existsF (andF (baseF (var 0)) (envLookupF (liftTerm 2 E) (var 1) (var 0)))) = true :=
    wf_impF_right hBody
  have hExBody : WellScopedChora (d + 2) 0
      (andF (baseF (var 0)) (envLookupF (liftTerm 2 E) (var 1) (var 0))) = true :=
    wf_existsF_body hCons
  have hBase : WellScopedChora (d + 2) 0 (baseF (var 0)) = true := wf_andF_left hExBody
  have hLook : WellScopedChora (d + 2) 0
      (envLookupF (liftTerm 2 E) (var 1) (var 0)) = true := wf_andF_right hExBody
  have hStd : WellScopedChora (d + 1) 0 (stdNatF (var 0)) = true := wf_andF_left hAnt
  have hLt : WellScopedChora (d + 1) 0 (natLtF (var 0) (liftTerm 1 depth)) = true :=
    wf_andF_right hAnt
  have hEval : ∀ iObj : HigherObj M.Carrier,
      ChoraEvalWith M trPred body hBody x (choraPushEnv iObj env) cEnv ↔
        ((∃ i : ℕ, iObj = baseObj M (M.natEmbed i)) →
          higherMem M iObj (baseObj M (M.natEmbed dv)) →
          ∃ yObj : HigherObj M.Carrier, yObj.1 = 0 ∧
            ∃ kv : ℕ, ∃ yv : M.Carrier,
              iObj = baseObj M (M.natEmbed kv) ∧
              yObj = baseObj M yv ∧
              EnvLookupSem M (ChoraEvalTerm M E hE x env) kv yv) := by
    intro iObj
    simp only [body, impF_eval_canon M trPred _ _ hBody hAnt hCons,
      andF_eval_canon M trPred _ _ hAnt hStd hLt,
      existsF_eval_canon M trPred _ hCons hExBody,
      andF_eval_canon M trPred _ _ hExBody hBase hLook,
      stdNatF_eval M trPred (var 0) hStd
        (wellScoped_var (d := d + 1) (by omega)) x
        (choraPushEnv iObj env) cEnv,
      natLtF_eval_auto M trPred (var 0) (liftTerm 1 depth) hLt x
        (choraPushEnv iObj env) cEnv,
      baseF_eval M trPred (var 0) hBase
        (wellScoped_var (d := d + 2) (by omega)) _ _ _,
      envLookupF_eval M trPred (liftTerm 2 E) (var 1) (var 0)
        (wellScoped_liftTerm 2 hE)
        (wellScoped_var (d := d + 2) (k := 1) (by omega))
        (wellScoped_var (d := d + 2) (by omega)) hLook _ _ _,
      choraEvalTerm_var_zero, choraEvalTerm_var_succ_auto,
      choraEvalTerm_liftTerm_succ, choraEvalTerm_liftTerm_zero_auto,
      choraEvalTerm_proof_irrel M d E _ hE, hdv]
    rw [and_imp]
  change ChoraEvalWith M trPred (forallF body) h x env cEnv ↔ _
  rw [forallF_eval_canon M trPred body h hBody]
  constructor
  · intro H i hi
    have hstd : ∃ k : ℕ, baseObj M (M.natEmbed i) = baseObj M (M.natEmbed k) := ⟨i, rfl⟩
    have hmem : higherMem M (baseObj M (M.natEmbed i)) (baseObj M (M.natEmbed dv)) := by
      simpa [baseObj, higherMem_base, natEmbed_mem_iff M i dv] using hi
    rcases ((hEval (baseObj M (M.natEmbed i))).1 (H (baseObj M (M.natEmbed i)))
      hstd hmem) with ⟨yObj, hy0, kv, yv, hkv, hyv, hsem⟩
    have hkvi : kv = i := M.natEmbed_inj (baseObj_injective M hkv.symm)
    refine ⟨yv, ?_⟩
    simpa [hkvi] using hsem
  · intro H iObj
    rw [hEval iObj]
    rintro ⟨i, rfl⟩ hmem
    have hi : i < dv := by
      simpa [baseObj, higherMem_base, natEmbed_mem_iff M i dv] using hmem
    rcases H i hi with ⟨y, hy⟩
    refine ⟨baseObj M y, rfl, i, y, rfl, rfl, hy⟩

private theorem envDepthBoundF_eval (M : UniverseModel.{u})
    (trPred : HigherObj M.Carrier → HigherObj M.Carrier → Prop) {d : ℕ}
    (E depth : ChoraTerm) (hE : WellScopedChoraTerm d E = true)
    (hd : WellScopedChoraTerm d depth = true)
    (h : WellScopedChora d 0 (envDepthBoundF E depth) = true)
    (x : HigherObj M.Carrier) (env : Fin d → HigherObj M.Carrier)
    (cEnv : Fin 0 → MetaClass M.Carrier) (dv : ℕ)
    (hdv : ChoraEvalTerm M depth hd x env = baseObj M (M.natEmbed dv)) :
    ChoraEvalWith M trPred (envDepthBoundF E depth) h x env cEnv ↔
      ∀ i : ℕ, ∀ y : M.Carrier,
        EnvLookupSem M (ChoraEvalTerm M E hE x env) i y → i < dv := by
  let body : ChoraFormula := impF
    (andF (stdNatF (var 1))
      (andF (baseF (var 0)) (envLookupF (liftTerm 2 E) (var 1) (var 0))))
    (natLtF (var 1) (liftTerm 2 depth))
  let hFor1 : WellScopedChora (d + 1) 0 (forallF body) = true := wf_forallF_body h
  let hBody : WellScopedChora (d + 2) 0 body = true := wf_forallF_body hFor1
  have hAnt : WellScopedChora (d + 2) 0
      (andF (stdNatF (var 1))
        (andF (baseF (var 0)) (envLookupF (liftTerm 2 E) (var 1) (var 0)))) = true :=
    wf_impF_left hBody
  have hCons : WellScopedChora (d + 2) 0
      (natLtF (var 1) (liftTerm 2 depth)) = true := wf_impF_right hBody
  have hStd : WellScopedChora (d + 2) 0 (stdNatF (var 1)) = true := wf_andF_left hAnt
  have hAnt2 : WellScopedChora (d + 2) 0
      (andF (baseF (var 0)) (envLookupF (liftTerm 2 E) (var 1) (var 0))) = true :=
    wf_andF_right hAnt
  have hBase : WellScopedChora (d + 2) 0 (baseF (var 0)) = true := wf_andF_left hAnt2
  have hLook : WellScopedChora (d + 2) 0
      (envLookupF (liftTerm 2 E) (var 1) (var 0)) = true := wf_andF_right hAnt2
  have hEval : ∀ (iObj yObj : HigherObj M.Carrier),
      ChoraEvalWith M trPred body hBody x
          (choraPushEnv yObj (choraPushEnv iObj env)) cEnv ↔
        (((∃ i : ℕ, iObj = baseObj M (M.natEmbed i)) ∧ yObj.1 = 0 ∧
          ∃ kv : ℕ, ∃ yv : M.Carrier,
            iObj = baseObj M (M.natEmbed kv) ∧
            yObj = baseObj M yv ∧
            EnvLookupSem M (ChoraEvalTerm M E hE x env) kv yv) →
          higherMem M iObj (baseObj M (M.natEmbed dv))) := by
    intro iObj yObj
    simp only [body, impF_eval_canon M trPred _ _ hBody hAnt hCons,
      andF_eval_canon M trPred _ _ hAnt hStd hAnt2,
      andF_eval_canon M trPred _ _ hAnt2 hBase hLook,
      stdNatF_eval M trPred (var 1) hStd
        (wellScoped_var (d := d + 2) (k := 1) (by omega)) _ _ _,
      baseF_eval M trPred (var 0) hBase
        (wellScoped_var (d := d + 2) (by omega)) _ _ _,
      envLookupF_eval M trPred (liftTerm 2 E) (var 1) (var 0)
        (wellScoped_liftTerm 2 hE)
        (wellScoped_var (d := d + 2) (k := 1) (by omega))
        (wellScoped_var (d := d + 2) (by omega)) hLook _ _ _,
      natLtF_eval_auto M trPred (var 1) (liftTerm 2 depth) hCons _ _ _,
      choraEvalTerm_var_zero, choraEvalTerm_var_succ_auto,
      choraEvalTerm_liftTerm_succ, choraEvalTerm_liftTerm_zero_auto,
      choraEvalTerm_proof_irrel M d E _ hE, hdv]
  change ChoraEvalWith M trPred (forallF (forallF body)) h x env cEnv ↔ _
  rw [forallF_eval_canon M trPred (forallF body) h hFor1]
  simp only [forallF_eval_canon M trPred body hFor1 hBody]
  constructor
  · intro H i y hsem
    have hstd : ∃ k : ℕ, baseObj M (M.natEmbed i) = baseObj M (M.natEmbed k) := ⟨i, rfl⟩
    have hex : ∃ kv : ℕ, ∃ yv : M.Carrier,
        baseObj M (M.natEmbed i) = baseObj M (M.natEmbed kv) ∧
        baseObj M y = baseObj M yv ∧
        EnvLookupSem M (ChoraEvalTerm M E hE x env) kv yv :=
      ⟨i, y, rfl, rfl, hsem⟩
    have hmem := ((hEval (baseObj M (M.natEmbed i)) (baseObj M y)).1
      (H (baseObj M (M.natEmbed i)) (baseObj M y))) ⟨hstd, rfl, hex⟩
    simpa [baseObj, higherMem_base, natEmbed_mem_iff M i dv] using hmem
  · intro H iObj yObj
    rw [hEval iObj yObj]
    rintro ⟨⟨i, rfl⟩, _hb, kv, yv, hkv, hyv, hsem⟩
    have hkvi : kv = i := M.natEmbed_inj (baseObj_injective M hkv.symm)
    have hsemi : EnvLookupSem M (ChoraEvalTerm M E hE x env) i yv := by
      simpa [hkvi] using hsem
    have hlt := H i yv hsemi
    simpa [baseObj, higherMem_base, natEmbed_mem_iff M i dv] using hlt

private theorem envDepthUniqueF_eval (M : UniverseModel.{u})
    (trPred : HigherObj M.Carrier → HigherObj M.Carrier → Prop) {d : ℕ}
    (E : ChoraTerm) (hE : WellScopedChoraTerm d E = true)
    (h : WellScopedChora d 0 (envDepthUniqueF E) = true)
    (x : HigherObj M.Carrier) (env : Fin d → HigherObj M.Carrier)
    (cEnv : Fin 0 → MetaClass M.Carrier) :
    ChoraEvalWith M trPred (envDepthUniqueF E) h x env cEnv ↔
      ∀ (i : ℕ) (y₁ y₂ : M.Carrier),
        EnvLookupSem M (ChoraEvalTerm M E hE x env) i y₁ →
        EnvLookupSem M (ChoraEvalTerm M E hE x env) i y₂ → y₁ = y₂ := by
  let body : ChoraFormula := impF
    (andF (stdNatF (var 2))
      (andF (baseF (var 1))
        (andF (baseF (var 0))
          (andF (envLookupF (liftTerm 3 E) (var 2) (var 1))
            (envLookupF (liftTerm 3 E) (var 2) (var 0))))))
    (.e (var 1) (var 0))
  let hFor1 : WellScopedChora (d + 1) 0 (forallF (forallF body)) = true :=
    wf_forallF_body h
  let hFor2 : WellScopedChora (d + 2) 0 (forallF body) = true :=
    wf_forallF_body hFor1
  let hBody : WellScopedChora (d + 3) 0 body = true :=
    wf_forallF_body hFor2
  have hAnt : WellScopedChora (d + 3) 0
      (andF (stdNatF (var 2))
        (andF (baseF (var 1))
          (andF (baseF (var 0))
            (andF (envLookupF (liftTerm 3 E) (var 2) (var 1))
              (envLookupF (liftTerm 3 E) (var 2) (var 0)))))) = true :=
    wf_impF_left hBody
  have hCons : WellScopedChora (d + 3) 0 (.e (var 1) (var 0)) = true :=
    wf_impF_right hBody
  have hStd : WellScopedChora (d + 3) 0 (stdNatF (var 2)) = true :=
    wf_andF_left hAnt
  have hAnt2 : WellScopedChora (d + 3) 0
      (andF (baseF (var 1))
        (andF (baseF (var 0))
          (andF (envLookupF (liftTerm 3 E) (var 2) (var 1))
            (envLookupF (liftTerm 3 E) (var 2) (var 0))))) = true :=
    wf_andF_right hAnt
  have hBase1 : WellScopedChora (d + 3) 0 (baseF (var 1)) = true :=
    wf_andF_left hAnt2
  have hAnt3 : WellScopedChora (d + 3) 0
      (andF (baseF (var 0))
        (andF (envLookupF (liftTerm 3 E) (var 2) (var 1))
          (envLookupF (liftTerm 3 E) (var 2) (var 0)))) = true :=
    wf_andF_right hAnt2
  have hBase0 : WellScopedChora (d + 3) 0 (baseF (var 0)) = true :=
    wf_andF_left hAnt3
  have hAnt4 : WellScopedChora (d + 3) 0
      (andF (envLookupF (liftTerm 3 E) (var 2) (var 1))
        (envLookupF (liftTerm 3 E) (var 2) (var 0))) = true :=
    wf_andF_right hAnt3
  have hLook1 : WellScopedChora (d + 3) 0
      (envLookupF (liftTerm 3 E) (var 2) (var 1)) = true := wf_andF_left hAnt4
  have hLook0 : WellScopedChora (d + 3) 0
      (envLookupF (liftTerm 3 E) (var 2) (var 0)) = true := wf_andF_right hAnt4
  have hEval : ∀ (iObj y₁Obj y₂Obj : HigherObj M.Carrier),
      ChoraEvalWith M trPred body hBody x
          (choraPushEnv y₂Obj (choraPushEnv y₁Obj (choraPushEnv iObj env))) cEnv ↔
        (((∃ i : ℕ, iObj = baseObj M (M.natEmbed i)) ∧
          y₁Obj.1 = 0 ∧ y₂Obj.1 = 0 ∧
          (∃ kv : ℕ, ∃ yv : M.Carrier,
            iObj = baseObj M (M.natEmbed kv) ∧
            y₁Obj = baseObj M yv ∧
            EnvLookupSem M (ChoraEvalTerm M E hE x env) kv yv) ∧
          (∃ kv : ℕ, ∃ yv : M.Carrier,
            iObj = baseObj M (M.natEmbed kv) ∧
            y₂Obj = baseObj M yv ∧
            EnvLookupSem M (ChoraEvalTerm M E hE x env) kv yv)) →
          y₁Obj = y₂Obj) := by
    intro iObj y₁Obj y₂Obj
    simp only [body, impF_eval_canon M trPred _ _ hBody hAnt hCons,
      andF_eval_canon M trPred _ _ hAnt hStd hAnt2,
      andF_eval_canon M trPred _ _ hAnt2 hBase1 hAnt3,
      andF_eval_canon M trPred _ _ hAnt3 hBase0 hAnt4,
      andF_eval_canon M trPred _ _ hAnt4 hLook1 hLook0,
      stdNatF_eval M trPred (var 2) hStd
        (wellScoped_var (d := d + 3) (k := 2) (by omega)) _ _ _,
      baseF_eval M trPred (var 1) hBase1
        (wellScoped_var (d := d + 3) (k := 1) (by omega)) _ _ _,
      baseF_eval M trPred (var 0) hBase0
        (wellScoped_var (d := d + 3) (by omega)) _ _ _,
      envLookupF_eval M trPred (liftTerm 3 E) (var 2) (var 1)
        (wellScoped_liftTerm 3 hE)
        (wellScoped_var (d := d + 3) (k := 2) (by omega))
        (wellScoped_var (d := d + 3) (k := 1) (by omega)) hLook1 _ _ _,
      envLookupF_eval M trPred (liftTerm 3 E) (var 2) (var 0)
        (wellScoped_liftTerm 3 hE)
        (wellScoped_var (d := d + 3) (k := 2) (by omega))
        (wellScoped_var (d := d + 3) (by omega)) hLook0 _ _ _,
      choraEvalTerm_var_zero, choraEvalTerm_var_succ_auto,
      choraEvalTerm_liftTerm_succ, choraEvalTerm_liftTerm_zero_auto,
      choraEvalTerm_proof_irrel M d E _ hE]
    have hEqEval : ChoraEvalWith M trPred (.e (var 1) (var 0)) hCons x
        (choraPushEnv y₂Obj (choraPushEnv y₁Obj (choraPushEnv iObj env))) cEnv ↔
        y₁Obj = y₂Obj := by
      change ChoraEvalTerm M (var 1) ((Bool.and_eq_true _ _).mp hCons).1 x
          (choraPushEnv y₂Obj (choraPushEnv y₁Obj (choraPushEnv iObj env))) =
        ChoraEvalTerm M (var 0) ((Bool.and_eq_true _ _).mp hCons).2 x
          (choraPushEnv y₂Obj (choraPushEnv y₁Obj (choraPushEnv iObj env))) ↔
        y₁Obj = y₂Obj
      simp [choraEvalTerm_var_succ_auto, choraEvalTerm_var_zero]
    rw [hEqEval]
  change ChoraEvalWith M trPred (forallF (forallF (forallF body))) h x env cEnv ↔ _
  rw [forallF_eval_canon M trPred (forallF (forallF body)) h hFor1]
  simp only [forallF_eval_canon M trPred (forallF body) hFor1 hFor2]
  simp only [forallF_eval_canon M trPred body hFor2 hBody]
  constructor
  · intro H i y₁ y₂ h₁ h₂
    let iObj := baseObj M (M.natEmbed i)
    let y₁Obj := baseObj M y₁
    let y₂Obj := baseObj M y₂
    have hstd : ∃ k : ℕ, iObj = baseObj M (M.natEmbed k) := ⟨i, rfl⟩
    have hx1 : ∃ kv : ℕ, ∃ yv : M.Carrier,
        iObj = baseObj M (M.natEmbed kv) ∧
        y₁Obj = baseObj M yv ∧
        EnvLookupSem M (ChoraEvalTerm M E hE x env) kv yv :=
      ⟨i, y₁, rfl, rfl, h₁⟩
    have hx2 : ∃ kv : ℕ, ∃ yv : M.Carrier,
        iObj = baseObj M (M.natEmbed kv) ∧
        y₂Obj = baseObj M yv ∧
        EnvLookupSem M (ChoraEvalTerm M E hE x env) kv yv :=
      ⟨i, y₂, rfl, rfl, h₂⟩
    have heq := ((hEval iObj y₁Obj y₂Obj).1 (H iObj y₁Obj y₂Obj))
      ⟨hstd, rfl, rfl, hx1, hx2⟩
    exact baseObj_injective M heq
  · intro H iObj y₁Obj y₂Obj
    rw [hEval iObj y₁Obj y₂Obj]
    rintro ⟨⟨i, rfl⟩, _hb1, _hb2, ⟨kv, yv, hkv, hy1, hs1⟩, ⟨kw, yw, hkw, hy2, hs2⟩⟩
    have hkvi : kv = i := M.natEmbed_inj (baseObj_injective M hkv.symm)
    have hkwi : kw = i := M.natEmbed_inj (baseObj_injective M hkw.symm)
    have hs1' : EnvLookupSem M (ChoraEvalTerm M E hE x env) i yv := by
      simpa [hkvi] using hs1
    have hs2' : EnvLookupSem M (ChoraEvalTerm M E hE x env) i yw := by
      simpa [hkwi] using hs2
    have heq : yv = yw := H i yv yw hs1' hs2'
    rw [hy1, hy2, heq]

private def EnvMatchesPrefix (M : UniverseModel.{u}) {d : ℕ}
    (E : HigherObj M.Carrier) (env : Fin d → M.Carrier) : Prop :=
  ∀ (k : ℕ) (z : M.Carrier) (hk : k < d),
    EnvLookupSem M E k z ↔ z = env ⟨k, hk⟩

private theorem exists_env_prefix (M : UniverseModel.{u})
    (E : HigherObj M.Carrier) :
    ∀ d : ℕ,
      (∀ i : ℕ, i < d → ∃ y : M.Carrier, EnvLookupSem M E i y) →
      (∀ i : ℕ, ∀ y₁ y₂ : M.Carrier,
        EnvLookupSem M E i y₁ → EnvLookupSem M E i y₂ → y₁ = y₂) →
      ∃ env : Fin d → M.Carrier, EnvMatchesPrefix M E env := by
  intro d
  induction d with
  | zero =>
      intro _ _
      refine ⟨Fin.elim0, ?_⟩
      intro k z hk
      omega
  | succ d ih =>
      intro htot huniq
      rcases ih (fun i hi => htot i (Nat.lt_succ_of_lt hi)) huniq with ⟨env, henv⟩
      rcases htot d (Nat.lt_succ_self d) with ⟨y₀, hy₀⟩
      refine ⟨Fin.snoc env y₀, ?_⟩
      intro k z hk
      by_cases hkd : k < d
      · have hval : (⟨k, hk⟩ : Fin (d + 1)) = Fin.castSucc ⟨k, hkd⟩ := rfl
        rw [hval, Fin.snoc_castSucc]
        exact henv k z hkd
      · have hkeq : k = d := by omega
        subst k
        have hval : (⟨d, hk⟩ : Fin (d + 1)) = Fin.last d := rfl
        rw [hval, Fin.snoc_last]
        constructor
        · intro hz
          exact huniq d z y₀ hz hy₀
        · intro hz
          simpa [hz] using hy₀

private theorem envMatchesPrefix_exact (M : UniverseModel.{u}) {d : ℕ}
    {E : HigherObj M.Carrier} {env : Fin d → M.Carrier}
    (hp : EnvMatchesPrefix M E env)
    (hbound : ∀ i : ℕ, ∀ y : M.Carrier, EnvLookupSem M E i y → i < d) :
    EnvMatchesExact M E env := by
  intro k z
  constructor
  · intro hk
    have hklt := hbound k z hk
    exact ⟨hklt, (hp k z hklt).1 hk⟩
  · rintro ⟨hklt, hz⟩
    exact (hp k z hklt).2 hz

/-- A layer-(1,2) object is an exact finite environment of depth `d` iff it has
totally, uniquely defined finite lookups indexed below `d`. -/
theorem isEnvOfDepthSem_iff (M : UniverseModel.{u}) (E : HigherObj M.Carrier) (d : ℕ) :
    IsEnvOfDepthSem M E d ↔
      E.1 = 1 ∧ IsLayer12Like M E ∧
        ∃ env : Fin d → M.Carrier, EnvMatchesExact M E env := by
  constructor
  · rintro ⟨h1, hL, htot, hbound, huniq⟩
    rcases exists_env_prefix M E d htot huniq with ⟨env, hp⟩
    exact ⟨h1, hL, env, envMatchesPrefix_exact M hp hbound⟩
  · rintro ⟨h1, hL, env, henv⟩
    refine ⟨h1, hL, ?_, ?_, ?_⟩
    · intro i hi
      exact ⟨env ⟨i, hi⟩, (henv i _).2 ⟨hi, rfl⟩⟩
    · intro i y hy
      exact ((henv i y).1 hy).1
    · intro i y₁ y₂ h₁ h₂
      rcases (henv i y₁).1 h₁ with ⟨_, hy₁⟩
      rcases (henv i y₂).1 h₂ with ⟨_, hy₂⟩
      exact hy₁.trans hy₂.symm

/-- Exact evaluation of the object-language environment-depth predicate. -/
theorem isEnvOfDepthF_eval (M : UniverseModel.{u})
    (trPred : HigherObj M.Carrier → HigherObj M.Carrier → Prop) {d : ℕ}
    (E depth : ChoraTerm) (hE : WellScopedChoraTerm d E = true)
    (hd : WellScopedChoraTerm d depth = true)
    (h : WellScopedChora d 0 (isEnvOfDepthF E depth) = true)
    (x : HigherObj M.Carrier) (env : Fin d → HigherObj M.Carrier)
    (cEnv : Fin 0 → MetaClass M.Carrier) :
    ChoraEvalWith M trPred (isEnvOfDepthF E depth) h x env cEnv ↔
      ∃ dv : ℕ,
        ChoraEvalTerm M depth hd x env = baseObj M (M.natEmbed dv) ∧
          IsEnvOfDepthSem M (ChoraEvalTerm M E hE x env) dv := by
  have hBlock : WellScopedChora d 0 (isBlock1F E) = true := wf_andF_left h
  have hRest1 : WellScopedChora d 0
      (andF (isLayer12LikeF E)
        (andF (stdNatF depth)
          (andF (envDepthTotalF E depth)
            (andF (envDepthBoundF E depth) (envDepthUniqueF E))))) = true :=
    wf_andF_right h
  have hLayer : WellScopedChora d 0 (isLayer12LikeF E) = true :=
    wf_andF_left hRest1
  have hRest2 : WellScopedChora d 0
      (andF (stdNatF depth)
        (andF (envDepthTotalF E depth)
          (andF (envDepthBoundF E depth) (envDepthUniqueF E)))) = true :=
    wf_andF_right hRest1
  have hStd : WellScopedChora d 0 (stdNatF depth) = true := wf_andF_left hRest2
  have hRest3 : WellScopedChora d 0
      (andF (envDepthTotalF E depth)
        (andF (envDepthBoundF E depth) (envDepthUniqueF E))) = true :=
    wf_andF_right hRest2
  have hTotal : WellScopedChora d 0 (envDepthTotalF E depth) = true :=
    wf_andF_left hRest3
  have hRest4 : WellScopedChora d 0
      (andF (envDepthBoundF E depth) (envDepthUniqueF E)) = true :=
    wf_andF_right hRest3
  have hBound : WellScopedChora d 0 (envDepthBoundF E depth) = true :=
    wf_andF_left hRest4
  have hUnique : WellScopedChora d 0 (envDepthUniqueF E) = true :=
    wf_andF_right hRest4
  unfold isEnvOfDepthF
  simp only [andF_eval_canon M trPred _ _ h hBlock hRest1,
    andF_eval_canon M trPred _ _ hRest1 hLayer hRest2,
    andF_eval_canon M trPred _ _ hRest2 hStd hRest3,
    andF_eval_canon M trPred _ _ hRest3 hTotal hRest4,
    andF_eval_canon M trPred _ _ hRest4 hBound hUnique,
    isBlock1F_eval M trPred E hE hBlock x env cEnv,
    isLayer12LikeF_eval M trPred E hE hLayer x env cEnv,
    stdNatF_eval M trPred depth hStd hd x env cEnv]
  constructor
  · rintro ⟨h1, hL, ⟨dv, hdv⟩, ht, hbd, hu⟩
    refine ⟨dv, hdv, h1, hL, ?_, ?_, ?_⟩
    · exact (envDepthTotalF_eval M trPred E depth hE hd hTotal x env cEnv dv hdv).1 ht
    · exact (envDepthBoundF_eval M trPred E depth hE hd hBound x env cEnv dv hdv).1 hbd
    · exact (envDepthUniqueF_eval M trPred E hE hUnique x env cEnv).1 hu
  · rintro ⟨dv, hdv, h1, hL, htot, hbd, hu⟩
    refine ⟨h1, hL, ⟨dv, hdv⟩, ?_, ?_, ?_⟩
    · exact (envDepthTotalF_eval M trPred E depth hE hd hTotal x env cEnv dv hdv).2 htot
    · exact (envDepthBoundF_eval M trPred E depth hE hd hBound x env cEnv dv hdv).2 hbd
    · exact (envDepthUniqueF_eval M trPred E hE hUnique x env cEnv).2 hu

/-- The exact finite depth of an environment object is unique. -/
theorem envMatchesExact_unique_depth (M : UniverseModel.{u}) {d₁ d₂ : ℕ}
    {E : HigherObj M.Carrier} {env₁ : Fin d₁ → M.Carrier} {env₂ : Fin d₂ → M.Carrier}
    (h₁ : EnvMatchesExact M E env₁) (h₂ : EnvMatchesExact M E env₂) : d₁ = d₂ := by
  by_contra hne
  rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
  · have hlook : EnvLookupSem M E d₁ (env₂ ⟨d₁, hlt⟩) :=
      (h₂ d₁ (env₂ ⟨d₁, hlt⟩)).2 ⟨hlt, rfl⟩
    rcases (h₁ d₁ (env₂ ⟨d₁, hlt⟩)).1 hlook with ⟨h, _⟩
    omega
  · have hlook : EnvLookupSem M E d₂ (env₁ ⟨d₂, hgt⟩) :=
      (h₁ d₂ (env₁ ⟨d₂, hgt⟩)).2 ⟨hgt, rfl⟩
    rcases (h₂ d₂ (env₁ ⟨d₂, hgt⟩)).1 hlook with ⟨h, _⟩
    omega

/-- Two exact environments for the same object agree at every common index. -/
theorem envMatchesExact_unique_val (M : UniverseModel.{u}) {d₁ d₂ : ℕ}
    {E : HigherObj M.Carrier} {env₁ : Fin d₁ → M.Carrier} {env₂ : Fin d₂ → M.Carrier}
    (h₁ : EnvMatchesExact M E env₁) (h₂ : EnvMatchesExact M E env₂) :
    ∀ (k : ℕ) (hk₁ : k < d₁) (hk₂ : k < d₂),
      env₁ ⟨k, hk₁⟩ = env₂ ⟨k, hk₂⟩ := by
  intro k hk₁ hk₂
  have hlook : EnvLookupSem M E k (env₂ ⟨k, hk₂⟩) :=
    (h₂ k (env₂ ⟨k, hk₂⟩)).2 ⟨hk₂, rfl⟩
  rcases (h₁ k (env₂ ⟨k, hk₂⟩)).1 hlook with ⟨_, hz⟩
  exact hz.symm

/-- Two exact environments of the same depth are equal. -/
theorem envMatchesExact_unique_env (M : UniverseModel.{u}) {d : ℕ}
    {E : HigherObj M.Carrier} {env₁ env₂ : Fin d → M.Carrier}
    (h₁ : EnvMatchesExact M E env₁) (h₂ : EnvMatchesExact M E env₂) : env₁ = env₂ := by
  funext i
  exact envMatchesExact_unique_val M h₁ h₂ i i.isLt i.isLt
