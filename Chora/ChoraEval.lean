/-
Copyright (c) 2026 Project Chora. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Project Chora
-/
module

public import Chora.ChoraAST
public import Chora.BaseDefinability

/-!
# Structural external-level semantics for Chora

`ChoraEvalWith` interprets a formula relative to an arbitrary truth predicate.
`ChoraEval` recursively interprets the external level: at level zero no `T`
atom is true, while at a successor level `T(t₁,t₂)` says that `t₁` is the code
of a unary closed formula true at `t₂` at the preceding level.  Both recursions
are structural.  The module proves proof irrelevance, `noTr` level invariance,
and invariance under model isomorphism.
-/

set_option linter.style.longLine false
@[expose] public section

universe u v

/-- Extend an environment by a new variable. -/
def choraPushEnv {α : Type u} {d : ℕ} (y : α) (env : Fin d → α) : Fin (d + 1) → α :=
  Fin.cases y env

/-- Evaluation of a well-scoped Chora term in the higher tower of a model. -/
def ChoraEvalTerm (M : UniverseModel.{u}) {d : ℕ} :
    (t : ChoraTerm) → WellScopedChoraTerm d t = true → HigherObj M.Carrier →
      (Fin d → HigherObj M.Carrier) → HigherObj M.Carrier
  | .x, _, a, _ => a
  | .b i, h, _, env => env ⟨i.toNat, of_decide_eq_true h⟩

/-- Evaluation relative to an arbitrary truth predicate for the `T` atom. -/
def ChoraEvalWith (M : UniverseModel.{u})
    (trPred : HigherObj M.Carrier → HigherObj M.Carrier → Prop) {d cd : ℕ} :
    (φ : ChoraFormula) → WellScopedChora d cd φ = true → HigherObj M.Carrier →
      (Fin d → HigherObj M.Carrier) → (Fin cd → MetaClass M.Carrier) → Prop
  | .e t₁ t₂, h, a, env, _ =>
      ChoraEvalTerm M t₁ ((Bool.and_eq_true _ _).mp h).1 a env =
        ChoraEvalTerm M t₂ ((Bool.and_eq_true _ _).mp h).2 a env
  | .m t₁ t₂, h, a, env, _ =>
      higherMem M (ChoraEvalTerm M t₁ ((Bool.and_eq_true _ _).mp h).1 a env)
        (ChoraEvalTerm M t₂ ((Bool.and_eq_true _ _).mp h).2 a env)
  | .u t₁ t₂, h, a, env, _ =>
      higherUniv M (ChoraEvalTerm M t₁ ((Bool.and_eq_true _ _).mp h).1 a env)
        (ChoraEvalTerm M t₂ ((Bool.and_eq_true _ _).mp h).2 a env)
  | .h t₁ t₂, h, a, env, _ =>
      higherTheta M (ChoraEvalTerm M t₁ ((Bool.and_eq_true _ _).mp h).1 a env)
        (ChoraEvalTerm M t₂ ((Bool.and_eq_true _ _).mp h).2 a env)
  | .cMem i t, h, a, env, cEnv =>
      cEnv ⟨i.toNat, of_decide_eq_true ((Bool.and_eq_true _ _).mp h).1⟩
        (ChoraEvalTerm M t ((Bool.and_eq_true _ _).mp h).2 a env)
  | .tr t₁ t₂, h, a, env, _ =>
      trPred (ChoraEvalTerm M t₁ ((Bool.and_eq_true _ _).mp h).1 a env)
        (ChoraEvalTerm M t₂ ((Bool.and_eq_true _ _).mp h).2 a env)
  | .n φ, h, a, env, cEnv => ¬ ChoraEvalWith M trPred φ h a env cEnv
  | .c φ ψ, h, a, env, cEnv =>
      ChoraEvalWith M trPred φ ((Bool.and_eq_true _ _).mp h).1 a env cEnv ∧
        ChoraEvalWith M trPred ψ ((Bool.and_eq_true _ _).mp h).2 a env cEnv
  | .q φ, h, a, env, cEnv =>
      ∃ y : HigherObj M.Carrier, ChoraEvalWith M trPred φ h a (choraPushEnv y env) cEnv
  | .qClass φ, h, a, env, cEnv =>
      ∃ S : MetaClass M.Carrier, ChoraEvalWith M trPred φ h a env (choraPushEnv S cEnv)

/-- Structural evaluation at an external truth level. -/
def ChoraEval (M : UniverseModel.{u}) :
    (level : ℕ) → {d cd : ℕ} → (φ : ChoraFormula) → WellScopedChora d cd φ = true →
      HigherObj M.Carrier → (Fin d → HigherObj M.Carrier) →
        (Fin cd → MetaClass M.Carrier) → Prop
  | 0, _, _, φ, h, a, env, cEnv =>
      ChoraEvalWith M (fun _ _ => False) φ h a env cEnv
  | l + 1, _, _, φ, h, a, env, cEnv =>
      ChoraEvalWith M
        (fun x y => ∃ ψ : ChoraFormula, ∃ hws : UnaryClosed ψ = true,
          x = baseObj M (M.natEmbed (astNat ψ)) ∧
            ChoraEval M l ψ hws y Fin.elim0 Fin.elim0)
        φ h a env cEnv

private def choraBaseProj (M : UniverseModel.{u}) (fallback : M.Carrier) :
    HigherObj M.Carrier → M.Carrier
  | ⟨0, x⟩ => x
  | ⟨_, _⟩ => fallback

/-- The base embedding is injective. -/
theorem baseObj_injective (M : UniverseModel.{u}) : Function.Injective (baseObj M) := by
  intro x y h
  have hx := congrArg (choraBaseProj M y) h
  simpa [choraBaseProj, baseObj] using hx

/-- Lift an equivalence of models to an equivalence of their metaclasses. -/
def liftMetaClassEquiv {M : UniverseModel.{u}} {N : UniverseModel.{v}} (e : ModelIso M N) :
    MetaClass M.Carrier ≃ MetaClass N.Carrier where
  toFun S y := S ((liftHigherObjEquiv e).symm y)
  invFun T x := T (liftHigherObjEquiv e x)
  left_inv S := by
    funext x
    exact congrArg S ((liftHigherObjEquiv e).symm_apply_apply x)
  right_inv T := by
    funext y
    exact congrArg T ((liftHigherObjEquiv e).apply_symm_apply y)

/-- Pointwise computation of the lifted metaclass equivalence. -/
theorem liftMetaClassEquiv_apply {M : UniverseModel.{u}} {N : UniverseModel.{v}}
    (e : ModelIso M N) (S : MetaClass M.Carrier) (y : HigherObj N.Carrier) :
    liftMetaClassEquiv e S y = S ((liftHigherObjEquiv e).symm y) := rfl

/-- Lifting preserves the embedded natural-number base objects. -/
theorem liftHigherObjEquiv_baseObj_natEmbed {M : UniverseModel.{u}} {N : UniverseModel.{v}}
    (e : ModelIso M N) (k : ℕ) :
    liftHigherObjEquiv e (baseObj M (M.natEmbed k)) = baseObj N (N.natEmbed k) := by
  simp [baseObj, e.natEmbed_comm]

/-- Term evaluation does not depend on the scope proof. -/
theorem choraEvalTerm_proof_irrel (M : UniverseModel.{u}) (d : ℕ) (t : ChoraTerm)
    (h₁ h₂ : WellScopedChoraTerm d t = true) (a : HigherObj M.Carrier)
    (env : Fin d → HigherObj M.Carrier) :
    ChoraEvalTerm M t h₁ a env = ChoraEvalTerm M t h₂ a env := by
  induction t with
  | x => rfl
  | b i => exact congrArg env (Fin.ext rfl)

/-- Formula evaluation is independent of the scope proof. -/
theorem choraEvalWith_proof_irrel (M : UniverseModel.{u})
    (trPred : HigherObj M.Carrier → HigherObj M.Carrier → Prop)
    {d cd : ℕ} (φ : ChoraFormula) (h₁ h₂ : WellScopedChora d cd φ = true)
    (a : HigherObj M.Carrier) (env : Fin d → HigherObj M.Carrier)
    (cEnv : Fin cd → MetaClass M.Carrier) :
    ChoraEvalWith M trPred φ h₁ a env cEnv ↔ ChoraEvalWith M trPred φ h₂ a env cEnv := by
  induction φ generalizing d cd <;> simp [ChoraEvalWith]

/-- Level evaluation is independent of the scope proof. -/
theorem choraEval_proof_irrel (M : UniverseModel.{u}) :
    ∀ (level : ℕ) {d cd : ℕ} (φ : ChoraFormula)
      (h₁ h₂ : WellScopedChora d cd φ = true) (a : HigherObj M.Carrier)
      (env : Fin d → HigherObj M.Carrier) (cEnv : Fin cd → MetaClass M.Carrier),
      ChoraEval M level φ h₁ a env cEnv ↔ ChoraEval M level φ h₂ a env cEnv := by
  intro level
  induction level with
  | zero => intro d cd φ h₁ h₂ a env cEnv; simp [ChoraEval]
  | succ l ih => intro d cd φ h₁ h₂ a env cEnv; simp [ChoraEval]

/-- No `T` atom is true at level zero. -/
theorem choraEval_zero_tr_false (M : UniverseModel.{u}) {d cd : ℕ}
    (t₁ t₂ : ChoraTerm) (hws : WellScopedChora d cd (.tr t₁ t₂) = true)
    (a : HigherObj M.Carrier) (env : Fin d → HigherObj M.Carrier)
    (cEnv : Fin cd → MetaClass M.Carrier) :
    ¬ ChoraEval M 0 (.tr t₁ t₂) hws a env cEnv := by
  simp [ChoraEval, ChoraEvalWith]

/-- The successor-level `T` atom unfolds to a named closed formula at the previous level. -/
theorem choraEval_succ_tr_iff (M : UniverseModel.{u}) (level : ℕ) {d cd : ℕ}
    (t₁ t₂ : ChoraTerm) (hws : WellScopedChora d cd (.tr t₁ t₂) = true)
    (a : HigherObj M.Carrier) (env : Fin d → HigherObj M.Carrier)
    (cEnv : Fin cd → MetaClass M.Carrier) :
    ChoraEval M (level + 1) (.tr t₁ t₂) hws a env cEnv ↔
      ∃ ψ : ChoraFormula, ∃ hψ : UnaryClosed ψ = true,
        ChoraEvalTerm M t₁ ((Bool.and_eq_true _ _).mp hws).1 a env =
            baseObj M (M.natEmbed (astNat ψ)) ∧
          ChoraEval M level ψ hψ
            (ChoraEvalTerm M t₂ ((Bool.and_eq_true _ _).mp hws).2 a env)
            Fin.elim0 Fin.elim0 := by
  simp only [ChoraEval, ChoraEvalWith]

/-- A `noTr` formula's truth is independent of the chosen `T` predicate. -/
theorem choraEvalWith_noTr_irrel (M : UniverseModel.{u})
    (tr₁ tr₂ : HigherObj M.Carrier → HigherObj M.Carrier → Prop) {d cd : ℕ}
    (φ : ChoraFormula) (hno : noTr φ = true) (h : WellScopedChora d cd φ = true)
    (a : HigherObj M.Carrier) (env : Fin d → HigherObj M.Carrier)
    (cEnv : Fin cd → MetaClass M.Carrier) :
    ChoraEvalWith M tr₁ φ h a env cEnv ↔ ChoraEvalWith M tr₂ φ h a env cEnv := by
  induction φ generalizing d cd with
  | e _ _ | m _ _ | u _ _ | h _ _ | cMem _ _ => rfl
  | tr _ _ => simp [noTr] at hno
  | n a ih =>
      simp only [ChoraEvalWith]
      exact not_congr (ih hno h env cEnv)
  | c a b ih_a ih_b =>
      have hn := (Bool.and_eq_true _ _).mp hno
      have hh := (Bool.and_eq_true _ _).mp h
      simp only [ChoraEvalWith]
      exact and_congr (ih_a hn.1 hh.1 env cEnv) (ih_b hn.2 hh.2 env cEnv)
  | q a ih =>
      simp only [ChoraEvalWith]
      exact exists_congr (fun y => ih hno h (choraPushEnv y env) cEnv)
  | qClass a ih =>
      simp only [ChoraEvalWith]
      exact exists_congr (fun S => ih hno h env (choraPushEnv S cEnv))

private theorem choraEval_noTr_zero_iff (M : UniverseModel.{u}) {d cd : ℕ}
    (φ : ChoraFormula) (hno : noTr φ = true) (h : WellScopedChora d cd φ = true)
    (level : ℕ) (a : HigherObj M.Carrier) (env : Fin d → HigherObj M.Carrier)
    (cEnv : Fin cd → MetaClass M.Carrier) :
    ChoraEval M level φ h a env cEnv ↔ ChoraEval M 0 φ h a env cEnv := by
  cases level with
  | zero => rfl
  | succ l =>
      simp only [ChoraEval]
      exact choraEvalWith_noTr_irrel M _ _ φ hno h a env cEnv

/-- A `noTr` formula has the same truth at every external level. -/
theorem choraEval_noTr_level_irrel (M : UniverseModel.{u}) {d cd : ℕ}
    (φ : ChoraFormula) (hno : noTr φ = true) (h : WellScopedChora d cd φ = true)
    (l₁ l₂ : ℕ) (a : HigherObj M.Carrier) (env : Fin d → HigherObj M.Carrier)
    (cEnv : Fin cd → MetaClass M.Carrier) :
    ChoraEval M l₁ φ h a env cEnv ↔ ChoraEval M l₂ φ h a env cEnv :=
  (choraEval_noTr_zero_iff M φ hno h l₁ a env cEnv).trans
    (choraEval_noTr_zero_iff M φ hno h l₂ a env cEnv).symm

private theorem chora_map_pushEnv {α : Type u} {β : Type v} (f : α → β) {d : ℕ}
    (y : α) (env : Fin d → α) :
    (fun i : Fin (d + 1) => f (choraPushEnv y env i)) =
      choraPushEnv (f y) (fun i : Fin d => f (env i)) := by
  funext i
  refine Fin.cases ?_ ?_ i <;> simp [choraPushEnv]

/-- Term evaluation is preserved by a model isomorphism. -/
theorem choraEvalTerm_iso {M : UniverseModel.{u}} {N : UniverseModel.{v}}
    (e : ModelIso M N) :
    ∀ {d : ℕ} (t : ChoraTerm) (h : WellScopedChoraTerm d t = true)
      (a : HigherObj M.Carrier) (env : Fin d → HigherObj M.Carrier),
      liftHigherObjEquiv e (ChoraEvalTerm M t h a env) =
        ChoraEvalTerm N t h (liftHigherObjEquiv e a)
          (fun i => liftHigherObjEquiv e (env i)) := by
  intro d t
  induction t with
  | x => intro h a env; rfl
  | b i => intro h a env; rfl

/-- Formula evaluation is preserved by a model isomorphism. -/
theorem choraEvalWith_iso {M : UniverseModel.{u}} {N : UniverseModel.{v}}
    (e : ModelIso M N)
    (trM : HigherObj M.Carrier → HigherObj M.Carrier → Prop)
    (trN : HigherObj N.Carrier → HigherObj N.Carrier → Prop)
    (htr : ∀ x y, trM x y ↔ trN (liftHigherObjEquiv e x) (liftHigherObjEquiv e y)) :
    ∀ {d cd : ℕ} (φ : ChoraFormula) (h : WellScopedChora d cd φ = true)
      (a : HigherObj M.Carrier) (env : Fin d → HigherObj M.Carrier)
      (cEnv : Fin cd → MetaClass M.Carrier),
      ChoraEvalWith M trM φ h a env cEnv ↔
        ChoraEvalWith N trN φ h (liftHigherObjEquiv e a)
          (fun i => liftHigherObjEquiv e (env i))
          (fun i => liftMetaClassEquiv e (cEnv i)) := by
  intro d cd φ
  induction φ generalizing d cd with
  | e t₁ t₂ =>
      intro h a env cEnv
      simp only [ChoraEvalWith]
      rw [← choraEvalTerm_iso e t₁, ← choraEvalTerm_iso e t₂]
      exact (liftHigherObjEquiv e).apply_eq_iff_eq.symm
  | m t₁ t₂ =>
      intro h a env cEnv
      simp only [ChoraEvalWith]
      rw [← choraEvalTerm_iso e t₁, ← choraEvalTerm_iso e t₂]
      exact (liftHigherObjEquiv_mem e _ _).symm
  | u t₁ t₂ =>
      intro h a env cEnv
      simp only [ChoraEvalWith]
      rw [← choraEvalTerm_iso e t₁, ← choraEvalTerm_iso e t₂]
      exact (liftHigherObjEquiv_univ e _ _).symm
  | h t₁ t₂ =>
      intro h a env cEnv
      simp only [ChoraEvalWith]
      rw [← choraEvalTerm_iso e t₁, ← choraEvalTerm_iso e t₂]
      exact (liftHigherObjEquiv_theta e _ _).symm
  | cMem i t =>
      intro h a env cEnv
      simp only [ChoraEvalWith]
      rw [← choraEvalTerm_iso e t]
      rw [liftMetaClassEquiv_apply, Equiv.symm_apply_apply]
  | tr t₁ t₂ =>
      intro h a env cEnv
      simp only [ChoraEvalWith]
      rw [← choraEvalTerm_iso e t₁, ← choraEvalTerm_iso e t₂]
      exact htr _ _
  | n φ ih =>
      intro h a env cEnv
      simp only [ChoraEvalWith]
      exact not_congr (ih h a env cEnv)
  | c φ ψ ihφ ihψ =>
      intro h a env cEnv
      have hh := (Bool.and_eq_true _ _).mp h
      simp only [ChoraEvalWith]
      exact and_congr (ihφ hh.1 a env cEnv) (ihψ hh.2 a env cEnv)
  | q φ ih =>
      intro h a env cEnv
      simp only [ChoraEvalWith]
      constructor
      · rintro ⟨y, hy⟩
        refine ⟨liftHigherObjEquiv e y, ?_⟩
        have hmap := chora_map_pushEnv (liftHigherObjEquiv e) (d := d) y env
        have hstep := (ih h a (choraPushEnv y env) cEnv).1 hy
        rw [hmap] at hstep
        exact hstep
      · rintro ⟨y', hy'⟩
        let y : HigherObj M.Carrier := (liftHigherObjEquiv e).symm y'
        refine ⟨y, ?_⟩
        have hmap := chora_map_pushEnv (liftHigherObjEquiv e) (d := d) y env
        have hLy : liftHigherObjEquiv e y = y' :=
          (liftHigherObjEquiv e).apply_symm_apply y'
        have hmap' : (fun i => liftHigherObjEquiv e (choraPushEnv y env i)) =
            choraPushEnv y' (fun i => liftHigherObjEquiv e (env i)) := by
          rw [hmap, hLy]
        have hyL : ChoraEvalWith N trN φ h (liftHigherObjEquiv e a)
            (fun i => liftHigherObjEquiv e (choraPushEnv y env i))
            (fun i => liftMetaClassEquiv e (cEnv i)) := by
          rw [hmap']
          exact hy'
        exact (ih h a (choraPushEnv y env) cEnv).2 hyL
  | qClass φ ih =>
      intro h a env cEnv
      simp only [ChoraEvalWith]
      constructor
      · rintro ⟨S, hS⟩
        refine ⟨liftMetaClassEquiv e S, ?_⟩
        have hmap := chora_map_pushEnv (liftMetaClassEquiv e) (d := cd) S cEnv
        have hstep := (ih h a env (choraPushEnv S cEnv)).1 hS
        rw [hmap] at hstep
        exact hstep
      · rintro ⟨T, hT⟩
        let S : MetaClass M.Carrier := (liftMetaClassEquiv e).symm T
        refine ⟨S, ?_⟩
        have hmap := chora_map_pushEnv (liftMetaClassEquiv e) (d := cd) S cEnv
        have hT' : liftMetaClassEquiv e S = T :=
          (liftMetaClassEquiv e).apply_symm_apply T
        have hmap' : (fun i => liftMetaClassEquiv e (choraPushEnv S cEnv i)) =
            choraPushEnv T (fun i => liftMetaClassEquiv e (cEnv i)) := by
          rw [hmap, hT']
        have hTL : ChoraEvalWith N trN φ h (liftHigherObjEquiv e a)
            (fun i => liftHigherObjEquiv e (env i))
            (fun i => liftMetaClassEquiv e (choraPushEnv S cEnv i)) := by
          rw [hmap']
          exact hT
        exact (ih h a env (choraPushEnv S cEnv)).2 hTL

private theorem chora_finZero_higher {M : UniverseModel.{u}} {N : UniverseModel.{v}}
    (e : ModelIso M N) :
    (fun i : Fin 0 => liftHigherObjEquiv e (Fin.elim0 i)) = Fin.elim0 := by
  funext i
  exact Fin.elim0 i

private theorem chora_finZero_meta {M : UniverseModel.{u}} {N : UniverseModel.{v}}
    (e : ModelIso M N) :
    (fun i : Fin 0 => liftMetaClassEquiv e (Fin.elim0 i)) = Fin.elim0 := by
  funext i
  exact Fin.elim0 i

/-- Evaluation at every external level is preserved by a model isomorphism. -/
theorem choraEval_iso {M : UniverseModel.{u}} {N : UniverseModel.{v}}
    (e : ModelIso M N) :
    ∀ (level : ℕ) {d cd : ℕ} (φ : ChoraFormula)
      (h : WellScopedChora d cd φ = true) (a : HigherObj M.Carrier)
      (env : Fin d → HigherObj M.Carrier) (cEnv : Fin cd → MetaClass M.Carrier),
      ChoraEval M level φ h a env cEnv ↔
        ChoraEval N level φ h (liftHigherObjEquiv e a)
          (fun i => liftHigherObjEquiv e (env i))
          (fun i => liftMetaClassEquiv e (cEnv i)) := by
  intro level
  induction level with
  | zero =>
      intro d cd φ h a env cEnv
      simp only [ChoraEval]
      exact choraEvalWith_iso e (fun _ _ => False) (fun _ _ => False) (by intro x y; rfl)
        φ h a env cEnv
  | succ l ih =>
      intro d cd φ h a env cEnv
      simp only [ChoraEval]
      refine choraEvalWith_iso e
        (fun x y => ∃ ψ : ChoraFormula, ∃ hws : UnaryClosed ψ = true,
          x = baseObj M (M.natEmbed (astNat ψ)) ∧
            ChoraEval M l ψ hws y Fin.elim0 Fin.elim0)
        (fun x y => ∃ ψ : ChoraFormula, ∃ hws : UnaryClosed ψ = true,
          x = baseObj N (N.natEmbed (astNat ψ)) ∧
            ChoraEval N l ψ hws y Fin.elim0 Fin.elim0) ?_ φ h a env cEnv
      intro x y
      constructor
      · rintro ⟨ψ, hws, hx, hy⟩
        refine ⟨ψ, hws, ?_, ?_⟩
        · rw [hx, liftHigherObjEquiv_baseObj_natEmbed]
        · have hN := (ih ψ hws y Fin.elim0 Fin.elim0).1 hy
          rw [chora_finZero_higher, chora_finZero_meta] at hN
          exact hN
      · rintro ⟨ψ, hws, hx, hy⟩
        refine ⟨ψ, hws, ?_, ?_⟩
        · apply (liftHigherObjEquiv e).injective
          calc
            liftHigherObjEquiv e x = baseObj N (N.natEmbed (astNat ψ)) := hx
            _ = liftHigherObjEquiv e (baseObj M (M.natEmbed (astNat ψ))) :=
                (liftHigherObjEquiv_baseObj_natEmbed e (astNat ψ)).symm
        · have hN : ChoraEval N l ψ hws (liftHigherObjEquiv e y)
              (fun i => liftHigherObjEquiv e (Fin.elim0 i))
              (fun i => liftMetaClassEquiv e (Fin.elim0 i)) := by
            rw [chora_finZero_higher, chora_finZero_meta]
            exact hy
          exact (ih ψ hws y Fin.elim0 Fin.elim0).2 hN
