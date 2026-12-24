/-
Copyright (c) 2026 Project Chora. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Project Chora
-/
module
public import Chora.LNGNRefEnv
public import Mathlib.SetTheory.Cardinal.Order
/-!
# Total environments for the original-language satisfaction tower

An infinite environment is encoded as a layer-`(1, 2)` object whose members are
the Kuratowski pairs `⟨k, env k⟩`, in the same format as `envObj` but indexed by
all naturals.  `TotalEnvMatches` records exact agreement; `totalEnvOf` extracts
the unique environment without choice, using the global well-order
of `M.Carrier`.  `isTotalEnvInUF` describes a total environment contained in a
universe `u`, and `envUpdateF` the point update of a total environment with an
`iff` confined to the zero-quantifier leaf `envUpdateBodyF`.
-/
set_option linter.style.longLine false
set_option linter.unusedSimpArgs false
set_option linter.style.multiGoal false
set_option linter.style.numericProjections false
set_option linter.longDeclaration false
@[expose] public section
attribute [local instance] Classical.propDecidable

/-- The external predicate of a total environment, indexed by all naturals. -/
def totalEnvPred (M : UniverseModel.{u}) (env : ℕ → M.Carrier) : Order1 M.Carrier 3 :=
  fun P => ∃ k : ℕ, P = kPair (M.natEmbed k) (env k)

/-- The layer-`(1, 2)` object coding the total environment `env`. -/
def totalEnvObj (M : UniverseModel.{u}) (env : ℕ → M.Carrier) : HigherObj M.Carrier :=
  ⟨1, ⟨2, totalEnvPred M env⟩⟩

theorem mem_totalEnvObj_iff (M : UniverseModel.{u}) (env : ℕ → M.Carrier)
    (p : HigherObj M.Carrier) :
    higherMem M p (totalEnvObj M env) ↔ ∃ k : ℕ, p = kPairObj M (M.natEmbed k) (env k) := by
  rcases p with ⟨mp, p2⟩
  cases mp with
  | zero =>
      simp [totalEnvObj, higherMem]
      intro k hk
      cases hk
  | succ mp =>
      rcases p2 with ⟨kp, S⟩
      cases mp with
      | zero =>
          cases kp with
          | zero =>
              simp [totalEnvObj, higherMem]
              intro k hk
              cases hk
          | succ kp =>
              cases kp with
              | zero =>
                  simp only [totalEnvObj, higherMem, totalEnvPred, kPairObj]
                  constructor
                  · rintro ⟨k, hk⟩
                    exact ⟨k, congrArg (fun P => (⟨1, ⟨1, P⟩⟩ : HigherObj M.Carrier)) hk⟩
                  · rintro ⟨k, hk⟩
                    injection hk with _ hk
                    injection hk with _ hS
                    exact ⟨k, hS⟩
              | succ kp =>
                  simp [totalEnvObj, higherMem]
                  intro k hk
                  cases hk
      | succ mp =>
          simp [totalEnvObj, higherMem]
          intro k hk
          cases hk

theorem totalEnvObj_layer12Like (M : UniverseModel.{u}) (env : ℕ → M.Carrier) :
    IsLayer12Like M (totalEnvObj M env) := by
  intro s hs z
  rcases (mem_totalEnvObj_iff M env s).1 hs with ⟨k, rfl⟩
  simp [baseObj, kPairObj, higherMem]

/-- Exact agreement between an environment object and a total function. -/
def TotalEnvMatches (M : UniverseModel.{u}) (E : HigherObj M.Carrier)
    (env : ℕ → M.Carrier) : Prop :=
  E.1 = 1 ∧ IsLayer12Like M E ∧
    ∀ (k : ℕ) (y : M.Carrier), EnvLookupSem M E k y ↔ y = env k

theorem totalEnvMatches_totalEnvObj (M : UniverseModel.{u}) (env : ℕ → M.Carrier) :
    TotalEnvMatches M (totalEnvObj M env) env := by
  refine ⟨rfl, totalEnvObj_layer12Like M env, ?_⟩
  intro k y
  constructor
  · rintro ⟨p, hp, hkp⟩
    rcases (mem_totalEnvObj_iff M env p).1 hp with ⟨j, rfl⟩
    have h := isKPairSem_unique M hkp (isKPairSem_kPairObj M (M.natEmbed j) (env j))
    have hkj : k = j := M.natEmbed_inj h.1
    simpa [hkj] using h.2
  · rintro rfl
    exact ⟨kPairObj M (M.natEmbed k) (env k),
      (mem_totalEnvObj_iff M env _).2 ⟨k, rfl⟩, isKPairSem_kPairObj M (M.natEmbed k) (env k)⟩

theorem totalEnvMatches_unique {M : UniverseModel.{u}} {E : HigherObj M.Carrier}
    {env₁ env₂ : ℕ → M.Carrier} (h₁ : TotalEnvMatches M E env₁)
    (h₂ : TotalEnvMatches M E env₂) : env₁ = env₂ := by
  funext k
  have h : EnvLookupSem M E k (env₁ k) := (h₁.2.2 k (env₁ k)).2 rfl
  exact (h₂.2.2 k (env₁ k)).1 h

/-- The uniquely determined total environment of a higher object, selected by the
global well-order of `M.Carrier`. -/
noncomputable def totalEnvOf (M : UniverseModel.{u}) (E : HigherObj M.Carrier) :
    ℕ → M.Carrier :=
  fun k =>
    if h : ∃ y : M.Carrier, EnvLookupSem M E k y then
      WellFounded.min (WellOrderingRel.isWellOrder (α := M.Carrier)).wf
        { y : M.Carrier | EnvLookupSem M E k y } h
    else M.natEmbed 0

theorem totalEnvOf_eq {M : UniverseModel.{u}} {E : HigherObj M.Carrier}
    {env : ℕ → M.Carrier} (hE : TotalEnvMatches M E env) :
    totalEnvOf M E = env := by
  funext k
  unfold totalEnvOf
  have hne : ∃ y : M.Carrier, EnvLookupSem M E k y :=
    ⟨env k, (hE.2.2 k (env k)).2 rfl⟩
  rw [dite_eq_left hne]
  exact (hE.2.2 k _).1
    (WellFounded.min_mem (WellOrderingRel.isWellOrder (α := M.Carrier)).wf
      { y : M.Carrier | EnvLookupSem M E k y } hne)

theorem totalEnvMatches_totalEnvOf {M : UniverseModel.{u}} {E : HigherObj M.Carrier}
    {env : ℕ → M.Carrier} (hE : TotalEnvMatches M E env) :
    TotalEnvMatches M E (totalEnvOf M E) := by
  rw [totalEnvOf_eq hE]
  exact hE


/-- Object-language totality of an environment: every natural index has a value. -/
def envTotalF (E : ChoraTerm) : ChoraFormula :=
  forallF (impF (stdNatF (var 0))
    (existsF (andF (baseF (var 0)) (envLookupF (liftTerm 2 E) (var 1) (var 0)))))

theorem envTotalF_wellScoped {d : ℕ} {E : ChoraTerm}
    (hE : WellScopedChoraTerm d E = true) :
    WellScopedChora d 0 (envTotalF E) = true := by
  unfold envTotalF
  apply forallF_wellScoped
  apply impF_wellScoped
  · exact stdNatF_wellScoped (wellScoped_var (d := d + 1) (by omega))
  · apply existsF_wellScoped
    apply andF_wellScoped
    · exact baseF_wellScoped (wellScoped_var (d := d + 2) (by omega))
    · exact envLookupF_wellScoped (wellScoped_liftTerm 2 hE)
        (wellScoped_var (d := d + 2) (k := 1) (by omega))
        (wellScoped_var (d := d + 2) (by omega))

theorem envTotalF_noTr (E : ChoraTerm) : noTr (envTotalF E) = true := by
  simp [envTotalF, forallF, impF, existsF, andF, noTr, stdNatF_noTr, baseF_noTr,
    envLookupF_noTr]

theorem envTotalF_len_le (E : ChoraTerm) :
    (envTotalF E).len ≤ 1000000 * (encodeChoraTerm E).length + 40000000 := by
  have hs := stdNatF_len_le (var 0)
  have hb := baseF_len_le (var 0)
  have hl := envLookupF_len_le (liftTerm 2 E) (var 1) (var 0)
  have hlift := liftTerm_len_le 2 E
  have h0 := var_len 0
  have h1 := var_len 1
  simp only [envTotalF, forallF_len, impF_len, existsF_len, andF_len]
  omega

theorem envTotalF_eval.{u} (M : UniverseModel.{u})
    (trPred : HigherObj M.Carrier → HigherObj M.Carrier → Prop) {d : ℕ} (E : ChoraTerm)
    (hE : WellScopedChoraTerm d E = true)
    (h : WellScopedChora d 0 (envTotalF E) = true)
    (x : HigherObj M.Carrier) (env : Fin d → HigherObj M.Carrier)
    (cEnv : Fin 0 → MetaClass M.Carrier) :
    ChoraEvalWith M trPred (envTotalF E) h x env cEnv ↔
      ∀ k : ℕ, ∃ y : M.Carrier, EnvLookupSem M (ChoraEvalTerm M E hE x env) k y := by
  unfold envTotalF at h ⊢
  have hFor := wf_forallF_body h
  have hImp := wf_impF_left hFor
  have hEx := wf_impF_right hFor
  have hAnd := wf_existsF_body hEx
  have hStd0 : WellScopedChora (d + 1) 0 (stdNatF (var 0)) = true :=
    stdNatF_wellScoped (wellScoped_var (d := d + 1) (by omega))
  have hBase0 : WellScopedChora (d + 2) 0 (baseF (var 0)) = true :=
    baseF_wellScoped (wellScoped_var (d := d + 2) (by omega))
  have hLook0 : WellScopedChora (d + 2) 0
      (envLookupF (liftTerm 2 E) (var 1) (var 0)) = true :=
    envLookupF_wellScoped (wellScoped_liftTerm 2 hE)
      (wellScoped_var (d := d + 2) (k := 1) (by omega))
      (wellScoped_var (d := d + 2) (by omega))
  rw [forallF_eval_canon M trPred _ h hFor]
  simp only [impF_eval_canon M trPred _ _ hFor hImp hEx,
    stdNatF_eval M trPred (var 0) hStd0 (wellScoped_var (d := d + 1) (by omega)),
    existsF_eval_canon M trPred _ hEx hAnd,
    andF_eval_canon M trPred _ _ hAnd hBase0 hLook0,
    baseF_eval M trPred (var 0) hBase0 (wellScoped_var (d := d + 2) (by omega)),
    envLookupF_eval M trPred (liftTerm 2 E) (var 1) (var 0) (wellScoped_liftTerm 2 hE)
      (wellScoped_var (d := d + 2) (k := 1) (by omega))
      (wellScoped_var (d := d + 2) (by omega)) hLook0,
    choraEvalTerm_var_zero, choraEvalTerm_var_succ_auto,
    choraEvalTerm_liftTerm_succ, choraEvalTerm_liftTerm_zero_auto,
    choraEvalTerm_proof_irrel M d E _ hE]
  constructor
  · intro H k
    rcases H (baseObj M (M.natEmbed k)) ⟨k, rfl⟩ with ⟨y1, _h1, kv, yv, hy, _hy1, hlook⟩
    have hk : k = kv := M.natEmbed_inj (baseObj_injective M hy)
    exact ⟨yv, by simpa [hk] using hlook⟩
  · intro H y hy
    rcases hy with ⟨k, rfl⟩
    rcases H k with ⟨yv, hlook⟩
    exact ⟨baseObj M yv, rfl, k, yv, rfl, rfl, hlook⟩

/-- Semantic total environment inside the universe element `u`. -/
def IsTotalEnvInUSem.{u} (M : UniverseModel.{u}) (E : HigherObj M.Carrier) (u : M.Carrier) : Prop :=
  E.1 = 1 ∧ IsLayer12Like M E ∧ (∀ k : ℕ, ∃ y : M.Carrier, EnvLookupSem M E k y) ∧
    ∀ (k : ℕ) (y : M.Carrier), EnvLookupSem M E k y → M.mem y u

theorem isTotalEnvInUSem_iff.{u} (M : UniverseModel.{u}) (E : HigherObj M.Carrier)
    (u : M.Carrier) :
    IsTotalEnvInUSem M E u ↔
      E.1 = 1 ∧ IsLayer12Like M E ∧ (∀ k : ℕ, ∃ y : M.Carrier, EnvLookupSem M E k y) ∧
        ∀ (k : ℕ) (y : M.Carrier), EnvLookupSem M E k y → M.mem y u := Iff.rfl

/-- Object-language total environment contained in `u`. -/
def isTotalEnvInUF (u E : ChoraTerm) : ChoraFormula :=
  andF (isBlock1F E) (andF (isLayer12LikeF E) (andF (baseF u)
    (andF (envTotalF E) (envInUF E u))))

theorem isTotalEnvInUF_wellScoped {d : ℕ} {u E : ChoraTerm}
    (hu : WellScopedChoraTerm d u = true) (hE : WellScopedChoraTerm d E = true) :
    WellScopedChora d 0 (isTotalEnvInUF u E) = true := by
  unfold isTotalEnvInUF
  apply andF_wellScoped
  · exact isBlock1F_wellScoped hE
  apply andF_wellScoped
  · exact isLayer12LikeF_wellScoped hE
  apply andF_wellScoped
  · exact baseF_wellScoped hu
  apply andF_wellScoped
  · exact envTotalF_wellScoped hE
  · exact envInUF_wellScoped hE hu

theorem isTotalEnvInUF_noTr (u E : ChoraTerm) : noTr (isTotalEnvInUF u E) = true := by
  simp [isTotalEnvInUF, andF, noTr, isBlock1F_noTr, isLayer12LikeF_noTr, baseF_noTr,
    envTotalF_noTr, envInUF_noTr]

theorem isTotalEnvInUF_len_le (u E : ChoraTerm) :
    (isTotalEnvInUF u E).len ≤ 10000000 *
      ((encodeChoraTerm u).length + (encodeChoraTerm E).length) + 1000000000 := by
  have h1 := isBlock1F_len_le E
  have h2 := isLayer12LikeF_len_le E
  have h3 := baseF_len_le u
  have h4 := envTotalF_len_le E
  have h5 := envInUF_len_le E u
  simp only [isTotalEnvInUF, andF_len]
  omega

theorem isTotalEnvInUF_eval.{u} (M : UniverseModel.{u})
    (trPred : HigherObj M.Carrier → HigherObj M.Carrier → Prop) {d : ℕ}
    (u E : ChoraTerm) (hu : WellScopedChoraTerm d u = true)
    (hE : WellScopedChoraTerm d E = true)
    (h : WellScopedChora d 0 (isTotalEnvInUF u E) = true)
    (x : HigherObj M.Carrier) (env : Fin d → HigherObj M.Carrier)
    (cEnv : Fin 0 → MetaClass M.Carrier) :
    ChoraEvalWith M trPred (isTotalEnvInUF u E) h x env cEnv ↔
      ∃ uv : M.Carrier, ChoraEvalTerm M u hu x env = baseObj M uv ∧
        IsTotalEnvInUSem M (ChoraEvalTerm M E hE x env) uv := by
  unfold isTotalEnvInUF at h ⊢
  have h1 := wf_andF_left h
  have hr1 := wf_andF_right h
  have h2 := wf_andF_left hr1
  have hr2 := wf_andF_right hr1
  have h3 := wf_andF_left hr2
  have hr3 := wf_andF_right hr2
  have h4 := wf_andF_left hr3
  have h5 := wf_andF_right hr3
  have w1 := isBlock1F_wellScoped (d := d) hE
  have w2 := isLayer12LikeF_wellScoped (d := d) hE
  have w3 := baseF_wellScoped (d := d) hu
  have w4 := envTotalF_wellScoped (d := d) hE
  have w5 := envInUF_wellScoped (d := d) hE hu
  rw [andF_eval_canon M trPred _ _ h h1 hr1]
  simp only [andF_eval_canon M trPred _ _ hr1 h2 hr2,
    andF_eval_canon M trPred _ _ hr2 h3 hr3,
    andF_eval_canon M trPred _ _ hr3 h4 h5,
    isBlock1F_eval M trPred E hE w1 x env cEnv,
    isLayer12LikeF_eval M trPred E hE w2 x env cEnv,
    baseF_eval M trPred u w3 hu x env cEnv,
    envTotalF_eval M trPred E hE w4 x env cEnv,
    envInUF_eval M trPred E u hE hu w5 x env cEnv]
  constructor
  · rintro ⟨hE1, hEL, hbase, htot, hIn⟩
    rcases exists_baseObj_of_zero hbase with ⟨uv, huv⟩
    refine ⟨uv, huv, hE1, hEL, htot, ?_⟩
    intro k y hlook
    have hmem := hIn k y hlook
    rw [huv] at hmem
    simpa [baseObj, higherMem] using hmem
  · rintro ⟨uv, huv, hE1, hEL, htot, hIn⟩
    refine ⟨hE1, hEL, ?_, htot, ?_⟩
    · rw [huv]
      rfl
    · intro k y hlook
      rw [huv]
      exact hIn k y hlook
