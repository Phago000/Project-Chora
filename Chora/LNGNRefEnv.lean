/-
Copyright (c) 2026 Project Chora. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Project Chora
-/
module

public import Chora.ChoraCDLift
public import Chora.CoherentLNGN

/-!
# Relative LNGN environments and satisfaction records

This module supplies the carrier closure of relative term evaluation,
the restricted environment predicate, quantifier-lightening wrappers for
well-scoped codes, and the five-slot satisfaction records used by the
relative Tarski clauses.
-/

set_option linter.style.longLine false
set_option linter.unusedSimpArgs false
set_option linter.style.multiGoal false
@[expose] public section

universe u

/-- Relative evaluation preserves the initial segment `U(α)`. -/
theorem lngnEvalInTerm_mem_univCarrier (M : LNGNAdmissibleModel.{u}) (α : CNFOrd) {d : ℕ}
    (t : LNGNTerm) (hws : WellScopedTerm d t = true) (a : M.Carrier)
    (env : Fin d → M.Carrier) (ha : M.mem a (univCarrier M α))
    (henv : ∀ j : Fin d, M.mem (env j) (univCarrier M α)) :
    M.mem (LNGNEvalInTerm M α t hws a env) (univCarrier M α) := by
  induction t with
  | x => simpa [LNGNEvalInTerm] using ha
  | b i =>
      have hi : i.toNat < d := of_decide_eq_true hws
      simpa [LNGNEvalInTerm] using henv ⟨i.toNat, hi⟩
  | u t ih =>
      simpa [LNGNEvalInTerm] using M.univFnAt_mem α _
        (ih hws)
  | theta t ih =>
      simpa [LNGNEvalInTerm] using M.thetaFnAt_mem α _
        (ih hws)

/-- Every base member of an environment lies in the carrier `u`. -/
def envInUF (E u : ChoraTerm) : ChoraFormula :=
  forallF (forallF (impF
    (andF (stdNatF (var 1))
      (andF (baseF (var 0)) (envLookupF (liftTerm 2 E) (var 1) (var 0))))
    (.m (var 0) (liftTerm 2 u))))

/-- An exact finite environment whose values all lie in `u`. -/
def isEnvOfDepthInUF (E depth u : ChoraTerm) : ChoraFormula :=
  andF (isEnvOfDepthF E depth) (andF (baseF u) (envInUF E u))

/-- Semantic version of the restricted exact-environment predicate. -/
def IsEnvOfDepthInUSem (M : UniverseModel.{u}) (E : HigherObj M.Carrier) (d : ℕ)
    (u : M.Carrier) : Prop :=
  IsEnvOfDepthSem M E d ∧ ∀ (k : ℕ) (z : M.Carrier), EnvLookupSem M E k z → M.mem z u

theorem envInUF_wellScoped {d : ℕ} {E u : ChoraTerm}
    (hE : WellScopedChoraTerm d E = true) (hu : WellScopedChoraTerm d u = true) :
    WellScopedChora d 0 (envInUF E u) = true := by
  unfold envInUF
  apply forallF_wellScoped
  apply forallF_wellScoped
  apply impF_wellScoped
  · apply andF_wellScoped
    · exact stdNatF_wellScoped (wellScoped_var (d := d + 2) (k := 1) (by omega))
    apply andF_wellScoped
    · exact baseF_wellScoped (wellScoped_var (d := d + 2) (by omega))
    · exact envLookupF_wellScoped (wellScoped_liftTerm 2 hE)
        (wellScoped_var (d := d + 2) (k := 1) (by omega))
        (wellScoped_var (d := d + 2) (by omega))
  · exact memF_wellScoped (wellScoped_var (d := d + 2) (by omega))
      (wellScoped_liftTerm 2 hu)

theorem envInUF_noTr (E u : ChoraTerm) : noTr (envInUF E u) = true := by
  simp [envInUF, forallF, impF, andF, noTr, stdNatF_noTr, baseF_noTr,
    envLookupF_noTr]

theorem envInUF_len_le (E u : ChoraTerm) :
    (envInUF E u).len ≤ 1000000 *
      ((encodeChoraTerm E).length + (encodeChoraTerm u).length) + 100000000 := by
  have hstd := stdNatF_len_le (var 1)
  have hbase := baseF_len_le (var 0)
  have hlook := envLookupF_len_le (liftTerm 2 E) (var 1) (var 0)
  have hlift := liftTerm_len_le 2 E
  have hu := liftTerm_len_le 2 u
  have hm := memF_len (var 0) (liftTerm 2 u)
  have h0 := var_len 0
  have h1 := var_len 1
  simp only [envInUF, forallF_len, impF_len, andF_len]
  omega

theorem isEnvOfDepthInUF_wellScoped {d : ℕ} {E depth u : ChoraTerm}
    (hE : WellScopedChoraTerm d E = true)
    (hd : WellScopedChoraTerm d depth = true)
    (hu : WellScopedChoraTerm d u = true) :
    WellScopedChora d 0 (isEnvOfDepthInUF E depth u) = true := by
  unfold isEnvOfDepthInUF
  apply andF_wellScoped
  · exact isEnvOfDepthF_wellScoped hE hd
  apply andF_wellScoped
  · exact baseF_wellScoped hu
  · exact envInUF_wellScoped hE hu

theorem isEnvOfDepthInUF_noTr (E depth u : ChoraTerm) :
    noTr (isEnvOfDepthInUF E depth u) = true := by
  simp [isEnvOfDepthInUF, andF, noTr, isEnvOfDepthF_noTr, baseF_noTr, envInUF_noTr]

theorem isEnvOfDepthInUF_len_le (E depth u : ChoraTerm) :
    (isEnvOfDepthInUF E depth u).len ≤ 1000000000 *
      ((encodeChoraTerm E).length + (encodeChoraTerm depth).length +
        (encodeChoraTerm u).length) + 10000000000 := by
  have hEnv := isEnvOfDepthF_len_le E depth
  have hBase := baseF_len_le u
  have hIn := envInUF_len_le E u
  simp only [isEnvOfDepthInUF, andF_len]
  omega

private theorem choraEvalTerm_liftTerm_one (M : UniverseModel.{u}) {d : ℕ}
    (t : ChoraTerm) (ht : WellScopedChoraTerm d t = true)
    (a : HigherObj M.Carrier) (env : Fin d → HigherObj M.Carrier)
    (y : HigherObj M.Carrier) :
    ChoraEvalTerm M (liftTerm 1 t) (wellScoped_liftTerm 1 ht) a (choraPushEnv y env) =
      ChoraEvalTerm M t ht a env := by
  have h := choraEvalTerm_liftTerm_succ M 0 t y a env (wellScoped_liftTerm 1 ht)
  simpa [liftTerm_zero, choraEvalTerm_proof_irrel M d t _ ht] using h

private theorem choraEvalTerm_liftTerm_two (M : UniverseModel.{u}) {d : ℕ}
    (t : ChoraTerm) (ht : WellScopedChoraTerm d t = true)
    (a : HigherObj M.Carrier) (env : Fin d → HigherObj M.Carrier)
    (y z : HigherObj M.Carrier) :
    ChoraEvalTerm M (liftTerm 2 t) (wellScoped_liftTerm 2 ht) a
        (choraPushEnv y (choraPushEnv z env)) =
      ChoraEvalTerm M t ht a env := by
  have h1 := choraEvalTerm_liftTerm_succ M (d := d + 1) 1 t y a
    (choraPushEnv z env) (wellScoped_liftTerm 2 ht)
  have h2 := choraEvalTerm_liftTerm_succ M (d := d) 0 t z a env
    (wellScoped_of_liftTerm_succ 1 (wellScoped_liftTerm 2 ht))
  have h2' : ChoraEvalTerm M (liftTerm 1 t)
      (wellScoped_of_liftTerm_succ 1 (wellScoped_liftTerm 2 ht)) a
      (choraPushEnv z env) = ChoraEvalTerm M t ht a env := by
    rw [h2]
    simp [liftTerm_zero, choraEvalTerm_proof_irrel M d t _ ht]
  exact h1.trans h2'

private theorem choraEvalTerm_var_zero_at (M : UniverseModel.{u}) {d : ℕ}
    (a : HigherObj M.Carrier) (env : Fin d → HigherObj M.Carrier)
    (y : HigherObj M.Carrier) :
    ChoraEvalTerm M (var 0) (wellScoped_var (d := d + 1) (by omega)) a
    (choraPushEnv y env) = y :=
  choraEvalTerm_var_zero M y a env (wellScoped_var (d := d + 1) (by omega))

private theorem choraEvalTerm_var_one_at (M : UniverseModel.{u}) {d : ℕ}
    (a : HigherObj M.Carrier) (env : Fin d → HigherObj M.Carrier)
    (y z : HigherObj M.Carrier) :
    ChoraEvalTerm M (var 1) (wellScoped_var (d := d + 2) (k := 1) (by omega)) a
      (choraPushEnv y (choraPushEnv z env)) = z := by
  have h := choraEvalTerm_var_succ_auto M y a (choraPushEnv z env)
    (wellScoped_var (d := d + 2) (k := 1) (by omega))
  have h0 : ChoraEvalTerm M (var 0) (wellScoped_var_of_succ
      (wellScoped_var (d := d + 2) (k := 1) (by omega))) a
      (choraPushEnv z env) = z := by
    simpa using choraEvalTerm_var_zero M z a env
      (wellScoped_var (d := d + 1) (by omega))
  exact h.trans h0

private theorem memF_eval_canon (M : UniverseModel.{u})
    (trPred : HigherObj M.Carrier → HigherObj M.Carrier → Prop) {d cd : ℕ}
    (u v : ChoraTerm) (hu : WellScopedChoraTerm d u = true)
    (hv : WellScopedChoraTerm d v = true)
    (h : WellScopedChora d cd (.m u v) = true)
    (a : HigherObj M.Carrier) (env : Fin d → HigherObj M.Carrier)
    (cEnv : Fin cd → MetaClass M.Carrier) :
    ChoraEvalWith M trPred (.m u v) h a env cEnv ↔
      higherMem M (ChoraEvalTerm M u hu a env) (ChoraEvalTerm M v hv a env) := by
  change higherMem M
      (ChoraEvalTerm M u ((Bool.and_eq_true _ _).mp h).1 a env)
      (ChoraEvalTerm M v ((Bool.and_eq_true _ _).mp h).2 a env) ↔ _
  rw [choraEvalTerm_proof_irrel M d u _ hu,
    choraEvalTerm_proof_irrel M d v _ hv]

/-- Evaluation of `envInUF`. -/
theorem envInUF_eval (M : UniverseModel.{u})
    (trPred : HigherObj M.Carrier → HigherObj M.Carrier → Prop) {d : ℕ}
    (E u : ChoraTerm) (hE : WellScopedChoraTerm d E = true)
    (hu : WellScopedChoraTerm d u = true)
    (h : WellScopedChora d 0 (envInUF E u) = true)
    (x : HigherObj M.Carrier) (env : Fin d → HigherObj M.Carrier)
    (cEnv : Fin 0 → MetaClass M.Carrier) :
    ChoraEvalWith M trPred (envInUF E u) h x env cEnv ↔
      ∀ (k : ℕ) (z : M.Carrier),
        EnvLookupSem M (ChoraEvalTerm M E hE x env) k z →
          higherMem M (baseObj M z) (ChoraEvalTerm M u hu x env) := by
  unfold envInUF at h ⊢
  have hFor1 := wf_forallF_body h
  have hFor2 := wf_forallF_body hFor1
  have hImp := wf_impF_left hFor2
  have hCon := wf_impF_right hFor2
  have hStd := wf_andF_left hImp
  have hRest := wf_andF_right hImp
  have hBase := wf_andF_left hRest
  have hLook := wf_andF_right hRest
  have hStd0 : WellScopedChora (d + 2) 0 (stdNatF (var 1)) = true :=
    stdNatF_wellScoped (wellScoped_var (d := d + 2) (k := 1) (by omega))
  have hBase0 : WellScopedChora (d + 2) 0 (baseF (var 0)) = true :=
    baseF_wellScoped (wellScoped_var (d := d + 2) (by omega))
  have hLook0 : WellScopedChora (d + 2) 0
      (envLookupF (liftTerm 2 E) (var 1) (var 0)) = true :=
    envLookupF_wellScoped (wellScoped_liftTerm 2 hE)
      (wellScoped_var (d := d + 2) (k := 1) (by omega))
      (wellScoped_var (d := d + 2) (by omega))
  have hMem0 : WellScopedChora (d + 2) 0 (.m (var 0) (liftTerm 2 u)) = true :=
    memF_wellScoped (wellScoped_var (d := d + 2) (by omega))
      (wellScoped_liftTerm 2 hu)
  rw [forallF_eval_canon M trPred _ h hFor1]
  simp only [forallF_eval_canon M trPred _ hFor1 hFor2]
  simp only [impF_eval_canon M trPred _ _ hFor2 hImp hCon,
    andF_eval_canon M trPred _ _ hImp hStd hRest,
    andF_eval_canon M trPred _ _ hRest hBase hLook,
    stdNatF_eval M trPred (var 1) hStd0
      (wellScoped_var (d := d + 2) (k := 1) (by omega)),
    baseF_eval M trPred (var 0) hBase0
      (wellScoped_var (d := d + 2) (by omega)),
    envLookupF_eval M trPred (liftTerm 2 E) (var 1) (var 0)
      (wellScoped_liftTerm 2 hE)
      (wellScoped_var (d := d + 2) (k := 1) (by omega))
      (wellScoped_var (d := d + 2) (by omega)) hLook0,
    memF_eval_canon M trPred (var 0) (liftTerm 2 u)
      (wellScoped_var (d := d + 2) (by omega)) (wellScoped_liftTerm 2 hu) hMem0,
    choraEvalTerm_var_zero, choraEvalTerm_var_succ_auto,
    choraEvalTerm_liftTerm_succ, choraEvalTerm_liftTerm_zero_auto,
    choraEvalTerm_proof_irrel M d E _ hE, choraEvalTerm_proof_irrel M d u _ hu]
  constructor
  · intro H k z hlook
    have hkstd : ∃ n : ℕ, baseObj M (M.natEmbed k) = baseObj M (M.natEmbed n) := ⟨k, rfl⟩
    have hzbase : (baseObj M z).1 = 0 := rfl
    have hspec := H (baseObj M (M.natEmbed k)) (baseObj M z)
      ⟨hkstd, hzbase, k, z, rfl, rfl, hlook⟩
    exact hspec
  · intro H kObj zObj hant
    rcases hant with ⟨⟨k, hkobj⟩, hzbase, kv, zv, hkv, hzv, hlook⟩
    rcases exists_baseObj_of_zero hzbase with ⟨z, rfl⟩
    have hk : k = kv := M.natEmbed_inj (baseObj_injective M (hkobj.symm.trans hkv))
    have hz : z = zv := baseObj_injective M hzv
    have hlook' : EnvLookupSem M (ChoraEvalTerm M E hE x env) k z := by
      simpa [hk, hz] using hlook
    exact (H k z hlook')

/-- Evaluation of the restricted exact-environment predicate. -/
theorem isEnvOfDepthInUF_eval (M : UniverseModel.{u})
    (trPred : HigherObj M.Carrier → HigherObj M.Carrier → Prop) {d : ℕ}
    (E depth u : ChoraTerm) (hE : WellScopedChoraTerm d E = true)
    (hd : WellScopedChoraTerm d depth = true)
    (hu : WellScopedChoraTerm d u = true)
    (h : WellScopedChora d 0 (isEnvOfDepthInUF E depth u) = true)
    (x : HigherObj M.Carrier) (env : Fin d → HigherObj M.Carrier)
    (cEnv : Fin 0 → MetaClass M.Carrier) :
    ChoraEvalWith M trPred (isEnvOfDepthInUF E depth u) h x env cEnv ↔
      ∃ (dv : ℕ) (uv : M.Carrier), ChoraEvalTerm M depth hd x env = baseObj M (M.natEmbed dv) ∧
        ChoraEvalTerm M u hu x env = baseObj M uv ∧
          IsEnvOfDepthInUSem M (ChoraEvalTerm M E hE x env) dv uv := by
  unfold isEnvOfDepthInUF at h ⊢
  have hDepth := wf_andF_left h
  have hRest := wf_andF_right h
  have hBase := wf_andF_left hRest
  have hIn := wf_andF_right hRest
  have hEnv0 := isEnvOfDepthF_wellScoped (d := d) hE hd
  have hBase0 := baseF_wellScoped (d := d) hu
  have hIn0 := envInUF_wellScoped (d := d) hE hu
  rw [andF_eval_canon M trPred _ _ h hDepth hRest]
  simp only [andF_eval_canon M trPred _ _ hRest hBase hIn,
    isEnvOfDepthF_eval M trPred E depth hE hd hEnv0 x env cEnv,
    baseF_eval M trPred u hBase0 hu x env cEnv,
    envInUF_eval M trPred E u hE hu hIn0 x env cEnv]
  constructor
  · rintro ⟨⟨dv, hdv, hS⟩, hbase, hInEval⟩
    rcases exists_baseObj_of_zero hbase with ⟨uv, huv⟩
    refine ⟨dv, uv, hdv, huv, hS, ?_⟩
    intro k z hlook
    have hzbase := hInEval k z hlook
    simpa [huv, baseObj, higherMem_base] using hzbase
  · rintro ⟨dv, uv, hdv, huv, hS, hInEval⟩
    refine ⟨⟨dv, hdv, hS⟩, ?_, ?_⟩
    · rw [huv]
      rfl
    · intro k z hlook
      have hzmem := hInEval k z hlook
      simpa [huv, baseObj, higherMem_base] using hzmem

/-- The restricted predicate is exactly an exact finite environment contained in `u`. -/
theorem isEnvOfDepthInUSem_iff (M : UniverseModel.{u}) (E : HigherObj M.Carrier)
    (d : ℕ) (u : M.Carrier) :
    IsEnvOfDepthInUSem M E d u ↔
      E.1 = 1 ∧ IsLayer12Like M E ∧
        ∃ env : Fin d → M.Carrier, EnvMatchesExact M E env ∧
          ∀ j : Fin d, M.mem (env j) u := by
  constructor
  · rintro ⟨hS, hmem⟩
    rcases (isEnvOfDepthSem_iff M E d).1 hS with ⟨h1, hL, env, hmatch⟩
    refine ⟨h1, hL, env, hmatch, ?_⟩
    intro j
    exact hmem j (env j) ((hmatch j (env j)).2 ⟨j.isLt, rfl⟩)
  · rintro ⟨h1, hL, env, hmatch, henv⟩
    refine ⟨(isEnvOfDepthSem_iff M E d).2 ⟨h1, hL, env, hmatch⟩, ?_⟩
    intro k z hlook
    rcases (hmatch k z).1 hlook with ⟨hk, rfl⟩
    exact henv ⟨k, hk⟩

/-- Quantifier-lightened reference to a well-scoped term code. -/
def wLngnTermAtF (t d : ChoraTerm) : ChoraFormula :=
  existsF (wLngnTermF (liftTerm 1 t) (liftTerm 1 d) (var 0))

/-- Quantifier-lightened reference to a well-scoped formula code. -/
def wLngnFormAtF (c d : ChoraTerm) : ChoraFormula :=
  existsF (wLngnFormF (liftTerm 1 c) (liftTerm 1 d) (var 0))

/-- Quantifier-lightened reference to a well-scoped formula at successor depth. -/
def wLngnFormSuccAtF (c d : ChoraTerm) : ChoraFormula :=
  existsF (andF (succF (liftTerm 1 d) (var 0))
    (wLngnFormAtF (liftTerm 1 c) (var 0)))

/-- Tagged pair code `1 + pair tag (pair a b)`. -/
def lngnTagPairF (tag : ℕ) (a b res : ChoraTerm) : ChoraFormula :=
  lngnPairCodeF tag a b res

theorem wLngnTermAtF_wellScoped {d : ℕ} {t dt : ChoraTerm}
    (ht : WellScopedChoraTerm d t = true) (hd : WellScopedChoraTerm d dt = true) :
    WellScopedChora d 0 (wLngnTermAtF t dt) = true := by
  unfold wLngnTermAtF
  apply existsF_wellScoped
  exact wLngnTermF_wellScoped (wellScoped_liftTerm 1 ht)
    (wellScoped_liftTerm 1 hd) (wellScoped_var (d := d + 1) (by omega))

theorem wLngnTermAtF_noTr (t d : ChoraTerm) : noTr (wLngnTermAtF t d) = true := by
  simp [wLngnTermAtF, existsF, noTr, wLngnTermF_noTr]

theorem wLngnTermAtF_len_le (t d : ChoraTerm) :
    (wLngnTermAtF t d).len ≤ 1000000000 *
      ((encodeChoraTerm t).length + (encodeChoraTerm d).length) + 10000000000 := by
  have h := wLngnTermF_len_le (liftTerm 1 t) (liftTerm 1 d) (var 0)
  have ht := liftTerm_len_le 1 t
  have hd := liftTerm_len_le 1 d
  have hv := var_len 0
  simp only [wLngnTermAtF, existsF_len]
  omega

/-- Evaluation of the quantifier-lightened well-scoped term wrapper. -/
theorem wLngnTermAtF_eval (M : UniverseModel.{u})
    (trPred : HigherObj M.Carrier → HigherObj M.Carrier → Prop) {d : ℕ}
    (t dt : ChoraTerm) (ht : WellScopedChoraTerm d t = true)
    (hd : WellScopedChoraTerm d dt = true)
    (h : WellScopedChora d 0 (wLngnTermAtF t dt) = true)
    (x : HigherObj M.Carrier) (env : Fin d → HigherObj M.Carrier)
    (cEnv : Fin 0 → MetaClass M.Carrier) :
    ChoraEvalWith M trPred (wLngnTermAtF t dt) h x env cEnv ↔
      ∃ tv dv : ℕ, ChoraEvalTerm M t ht x env = baseObj M (M.natEmbed tv) ∧
        ChoraEvalTerm M dt hd x env = baseObj M (M.natEmbed dv) ∧
          ∃ u : LNGNTerm, WellScopedTerm dv u = true ∧ tv = lngnAstTerm u := by
  unfold wLngnTermAtF at h ⊢
  have hBody := wf_existsF_body h
  rw [existsF_eval_canon M trPred _ h hBody]
  simp only [wLngnTermF_eval M trPred (liftTerm 1 t) (liftTerm 1 dt) (var 0)
    (wellScoped_liftTerm 1 ht) (wellScoped_liftTerm 1 hd)
    (wellScoped_var (d := d + 1) (by omega)) hBody, choraEvalTerm_var_zero]
  constructor
  · rintro ⟨lvObj, tv, dv, lv, htval, hdval, hlval, u, hws, hcode, hlen⟩
    have hlv : lvObj = baseObj M (M.natEmbed lv) := hlval
    have ht' : ChoraEvalTerm M (liftTerm 1 t) (wellScoped_liftTerm 1 ht) x
        (choraPushEnv lvObj env) = baseObj M (M.natEmbed tv) := htval
    have hd' : ChoraEvalTerm M (liftTerm 1 dt) (wellScoped_liftTerm 1 hd) x
        (choraPushEnv lvObj env) = baseObj M (M.natEmbed dv) := hdval
    have htEq := choraEvalTerm_liftTerm_one M t ht x env lvObj
    have hdEq := choraEvalTerm_liftTerm_one M dt hd x env lvObj
    rw [htEq] at ht'
    rw [hdEq] at hd'
    refine ⟨tv, dv, ht', hd', u, hws, hcode⟩
  · rintro ⟨tv, dv, htval, hdval, u, hws, hcode⟩
    refine ⟨baseObj M (M.natEmbed (encodeTerm u).length), tv, dv,
      (encodeTerm u).length, ?_, ?_, rfl, u, hws, hcode, rfl⟩
    · rw [choraEvalTerm_liftTerm_one M t ht x env]
      exact htval
    · rw [choraEvalTerm_liftTerm_one M dt hd x env]
      exact hdval

theorem wLngnFormAtF_wellScoped {d : ℕ} {c dc : ChoraTerm}
    (hc : WellScopedChoraTerm d c = true) (hd : WellScopedChoraTerm d dc = true) :
    WellScopedChora d 0 (wLngnFormAtF c dc) = true := by
  unfold wLngnFormAtF
  apply existsF_wellScoped
  exact wLngnFormF_wellScoped (wellScoped_liftTerm 1 hc)
    (wellScoped_liftTerm 1 hd) (wellScoped_var (d := d + 1) (by omega))

theorem wLngnFormAtF_noTr (c d : ChoraTerm) : noTr (wLngnFormAtF c d) = true := by
  simp [wLngnFormAtF, existsF, noTr, wLngnFormF_noTr]

/-- Length estimate for the quantifier-lightened formula wrapper. -/
theorem wLngnFormAtF_len_le (c d : ChoraTerm) :
    (wLngnFormAtF c d).len ≤ 1000000000 *
      ((encodeChoraTerm c).length + (encodeChoraTerm d).length) + 100000000000 := by
  have h := wLngnFormF_len_le (liftTerm 1 c) (liftTerm 1 d) (var 0)
  have hc := liftTerm_len_le 1 c
  have hd := liftTerm_len_le 1 d
  have hv := var_len 0
  simp only [wLngnFormAtF, existsF_len]
  omega

/-- Evaluation of the quantifier-lightened well-scoped formula wrapper. -/
theorem wLngnFormAtF_eval (M : UniverseModel.{u})
    (trPred : HigherObj M.Carrier → HigherObj M.Carrier → Prop) {d : ℕ}
    (c dc : ChoraTerm) (hc : WellScopedChoraTerm d c = true)
    (hd : WellScopedChoraTerm d dc = true)
    (h : WellScopedChora d 0 (wLngnFormAtF c dc) = true)
    (x : HigherObj M.Carrier) (env : Fin d → HigherObj M.Carrier)
    (cEnv : Fin 0 → MetaClass M.Carrier) :
    ChoraEvalWith M trPred (wLngnFormAtF c dc) h x env cEnv ↔
      ∃ cv dv : ℕ, ChoraEvalTerm M c hc x env = baseObj M (M.natEmbed cv) ∧
        ChoraEvalTerm M dc hd x env = baseObj M (M.natEmbed dv) ∧
          ∃ φ : LNGNFormula, WellScoped dv φ = true ∧ cv = lngnAst φ := by
  unfold wLngnFormAtF at h ⊢
  have hBody := wf_existsF_body h
  rw [existsF_eval_canon M trPred _ h hBody]
  simp only [wLngnFormF_eval M trPred (liftTerm 1 c) (liftTerm 1 dc) (var 0)
    (wellScoped_liftTerm 1 hc) (wellScoped_liftTerm 1 hd)
    (wellScoped_var (d := d + 1) (by omega)) hBody, choraEvalTerm_var_zero]
  constructor
  · rintro ⟨lvObj, cv, dv, lv, hcval, hdval, hlval, φ, hws, hcode, hlen⟩
    have hc' : ChoraEvalTerm M (liftTerm 1 c) (wellScoped_liftTerm 1 hc) x
        (choraPushEnv lvObj env) = baseObj M (M.natEmbed cv) := hcval
    have hd' : ChoraEvalTerm M (liftTerm 1 dc) (wellScoped_liftTerm 1 hd) x
        (choraPushEnv lvObj env) = baseObj M (M.natEmbed dv) := hdval
    rw [choraEvalTerm_liftTerm_one M c hc x env lvObj] at hc'
    rw [choraEvalTerm_liftTerm_one M dc hd x env lvObj] at hd'
    exact ⟨cv, dv, hc', hd', φ, hws, hcode⟩
  · rintro ⟨cv, dv, hcval, hdval, φ, hws, hcode⟩
    refine ⟨baseObj M (M.natEmbed φ.len), cv, dv,
      φ.len, ?_, ?_, rfl, φ, hws, hcode, rfl⟩
    · rw [choraEvalTerm_liftTerm_one M c hc x env]
      exact hcval
    · rw [choraEvalTerm_liftTerm_one M dc hd x env]
      exact hdval

theorem wLngnFormSuccAtF_wellScoped {d : ℕ} {c dc : ChoraTerm}
    (hc : WellScopedChoraTerm d c = true) (hd : WellScopedChoraTerm d dc = true) :
    WellScopedChora d 0 (wLngnFormSuccAtF c dc) = true := by
  unfold wLngnFormSuccAtF
  apply existsF_wellScoped
  apply andF_wellScoped
  · exact succF_wellScoped (wellScoped_liftTerm 1 hd)
      (wellScoped_var (d := d + 1) (by omega))
  · exact wLngnFormAtF_wellScoped (wellScoped_liftTerm 1 hc)
      (wellScoped_var (d := d + 1) (by omega))

theorem wLngnFormSuccAtF_noTr (c d : ChoraTerm) :
    noTr (wLngnFormSuccAtF c d) = true := by
  simp [wLngnFormSuccAtF, existsF, andF, noTr, succF_noTr,
    wLngnFormAtF_noTr]

theorem wLngnFormSuccAtF_len_le (c d : ChoraTerm) :
    (wLngnFormSuccAtF c d).len ≤ 1000000000000 *
      ((encodeChoraTerm c).length + (encodeChoraTerm d).length) + 1000000000000 := by
  have hs := succF_len_le (liftTerm 1 d) (var 0)
  have hw := wLngnFormAtF_len_le (liftTerm 1 c) (var 0)
  have hc := liftTerm_len_le 1 c
  have hd := liftTerm_len_le 1 d
  have hv := var_len 0
  simp only [wLngnFormSuccAtF, existsF_len, andF_len]
  omega

private theorem mem_natEmbed_iff_exists_lt (M : UniverseModel.{u}) (n : ℕ)
    (z : M.Carrier) :
    M.mem z (M.natEmbed n) ↔ ∃ k : ℕ, k < n ∧ z = M.natEmbed k := by
  induction n generalizing z with
  | zero =>
      constructor
      · intro hz
        exact False.elim (M.natEmbed_zero_empty z hz)
      · rintro ⟨k, hk, _hz⟩
        omega
  | succ n ih =>
      rw [M.natEmbed_succ_iff n z]
      constructor
      · rintro (hz | rfl)
        · rcases (ih z).1 hz with ⟨k, hk, hzk⟩
          exact ⟨k, by omega, hzk⟩
        · exact ⟨n, Nat.lt_succ_self n, rfl⟩
      · rintro ⟨k, hk, rfl⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hlt | rfl
        · exact Or.inl ((ih (M.natEmbed k)).2 ⟨k, hlt, rfl⟩)
        · exact Or.inr rfl

private theorem succ_of_base_right (M : UniverseModel.{u}) {k : ℕ}
    {u y : HigherObj M.Carrier}
    (hy : y = baseObj M (M.natEmbed k)) (hu0 : u.1 = 0)
    (hrel : ∀ z : HigherObj M.Carrier,
      higherMem M z y ↔ higherMem M z u ∨ z = u) :
    ∃ j : ℕ, k = j + 1 ∧ u = baseObj M (M.natEmbed j) := by
  have hu_mem : higherMem M u y := (hrel u).2 (Or.inr rfl)
  rw [hy] at hu_mem
  rcases exists_baseObj_of_zero hu0 with ⟨c, rfl⟩
  have hu_mem' : M.mem c (M.natEmbed k) := by
    simpa [baseObj, higherMem_base] using hu_mem
  rcases (mem_natEmbed_iff_exists_lt M k c).1 hu_mem' with ⟨j, hj, rfl⟩
  have hybase : y = baseObj M (M.natEmbed (j + 1)) :=
    succObj_eq_of_base_left M rfl ⟨rfl, by rw [hy]; rfl, hrel⟩
  have hk : k = j + 1 :=
    M.natEmbed_inj (baseObj_injective M (hy.symm.trans hybase))
  exact ⟨j, hk, rfl⟩

/-- Evaluation of the successor-depth formula wrapper. -/
theorem wLngnFormSuccAtF_eval (M : UniverseModel.{u})
    (trPred : HigherObj M.Carrier → HigherObj M.Carrier → Prop) {d : ℕ}
    (c dc : ChoraTerm) (hc : WellScopedChoraTerm d c = true)
    (hd : WellScopedChoraTerm d dc = true)
    (h : WellScopedChora d 0 (wLngnFormSuccAtF c dc) = true)
    (x : HigherObj M.Carrier) (env : Fin d → HigherObj M.Carrier)
    (cEnv : Fin 0 → MetaClass M.Carrier) :
    ChoraEvalWith M trPred (wLngnFormSuccAtF c dc) h x env cEnv ↔
      ∃ cv dv : ℕ, ChoraEvalTerm M c hc x env = baseObj M (M.natEmbed cv) ∧
        ChoraEvalTerm M dc hd x env = baseObj M (M.natEmbed dv) ∧
          ∃ φ : LNGNFormula, WellScoped (dv + 1) φ = true ∧ cv = lngnAst φ := by
  unfold wLngnFormSuccAtF at h ⊢
  have hBody := wf_existsF_body h
  have hSucc := wf_andF_left hBody
  have hW := wf_andF_right hBody
  have hv : WellScopedChoraTerm (d + 1) (var 0) = true :=
    wellScoped_var (d := d + 1) (by omega)
  rw [existsF_eval_canon M trPred _ h hBody]
  constructor
  · rintro ⟨y, hyAnd⟩
    rw [andF_eval_canon M trPred _ _ hBody hSucc hW] at hyAnd
    rcases hyAnd with ⟨hSuccRaw, hWRaw⟩
    rw [succF_eval M trPred (liftTerm 1 dc) (var 0) hSucc
      (wellScoped_liftTerm 1 hd) hv] at hSuccRaw
    rw [wLngnFormAtF_eval M trPred (liftTerm 1 c) (var 0)
      (wellScoped_liftTerm 1 hc) hv hW] at hWRaw
    rcases hWRaw with ⟨cv, dvy, hcRaw, hyval, φ, hws, hcode⟩
    have hc_eval := choraEvalTerm_liftTerm_one M c hc x env y
    have hdc_eval := choraEvalTerm_liftTerm_one M dc hd x env y
    rw [hc_eval] at hcRaw
    have hybase : y = baseObj M (M.natEmbed dvy) := by
      simpa [choraEvalTerm_var_zero] using hyval
    rw [hdc_eval] at hSuccRaw
    rcases exists_baseObj_of_zero hSuccRaw.1 with ⟨uc, huc⟩
    rw [huc] at hSuccRaw
    rcases succ_of_base_right M hybase rfl hSuccRaw.2.2 with ⟨j, hdvj, hucj⟩
    refine ⟨cv, j, hcRaw, ?_, φ, by simpa [hdvj] using hws, hcode⟩
    exact huc.trans hucj
  · rintro ⟨cv, dv, hcval, hdcval, φ, hws, hcode⟩
    let y := baseObj M (M.natEmbed (dv + 1))
    have hc_eval := choraEvalTerm_liftTerm_one M c hc x env y
    have hdc_eval := choraEvalTerm_liftTerm_one M dc hd x env y
    have hSuccEval : ChoraEvalWith M trPred
        (succF (liftTerm 1 dc) (var 0)) hSucc x (choraPushEnv y env) cEnv := by
      rw [succF_eval M trPred (liftTerm 1 dc) (var 0) hSucc
        (wellScoped_liftTerm 1 hd) hv]
      refine ⟨?_, ?_, ?_⟩
      · rw [hdc_eval, hdcval]
        rfl
      · rfl
      · intro z
        rw [hdc_eval, hdcval, choraEvalTerm_var_zero]
        exact succObj_iff_base M dv z
    have hWEval : ChoraEvalWith M trPred
        (wLngnFormAtF (liftTerm 1 c) (var 0)) hW x (choraPushEnv y env) cEnv := by
      rw [wLngnFormAtF_eval M trPred (liftTerm 1 c) (var 0)
        (wellScoped_liftTerm 1 hc) hv hW]
      refine ⟨cv, dv + 1, ?_, ?_, φ, hws, hcode⟩
      · rw [hc_eval]
        exact hcval
      · simp [y, choraEvalTerm_var_zero]
    refine ⟨y, ?_⟩
    rw [andF_eval_canon M trPred _ _ hBody hSucc hW]
    exact ⟨hSuccEval, hWEval⟩

theorem lngnTagPairF_wellScoped {d : ℕ} {tag : ℕ} {a b res : ChoraTerm}
    (ha : WellScopedChoraTerm d a = true) (hb : WellScopedChoraTerm d b = true)
    (hr : WellScopedChoraTerm d res = true) :
    WellScopedChora d 0 (lngnTagPairF tag a b res) = true := by
  unfold lngnTagPairF lngnPairCodeF
  apply existsF_wellScoped
  apply andF_wellScoped
  · exact natPairF_wellScoped (wellScoped_liftTerm 1 ha) (wellScoped_liftTerm 1 hb)
      (wellScoped_var (d := d + 1) (by omega))
  · exact taggedCodeF_wellScoped (wellScoped_var (d := d + 1) (by omega))
      (wellScoped_liftTerm 1 hr)

theorem lngnTagPairF_noTr (tag : ℕ) (a b res : ChoraTerm) :
    noTr (lngnTagPairF tag a b res) = true := by
  simp [lngnTagPairF, lngnPairCodeF, existsF, andF, noTr, natPairF_noTr,
    taggedCodeF_noTr]

theorem lngnTagPairF_len_le (tag : ℕ) (a b res : ChoraTerm) :
    (lngnTagPairF tag a b res).len ≤ 1000000 *
      ((encodeChoraTerm a).length + (encodeChoraTerm b).length +
        (encodeChoraTerm res).length) + 1000 * tag + 20000000 := by
  unfold lngnTagPairF lngnPairCodeF
  have hn := natPairF_len_le (liftTerm 1 a) (liftTerm 1 b) (var 0)
  have ht := taggedCodeF_len_le tag (var 0) (liftTerm 1 res)
  have ha := liftTerm_len_le 1 a
  have hb := liftTerm_len_le 1 b
  have hr := liftTerm_len_le 1 res
  have h0 := var_len 0
  simp only [existsF_len, andF_len]
  omega

/-- Evaluation of the tagged pair code. -/
theorem lngnTagPairF_eval (M : UniverseModel.{u})
    (trPred : HigherObj M.Carrier → HigherObj M.Carrier → Prop) {d : ℕ}
    (tag : ℕ) (a b res : ChoraTerm)
    (ha : WellScopedChoraTerm d a = true) (hb : WellScopedChoraTerm d b = true)
    (hr : WellScopedChoraTerm d res = true)
    (h : WellScopedChora d 0 (lngnTagPairF tag a b res) = true)
    (x : HigherObj M.Carrier) (env : Fin d → HigherObj M.Carrier)
    (cEnv : Fin 0 → MetaClass M.Carrier) :
    ChoraEvalWith M trPred (lngnTagPairF tag a b res) h x env cEnv ↔
      ∃ av bv rv : ℕ,
        ChoraEvalTerm M a ha x env = baseObj M (M.natEmbed av) ∧
        ChoraEvalTerm M b hb x env = baseObj M (M.natEmbed bv) ∧
        ChoraEvalTerm M res hr x env = baseObj M (M.natEmbed rv) ∧
        rv = 1 + Nat.pair tag (Nat.pair av bv) := by
  unfold lngnTagPairF lngnPairCodeF at h ⊢
  have hBody := wf_existsF_body h
  have hNat := wf_andF_left hBody
  have hTag := wf_andF_right hBody
  rw [existsF_eval_canon M trPred _ h hBody]
  simp only [andF_eval_canon M trPred _ _ hBody hNat hTag,
    natPairF_eval M trPred (liftTerm 1 a) (liftTerm 1 b) (var 0)
      (wellScoped_liftTerm 1 ha) (wellScoped_liftTerm 1 hb)
      (wellScoped_var (d := d + 1) (by omega)) hNat,
    taggedCodeF_eval M trPred tag (var 0) (liftTerm 1 res)
      (wellScoped_var (d := d + 1) (by omega)) (wellScoped_liftTerm 1 hr) hTag,
    choraEvalTerm_var_zero, choraEvalTerm_liftTerm_succ,
    choraEvalTerm_liftTerm_zero_auto]
  constructor
  · rintro ⟨pObj, ⟨m, n, q, hae, hbe, hpe, hpq⟩, ⟨pv, rv, hpv, hre, hrv⟩⟩
    have hpe' : pObj = baseObj M (M.natEmbed q) := by
      simpa [choraEvalTerm_var_zero] using hpe
    have hpv' : pv = q := M.natEmbed_inj (baseObj_injective M (hpv.symm.trans hpe'))
    refine ⟨m, n, rv, ?_, ?_, ?_, ?_⟩
    · simpa [choraEvalTerm_liftTerm_succ, choraEvalTerm_liftTerm_zero_auto,
        choraEvalTerm_proof_irrel M d a _ ha] using hae
    · simpa [choraEvalTerm_liftTerm_succ, choraEvalTerm_liftTerm_zero_auto,
        choraEvalTerm_proof_irrel M d b _ hb] using hbe
    · simpa [choraEvalTerm_liftTerm_succ, choraEvalTerm_liftTerm_zero_auto,
        choraEvalTerm_proof_irrel M d res _ hr] using hre
    · simpa [hpv', hpq] using hrv
  · rintro ⟨av, bv, rv, hae, hbe, hre, hrv⟩
    refine ⟨baseObj M (M.natEmbed (Nat.pair av bv)),
      ⟨av, bv, Nat.pair av bv, ?_, ?_, rfl, rfl⟩,
      ⟨Nat.pair av bv, rv, rfl, ?_, ?_⟩⟩
    · simpa [choraEvalTerm_liftTerm_succ, choraEvalTerm_liftTerm_zero_auto,
        choraEvalTerm_proof_irrel M d a _ ha] using hae
    · simpa [choraEvalTerm_liftTerm_succ, choraEvalTerm_liftTerm_zero_auto,
        choraEvalTerm_proof_irrel M d b _ hb] using hbe
    · simpa [choraEvalTerm_liftTerm_succ, choraEvalTerm_liftTerm_zero_auto,
        choraEvalTerm_proof_irrel M d res _ hr] using hre
    · simpa using hrv

end
