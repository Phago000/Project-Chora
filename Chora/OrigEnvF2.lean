/-
Copyright (c) 2026 Project Chora. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Project Chora
-/
module
public import Chora.OrigEnvF
/-!
# Point updates of total environments

`envUpdateBodyF` is the zero-quantifier leaf expressing the point update of an
environment at the two bound variables `k` (variable 1) and `z` (variable 0);
`envUpdateF` binds them and adds the new pair `⟨i, y⟩`.  The semantic relation
`EnvUpdateSem` is characterized by `envUpdateF_eval`, and is compatible with
`TotalEnvMatches` and `totalEnvObj`.
-/
set_option linter.style.longLine false
set_option linter.unusedSimpArgs false
set_option linter.style.multiGoal false
set_option linter.style.numericProjections false
set_option linter.longDeclaration false
@[expose] public section
def envUpdateBodyF (E i y E' : ChoraTerm) : ChoraFormula :=
  andF (impF (.e (var 1) (liftTerm 2 i))
          (impF (envLookupF (liftTerm 2 E') (var 1) (var 0)) (.e (var 0) (liftTerm 2 y))))
    (andF (impF (notF (.e (var 1) (liftTerm 2 i)))
          (impF (envLookupF (liftTerm 2 E') (var 1) (var 0)) (envLookupF (liftTerm 2 E) (var 1) (var 0))))
          (impF (notF (.e (var 1) (liftTerm 2 i)))
          (impF (envLookupF (liftTerm 2 E) (var 1) (var 0)) (envLookupF (liftTerm 2 E') (var 1) (var 0)))))

def envUpdateF (E i y E' : ChoraTerm) : ChoraFormula :=
  andF (envLookupF E' i y)
    (forallF (forallF (impF (andF (stdNatF (var 1)) (baseF (var 0)))
      (envUpdateBodyF E i y E'))))

def EnvUpdateSem.{u} (M : UniverseModel.{u}) (E : HigherObj M.Carrier) (i : ℕ) (y : M.Carrier)
    (E' : HigherObj M.Carrier) : Prop :=
  ∀ (k : ℕ) (z : M.Carrier),
    EnvLookupSem M E' k z ↔ (k = i ∧ z = y) ∨ (k ≠ i ∧ EnvLookupSem M E k z)

theorem envUpdateBodyF_wellScoped {d : ℕ} {E i y E' : ChoraTerm}
    (hE : WellScopedChoraTerm d E = true) (hi : WellScopedChoraTerm d i = true)
    (hy : WellScopedChoraTerm d y = true) (hE' : WellScopedChoraTerm d E' = true) :
    WellScopedChora (d + 2) 0 (envUpdateBodyF E i y E') = true := by
  unfold envUpdateBodyF
  apply andF_wellScoped
  · apply impF_wellScoped
    · exact eqF_wellScoped (wellScoped_var (d := d + 2) (k := 1) (by omega))
        (wellScoped_liftTerm 2 hi)
    · apply impF_wellScoped
      · exact envLookupF_wellScoped (wellScoped_liftTerm 2 hE')
          (wellScoped_var (d := d + 2) (k := 1) (by omega))
          (wellScoped_var (d := d + 2) (by omega))
      · exact eqF_wellScoped (wellScoped_var (d := d + 2) (by omega))
          (wellScoped_liftTerm 2 hy)
  apply andF_wellScoped
  · apply impF_wellScoped
    · exact notF_wellScoped (eqF_wellScoped (wellScoped_var (d := d + 2) (k := 1) (by omega))
        (wellScoped_liftTerm 2 hi))
    · apply impF_wellScoped
      · exact envLookupF_wellScoped (wellScoped_liftTerm 2 hE')
          (wellScoped_var (d := d + 2) (k := 1) (by omega))
          (wellScoped_var (d := d + 2) (by omega))
      · exact envLookupF_wellScoped (wellScoped_liftTerm 2 hE)
          (wellScoped_var (d := d + 2) (k := 1) (by omega))
          (wellScoped_var (d := d + 2) (by omega))
  · apply impF_wellScoped
    · exact notF_wellScoped (eqF_wellScoped (wellScoped_var (d := d + 2) (k := 1) (by omega))
        (wellScoped_liftTerm 2 hi))
    · apply impF_wellScoped
      · exact envLookupF_wellScoped (wellScoped_liftTerm 2 hE)
          (wellScoped_var (d := d + 2) (k := 1) (by omega))
          (wellScoped_var (d := d + 2) (by omega))
      · exact envLookupF_wellScoped (wellScoped_liftTerm 2 hE')
          (wellScoped_var (d := d + 2) (k := 1) (by omega))
          (wellScoped_var (d := d + 2) (by omega))

theorem envUpdateF_wellScoped {d : ℕ} {E i y E' : ChoraTerm}
    (hE : WellScopedChoraTerm d E = true) (hi : WellScopedChoraTerm d i = true)
    (hy : WellScopedChoraTerm d y = true) (hE' : WellScopedChoraTerm d E' = true) :
    WellScopedChora d 0 (envUpdateF E i y E') = true := by
  unfold envUpdateF
  apply andF_wellScoped
  · exact envLookupF_wellScoped hE' hi hy
  · apply forallF_wellScoped
    apply forallF_wellScoped
    apply impF_wellScoped
    · exact andF_wellScoped
        (stdNatF_wellScoped (wellScoped_var (d := d + 2) (k := 1) (by omega)))
        (baseF_wellScoped (wellScoped_var (d := d + 2) (by omega)))
    · exact envUpdateBodyF_wellScoped hE hi hy hE'

theorem envUpdateBodyF_eval.{u} (M : UniverseModel.{u})
    (trPred : HigherObj M.Carrier → HigherObj M.Carrier → Prop) {d : ℕ}
    (E i y E' : ChoraTerm) (hE : WellScopedChoraTerm d E = true)
    (hi : WellScopedChoraTerm d i = true) (hy : WellScopedChoraTerm d y = true)
    (hE' : WellScopedChoraTerm d E' = true)
    (h : WellScopedChora (d + 2) 0 (envUpdateBodyF E i y E') = true)
    (x : HigherObj M.Carrier) (env : Fin d → HigherObj M.Carrier)
    (cEnv : Fin 0 → MetaClass M.Carrier) (y1 z0 : HigherObj M.Carrier) :
    ChoraEvalWith M trPred (envUpdateBodyF E i y E') h x
        (choraPushEnv z0 (choraPushEnv y1 env)) cEnv ↔
      ((y1 = ChoraEvalTerm M i hi x env) →
        ((∃ z : M.Carrier, z0 = baseObj M z ∧
          (∃ k : ℕ, y1 = baseObj M (M.natEmbed k) ∧
            EnvLookupSem M (ChoraEvalTerm M E' hE' x env) k z)) →
        z0 = ChoraEvalTerm M y hy x env)) ∧
        ((y1 ≠ ChoraEvalTerm M i hi x env) → (((∃ z : M.Carrier, z0 = baseObj M z ∧
          (∃ k : ℕ, y1 = baseObj M (M.natEmbed k) ∧
            EnvLookupSem M (ChoraEvalTerm M E' hE' x env) k z))) →
          ((∃ z : M.Carrier, z0 = baseObj M z ∧
            (∃ k : ℕ, y1 = baseObj M (M.natEmbed k) ∧
              EnvLookupSem M (ChoraEvalTerm M E hE x env) k z))))) ∧
        ((y1 ≠ ChoraEvalTerm M i hi x env) → (((∃ z : M.Carrier, z0 = baseObj M z ∧
          (∃ k : ℕ, y1 = baseObj M (M.natEmbed k) ∧
            EnvLookupSem M (ChoraEvalTerm M E hE x env) k z))) →
          ((∃ z : M.Carrier, z0 = baseObj M z ∧
            (∃ k : ℕ, y1 = baseObj M (M.natEmbed k) ∧
              EnvLookupSem M (ChoraEvalTerm M E' hE' x env) k z))))) := by
  unfold envUpdateBodyF at h ⊢
  have h1 := wf_andF_left h
  have h2 := wf_andF_right h
  have h2a := wf_andF_left h2
  have h2b := wf_andF_right h2
  have h2b1 := wf_andF_left h2b
  have h2b2 := wf_andF_right h2b
  have h1a := wf_impF_left h1
  have h1b := wf_impF_right h1
  have h1b1 := wf_impF_left h1b
  have h1b2 := wf_impF_right h1b
  have h2aa := wf_impF_left h2a
  have h2ab := wf_impF_right h2a
  have h2ba := wf_impF_left h2b
  have h2bb := wf_impF_right h2b
  have l1 : WellScopedChora (d + 2) 0
      (envLookupF (liftTerm 2 E') (var 1) (var 0)) = true :=
    envLookupF_wellScoped (wellScoped_liftTerm 2 hE')
      (wellScoped_var (d := d + 2) (k := 1) (by omega))
      (wellScoped_var (d := d + 2) (by omega))
  have l2 : WellScopedChora (d + 2) 0
      (envLookupF (liftTerm 2 E) (var 1) (var 0)) = true :=
    envLookupF_wellScoped (wellScoped_liftTerm 2 hE)
      (wellScoped_var (d := d + 2) (k := 1) (by omega))
      (wellScoped_var (d := d + 2) (by omega))
  rw [andF_eval_canon M trPred _ _ h h1 h2]
  simp only [andF_eval_canon M trPred _ _ h2 h2a h2b,
    impF_eval_canon M trPred _ _ h1 h1a h1b,
    impF_eval_canon M trPred _ _ h2a h2aa h2ab,
    impF_eval_canon M trPred _ _ h2b h2ba h2bb,
    impF_eval_canon M trPred _ _ h1b h1b1 h1b2,
    impF_eval_canon M trPred _ _ h1b1 (wf_impF_left h1b1) (wf_impF_right h1b1),
    envLookupF_eval M trPred (liftTerm 2 E') (var 1) (var 0) (wellScoped_liftTerm 2 hE')
      (wellScoped_var (d := d + 2) (k := 1) (by omega))
      (wellScoped_var (d := d + 2) (by omega)) l1,
    envLookupF_eval M trPred (liftTerm 2 E) (var 1) (var 0) (wellScoped_liftTerm 2 hE)
      (wellScoped_var (d := d + 2) (k := 1) (by omega))
      (wellScoped_var (d := d + 2) (by omega)) l2,
    notF_eval_canon M trPred (ChoraFormula.e (var 1) (liftTerm 2 i)) h2aa h1a,
    notF_eval_canon M trPred (ChoraFormula.e (var 1) (liftTerm 2 i)) h2ba h1a,
    impF_eval_canon M trPred _ _ h2ab (wf_impF_left h2ab) (wf_impF_right h2ab),
    impF_eval_canon M trPred _ _ h2bb (wf_impF_left h2bb) (wf_impF_right h2bb),
    choraEvalTerm_var_zero, choraEvalTerm_var_succ_auto,
    choraEvalTerm_liftTerm_succ, choraEvalTerm_liftTerm_zero_auto,
    choraEvalTerm_proof_irrel M d E _ hE, choraEvalTerm_proof_irrel M d E' _ hE',
    choraEvalTerm_proof_irrel M d i _ hi, choraEvalTerm_proof_irrel M d y _ hy,
    ChoraEvalWith]
  constructor
  · rintro ⟨h1p, h2p, h3p⟩
    refine ⟨?_, ?_, ?_⟩
    · intro heq hl
      rcases hl with ⟨z, hz0, k, hy1, hlook⟩
      exact h1p heq ⟨k, z, hy1, hz0, hlook⟩
    · intro hne h
      rcases h with ⟨z, hz0, k, hy1, hlook⟩
      rcases h2p hne ⟨k, z, hy1, hz0, hlook⟩ with ⟨kv, yv, hyk, hzv, hlook'⟩
      exact ⟨yv, hzv, kv, hyk, hlook'⟩
    · intro hne h
      rcases h with ⟨z, hz0, k, hy1, hlook⟩
      rcases h3p hne ⟨k, z, hy1, hz0, hlook⟩ with ⟨kv, yv, hyk, hzv, hlook'⟩
      exact ⟨yv, hzv, kv, hyk, hlook'⟩
  · rintro ⟨h1r, h2r, h3r⟩
    refine ⟨?_, ?_, ?_⟩
    · intro heq hl
      rcases hl with ⟨kv, yv, hy1, hz0, hlook⟩
      exact h1r heq ⟨yv, hz0, kv, hy1, hlook⟩
    · intro hne h
      rcases h with ⟨kv, yv, hy1, hz0, hlook⟩
      rcases h2r hne ⟨yv, hz0, kv, hy1, hlook⟩ with ⟨z, hz0', k, hy1', hlook'⟩
      exact ⟨k, z, hy1', hz0', hlook'⟩
    · intro hne h
      rcases h with ⟨kv, yv, hy1, hz0, hlook⟩
      rcases h3r hne ⟨yv, hz0, kv, hy1, hlook⟩ with ⟨z, hz0', k, hy1', hlook'⟩
      exact ⟨k, z, hy1', hz0', hlook'⟩

theorem envUpdateF_eval.{u} (M : UniverseModel.{u})
    (trPred : HigherObj M.Carrier → HigherObj M.Carrier → Prop) {d : ℕ}
    (E i y E' : ChoraTerm) (hE : WellScopedChoraTerm d E = true)
    (hi : WellScopedChoraTerm d i = true) (hy : WellScopedChoraTerm d y = true)
    (hE' : WellScopedChoraTerm d E' = true)
    (h : WellScopedChora d 0 (envUpdateF E i y E') = true)
    (x : HigherObj M.Carrier) (env : Fin d → HigherObj M.Carrier)
    (cEnv : Fin 0 → MetaClass M.Carrier) :
    ChoraEvalWith M trPred (envUpdateF E i y E') h x env cEnv ↔
      ∃ (iv : ℕ) (yv : M.Carrier),
        ChoraEvalTerm M i hi x env = baseObj M (M.natEmbed iv) ∧
        ChoraEvalTerm M y hy x env = baseObj M yv ∧
        EnvUpdateSem M (ChoraEvalTerm M E hE x env) iv yv
          (ChoraEvalTerm M E' hE' x env) := by
  unfold envUpdateF at h ⊢
  have h1 := wf_andF_left h
  have hr := wf_andF_right h
  have hFor1 := wf_forallF_body hr
  have hFor2 := wf_forallF_body hFor1
  have himp := wf_impF_left hFor2
  have hbody := wf_impF_right hFor2
  have hAnt1 := wf_andF_left himp
  have hAnt2 := wf_andF_right himp
  have w1 := envLookupF_wellScoped (d := d) hE' hi hy
  have wb := envUpdateBodyF_wellScoped (d := d) hE hi hy hE'
  rw [andF_eval_canon M trPred _ _ h h1 hr]
  simp only [envLookupF_eval M trPred E' i y hE' hi hy w1,
    forallF_eval_canon M trPred _ hr hFor1,
    forallF_eval_canon M trPred _ hFor1 hFor2,
    impF_eval_canon M trPred _ _ hFor2 himp hbody,
    andF_eval_canon M trPred _ _ himp hAnt1 hAnt2,
    stdNatF_eval M trPred (var 1) hAnt1 (wellScoped_var (d := d + 2) (k := 1) (by omega)),
    baseF_eval M trPred (var 0) hAnt2 (wellScoped_var (d := d + 2) (by omega)),
    envUpdateBodyF_eval M trPred E i y E' hE hi hy hE' wb x env cEnv,
    choraEvalTerm_var_zero, choraEvalTerm_var_succ_auto]
  constructor
  · rintro ⟨⟨iv, yv, hI, hY, hlook⟩, H⟩
    refine ⟨iv, yv, hI, hY, ?_⟩
    intro k z
    constructor
    · intro hz
      have hb := H (baseObj M (M.natEmbed k)) (baseObj M z) ⟨⟨k, rfl⟩, rfl⟩
      rcases hb with ⟨h1, h2, h3⟩
      by_cases hki : k = iv
      · subst hki
        have heq : baseObj M (M.natEmbed k) = ChoraEvalTerm M i hi x env := hI.symm
        have hzY := h1 heq ⟨z, rfl, k, rfl, hz⟩
        exact Or.inl ⟨rfl, baseObj_injective M (hzY.trans hY)⟩
      · have hne : baseObj M (M.natEmbed k) ≠ ChoraEvalTerm M i hi x env := by
          intro h
          exact hki (M.natEmbed_inj (baseObj_injective M (h.trans hI)))
        rcases h2 hne ⟨z, rfl, k, rfl, hz⟩ with ⟨z', hz', k', hyk', hlook'⟩
        have hk : k = k' := M.natEmbed_inj (baseObj_injective M hyk')
        have hz' : z = z' := baseObj_injective M hz'
        rw [← hk, ← hz'] at hlook'
        exact Or.inr ⟨hki, hlook'⟩
    · rintro (⟨hkiv, hzy⟩ | ⟨hkne, hzE⟩)
      · subst hkiv
        subst hzy
        exact hlook
      · have hb := H (baseObj M (M.natEmbed k)) (baseObj M z) ⟨⟨k, rfl⟩, rfl⟩
        rcases hb with ⟨h1, h2, h3⟩
        have hne : baseObj M (M.natEmbed k) ≠ ChoraEvalTerm M i hi x env := by
          intro h
          exact hkne (M.natEmbed_inj (baseObj_injective M (h.trans hI)))
        rcases h3 hne ⟨z, rfl, k, rfl, hzE⟩ with ⟨z', hz', k', hyk', hlook'⟩
        have hk : k = k' := M.natEmbed_inj (baseObj_injective M hyk')
        have hz' : z = z' := baseObj_injective M hz'
        rw [← hk, ← hz'] at hlook'
        exact hlook'
  · rintro ⟨iv, yv, hI, hY, hU⟩
    refine ⟨⟨iv, yv, hI, hY, ?_⟩, ?_⟩
    · exact (hU iv yv).2 (Or.inl ⟨rfl, rfl⟩)
    · intro y1 y2 hstd
      rcases hstd with ⟨⟨k, hy1⟩, hz0⟩
      rcases exists_baseObj_of_zero hz0 with ⟨z, rfl⟩
      rw [hy1]
      refine ⟨?_, ?_, ?_⟩
      · intro heq hl
        rcases hl with ⟨z', hz', k', hyk', hlook'⟩
        have hk : k = k' := M.natEmbed_inj (baseObj_injective M hyk')
        have hzz : z = z' := baseObj_injective M hz'
        rw [← hk, ← hzz] at hlook'
        have hkiv : k = iv := M.natEmbed_inj (baseObj_injective M (heq.trans hI))
        rw [hkiv] at hlook'
        have hzy : z = yv := by
          rcases (hU iv z).1 hlook' with ⟨_, hzy⟩ | ⟨hne, _⟩
          · exact hzy
          · exact absurd rfl hne
        rw [hzy, ← hY]
      · intro hne hl
        rcases hl with ⟨z', hz', k', hyk', hlook'⟩
        have hk : k = k' := M.natEmbed_inj (baseObj_injective M hyk')
        have hzz : z = z' := baseObj_injective M hz'
        rw [← hk, ← hzz] at hlook'
        have hkne : k ≠ iv := by
          intro hki; apply hne; rw [hki, hI]
        refine ⟨z, rfl, k, rfl, ?_⟩
        rcases (hU k z).1 hlook' with ⟨hki, _⟩ | ⟨_, hlookE⟩
        · exact absurd hki hkne
        · exact hlookE
      · intro hne hl
        rcases hl with ⟨z', hz', k', hyk', hlook'⟩
        have hk : k = k' := M.natEmbed_inj (baseObj_injective M hyk')
        have hzz : z = z' := baseObj_injective M hz'
        rw [← hk, ← hzz] at hlook'
        have hkne : k ≠ iv := by
          intro hki; apply hne; rw [hki, hI]
        refine ⟨z, rfl, k, rfl, ?_⟩
        exact (hU k z).2 (Or.inr ⟨hkne, hlook'⟩)
theorem envUpdateBodyF_noTr (E i y E' : ChoraTerm) :
    noTr (envUpdateBodyF E i y E') = true := by
  simp [envUpdateBodyF, impF, notF, andF, noTr, envLookupF_noTr]

theorem envUpdateBodyF_len_le (E i y E' : ChoraTerm) :
    (envUpdateBodyF E i y E').len ≤ 1000000 *
      ((encodeChoraTerm E).length + (encodeChoraTerm i).length +
        (encodeChoraTerm y).length + (encodeChoraTerm E').length) + 1000000000 := by
  have hlE := envLookupF_len_le (liftTerm 2 E) (var 1) (var 0)
  have hlE' := envLookupF_len_le (liftTerm 2 E') (var 1) (var 0)
  have hE := liftTerm_len_le 2 E
  have hE' := liftTerm_len_le 2 E'
  have hi := liftTerm_len_le 2 i
  have hy := liftTerm_len_le 2 y
  have h0 := var_len 0
  have h1 := var_len 1
  have he1 := eqF_len (var 1) (liftTerm 2 i)
  have he2 := eqF_len (var 0) (liftTerm 2 y)
  simp only [envUpdateBodyF, andF_len, impF_len, notF_len]
  omega

theorem envUpdateF_noTr (E i y E' : ChoraTerm) : noTr (envUpdateF E i y E') = true := by
  simp [envUpdateF, andF, forallF, impF, noTr, envLookupF_noTr, stdNatF_noTr,
    baseF_noTr, envUpdateBodyF_noTr]

theorem envUpdateF_len_le (E i y E' : ChoraTerm) :
    (envUpdateF E i y E').len ≤ 10000000 *
      ((encodeChoraTerm E).length + (encodeChoraTerm i).length +
        (encodeChoraTerm y).length + (encodeChoraTerm E').length) + 10000000000 := by
  have hl := envLookupF_len_le E' i y
  have hb := envUpdateBodyF_len_le E i y E'
  have hstd := stdNatF_len_le (var 1)
  have hbase := baseF_len_le (var 0)
  have h0 := var_len 0
  have h1 := var_len 1
  simp only [envUpdateF, andF_len, forallF_len, impF_len]
  omega

theorem envUpdateSem_matches.{u} {M : UniverseModel.{u}} {E E' : HigherObj M.Carrier}
    {env : ℕ → M.Carrier} {i : ℕ} {y : M.Carrier}
    (hE : TotalEnvMatches M E env) (h1 : E'.1 = 1) (hL : IsLayer12Like M E')
    (hU : EnvUpdateSem M E i y E') :
    TotalEnvMatches M E' (Function.update env i y) := by
  refine ⟨h1, hL, ?_⟩
  intro k z
  rw [hU k z]
  constructor
  · rintro (⟨rfl, rfl⟩ | ⟨hk, hlook⟩)
    · simp
    · have hz : z = env k := (hE.2.2 k z).1 hlook
      rw [hz]
      simp [Function.update, hk]
  · intro hz
    by_cases hki : k = i
    · subst hki
      left
      exact ⟨rfl, by simpa using hz⟩
    · right
      refine ⟨hki, ?_⟩
      have hzk : z = env k := by simpa [Function.update, hki] using hz
      rw [hzk]
      exact (hE.2.2 k (env k)).2 rfl

theorem envUpdateSem_totalEnvObj.{u} (M : UniverseModel.{u}) (env : ℕ → M.Carrier)
    (i : ℕ) (y : M.Carrier) :
    EnvUpdateSem M (totalEnvObj M env) i y (totalEnvObj M (Function.update env i y)) := by
  intro k z
  have h1 := (totalEnvMatches_totalEnvObj M env).2.2 k z
  have h2 := (totalEnvMatches_totalEnvObj M (Function.update env i y)).2.2 k z
  rw [h1, h2]
  by_cases hki : k = i
  · subst hki
    simp [Function.update]
  · simp [Function.update, hki]

theorem totalEnvMatches_isTotalEnvInUSem.{u} {M : UniverseModel.{u}} {E : HigherObj M.Carrier}
    {env : ℕ → M.Carrier} {u : M.Carrier} (hE : TotalEnvMatches M E env)
    (hu : ∀ k : ℕ, M.mem (env k) u) : IsTotalEnvInUSem M E u := by
  refine ⟨hE.1, hE.2.1, fun k => ⟨env k, (hE.2.2 k (env k)).2 rfl⟩, ?_⟩
  intro k y hlook
  have hy : y = env k := (hE.2.2 k y).1 hlook
  rw [hy]
  exact hu k
