/-
Copyright (c) 2026 Project Chora. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Project Chora
-/
module
public import Chora.OrigEnvF
public import Chora.ChoraRelComb

/-!
# Functional total environments

`isTotalEnvInUF` records totality and containment in `u`, but does not force
the lookup relation to be single-valued.  The final predicate below adds that
missing functionality condition.  Extra objects in an environment which are
not Kuratowski pairs (or whose key is not a standard natural) are irrelevant
to the semantic `TotalEnvMatches` relation.
-/
set_option linter.style.longLine false
set_option linter.unusedSimpArgs false
set_option linter.style.multiGoal false
set_option linter.style.numericProjections false
set_option linter.longDeclaration false
set_option maxRecDepth 100000
@[expose] public section

/-- At a fixed index, two base-valued lookups have equal values. -/
noncomputable def envFuncInnerF (E k : ChoraTerm) : ChoraFormula :=
  forallF (forallF
    (impF
      (andF (andF (baseF (var 1)) (baseF (var 0)))
        (andF (envLookupF (liftTerm 2 E) (liftTerm 2 k) (var 1))
          (envLookupF (liftTerm 2 E) (liftTerm 2 k) (var 0))))
      (.e (var 1) (var 0))))

/-- Every natural-number lookup in `E` is single-valued. -/
noncomputable def envFuncF (E : ChoraTerm) : ChoraFormula :=
  forallF (impF (stdNatF (var 0)) (envFuncInnerF (liftTerm 1 E) (var 0)))

/-- A total environment in `u`, with single-valued natural-number lookups. -/
noncomputable def isTotalFuncEnvInUF (u E : ChoraTerm) : ChoraFormula :=
  andF (isTotalEnvInUF u E) (envFuncF E)

/-- Semantic functionality of an environment object. -/
def EnvFuncSem.{u} (M : UniverseModel.{u}) (E : HigherObj M.Carrier) : Prop :=
  ∀ (k : ℕ) (y₁ y₂ : M.Carrier),
    EnvLookupSem M E k y₁ → EnvLookupSem M E k y₂ → y₁ = y₂

/-- Semantic version of `isTotalFuncEnvInUF`. -/
def IsTotalFuncEnvInUSem.{u} (M : UniverseModel.{u})
    (E : HigherObj M.Carrier) (u : M.Carrier) : Prop :=
  IsTotalEnvInUSem M E u ∧ EnvFuncSem M E

theorem envFuncInnerF_wellScoped {d : ℕ} {E k : ChoraTerm}
    (hE : WellScopedChoraTerm d E = true)
    (hk : WellScopedChoraTerm d k = true) :
    WellScopedChora d 0 (envFuncInnerF E k) = true := by
  unfold envFuncInnerF
  apply forallF_wellScoped
  apply forallF_wellScoped
  apply impF_wellScoped
  · apply andF_wellScoped
    · apply andF_wellScoped
      · exact baseF_wellScoped (wellScoped_var (d := d + 2) (k := 1) (by omega))
      · exact baseF_wellScoped (wellScoped_var (d := d + 2) (by omega))
    · apply andF_wellScoped
      · exact envLookupF_wellScoped (wellScoped_liftTerm 2 hE)
          (wellScoped_liftTerm 2 hk)
          (wellScoped_var (d := d + 2) (k := 1) (by omega))
      · exact envLookupF_wellScoped (wellScoped_liftTerm 2 hE)
          (wellScoped_liftTerm 2 hk)
          (wellScoped_var (d := d + 2) (by omega))
  · exact eqF_wellScoped (wellScoped_var (d := d + 2) (k := 1) (by omega))
      (wellScoped_var (d := d + 2) (by omega))

theorem envFuncF_wellScoped {d : ℕ} {E : ChoraTerm}
    (hE : WellScopedChoraTerm d E = true) :
    WellScopedChora d 0 (envFuncF E) = true := by
  unfold envFuncF
  apply forallF_wellScoped
  apply impF_wellScoped
  · exact stdNatF_wellScoped (wellScoped_var (d := d + 1) (by omega))
  · exact envFuncInnerF_wellScoped (wellScoped_liftTerm 1 hE)
      (wellScoped_var (d := d + 1) (by omega))

theorem envFuncInnerF_noTr (E k : ChoraTerm) :
    noTr (envFuncInnerF E k) = true := by
  unfold envFuncInnerF
  simp [forallF, impF, andF, noTr, baseF_noTr, envLookupF_noTr]

theorem envFuncF_noTr (E : ChoraTerm) : noTr (envFuncF E) = true := by
  unfold envFuncF
  simp [forallF, impF, noTr, stdNatF_noTr, envFuncInnerF_noTr]

theorem isTotalFuncEnvInUF_wellScoped {d : ℕ} {u E : ChoraTerm}
    (hu : WellScopedChoraTerm d u = true)
    (hE : WellScopedChoraTerm d E = true) :
    WellScopedChora d 0 (isTotalFuncEnvInUF u E) = true := by
  unfold isTotalFuncEnvInUF
  exact andF_wellScoped (isTotalEnvInUF_wellScoped hu hE)
    (envFuncF_wellScoped hE)

theorem isTotalFuncEnvInUF_noTr (u E : ChoraTerm) :
    noTr (isTotalFuncEnvInUF u E) = true := by
  unfold isTotalFuncEnvInUF
  simp [andF, noTr, isTotalEnvInUF_noTr, envFuncF_noTr]

private theorem envFuncInnerF_len_le_gen (E k : ChoraTerm) (b b' l l' e : ℕ)
    (hb : (baseF (var 1)).len ≤ b)
    (hb' : (baseF (var 0)).len ≤ b')
    (hl : (envLookupF (liftTerm 2 E) (liftTerm 2 k) (var 1)).len ≤ l)
    (hl' : (envLookupF (liftTerm 2 E) (liftTerm 2 k) (var 0)).len ≤ l')
    (he : (ChoraFormula.e (var 1) (var 0)).len ≤ e) :
    (envFuncInnerF E k).len ≤ b + b' + l + l' + e + 20 := by
  unfold envFuncInnerF
  simp only [forallF_len, impF_len, andF_len]
  omega

theorem envFuncInnerF_len_le (E k : ChoraTerm) :
    (envFuncInnerF E k).len ≤
      300000000 * ((encodeChoraTerm E).length + (encodeChoraTerm k).length) +
        10000000000 := by
  let S := (encodeChoraTerm E).length + (encodeChoraTerm k).length
  have hb : (baseF (var 1)).len ≤ 200 := by
    have h := baseF_len_le (var 1)
    rw [var_len 1] at h
    omega
  have hb' : (baseF (var 0)).len ≤ 200 := by
    have h := baseF_len_le (var 0)
    rw [var_len 0] at h
    omega
  have hl : (envLookupF (liftTerm 2 E) (liftTerm 2 k) (var 1)).len ≤
      100000000 * (S + 10) := by
    have h := envLookupF_len_le (liftTerm 2 E) (liftTerm 2 k) (var 1)
    have hE := liftTerm_len_le 2 E
    have hk := liftTerm_len_le 2 k
    have h1 := var_len 1
    omega
  have hl' : (envLookupF (liftTerm 2 E) (liftTerm 2 k) (var 0)).len ≤
      100000000 * (S + 10) := by
    have h := envLookupF_len_le (liftTerm 2 E) (liftTerm 2 k) (var 0)
    have hE := liftTerm_len_le 2 E
    have hk := liftTerm_len_le 2 k
    have h0 := var_len 0
    omega
  have he : (ChoraFormula.e (var 1) (var 0)).len ≤ 20 := by
    rw [eqF_len, var_len 1, var_len 0]
    omega
  have h := envFuncInnerF_len_le_gen E k 200 200
    (100000000 * (S + 10)) (100000000 * (S + 10)) 20 hb hb' hl hl' he
  simp only [S] at h
  linarith

private theorem envFuncF_len_le_gen (E : ChoraTerm) (s i : ℕ)
    (hs : (stdNatF (var 0)).len ≤ s)
    (hi : (envFuncInnerF (liftTerm 1 E) (var 0)).len ≤ i) :
    (envFuncF E).len ≤ s + i + 20 := by
  unfold envFuncF
  simp only [forallF_len, impF_len]
  omega

theorem envFuncF_len_le (E : ChoraTerm) :
    (envFuncF E).len ≤ 300000000 * (encodeChoraTerm E).length + 72000000000 := by
  have hs : (stdNatF (var 0)).len ≤ 1000000 := by
    have h := stdNatF_len_le (var 0)
    rw [var_len 0] at h
    omega
  have hi : (envFuncInnerF (liftTerm 1 E) (var 0)).len ≤
      300000000 * (encodeChoraTerm E).length + 71000000000 := by
    have h := envFuncInnerF_len_le (liftTerm 1 E) (var 0)
    have hE := liftTerm_len_le 1 E
    have h0 := var_len 0
    omega
  have h := envFuncF_len_le_gen E 1000000
    (300000000 * (encodeChoraTerm E).length + 71000000000) hs hi
  linarith

theorem isTotalFuncEnvInUF_len_le (u E : ChoraTerm) :
    (isTotalFuncEnvInUF u E).len ≤
      400000000 * ((encodeChoraTerm u).length + (encodeChoraTerm E).length) +
        100000000000 := by
  unfold isTotalFuncEnvInUF
  have h1 := isTotalEnvInUF_len_le u E
  have h2 := envFuncF_len_le E
  simp only [andF_len]
  linarith


theorem isTotalFuncEnvInUSem_iff.{u} (M : UniverseModel.{u})
    (E : HigherObj M.Carrier) (u : M.Carrier) :
    IsTotalFuncEnvInUSem M E u ↔
      E.1 = 1 ∧ IsLayer12Like M E ∧
        ∃ env : ℕ → M.Carrier,
          TotalEnvMatches M E env ∧ (∀ k : ℕ, M.mem (env k) u) := by
  constructor
  · rintro ⟨hT, hfun⟩
    rcases hT with ⟨hblock, hlayer, htot, hin⟩
    let env : ℕ → M.Carrier := totalEnvOf M E
    have henv : ∀ k, EnvLookupSem M E k (env k) := by
      intro k
      unfold env totalEnvOf
      rw [dite_eq_left (htot k)]
      exact WellFounded.min_mem (WellOrderingRel.isWellOrder (α := M.Carrier)).wf
        { y : M.Carrier | EnvLookupSem M E k y } (htot k)
    have hmem : ∀ k, M.mem (env k) u := fun k => hin k _ (henv k)
    refine ⟨hblock, hlayer, env, ?_, hmem⟩
    refine ⟨hblock, hlayer, ?_⟩
    intro k z
    constructor
    · intro hz
      exact hfun k z (env k) hz (henv k)
    · rintro rfl
      exact henv k
  · rintro ⟨hblock, hlayer, env, hTE, hmem⟩
    have hTE' := hTE
    rcases hTE with ⟨_, _, hlook⟩
    refine ⟨⟨hblock, hlayer, ?_, ?_⟩, ?_⟩
    · intro k
      exact ⟨env k, (hlook k (env k)).2 rfl⟩
    · intro k y hy
      rw [(hlook k y).1 hy]
      exact hmem k
    · intro k y₁ y₂ hy1 hy2
      exact ((hlook k y₁).1 hy1).trans ((hlook k y₂).1 hy2).symm
