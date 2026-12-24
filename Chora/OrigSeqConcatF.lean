/-
Copyright (c) 2026 Project Chora. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Project Chora
-/
module

public import Chora.OrigSeqF

/-!
# Concatenation of original sequence codes

The concatenation formula is assembled from ordinary top-level Chora formulas.
Its semantic characterization is the actual append law for `origEncode`.
-/
set_option linter.style.longLine false
set_option linter.unusedSimpArgs false
set_option linter.style.multiGoal false
set_option linter.style.numericProjections false
set_option linter.longDeclaration false

@[expose] public section

@[irreducible] noncomputable def origSeqElemBox.{u} (c k v : ChoraTerm) : ChoraFormula :=
  origSeqElemR.{u}.form c k v

@[irreducible] noncomputable def origSeqValidBox.{u} (c h : ChoraTerm) : ChoraFormula :=
  origSeqValidR.{u}.form c h

private theorem origSeqFormulaEvalEq (M : UniverseModel.{u})
    (trPred : HigherObj M.Carrier → HigherObj M.Carrier → Prop)
    {d cd : ℕ} {φ ψ : ChoraFormula} (hEq : φ = ψ)
    (hφ : WellScopedChora d cd φ = true)
    (hψ : WellScopedChora d cd ψ = true)
    (x : HigherObj M.Carrier) (env : Fin d → HigherObj M.Carrier)
    (cEnv : Fin cd → MetaClass M.Carrier) :
    ChoraEvalWith M trPred φ hφ x env cEnv ↔
      ChoraEvalWith M trPred ψ hψ x env cEnv := by
  cases hEq
  exact Iff.rfl

private theorem origSeqElemBox_ws {d : ℕ} {c k v : ChoraTerm}
    (hc : WellScopedChoraTerm d c = true)
    (hk : WellScopedChoraTerm d k = true)
    (hv : WellScopedChoraTerm d v = true) :
    WellScopedChora d 0 (origSeqElemBox.{u} c k v) = true := by
  have hEq : origSeqElemBox.{u} c k v = origSeqElemR.{u}.form c k v := by
    unfold origSeqElemBox
    rfl
  rw [hEq]
  exact origSeqElemR.{u}.ws hc hk hv

private theorem origSeqValidBox_ws {d : ℕ} {c hTerm : ChoraTerm}
    (hc : WellScopedChoraTerm d c = true)
    (hh : WellScopedChoraTerm d hTerm = true) :
    WellScopedChora d 0 (origSeqValidBox.{u} c hTerm) = true := by
  have hEq : origSeqValidBox.{u} c hTerm = origSeqValidR.{u}.form c hTerm := by
    unfold origSeqValidBox
    rfl
  rw [hEq]
  exact origSeqValidR.{u}.ws hc hh

private theorem origSeqElemBox_noTr (c k v : ChoraTerm) :
    noTr (origSeqElemBox.{u} c k v) = true := by
  have hEq : origSeqElemBox.{u} c k v = origSeqElemR.{u}.form c k v := by
    unfold origSeqElemBox
    rfl
  rw [hEq]
  exact origSeqElemR.{u}.noTr c k v

private theorem origSeqValidBox_noTr (c h : ChoraTerm) :
    noTr (origSeqValidBox.{u} c h) = true := by
  have hEq : origSeqValidBox.{u} c h = origSeqValidR.{u}.form c h := by
    unfold origSeqValidBox
    rfl
  rw [hEq]
  exact origSeqValidR.{u}.noTr c h

noncomputable def origSeqAgreeAtF.{u} (c₁ c₂ k₁ k₂ : ChoraTerm) : ChoraFormula :=
  existsF (andF (stdNatF (var 0))
    (andF
      (origSeqElemBox.{u} (liftTerm 1 c₁) (liftTerm 1 k₁) (var 0))
      (origSeqElemBox.{u} (liftTerm 1 c₂) (liftTerm 1 k₂) (var 0))))

noncomputable def origSeqAgreeLeftF.{u} (c₁ c h₁ : ChoraTerm) : ChoraFormula :=
  forallF (impF
    (andF (stdNatF (var 0)) (natLtF (var 0) (liftTerm 1 h₁)))
    (origSeqAgreeAtF.{u} (liftTerm 1 c₁) (liftTerm 1 c) (var 0) (var 0)))

noncomputable def origSeqAgreeRightF.{u} (c₂ c h₁ h₂ : ChoraTerm) : ChoraFormula :=
  forallF (forallF (impF
    (andF (stdNatF (var 1))
      (andF (natLtF (var 1) (liftTerm 2 h₂))
        (addF (liftTerm 2 h₁) (var 1) (var 0))))
    (origSeqAgreeAtF.{u} (liftTerm 2 c₂) (liftTerm 2 c) (var 1) (var 0))))

noncomputable def origSeqConcatBodyF.{u} (c₁ c₂ c h₁ h₂ h : ChoraTerm) : ChoraFormula :=
  andF (origSeqValidBox.{u} c₁ h₁)
    (andF (origSeqValidBox.{u} c₂ h₂)
      (andF (addF h₁ h₂ h)
        (andF (origSeqValidBox.{u} c h)
          (andF (origSeqAgreeLeftF.{u} c₁ c h₁)
            (origSeqAgreeRightF.{u} c₂ c h₁ h₂)))))

noncomputable def origSeqConcatInnerF.{u} (c₁ c₂ c h₁ h₂ : ChoraTerm) : ChoraFormula :=
  existsF (andF (stdNatF (var 0))
    (origSeqConcatBodyF.{u} (liftTerm 1 c₁) (liftTerm 1 c₂) (liftTerm 1 c)
      (liftTerm 1 h₁) (liftTerm 1 h₂) (var 0)))

noncomputable def origSeqConcatF.{u} (c₁ c₂ c : ChoraTerm) : ChoraFormula :=
  existsF (andF (stdNatF (var 0))
    (existsF (andF (stdNatF (var 0))
      (origSeqConcatInnerF.{u} (liftTerm 2 c₁) (liftTerm 2 c₂) (liftTerm 2 c)
        (var 1) (var 0)))))

theorem origSeqAgreeAtF_wellScoped {d : ℕ} {c₁ c₂ k₁ k₂ : ChoraTerm}
    (hc₁ : WellScopedChoraTerm d c₁ = true)
    (hc₂ : WellScopedChoraTerm d c₂ = true)
    (hk₁ : WellScopedChoraTerm d k₁ = true)
    (hk₂ : WellScopedChoraTerm d k₂ = true) :
    WellScopedChora d 0 (origSeqAgreeAtF.{u} c₁ c₂ k₁ k₂) = true := by
  unfold origSeqAgreeAtF
  apply existsF_wellScoped
  apply andF_wellScoped
  · exact stdNatF_wellScoped (wellScoped_var (d := d + 1) (by omega))
  apply andF_wellScoped
  · exact origSeqElemBox_ws (wellScoped_liftTerm 1 hc₁)
      (wellScoped_liftTerm 1 hk₁) (wellScoped_var (d := d + 1) (by omega))
  · exact origSeqElemBox_ws (wellScoped_liftTerm 1 hc₂)
      (wellScoped_liftTerm 1 hk₂) (wellScoped_var (d := d + 1) (by omega))

theorem origSeqAgreeLeftF_wellScoped {d : ℕ} {c₁ c h₁ : ChoraTerm}
    (hc₁ : WellScopedChoraTerm d c₁ = true)
    (hc : WellScopedChoraTerm d c = true)
    (hh₁ : WellScopedChoraTerm d h₁ = true) :
    WellScopedChora d 0 (origSeqAgreeLeftF.{u} c₁ c h₁) = true := by
  unfold origSeqAgreeLeftF
  apply forallF_wellScoped
  apply impF_wellScoped
  · exact andF_wellScoped
      (stdNatF_wellScoped (wellScoped_var (d := d + 1) (by omega)))
      (natLtF_wellScoped (wellScoped_var (d := d + 1) (by omega))
        (wellScoped_liftTerm 1 hh₁))
  · exact origSeqAgreeAtF_wellScoped
      (wellScoped_liftTerm 1 hc₁) (wellScoped_liftTerm 1 hc)
      (wellScoped_var (d := d + 1) (by omega))
      (wellScoped_var (d := d + 1) (by omega))

theorem origSeqAgreeRightF_wellScoped {d : ℕ} {c₂ c h₁ h₂ : ChoraTerm}
    (hc₂ : WellScopedChoraTerm d c₂ = true)
    (hc : WellScopedChoraTerm d c = true)
    (hh₁ : WellScopedChoraTerm d h₁ = true)
    (hh₂ : WellScopedChoraTerm d h₂ = true) :
    WellScopedChora d 0 (origSeqAgreeRightF.{u} c₂ c h₁ h₂) = true := by
  unfold origSeqAgreeRightF
  apply forallF_wellScoped
  apply forallF_wellScoped
  apply impF_wellScoped
  · apply andF_wellScoped
    · exact stdNatF_wellScoped
        (wellScoped_var (d := d + 2) (k := 1) (by omega))
    apply andF_wellScoped
    · exact natLtF_wellScoped
        (wellScoped_var (d := d + 2) (k := 1) (by omega))
        (wellScoped_liftTerm 2 hh₂)
    · exact addF_wellScoped (wellScoped_liftTerm 2 hh₁)
        (wellScoped_var (d := d + 2) (k := 1) (by omega))
        (wellScoped_var (d := d + 2) (by omega))
  · exact origSeqAgreeAtF_wellScoped
      (wellScoped_liftTerm 2 hc₂) (wellScoped_liftTerm 2 hc)
      (wellScoped_var (d := d + 2) (k := 1) (by omega))
      (wellScoped_var (d := d + 2) (by omega))

theorem origSeqConcatBodyF_wellScoped {d : ℕ} {c₁ c₂ c h₁ h₂ h : ChoraTerm}
    (hc₁ : WellScopedChoraTerm d c₁ = true)
    (hc₂ : WellScopedChoraTerm d c₂ = true)
    (hc : WellScopedChoraTerm d c = true)
    (hh₁ : WellScopedChoraTerm d h₁ = true)
    (hh₂ : WellScopedChoraTerm d h₂ = true)
    (hh : WellScopedChoraTerm d h = true) :
    WellScopedChora d 0 (origSeqConcatBodyF.{u} c₁ c₂ c h₁ h₂ h) = true := by
  unfold origSeqConcatBodyF
  apply andF_wellScoped
  · exact origSeqValidBox_ws hc₁ hh₁
  apply andF_wellScoped
  · exact origSeqValidBox_ws hc₂ hh₂
  apply andF_wellScoped
  · exact addF_wellScoped hh₁ hh₂ hh
  apply andF_wellScoped
  · exact origSeqValidBox_ws hc hh
  apply andF_wellScoped
  · exact origSeqAgreeLeftF_wellScoped hc₁ hc hh₁
  · exact origSeqAgreeRightF_wellScoped hc₂ hc hh₁ hh₂

theorem origSeqConcatInnerF_wellScoped {d : ℕ} {c₁ c₂ c h₁ h₂ : ChoraTerm}
    (hc₁ : WellScopedChoraTerm d c₁ = true)
    (hc₂ : WellScopedChoraTerm d c₂ = true)
    (hc : WellScopedChoraTerm d c = true)
    (hh₁ : WellScopedChoraTerm d h₁ = true)
    (hh₂ : WellScopedChoraTerm d h₂ = true) :
    WellScopedChora d 0 (origSeqConcatInnerF.{u} c₁ c₂ c h₁ h₂) = true := by
  unfold origSeqConcatInnerF
  apply existsF_wellScoped
  apply andF_wellScoped
  · exact stdNatF_wellScoped (wellScoped_var (d := d + 1) (by omega))
  · exact origSeqConcatBodyF_wellScoped
      (wellScoped_liftTerm 1 hc₁) (wellScoped_liftTerm 1 hc₂)
      (wellScoped_liftTerm 1 hc) (wellScoped_liftTerm 1 hh₁)
      (wellScoped_liftTerm 1 hh₂)
      (wellScoped_var (d := d + 1) (by omega))

theorem origSeqConcatF_wellScoped {d : ℕ} {c₁ c₂ c : ChoraTerm}
    (hc₁ : WellScopedChoraTerm d c₁ = true)
    (hc₂ : WellScopedChoraTerm d c₂ = true)
    (hc : WellScopedChoraTerm d c = true) :
    WellScopedChora d 0 (origSeqConcatF.{u} c₁ c₂ c) = true := by
  unfold origSeqConcatF
  apply existsF_wellScoped
  apply andF_wellScoped
  · exact stdNatF_wellScoped (wellScoped_var (d := d + 1) (by omega))
  apply existsF_wellScoped
  apply andF_wellScoped
  · exact stdNatF_wellScoped
      (wellScoped_var (d := d + 2) (by omega))
  · exact origSeqConcatInnerF_wellScoped
      (wellScoped_liftTerm 2 hc₁) (wellScoped_liftTerm 2 hc₂)
      (wellScoped_liftTerm 2 hc)
      (wellScoped_var (d := d + 2) (k := 1) (by omega))
      (wellScoped_var (d := d + 2) (by omega))

theorem origSeqAgreeAtF_noTr (c₁ c₂ k₁ k₂ : ChoraTerm) :
    noTr (origSeqAgreeAtF.{u} c₁ c₂ k₁ k₂) = true := by
  unfold origSeqAgreeAtF
  apply existsF_noTr
  apply andF_noTr
  · exact stdNatF_noTr (var 0)
  apply andF_noTr
  · exact origSeqElemBox_noTr _ _ _
  · exact origSeqElemBox_noTr _ _ _

theorem origSeqAgreeLeftF_noTr (c₁ c h₁ : ChoraTerm) :
    noTr (origSeqAgreeLeftF.{u} c₁ c h₁) = true := by
  unfold origSeqAgreeLeftF
  apply forallF_noTr
  apply impF_noTr
  · exact andF_noTr (stdNatF_noTr (var 0))
      (natLtF_noTr (var 0) (liftTerm 1 h₁))
  · exact origSeqAgreeAtF_noTr _ _ _ _

theorem origSeqAgreeRightF_noTr (c₂ c h₁ h₂ : ChoraTerm) :
    noTr (origSeqAgreeRightF.{u} c₂ c h₁ h₂) = true := by
  unfold origSeqAgreeRightF
  apply forallF_noTr
  apply forallF_noTr
  apply impF_noTr
  · apply andF_noTr
    · exact stdNatF_noTr (var 1)
    apply andF_noTr
    · exact natLtF_noTr (var 1) (liftTerm 2 h₂)
    · exact addF_noTr _ _ _
  · exact origSeqAgreeAtF_noTr _ _ _ _

theorem origSeqConcatBodyF_noTr (c₁ c₂ c h₁ h₂ h : ChoraTerm) :
    noTr (origSeqConcatBodyF.{u} c₁ c₂ c h₁ h₂ h) = true := by
  unfold origSeqConcatBodyF
  apply andF_noTr
  · exact origSeqValidBox_noTr _ _
  apply andF_noTr
  · exact origSeqValidBox_noTr _ _
  apply andF_noTr
  · exact addF_noTr _ _ _
  apply andF_noTr
  · exact origSeqValidBox_noTr _ _
  apply andF_noTr
  · exact origSeqAgreeLeftF_noTr _ _ _
  · exact origSeqAgreeRightF_noTr _ _ _ _

theorem origSeqConcatInnerF_noTr (c₁ c₂ c h₁ h₂ : ChoraTerm) :
    noTr (origSeqConcatInnerF.{u} c₁ c₂ c h₁ h₂) = true := by
  unfold origSeqConcatInnerF
  apply existsF_noTr
  apply andF_noTr
  · exact stdNatF_noTr (var 0)
  · exact origSeqConcatBodyF_noTr _ _ _ _ _ _

theorem origSeqConcatF_noTr (c₁ c₂ c : ChoraTerm) :
    noTr (origSeqConcatF.{u} c₁ c₂ c) = true := by
  unfold origSeqConcatF
  apply existsF_noTr
  apply andF_noTr
  · exact stdNatF_noTr (var 0)
  apply existsF_noTr
  apply andF_noTr
  · exact stdNatF_noTr (var 0)
  · exact origSeqConcatInnerF_noTr _ _ _ _ _

private theorem origSeqEvalLiftOne (M : UniverseModel.{u}) {d : ℕ}
    (t : ChoraTerm) (h : WellScopedChoraTerm (d + 1) (liftTerm 1 t) = true)
    (y a : HigherObj M.Carrier) (env : Fin d → HigherObj M.Carrier)
    (ht : WellScopedChoraTerm d t = true) :
    ChoraEvalTerm M (liftTerm 1 t) h a (choraPushEnv y env) =
      ChoraEvalTerm M t ht a env := by
  have hz := choraEvalTerm_liftTerm_succ M 0 t y a env h
  have h0 := wellScoped_of_liftTerm_succ (d := d) 0 h
  rw [hz, choraEvalTerm_liftTerm_zero_auto M t h0 a env]

private theorem origSeqEvalLiftTwo (M : UniverseModel.{u}) {d : ℕ}
    (t : ChoraTerm) (h : WellScopedChoraTerm (d + 2) (liftTerm 2 t) = true)
    (y₂ y₁ a : HigherObj M.Carrier) (env : Fin d → HigherObj M.Carrier)
    (ht : WellScopedChoraTerm d t = true) :
    ChoraEvalTerm M (liftTerm 2 t) h a (choraPushEnv y₂ (choraPushEnv y₁ env)) =
      ChoraEvalTerm M t ht a env := by
  rw [choraEvalTerm_liftTerm_succ M 1 t y₂ a (choraPushEnv y₁ env) h]
  exact origSeqEvalLiftOne M t (wellScoped_of_liftTerm_succ (d := d + 1) 1 h)
    y₁ a env ht

private theorem origSeqEvalVarOne (M : UniverseModel.{u}) {d : ℕ}
    (y₂ y₁ a : HigherObj M.Carrier) (env : Fin d → HigherObj M.Carrier)
    (h : WellScopedChoraTerm (d + 2) (var 1) = true) :
    ChoraEvalTerm M (var 1) h a (choraPushEnv y₂ (choraPushEnv y₁ env)) = y₁ := by
  rw [choraEvalTerm_var_succ_auto M y₂ a (choraPushEnv y₁ env) h]
  exact choraEvalTerm_var_zero M y₁ a env _

private theorem origSeqNatWitness (M : UniverseModel.{u})
    (trPred : HigherObj M.Carrier → HigherObj M.Carrier → Prop) {d : ℕ}
    (y a : HigherObj M.Carrier) (env : Fin d → HigherObj M.Carrier)
    (hStd : WellScopedChora (d + 1) 0 (stdNatF (var 0)) = true)
    (hy : ChoraEvalWith M trPred (stdNatF (var 0)) hStd a
      (choraPushEnv y env) (Fin.elim0 : Fin 0 → MetaClass M.Carrier)) :
    ∃ k : ℕ, y = baseObj M (M.natEmbed k) := by
  have hvar : WellScopedChoraTerm (d + 1) (var 0) = true :=
    wellScoped_var (d := d + 1) (by omega)
  rw [stdNatF_eval M trPred (var 0) hStd hvar a _ Fin.elim0] at hy
  rcases hy with ⟨k, hk⟩
  rw [choraEvalTerm_var_zero M y a env hvar] at hk
  exact ⟨k, hk⟩

private theorem origSeqElem_eval_box (M : UniverseModel.{u})
    (trPred : HigherObj M.Carrier → HigherObj M.Carrier → Prop)
    {d cd : ℕ} (c k v : ChoraTerm)
    (hc : WellScopedChoraTerm d c = true)
    (hk : WellScopedChoraTerm d k = true)
    (hv : WellScopedChoraTerm d v = true)
    (h : WellScopedChora d cd (origSeqElemBox.{u} c k v) = true)
    (x : HigherObj M.Carrier) (env : Fin d → HigherObj M.Carrier)
    (cEnv : Fin cd → MetaClass M.Carrier)
    (nc nk nv : ℕ)
    (hce : ChoraEvalTerm M c hc x env = baseObj M (M.natEmbed nc))
    (hke : ChoraEvalTerm M k hk x env = baseObj M (M.natEmbed nk))
    (hve : ChoraEvalTerm M v hv x env = baseObj M (M.natEmbed nv)) :
    ChoraEvalWith M trPred (origSeqElemBox.{u} c k v) h x env cEnv ↔
      nv = (nc + 1).factorization (nthPrime (nk + 1)) := by
  have hEq : origSeqElemBox.{u} c k v = origSeqElemR.{u}.form c k v := by
    unfold origSeqElemBox
    rfl
  have hForm : WellScopedChora d cd (origSeqElemR.{u}.form c k v) = true := by
    rw [← hEq]
    exact h
  exact (origSeqFormulaEvalEq M trPred hEq h hForm x env cEnv).trans
    (origSeqElemR.{u}.eval_cd M trPred c k v hc hk hv x env cEnv nc nk nv
      hce hke hve)

private theorem origSeqValid_eval_box (M : UniverseModel.{u})
    (trPred : HigherObj M.Carrier → HigherObj M.Carrier → Prop)
    {d cd : ℕ} (c hTerm : ChoraTerm)
    (hc : WellScopedChoraTerm d c = true)
    (hh : WellScopedChoraTerm d hTerm = true)
    (h : WellScopedChora d cd (origSeqValidBox.{u} c hTerm) = true)
    (x : HigherObj M.Carrier) (env : Fin d → HigherObj M.Carrier)
    (cEnv : Fin cd → MetaClass M.Carrier)
    (nc nh : ℕ)
    (hce : ChoraEvalTerm M c hc x env = baseObj M (M.natEmbed nc))
    (hhe : ChoraEvalTerm M hTerm hh x env = baseObj M (M.natEmbed nh)) :
    ChoraEvalWith M trPred (origSeqValidBox.{u} c hTerm) h x env cEnv ↔
      ∃ a : List ℕ, a.length = nh ∧ nc = origEncode a := by
  have hEq : origSeqValidBox.{u} c hTerm = origSeqValidR.{u}.form c hTerm := by
    unfold origSeqValidBox
    rfl
  have hForm : WellScopedChora d cd (origSeqValidR.{u}.form c hTerm) = true := by
    rw [← hEq]
    exact h
  exact (origSeqFormulaEvalEq M trPred hEq h hForm x env cEnv).trans
    (origSeqValidR.{u}.eval_cd M trPred c hTerm hc hh x env cEnv nc nh hce hhe)

private theorem origSeqThreeAddLe {a b c d e f : ℕ}
    (h1 : a ≤ b) (h2 : c ≤ d) (h3 : e ≤ f) : a + c + e ≤ b + d + f :=
  Nat.add_le_add (Nat.add_le_add h1 h2) h3

private theorem origSeqAddLeConst {a b c : ℕ} (h : a ≤ b) : a + c ≤ b + c := by
  omega

private theorem origSeqAgreeAtF_len_le (c₁ c₂ k₁ k₂ : ChoraTerm) :
    (origSeqAgreeAtF.{u} c₁ c₂ k₁ k₂).len ≤
      2 * (origSeqElemR.{u}.C * (
          ((encodeChoraTerm c₁).length + (encodeChoraTerm c₂).length +
            (encodeChoraTerm k₁).length + (encodeChoraTerm k₂).length) + 4)) +
        (2 * origSeqElemR.{u}.K + 10000) := by
  have helem : ∀ c k v : ChoraTerm,
      (origSeqElemBox.{u} c k v).len ≤
        origSeqElemR.{u}.C * ((encodeChoraTerm c).length +
          (encodeChoraTerm k).length + (encodeChoraTerm v).length) +
        origSeqElemR.{u}.K := by
    intro c k v
    have hEq : origSeqElemBox.{u} c k v = origSeqElemR.{u}.form c k v := by
      unfold origSeqElemBox
      rfl
    rw [hEq]
    exact origSeqElemR.{u}.len c k v
  suffices H : ∀ C K : ℕ,
      (∀ c k v : ChoraTerm, (origSeqElemBox.{u} c k v).len ≤
        C * ((encodeChoraTerm c).length + (encodeChoraTerm k).length +
          (encodeChoraTerm v).length) + K) →
      (origSeqAgreeAtF.{u} c₁ c₂ k₁ k₂).len ≤
        2 * (C * (((encodeChoraTerm c₁).length + (encodeChoraTerm c₂).length +
          (encodeChoraTerm k₁).length + (encodeChoraTerm k₂).length) + 4)) +
        (2 * K + 10000) by
    exact H origSeqElemR.{u}.C origSeqElemR.{u}.K helem
  intro C K helem
  set S : ℕ := (encodeChoraTerm c₁).length + (encodeChoraTerm c₂).length +
    (encodeChoraTerm k₁).length + (encodeChoraTerm k₂).length
  have hstd := stdNatF_len_le (var 0)
  have he1_0 := helem (liftTerm 1 c₁) (liftTerm 1 k₁) (var 0)
  have he2_0 := helem (liftTerm 1 c₂) (liftTerm 1 k₂) (var 0)
  have hc1 := liftTerm_len_le 1 c₁
  have hc2 := liftTerm_len_le 1 c₂
  have hk1 := liftTerm_len_le 1 k₁
  have hk2 := liftTerm_len_le 1 k₂
  rw [var_len 0] at hstd
  have hS1 : (encodeChoraTerm (liftTerm 1 c₁)).length +
      (encodeChoraTerm (liftTerm 1 k₁)).length + (encodeChoraTerm (var 0)).length ≤ S + 4 := by
    rw [var_len 0]
    dsimp [S]
    omega
  have hS2 : (encodeChoraTerm (liftTerm 1 c₂)).length +
      (encodeChoraTerm (liftTerm 1 k₂)).length + (encodeChoraTerm (var 0)).length ≤ S + 4 := by
    rw [var_len 0]
    dsimp [S]
    omega
  have hm1 := Nat.mul_le_mul_left C hS1
  have hm2 := Nat.mul_le_mul_left C hS2
  have he1 := le_trans he1_0 (Nat.add_le_add_right hm1 K)
  have he2 := le_trans he2_0 (Nat.add_le_add_right hm2 K)
  unfold origSeqAgreeAtF
  rw [existsF_len, andF_len, andF_len]
  omega

private theorem origSeqAgreeLeftF_len_le (c₁ c h₁ : ChoraTerm) :
    (origSeqAgreeLeftF.{u} c₁ c h₁).len ≤
      2 * (origSeqElemR.{u}.C *
        (((encodeChoraTerm c₁).length + (encodeChoraTerm c).length +
          (encodeChoraTerm h₁).length) + 32)) +
        (2 * origSeqElemR.{u}.K + 20000) +
        ((encodeChoraTerm c₁).length + (encodeChoraTerm c).length +
          (encodeChoraTerm h₁).length) := by
  set S : ℕ := (encodeChoraTerm c₁).length + (encodeChoraTerm c).length +
    (encodeChoraTerm h₁).length
  have hAt := origSeqAgreeAtF_len_le (liftTerm 1 c₁) (liftTerm 1 c) (var 0) (var 0)
  have hc1 := liftTerm_len_le 1 c₁
  have hc := liftTerm_len_le 1 c
  have hh1 := liftTerm_len_le 1 h₁
  have hSat : (encodeChoraTerm (liftTerm 1 c₁)).length +
      (encodeChoraTerm (liftTerm 1 c)).length + (encodeChoraTerm (var 0)).length +
      (encodeChoraTerm (var 0)).length + 4 ≤ S + 32 := by
    rw [var_len 0]
    dsimp [S]
    omega
  have hAtMul : 2 * (origSeqElemR.{u}.C *
      ((encodeChoraTerm (liftTerm 1 c₁)).length +
        (encodeChoraTerm (liftTerm 1 c)).length +
        (encodeChoraTerm (var 0)).length +
        (encodeChoraTerm (var 0)).length + 4)) ≤
      2 * (origSeqElemR.{u}.C * (S + 32)) :=
    Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left origSeqElemR.{u}.C hSat)
  have hstd := stdNatF_len_le (var 0)
  have hnat := natLtF_len (var 0) (liftTerm 1 h₁)
  have hnat' : (natLtF (var 0) (liftTerm 1 h₁)).len ≤ S + 10 := by
    rw [var_len 0] at hnat
    dsimp [S]
    omega
  rw [var_len 0] at hstd
  unfold origSeqAgreeLeftF
  rw [forallF_len, impF_len, andF_len]
  omega

private theorem origSeqAgreeRightF_len_le (c₂ c h₁ h₂ : ChoraTerm) :
    (origSeqAgreeRightF.{u} c₂ c h₁ h₂).len ≤
      2 * (origSeqElemR.{u}.C *
        (((encodeChoraTerm c₂).length + (encodeChoraTerm c).length +
          (encodeChoraTerm h₁).length + (encodeChoraTerm h₂).length) + 32)) +
        (2 * origSeqElemR.{u}.K + 100000) +
        400 * ((encodeChoraTerm c₂).length + (encodeChoraTerm c).length +
          (encodeChoraTerm h₁).length + (encodeChoraTerm h₂).length) := by
  set S : ℕ := (encodeChoraTerm c₂).length + (encodeChoraTerm c).length +
    (encodeChoraTerm h₁).length + (encodeChoraTerm h₂).length
  have hAt := origSeqAgreeAtF_len_le (liftTerm 2 c₂) (liftTerm 2 c)
    (var 1) (var 0)
  have hc₂ := liftTerm_len_le 2 c₂
  have hc := liftTerm_len_le 2 c
  have hh₁ := liftTerm_len_le 2 h₁
  have hh₂ := liftTerm_len_le 2 h₂
  have hSat : (encodeChoraTerm (liftTerm 2 c₂)).length +
      (encodeChoraTerm (liftTerm 2 c)).length + (encodeChoraTerm (var 1)).length +
      (encodeChoraTerm (var 0)).length + 4 ≤ S + 32 := by
    rw [var_len 1, var_len 0]
    dsimp [S]
    omega
  have hAtMul : 2 * (origSeqElemR.{u}.C *
      ((encodeChoraTerm (liftTerm 2 c₂)).length +
        (encodeChoraTerm (liftTerm 2 c)).length +
        (encodeChoraTerm (var 1)).length +
        (encodeChoraTerm (var 0)).length + 4)) ≤
      2 * (origSeqElemR.{u}.C * (S + 32)) :=
    Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left origSeqElemR.{u}.C hSat)
  have hstd := stdNatF_len_le (var 1)
  have hlt := natLtF_len (var 1) (liftTerm 2 h₂)
  have hadd := addF_len_le (liftTerm 2 h₁) (var 1) (var 0)
  rw [var_len 1] at hstd hlt hadd
  rw [var_len 0] at hadd
  have hlt' : (natLtF (var 1) (liftTerm 2 h₂)).len ≤ S + 20 := by
    dsimp [S]
    omega
  have hadd' : (addF (liftTerm 2 h₁) (var 1) (var 0)).len ≤ 400 * S + 40000 := by
    dsimp [S]
    omega
  unfold origSeqAgreeRightF
  rw [forallF_len, forallF_len, impF_len, andF_len, andF_len]
  omega

private theorem origSeqValidBox_len_le (c h : ChoraTerm) :
    (origSeqValidBox.{u} c h).len ≤
      origSeqValidR.{u}.C * ((encodeChoraTerm c).length + (encodeChoraTerm h).length) +
        origSeqValidR.{u}.K := by
  have hEq : origSeqValidBox.{u} c h = origSeqValidR.{u}.form c h := by
    unfold origSeqValidBox
    rfl
  rw [hEq]
  exact origSeqValidR.{u}.len c h

private theorem origSeqConcatBodyF_len_le (c₁ c₂ c h₁ h₂ hTerm : ChoraTerm) :
    (origSeqConcatBodyF.{u} c₁ c₂ c h₁ h₂ hTerm).len ≤
      2 * (2 * (origSeqElemR.{u}.C *
          (((encodeChoraTerm c₁).length + (encodeChoraTerm c₂).length +
            (encodeChoraTerm c).length + (encodeChoraTerm h₁).length +
            (encodeChoraTerm h₂).length + (encodeChoraTerm hTerm).length) + 32)) +
        (2 * origSeqElemR.{u}.K + 20000) +
        ((encodeChoraTerm c₁).length + (encodeChoraTerm c₂).length +
          (encodeChoraTerm c).length + (encodeChoraTerm h₁).length +
          (encodeChoraTerm h₂).length + (encodeChoraTerm hTerm).length)) +
      3 * (origSeqValidR.{u}.C *
          (((encodeChoraTerm c₁).length + (encodeChoraTerm c₂).length +
            (encodeChoraTerm c).length + (encodeChoraTerm h₁).length +
            (encodeChoraTerm h₂).length + (encodeChoraTerm hTerm).length) + 64) +
        origSeqValidR.{u}.K + 10000) +
      2000 * ((encodeChoraTerm c₁).length + (encodeChoraTerm c₂).length +
        (encodeChoraTerm c).length + (encodeChoraTerm h₁).length +
        (encodeChoraTerm h₂).length + (encodeChoraTerm hTerm).length) +
      140000 := by
  set S : ℕ := (encodeChoraTerm c₁).length + (encodeChoraTerm c₂).length +
    (encodeChoraTerm c).length + (encodeChoraTerm h₁).length +
    (encodeChoraTerm h₂).length + (encodeChoraTerm hTerm).length
  have hL := origSeqAgreeLeftF_len_le c₁ c h₁
  have hL' : (origSeqAgreeLeftF.{u} c₁ c h₁).len ≤
      2 * (origSeqElemR.{u}.C * (S + 32)) +
        (2 * origSeqElemR.{u}.K + 20000) + S := by
    have hS : (encodeChoraTerm c₁).length + (encodeChoraTerm c).length +
        (encodeChoraTerm h₁).length ≤ S := by
      dsimp [S]
      omega
    have hS32 : ((encodeChoraTerm c₁).length + (encodeChoraTerm c).length +
        (encodeChoraTerm h₁).length) + 32 ≤ S + 32 := by omega
    have hm := Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left origSeqElemR.{u}.C hS32)
    exact le_trans hL (Nat.add_le_add (Nat.add_le_add hm (Nat.le_refl _)) hS)
  have hR := origSeqAgreeRightF_len_le c₂ c h₁ h₂
  have hR'' : (origSeqAgreeRightF.{u} c₂ c h₁ h₂).len ≤
      2 * (origSeqElemR.{u}.C * (S + 32)) +
        (2 * origSeqElemR.{u}.K + 100000) + 400 * S := by
    have hS : (encodeChoraTerm c₂).length + (encodeChoraTerm c).length +
        (encodeChoraTerm h₁).length + (encodeChoraTerm h₂).length ≤ S := by
      dsimp [S]
      omega
    have hS32 : ((encodeChoraTerm c₂).length + (encodeChoraTerm c).length +
        (encodeChoraTerm h₁).length + (encodeChoraTerm h₂).length) + 32 ≤ S + 32 := by
      omega
    have hm := Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left origSeqElemR.{u}.C hS32)
    have hlin : 400 * ((encodeChoraTerm c₂).length + (encodeChoraTerm c).length +
        (encodeChoraTerm h₁).length + (encodeChoraTerm h₂).length) ≤ 400 * S :=
      Nat.mul_le_mul_left 400 hS
    exact le_trans hR (Nat.add_le_add (Nat.add_le_add hm (Nat.le_refl _)) hlin)
  have hV1 := origSeqValidBox_len_le c₁ h₁
  have hV2 := origSeqValidBox_len_le c₂ h₂
  have hVc := origSeqValidBox_len_le c hTerm
  have hV1' : (origSeqValidBox.{u} c₁ h₁).len ≤
      origSeqValidR.{u}.C * (S + 64) + origSeqValidR.{u}.K + 10000 := by
    have hS : (encodeChoraTerm c₁).length + (encodeChoraTerm h₁).length ≤ S + 64 := by
      dsimp [S]
      omega
    have hm := Nat.mul_le_mul_left origSeqValidR.{u}.C hS
    exact le_trans hV1 (Nat.le_trans (Nat.add_le_add_right hm _) (Nat.le_add_right _ 10000))
  have hV2' : (origSeqValidBox.{u} c₂ h₂).len ≤
      origSeqValidR.{u}.C * (S + 64) + origSeqValidR.{u}.K + 10000 := by
    have hS : (encodeChoraTerm c₂).length + (encodeChoraTerm h₂).length ≤ S + 64 := by
      dsimp [S]
      omega
    have hm := Nat.mul_le_mul_left origSeqValidR.{u}.C hS
    exact le_trans hV2 (Nat.le_trans (Nat.add_le_add_right hm _) (Nat.le_add_right _ 10000))
  have hVc' : (origSeqValidBox.{u} c hTerm).len ≤
      origSeqValidR.{u}.C * (S + 64) + origSeqValidR.{u}.K + 10000 := by
    have hS : (encodeChoraTerm c).length + (encodeChoraTerm hTerm).length ≤ S + 64 := by
      dsimp [S]
      omega
    have hm := Nat.mul_le_mul_left origSeqValidR.{u}.C hS
    exact le_trans hVc (Nat.le_trans (Nat.add_le_add_right hm _) (Nat.le_add_right _ 10000))
  have hAdd := addF_len_le h₁ h₂ hTerm
  have hAdd' : (addF h₁ h₂ hTerm).len ≤ 400 * S + 40000 := by
    dsimp [S]
    omega
  unfold origSeqConcatBodyF
  rw [andF_len, andF_len, andF_len, andF_len, andF_len]
  omega

theorem origSeqConcatF_len_le (c₁ c₂ c : ChoraTerm) :
    (origSeqConcatF.{u} c₁ c₂ c).len ≤
      2 * (2 * (origSeqElemR.{u}.C *
          (((encodeChoraTerm c₁).length + (encodeChoraTerm c₂).length +
            (encodeChoraTerm c).length) + 128 + 32)) +
        (2 * origSeqElemR.{u}.K + 20000) +
        (((encodeChoraTerm c₁).length + (encodeChoraTerm c₂).length +
          (encodeChoraTerm c).length) + 128)) +
      3 * (origSeqValidR.{u}.C *
          (((encodeChoraTerm c₁).length + (encodeChoraTerm c₂).length +
            (encodeChoraTerm c).length) + 128 + 64) +
        origSeqValidR.{u}.K + 10000) +
      2000 * (((encodeChoraTerm c₁).length + (encodeChoraTerm c₂).length +
        (encodeChoraTerm c).length) + 128) +
      140000 + 10000 := by
  set S : ℕ := (encodeChoraTerm c₁).length + (encodeChoraTerm c₂).length +
    (encodeChoraTerm c).length
  have hBody := origSeqConcatBodyF_len_le
    (liftTerm 1 (liftTerm 2 c₁)) (liftTerm 1 (liftTerm 2 c₂))
    (liftTerm 1 (liftTerm 2 c)) (liftTerm 1 (var 1))
    (liftTerm 1 (var 0)) (var 0)
  set T : ℕ := (encodeChoraTerm (liftTerm 1 (liftTerm 2 c₁))).length +
    (encodeChoraTerm (liftTerm 1 (liftTerm 2 c₂))).length +
    (encodeChoraTerm (liftTerm 1 (liftTerm 2 c))).length +
    (encodeChoraTerm (liftTerm 1 (var 1))).length +
    (encodeChoraTerm (liftTerm 1 (var 0))).length +
    (encodeChoraTerm (var 0)).length
  have hBodyT : (origSeqConcatBodyF.{u}
      (liftTerm 1 (liftTerm 2 c₁)) (liftTerm 1 (liftTerm 2 c₂))
      (liftTerm 1 (liftTerm 2 c)) (liftTerm 1 (var 1))
      (liftTerm 1 (var 0)) (var 0)).len ≤
      2 * (2 * (origSeqElemR.{u}.C * (T + 32)) +
        (2 * origSeqElemR.{u}.K + 20000) + T) +
      3 * (origSeqValidR.{u}.C * (T + 64) + origSeqValidR.{u}.K + 10000) +
      2000 * T + 140000 := hBody
  have hTle : T ≤ S + 18 := by
    have h1a := liftTerm_len_le 1 (liftTerm 2 c₁)
    have h1b := liftTerm_len_le 2 c₁
    have h2a := liftTerm_len_le 1 (liftTerm 2 c₂)
    have h2b := liftTerm_len_le 2 c₂
    have h3a := liftTerm_len_le 1 (liftTerm 2 c)
    have h3b := liftTerm_len_le 2 c
    have hv1 := liftTerm_len_le 1 (var 1)
    have hv0 := liftTerm_len_le 1 (var 0)
    rw [var_len 1] at hv1
    rw [var_len 0] at hv0
    dsimp [S, T]
    rw [var_len 0]
    omega
  have hEprod : origSeqElemR.{u}.C * (T + 32) ≤
      origSeqElemR.{u}.C * ((S + 128) + 32) :=
    Nat.mul_le_mul_left origSeqElemR.{u}.C (by omega)
  have hVprod : origSeqValidR.{u}.C * (T + 64) ≤
      origSeqValidR.{u}.C * ((S + 128) + 64) :=
    Nat.mul_le_mul_left origSeqValidR.{u}.C (by omega)
  have hT128 : T ≤ S + 128 := by omega
  have hinner := Nat.add_le_add
    (Nat.add_le_add (Nat.mul_le_mul_left 2 hEprod)
      (Nat.le_refl (2 * origSeqElemR.{u}.K + 20000)))
    hT128
  have hfirst := Nat.mul_le_mul_left 2 hinner
  have hvalid := Nat.mul_le_mul_left 3
    (Nat.add_le_add_right
      (Nat.add_le_add hVprod (Nat.le_refl origSeqValidR.{u}.K)) 10000)
  have hlin := Nat.mul_le_mul_left 2000 hT128
  have hsum := origSeqThreeAddLe hfirst hvalid hlin
  have hBodyL := le_trans hBodyT (Nat.add_le_add hsum (Nat.le_refl 140000))
  have hstd := stdNatF_len_le (var 0)
  rw [var_len 0] at hstd
  unfold origSeqConcatF origSeqConcatInnerF
  simp only [existsF_len, andF_len]
  linarith

theorem origSeqAgreeAtF_eval_nat (M : UniverseModel.{u})
    (trPred : HigherObj M.Carrier → HigherObj M.Carrier → Prop)
    {d : ℕ} (c₁ c₂ k₁ k₂ : ChoraTerm)
    (hc₁ : WellScopedChoraTerm d c₁ = true)
    (hc₂ : WellScopedChoraTerm d c₂ = true)
    (hk₁ : WellScopedChoraTerm d k₁ = true)
    (hk₂ : WellScopedChoraTerm d k₂ = true)
    (h : WellScopedChora d 0 (origSeqAgreeAtF.{u} c₁ c₂ k₁ k₂) = true)
    (x : HigherObj M.Carrier) (env : Fin d → HigherObj M.Carrier)
    (cEnv : Fin 0 → MetaClass M.Carrier)
    (nc₁ nc₂ nk₁ nk₂ : ℕ)
    (hc₁e : ChoraEvalTerm M c₁ hc₁ x env = baseObj M (M.natEmbed nc₁))
    (hc₂e : ChoraEvalTerm M c₂ hc₂ x env = baseObj M (M.natEmbed nc₂))
    (hk₁e : ChoraEvalTerm M k₁ hk₁ x env = baseObj M (M.natEmbed nk₁))
    (hk₂e : ChoraEvalTerm M k₂ hk₂ x env = baseObj M (M.natEmbed nk₂)) :
    ChoraEvalWith M trPred (origSeqAgreeAtF.{u} c₁ c₂ k₁ k₂) h x env cEnv ↔
      (nc₁ + 1).factorization (nthPrime (nk₁ + 1)) =
        (nc₂ + 1).factorization (nthPrime (nk₂ + 1)) := by
  have hc₁l : WellScopedChoraTerm (d + 1) (liftTerm 1 c₁) = true :=
    wellScoped_liftTerm 1 hc₁
  have hc₂l : WellScopedChoraTerm (d + 1) (liftTerm 1 c₂) = true :=
    wellScoped_liftTerm 1 hc₂
  have hk₁l : WellScopedChoraTerm (d + 1) (liftTerm 1 k₁) = true :=
    wellScoped_liftTerm 1 hk₁
  have hk₂l : WellScopedChoraTerm (d + 1) (liftTerm 1 k₂) = true :=
    wellScoped_liftTerm 1 hk₂
  have hvar : WellScopedChoraTerm (d + 1) (var 0) = true :=
    wellScoped_var (d := d + 1) (by omega)
  have hStd : WellScopedChora (d + 1) 0 (stdNatF (var 0)) = true :=
    stdNatF_wellScoped hvar
  have hE₁ : WellScopedChora (d + 1) 0
      (origSeqElemBox.{u} (liftTerm 1 c₁) (liftTerm 1 k₁) (var 0)) = true :=
    origSeqElemBox_ws hc₁l hk₁l hvar
  have hE₂ : WellScopedChora (d + 1) 0
      (origSeqElemBox.{u} (liftTerm 1 c₂) (liftTerm 1 k₂) (var 0)) = true :=
    origSeqElemBox_ws hc₂l hk₂l hvar
  have hElems : WellScopedChora (d + 1) 0
      (andF (origSeqElemBox.{u} (liftTerm 1 c₁) (liftTerm 1 k₁) (var 0))
        (origSeqElemBox.{u} (liftTerm 1 c₂) (liftTerm 1 k₂) (var 0))) = true :=
    andF_wellScoped hE₁ hE₂
  have hBody : WellScopedChora (d + 1) 0
      (andF (stdNatF (var 0))
        (andF (origSeqElemBox.{u} (liftTerm 1 c₁) (liftTerm 1 k₁) (var 0))
          (origSeqElemBox.{u} (liftTerm 1 c₂) (liftTerm 1 k₂) (var 0)))) = true :=
    andF_wellScoped hStd hElems
  unfold origSeqAgreeAtF
  rw [existsF_eval_canon M trPred _ h hBody x env cEnv]
  constructor
  · rintro ⟨y, hy⟩
    have hySplit := (andF_eval_canon M trPred (stdNatF (var 0))
      (andF
        (origSeqElemBox.{u} (liftTerm 1 c₁) (liftTerm 1 k₁) (var 0))
        (origSeqElemBox.{u} (liftTerm 1 c₂) (liftTerm 1 k₂) (var 0)))
      hBody hStd hElems x (choraPushEnv y env) cEnv).1 hy
    rcases hySplit with ⟨hyStd, hyElems⟩
    have hyElemsSplit := (andF_eval_canon M trPred
      (origSeqElemBox.{u} (liftTerm 1 c₁) (liftTerm 1 k₁) (var 0))
      (origSeqElemBox.{u} (liftTerm 1 c₂) (liftTerm 1 k₂) (var 0))
      hElems hE₁ hE₂ x (choraPushEnv y env) cEnv).1 hyElems
    rcases hyElemsSplit with ⟨hyE₁, hyE₂⟩
    rcases origSeqNatWitness M trPred y x env hStd hyStd with ⟨v, rfl⟩
    have hc₁e' : ChoraEvalTerm M (liftTerm 1 c₁) hc₁l x
        (choraPushEnv (baseObj M (M.natEmbed v)) env) =
        baseObj M (M.natEmbed nc₁) := by
      rw [origSeqEvalLiftOne M c₁ hc₁l _ x env hc₁, hc₁e]
    have hc₂e' : ChoraEvalTerm M (liftTerm 1 c₂) hc₂l x
        (choraPushEnv (baseObj M (M.natEmbed v)) env) =
        baseObj M (M.natEmbed nc₂) := by
      rw [origSeqEvalLiftOne M c₂ hc₂l _ x env hc₂, hc₂e]
    have hk₁e' : ChoraEvalTerm M (liftTerm 1 k₁) hk₁l x
        (choraPushEnv (baseObj M (M.natEmbed v)) env) =
        baseObj M (M.natEmbed nk₁) := by
      rw [origSeqEvalLiftOne M k₁ hk₁l _ x env hk₁, hk₁e]
    have hk₂e' : ChoraEvalTerm M (liftTerm 1 k₂) hk₂l x
        (choraPushEnv (baseObj M (M.natEmbed v)) env) =
        baseObj M (M.natEmbed nk₂) := by
      rw [origSeqEvalLiftOne M k₂ hk₂l _ x env hk₂, hk₂e]
    have hve : ChoraEvalTerm M (var 0) hvar x
        (choraPushEnv (baseObj M (M.natEmbed v)) env) =
        baseObj M (M.natEmbed v) :=
      choraEvalTerm_var_zero M _ x env hvar
    have hv₁ := (origSeqElem_eval_box M trPred
      (liftTerm 1 c₁) (liftTerm 1 k₁) (var 0) hc₁l hk₁l hvar hE₁ x
      (choraPushEnv (baseObj M (M.natEmbed v)) env) cEnv
      nc₁ nk₁ v hc₁e' hk₁e' hve).1 hyE₁
    have hv₂ := (origSeqElem_eval_box M trPred
      (liftTerm 1 c₂) (liftTerm 1 k₂) (var 0) hc₂l hk₂l hvar hE₂ x
      (choraPushEnv (baseObj M (M.natEmbed v)) env) cEnv
      nc₂ nk₂ v hc₂e' hk₂e' hve).1 hyE₂
    exact hv₁.symm.trans hv₂
  · intro hfac
    let nv : ℕ := (nc₁ + 1).factorization (nthPrime (nk₁ + 1))
    refine ⟨baseObj M (M.natEmbed nv), ?_⟩
    have hc₁e' : ChoraEvalTerm M (liftTerm 1 c₁) hc₁l x
        (choraPushEnv (baseObj M (M.natEmbed nv)) env) =
        baseObj M (M.natEmbed nc₁) := by
      rw [origSeqEvalLiftOne M c₁ hc₁l _ x env hc₁, hc₁e]
    have hk₁e' : ChoraEvalTerm M (liftTerm 1 k₁) hk₁l x
        (choraPushEnv (baseObj M (M.natEmbed nv)) env) =
        baseObj M (M.natEmbed nk₁) := by
      rw [origSeqEvalLiftOne M k₁ hk₁l _ x env hk₁, hk₁e]
    have hc₂e' : ChoraEvalTerm M (liftTerm 1 c₂) hc₂l x
        (choraPushEnv (baseObj M (M.natEmbed nv)) env) =
        baseObj M (M.natEmbed nc₂) := by
      rw [origSeqEvalLiftOne M c₂ hc₂l _ x env hc₂, hc₂e]
    have hk₂e' : ChoraEvalTerm M (liftTerm 1 k₂) hk₂l x
        (choraPushEnv (baseObj M (M.natEmbed nv)) env) =
        baseObj M (M.natEmbed nk₂) := by
      rw [origSeqEvalLiftOne M k₂ hk₂l _ x env hk₂, hk₂e]
    have hve : ChoraEvalTerm M (var 0) hvar x
        (choraPushEnv (baseObj M (M.natEmbed nv)) env) =
        baseObj M (M.natEmbed nv) :=
      choraEvalTerm_var_zero M _ x env hvar
    have hE₁eval : ChoraEvalWith M trPred
        (origSeqElemBox.{u} (liftTerm 1 c₁) (liftTerm 1 k₁) (var 0)) hE₁ x
        (choraPushEnv (baseObj M (M.natEmbed nv)) env) cEnv :=
      (origSeqElem_eval_box M trPred
        (liftTerm 1 c₁) (liftTerm 1 k₁) (var 0) hc₁l hk₁l hvar hE₁ x _
        cEnv nc₁ nk₁ nv hc₁e' hk₁e' hve).2 rfl
    have hE₂eval : ChoraEvalWith M trPred
        (origSeqElemBox.{u} (liftTerm 1 c₂) (liftTerm 1 k₂) (var 0)) hE₂ x
        (choraPushEnv (baseObj M (M.natEmbed nv)) env) cEnv :=
      (origSeqElem_eval_box M trPred
        (liftTerm 1 c₂) (liftTerm 1 k₂) (var 0) hc₂l hk₂l hvar hE₂ x _
        cEnv nc₂ nk₂ nv hc₂e' hk₂e' hve).2 hfac
    have hStdEval : ChoraEvalWith M trPred (stdNatF (var 0)) hStd x
        (choraPushEnv (baseObj M (M.natEmbed nv)) env) cEnv :=
      (stdNatF_eval M trPred (var 0) hStd hvar x _ cEnv).2
        ⟨nv, choraEvalTerm_var_zero M _ x env hvar⟩
    exact (andF_eval_canon M trPred (stdNatF (var 0))
      (andF
        (origSeqElemBox.{u} (liftTerm 1 c₁) (liftTerm 1 k₁) (var 0))
        (origSeqElemBox.{u} (liftTerm 1 c₂) (liftTerm 1 k₂) (var 0)))
      hBody hStd hElems x _ cEnv).2
      ⟨hStdEval, (andF_eval_canon M trPred
        (origSeqElemBox.{u} (liftTerm 1 c₁) (liftTerm 1 k₁) (var 0))
        (origSeqElemBox.{u} (liftTerm 1 c₂) (liftTerm 1 k₂) (var 0))
        hElems hE₁ hE₂ x _ cEnv).2 ⟨hE₁eval, hE₂eval⟩⟩

theorem origSeqAgreeLeftF_eval_nat (M : UniverseModel.{u})
    (trPred : HigherObj M.Carrier → HigherObj M.Carrier → Prop)
    {d : ℕ} (c₁ c h₁ : ChoraTerm)
    (hc₁ : WellScopedChoraTerm d c₁ = true)
    (hc : WellScopedChoraTerm d c = true)
    (hh₁ : WellScopedChoraTerm d h₁ = true)
    (h : WellScopedChora d 0 (origSeqAgreeLeftF.{u} c₁ c h₁) = true)
    (x : HigherObj M.Carrier) (env : Fin d → HigherObj M.Carrier)
    (cEnv : Fin 0 → MetaClass M.Carrier)
    (nc₁ nc nh₁ : ℕ)
    (hc₁e : ChoraEvalTerm M c₁ hc₁ x env = baseObj M (M.natEmbed nc₁))
    (hce : ChoraEvalTerm M c hc x env = baseObj M (M.natEmbed nc))
    (hh₁e : ChoraEvalTerm M h₁ hh₁ x env = baseObj M (M.natEmbed nh₁)) :
    ChoraEvalWith M trPred (origSeqAgreeLeftF.{u} c₁ c h₁) h x env cEnv ↔
      ∀ k : ℕ, k < nh₁ →
        (nc₁ + 1).factorization (nthPrime (k + 1)) =
          (nc + 1).factorization (nthPrime (k + 1)) := by
  have hvar : WellScopedChoraTerm (d + 1) (var 0) = true :=
    wellScoped_var (d := d + 1) (by omega)
  have hc₁l : WellScopedChoraTerm (d + 1) (liftTerm 1 c₁) = true :=
    wellScoped_liftTerm 1 hc₁
  have hcl : WellScopedChoraTerm (d + 1) (liftTerm 1 c) = true :=
    wellScoped_liftTerm 1 hc
  have hh₁l : WellScopedChoraTerm (d + 1) (liftTerm 1 h₁) = true :=
    wellScoped_liftTerm 1 hh₁
  have hstd : WellScopedChora (d + 1) 0 (stdNatF (var 0)) = true :=
    stdNatF_wellScoped hvar
  have hlt : WellScopedChora (d + 1) 0
      (natLtF (var 0) (liftTerm 1 h₁)) = true :=
    natLtF_wellScoped hvar hh₁l
  have hant : WellScopedChora (d + 1) 0
      (andF (stdNatF (var 0)) (natLtF (var 0) (liftTerm 1 h₁))) = true :=
    andF_wellScoped hstd hlt
  have hcons : WellScopedChora (d + 1) 0
      (origSeqAgreeAtF.{u} (liftTerm 1 c₁) (liftTerm 1 c) (var 0) (var 0)) = true :=
    origSeqAgreeAtF_wellScoped hc₁l hcl hvar hvar
  have himp : WellScopedChora (d + 1) 0
      (impF
        (andF (stdNatF (var 0)) (natLtF (var 0) (liftTerm 1 h₁)))
        (origSeqAgreeAtF.{u} (liftTerm 1 c₁) (liftTerm 1 c) (var 0) (var 0))) = true :=
    impF_wellScoped hant hcons
  unfold origSeqAgreeLeftF
  rw [forallF_eval_canon M trPred _ h himp x env cEnv]
  constructor
  · intro hf k hk
    let y : HigherObj M.Carrier := baseObj M (M.natEmbed k)
    have hy : ChoraEvalTerm M (var 0) hvar x (choraPushEnv y env) = y :=
      choraEvalTerm_var_zero M y x env hvar
    have hstdE : ChoraEvalWith M trPred (stdNatF (var 0)) hstd x
        (choraPushEnv y env) cEnv :=
      (stdNatF_eval M trPred (var 0) hstd hvar x _ cEnv).2 ⟨k, hy⟩
    have hh₁lE : ChoraEvalTerm M (liftTerm 1 h₁) hh₁l x
        (choraPushEnv y env) = baseObj M (M.natEmbed nh₁) := by
      rw [origSeqEvalLiftOne M h₁ hh₁l y x env hh₁, hh₁e]
    have hltE : ChoraEvalWith M trPred
        (natLtF (var 0) (liftTerm 1 h₁)) hlt x (choraPushEnv y env) cEnv :=
      (natLtF_eval_nat M trPred (var 0) (liftTerm 1 h₁) hlt hvar hh₁l x _ cEnv
        k nh₁ hy hh₁lE).2 hk
    have hantE : ChoraEvalWith M trPred
        (andF (stdNatF (var 0)) (natLtF (var 0) (liftTerm 1 h₁)))
        hant x (choraPushEnv y env) cEnv :=
      (andF_eval_canon M trPred (stdNatF (var 0)) _ hant hstd hlt x _ cEnv).2
        ⟨hstdE, hltE⟩
    have hconsE : ChoraEvalWith M trPred
        (origSeqAgreeAtF.{u} (liftTerm 1 c₁) (liftTerm 1 c) (var 0) (var 0))
        hcons x (choraPushEnv y env) cEnv :=
      ((impF_eval_canon M trPred _ _ himp hant hcons x
        (choraPushEnv y env) cEnv).1 (hf y)) hantE
    have hc₁E : ChoraEvalTerm M (liftTerm 1 c₁) hc₁l x
        (choraPushEnv y env) = baseObj M (M.natEmbed nc₁) := by
      rw [origSeqEvalLiftOne M c₁ hc₁l y x env hc₁, hc₁e]
    have hcE : ChoraEvalTerm M (liftTerm 1 c) hcl x
        (choraPushEnv y env) = baseObj M (M.natEmbed nc) := by
      rw [origSeqEvalLiftOne M c hcl y x env hc, hce]
    exact (origSeqAgreeAtF_eval_nat M trPred
      (liftTerm 1 c₁) (liftTerm 1 c) (var 0) (var 0)
      hc₁l hcl hvar hvar hcons x _ cEnv nc₁ nc k k hc₁E hcE hy hy).1 hconsE
  · intro hnum y
    refine (impF_eval_canon M trPred _ _ himp hant hcons x
      (choraPushEnv y env) cEnv).2 ?_
    intro hantE
    have hparts := (andF_eval_canon M trPred (stdNatF (var 0)) _
      hant hstd hlt x (choraPushEnv y env) cEnv).1 hantE
    rcases hparts with ⟨hstdE, hltE⟩
    rcases origSeqNatWitness M trPred y x env hstd hstdE with ⟨k, rfl⟩
    have hy : ChoraEvalTerm M (var 0) hvar x
        (choraPushEnv (baseObj M (M.natEmbed k)) env) =
        baseObj M (M.natEmbed k) :=
      choraEvalTerm_var_zero M _ x env hvar
    have hh₁lE : ChoraEvalTerm M (liftTerm 1 h₁) hh₁l x
        (choraPushEnv (baseObj M (M.natEmbed k)) env) =
        baseObj M (M.natEmbed nh₁) := by
      rw [origSeqEvalLiftOne M h₁ hh₁l _ x env hh₁, hh₁e]
    have hklt : k < nh₁ :=
      (natLtF_eval_nat M trPred (var 0) (liftTerm 1 h₁) hlt hvar hh₁l
        x _ cEnv k nh₁ hy hh₁lE).1 hltE
    have hc₁E : ChoraEvalTerm M (liftTerm 1 c₁) hc₁l x
        (choraPushEnv (baseObj M (M.natEmbed k)) env) =
        baseObj M (M.natEmbed nc₁) := by
      rw [origSeqEvalLiftOne M c₁ hc₁l _ x env hc₁, hc₁e]
    have hcE : ChoraEvalTerm M (liftTerm 1 c) hcl x
        (choraPushEnv (baseObj M (M.natEmbed k)) env) =
        baseObj M (M.natEmbed nc) := by
      rw [origSeqEvalLiftOne M c hcl _ x env hc, hce]
    exact (origSeqAgreeAtF_eval_nat M trPred
      (liftTerm 1 c₁) (liftTerm 1 c) (var 0) (var 0)
      hc₁l hcl hvar hvar hcons x _ cEnv nc₁ nc k k hc₁E hcE hy hy).2
      (hnum k hklt)

theorem origSeqAgreeRightF_eval_nat (M : UniverseModel.{u})
    (trPred : HigherObj M.Carrier → HigherObj M.Carrier → Prop)
    {d : ℕ} (c₂ c h₁ h₂ : ChoraTerm)
    (hc₂ : WellScopedChoraTerm d c₂ = true)
    (hc : WellScopedChoraTerm d c = true)
    (hh₁ : WellScopedChoraTerm d h₁ = true)
    (hh₂ : WellScopedChoraTerm d h₂ = true)
    (h : WellScopedChora d 0 (origSeqAgreeRightF.{u} c₂ c h₁ h₂) = true)
    (x : HigherObj M.Carrier) (env : Fin d → HigherObj M.Carrier)
    (cEnv : Fin 0 → MetaClass M.Carrier)
    (nc₂ nc nh₁ nh₂ : ℕ)
    (hc₂e : ChoraEvalTerm M c₂ hc₂ x env = baseObj M (M.natEmbed nc₂))
    (hce : ChoraEvalTerm M c hc x env = baseObj M (M.natEmbed nc))
    (hh₁e : ChoraEvalTerm M h₁ hh₁ x env = baseObj M (M.natEmbed nh₁))
    (hh₂e : ChoraEvalTerm M h₂ hh₂ x env = baseObj M (M.natEmbed nh₂)) :
    ChoraEvalWith M trPred (origSeqAgreeRightF.{u} c₂ c h₁ h₂) h x env cEnv ↔
      ∀ j k : ℕ, j < nh₂ → nh₁ + j = k →
        (nc₂ + 1).factorization (nthPrime (j + 1)) =
          (nc + 1).factorization (nthPrime (k + 1)) := by
  have hvar1 : WellScopedChoraTerm (d + 2) (var 1) = true :=
    wellScoped_var (d := d + 2) (k := 1) (by omega)
  have hvar0 : WellScopedChoraTerm (d + 2) (var 0) = true :=
    wellScoped_var (d := d + 2) (by omega)
  have hc₂2 : WellScopedChoraTerm (d + 2) (liftTerm 2 c₂) = true :=
    wellScoped_liftTerm 2 hc₂
  have hc2 : WellScopedChoraTerm (d + 2) (liftTerm 2 c) = true :=
    wellScoped_liftTerm 2 hc
  have hh₁2 : WellScopedChoraTerm (d + 2) (liftTerm 2 h₁) = true :=
    wellScoped_liftTerm 2 hh₁
  have hh₂2 : WellScopedChoraTerm (d + 2) (liftTerm 2 h₂) = true :=
    wellScoped_liftTerm 2 hh₂
  have hstd : WellScopedChora (d + 2) 0 (stdNatF (var 1)) = true :=
    stdNatF_wellScoped hvar1
  have hlt : WellScopedChora (d + 2) 0
      (natLtF (var 1) (liftTerm 2 h₂)) = true :=
    natLtF_wellScoped hvar1 hh₂2
  have hadd : WellScopedChora (d + 2) 0
      (addF (liftTerm 2 h₁) (var 1) (var 0)) = true :=
    addF_wellScoped hh₁2 hvar1 hvar0
  have hantInner : WellScopedChora (d + 2) 0
      (andF (natLtF (var 1) (liftTerm 2 h₂))
        (addF (liftTerm 2 h₁) (var 1) (var 0))) = true :=
    andF_wellScoped hlt hadd
  have hant : WellScopedChora (d + 2) 0
      (andF (stdNatF (var 1))
        (andF (natLtF (var 1) (liftTerm 2 h₂))
          (addF (liftTerm 2 h₁) (var 1) (var 0)))) = true :=
    andF_wellScoped hstd hantInner
  have hcons : WellScopedChora (d + 2) 0
      (origSeqAgreeAtF.{u} (liftTerm 2 c₂) (liftTerm 2 c) (var 1) (var 0)) = true :=
    origSeqAgreeAtF_wellScoped hc₂2 hc2 hvar1 hvar0
  have himp : WellScopedChora (d + 2) 0
      (impF
        (andF (stdNatF (var 1))
          (andF (natLtF (var 1) (liftTerm 2 h₂))
            (addF (liftTerm 2 h₁) (var 1) (var 0))))
        (origSeqAgreeAtF.{u} (liftTerm 2 c₂) (liftTerm 2 c) (var 1) (var 0))) = true :=
    impF_wellScoped hant hcons
  have hinner : WellScopedChora (d + 1) 0
      (forallF (impF
        (andF (stdNatF (var 1))
          (andF (natLtF (var 1) (liftTerm 2 h₂))
            (addF (liftTerm 2 h₁) (var 1) (var 0))))
        (origSeqAgreeAtF.{u} (liftTerm 2 c₂) (liftTerm 2 c) (var 1) (var 0)))) = true :=
    forallF_wellScoped himp
  unfold origSeqAgreeRightF
  rw [forallF_eval_canon M trPred _ h hinner x env cEnv]
  constructor
  · intro hf j k hj haddjk
    let y₁ : HigherObj M.Carrier := baseObj M (M.natEmbed j)
    let y₂ : HigherObj M.Carrier := baseObj M (M.natEmbed k)
    have hy1 : ChoraEvalTerm M (var 1) hvar1 x
        (choraPushEnv y₂ (choraPushEnv y₁ env)) = y₁ :=
      origSeqEvalVarOne M y₂ y₁ x env hvar1
    have hy0 : ChoraEvalTerm M (var 0) hvar0 x
        (choraPushEnv y₂ (choraPushEnv y₁ env)) = y₂ :=
      choraEvalTerm_var_zero M y₂ x (choraPushEnv y₁ env) hvar0
    have hstdE : ChoraEvalWith M trPred (stdNatF (var 1)) hstd x
        (choraPushEnv y₂ (choraPushEnv y₁ env)) cEnv :=
      (stdNatF_eval M trPred (var 1) hstd hvar1 x _ cEnv).2 ⟨j, hy1⟩
    have hh₂E : ChoraEvalTerm M (liftTerm 2 h₂) hh₂2 x
        (choraPushEnv y₂ (choraPushEnv y₁ env)) = baseObj M (M.natEmbed nh₂) := by
      rw [origSeqEvalLiftTwo M h₂ hh₂2 y₂ y₁ x env hh₂, hh₂e]
    have hltE : ChoraEvalWith M trPred
        (natLtF (var 1) (liftTerm 2 h₂)) hlt x
        (choraPushEnv y₂ (choraPushEnv y₁ env)) cEnv :=
      (natLtF_eval_nat M trPred (var 1) (liftTerm 2 h₂) hlt hvar1 hh₂2
        x _ cEnv j nh₂ hy1 hh₂E).2 hj
    have hh₁E : ChoraEvalTerm M (liftTerm 2 h₁) hh₁2 x
        (choraPushEnv y₂ (choraPushEnv y₁ env)) = baseObj M (M.natEmbed nh₁) := by
      rw [origSeqEvalLiftTwo M h₁ hh₁2 y₂ y₁ x env hh₁, hh₁e]
    have haddE : ChoraEvalWith M trPred
        (addF (liftTerm 2 h₁) (var 1) (var 0)) hadd x
        (choraPushEnv y₂ (choraPushEnv y₁ env)) cEnv :=
      (addF_eval_nat M trPred (liftTerm 2 h₁) (var 1) (var 0)
        hh₁2 hvar1 hvar0 hadd x _ cEnv nh₁ j k hh₁E hy1 hy0).2 haddjk
    have hantInnerE : ChoraEvalWith M trPred
        (andF (natLtF (var 1) (liftTerm 2 h₂))
          (addF (liftTerm 2 h₁) (var 1) (var 0))) hantInner x
        (choraPushEnv y₂ (choraPushEnv y₁ env)) cEnv :=
      (andF_eval_canon M trPred _ _ hantInner hlt hadd x _ cEnv).2 ⟨hltE, haddE⟩
    have hantE : ChoraEvalWith M trPred
        (andF (stdNatF (var 1))
          (andF (natLtF (var 1) (liftTerm 2 h₂))
            (addF (liftTerm 2 h₁) (var 1) (var 0)))) hant x
        (choraPushEnv y₂ (choraPushEnv y₁ env)) cEnv :=
      (andF_eval_canon M trPred (stdNatF (var 1)) _ hant hstd hantInner x _ cEnv).2
        ⟨hstdE, hantInnerE⟩
    have hinnerE := (forallF_eval_canon M trPred _ hinner himp x
      (choraPushEnv y₁ env) cEnv).1 (hf y₁) y₂
    have hconsE : ChoraEvalWith M trPred
        (origSeqAgreeAtF.{u} (liftTerm 2 c₂) (liftTerm 2 c) (var 1) (var 0))
        hcons x (choraPushEnv y₂ (choraPushEnv y₁ env)) cEnv :=
      ((impF_eval_canon M trPred _ _ himp hant hcons x _ cEnv).1 hinnerE) hantE
    have hc₂E : ChoraEvalTerm M (liftTerm 2 c₂) hc₂2 x
        (choraPushEnv y₂ (choraPushEnv y₁ env)) = baseObj M (M.natEmbed nc₂) := by
      rw [origSeqEvalLiftTwo M c₂ hc₂2 y₂ y₁ x env hc₂, hc₂e]
    have hcE : ChoraEvalTerm M (liftTerm 2 c) hc2 x
        (choraPushEnv y₂ (choraPushEnv y₁ env)) = baseObj M (M.natEmbed nc) := by
      rw [origSeqEvalLiftTwo M c hc2 y₂ y₁ x env hc, hce]
    exact (origSeqAgreeAtF_eval_nat M trPred
      (liftTerm 2 c₂) (liftTerm 2 c) (var 1) (var 0)
      hc₂2 hc2 hvar1 hvar0 hcons x _ cEnv nc₂ nc j k hc₂E hcE hy1 hy0).1 hconsE
  · intro hnum y₁
    refine (forallF_eval_canon M trPred _ hinner himp x
      (choraPushEnv y₁ env) cEnv).2 ?_
    intro y₂
    refine (impF_eval_canon M trPred _ _ himp hant hcons x
      (choraPushEnv y₂ (choraPushEnv y₁ env)) cEnv).2 ?_
    intro hantE
    have hparts := (andF_eval_canon M trPred (stdNatF (var 1)) _
      hant hstd hantInner x _ cEnv).1 hantE
    rcases hparts with ⟨hstdE, hrestE⟩
    have hparts2 := (andF_eval_canon M trPred _ _ hantInner hlt hadd x _ cEnv).1 hrestE
    rcases hparts2 with ⟨hltE, haddE⟩
    rw [stdNatF_eval M trPred (var 1) hstd hvar1 x _ cEnv] at hstdE
    rcases hstdE with ⟨j, hjE⟩
    rw [origSeqEvalVarOne M y₂ y₁ x env hvar1] at hjE
    subst y₁
    have hy1 : ChoraEvalTerm M (var 1) hvar1 x
        (choraPushEnv y₂ (choraPushEnv (baseObj M (M.natEmbed j)) env)) =
        baseObj M (M.natEmbed j) :=
      origSeqEvalVarOne M y₂ _ x env hvar1
    have hh₂E : ChoraEvalTerm M (liftTerm 2 h₂) hh₂2 x
        (choraPushEnv y₂ (choraPushEnv (baseObj M (M.natEmbed j)) env)) =
        baseObj M (M.natEmbed nh₂) := by
      rw [origSeqEvalLiftTwo M h₂ hh₂2 y₂ _ x env hh₂, hh₂e]
    have hjlt : j < nh₂ :=
      (natLtF_eval_nat M trPred (var 1) (liftTerm 2 h₂) hlt hvar1 hh₂2
        x _ cEnv j nh₂ hy1 hh₂E).1 hltE
    have haddParts := (addF_eval M trPred (liftTerm 2 h₁) (var 1) (var 0)
      hh₁2 hvar1 hvar0 hadd x _ cEnv).1 haddE
    rcases haddParts with ⟨a, b, p, haE, hbE, hpE, hsum⟩
    have hh₁E : ChoraEvalTerm M (liftTerm 2 h₁) hh₁2 x
        (choraPushEnv y₂ (choraPushEnv (baseObj M (M.natEmbed j)) env)) =
        baseObj M (M.natEmbed nh₁) := by
      rw [origSeqEvalLiftTwo M h₁ hh₁2 y₂ _ x env hh₁, hh₁e]
    have haeq : a = nh₁ :=
      M.natEmbed_inj (baseObj_injective M (haE.symm.trans hh₁E))
    have hbeq : b = j :=
      M.natEmbed_inj (baseObj_injective M (hbE.symm.trans hy1))
    have hy2p : y₂ = baseObj M (M.natEmbed p) := by
      have hz : ChoraEvalTerm M (var 0) hvar0 x
          (choraPushEnv y₂ (choraPushEnv (baseObj M (M.natEmbed j)) env)) = y₂ :=
        choraEvalTerm_var_zero M y₂ x
          (choraPushEnv (baseObj M (M.natEmbed j)) env) hvar0
      exact hz.symm.trans hpE
    subst y₂
    have hkadd : nh₁ + j = p := by omega
    have hy0 : ChoraEvalTerm M (var 0) hvar0 x
        (choraPushEnv (baseObj M (M.natEmbed p))
          (choraPushEnv (baseObj M (M.natEmbed j)) env)) =
        baseObj M (M.natEmbed p) :=
      choraEvalTerm_var_zero M _ x _ hvar0
    have hc₂E : ChoraEvalTerm M (liftTerm 2 c₂) hc₂2 x
        (choraPushEnv (baseObj M (M.natEmbed p))
          (choraPushEnv (baseObj M (M.natEmbed j)) env)) =
        baseObj M (M.natEmbed nc₂) := by
      rw [origSeqEvalLiftTwo M c₂ hc₂2 _ _ x env hc₂, hc₂e]
    have hcE : ChoraEvalTerm M (liftTerm 2 c) hc2 x
        (choraPushEnv (baseObj M (M.natEmbed p))
          (choraPushEnv (baseObj M (M.natEmbed j)) env)) =
        baseObj M (M.natEmbed nc) := by
      rw [origSeqEvalLiftTwo M c hc2 _ _ x env hc, hce]
    exact (origSeqAgreeAtF_eval_nat M trPred
      (liftTerm 2 c₂) (liftTerm 2 c) (var 1) (var 0)
      hc₂2 hc2 hvar1 hvar0 hcons x _ cEnv nc₂ nc j p hc₂E hcE hy1 hy0).2
      (hnum j p hjlt hkadd)

theorem origSeqConcatBodyF_eval_nat (M : UniverseModel.{u})
    (trPred : HigherObj M.Carrier → HigherObj M.Carrier → Prop)
    {d : ℕ} (c₁ c₂ c h₁ h₂ hTerm : ChoraTerm)
    (hc₁ : WellScopedChoraTerm d c₁ = true)
    (hc₂ : WellScopedChoraTerm d c₂ = true)
    (hc : WellScopedChoraTerm d c = true)
    (hh₁ : WellScopedChoraTerm d h₁ = true)
    (hh₂ : WellScopedChoraTerm d h₂ = true)
    (hh : WellScopedChoraTerm d hTerm = true)
    (h : WellScopedChora d 0
      (origSeqConcatBodyF.{u} c₁ c₂ c h₁ h₂ hTerm) = true)
    (x : HigherObj M.Carrier) (env : Fin d → HigherObj M.Carrier)
    (cEnv : Fin 0 → MetaClass M.Carrier)
    (nc₁ nc₂ nc nh₁ nh₂ nh : ℕ)
    (hc₁e : ChoraEvalTerm M c₁ hc₁ x env = baseObj M (M.natEmbed nc₁))
    (hc₂e : ChoraEvalTerm M c₂ hc₂ x env = baseObj M (M.natEmbed nc₂))
    (hce : ChoraEvalTerm M c hc x env = baseObj M (M.natEmbed nc))
    (hh₁e : ChoraEvalTerm M h₁ hh₁ x env = baseObj M (M.natEmbed nh₁))
    (hh₂e : ChoraEvalTerm M h₂ hh₂ x env = baseObj M (M.natEmbed nh₂))
    (hhe : ChoraEvalTerm M hTerm hh x env = baseObj M (M.natEmbed nh)) :
    ChoraEvalWith M trPred
      (origSeqConcatBodyF.{u} c₁ c₂ c h₁ h₂ hTerm) h x env cEnv ↔
      (∃ a : List ℕ, a.length = nh₁ ∧ nc₁ = origEncode a) ∧
      (∃ b : List ℕ, b.length = nh₂ ∧ nc₂ = origEncode b) ∧
      nh₁ + nh₂ = nh ∧
      (∃ e : List ℕ, e.length = nh ∧ nc = origEncode e) ∧
      (∀ k : ℕ, k < nh₁ →
        (nc₁ + 1).factorization (nthPrime (k + 1)) =
          (nc + 1).factorization (nthPrime (k + 1))) ∧
      (∀ j k : ℕ, j < nh₂ → nh₁ + j = k →
        (nc₂ + 1).factorization (nthPrime (j + 1)) =
          (nc + 1).factorization (nthPrime (k + 1))) := by
  have hA₁ : WellScopedChora d 0 (origSeqValidBox.{u} c₁ h₁) = true :=
    origSeqValidBox_ws hc₁ hh₁
  have hA₂ : WellScopedChora d 0 (origSeqValidBox.{u} c₂ h₂) = true :=
    origSeqValidBox_ws hc₂ hh₂
  have hA₃ : WellScopedChora d 0 (addF h₁ h₂ hTerm) = true :=
    addF_wellScoped hh₁ hh₂ hh
  have hA₄ : WellScopedChora d 0 (origSeqValidBox.{u} c hTerm) = true :=
    origSeqValidBox_ws hc hh
  have hA₅ : WellScopedChora d 0 (origSeqAgreeLeftF.{u} c₁ c h₁) = true :=
    origSeqAgreeLeftF_wellScoped hc₁ hc hh₁
  have hA₆ : WellScopedChora d 0
      (origSeqAgreeRightF.{u} c₂ c h₁ h₂) = true :=
    origSeqAgreeRightF_wellScoped hc₂ hc hh₁ hh₂
  have hR₁ : WellScopedChora d 0
      (andF (origSeqAgreeLeftF.{u} c₁ c h₁)
        (origSeqAgreeRightF.{u} c₂ c h₁ h₂)) = true :=
    andF_wellScoped hA₅ hA₆
  have hR₂ : WellScopedChora d 0
      (andF (origSeqValidBox.{u} c hTerm)
        (andF (origSeqAgreeLeftF.{u} c₁ c h₁)
          (origSeqAgreeRightF.{u} c₂ c h₁ h₂))) = true :=
    andF_wellScoped hA₄ hR₁
  have hR₃ : WellScopedChora d 0
      (andF (addF h₁ h₂ hTerm)
        (andF (origSeqValidBox.{u} c hTerm)
          (andF (origSeqAgreeLeftF.{u} c₁ c h₁)
            (origSeqAgreeRightF.{u} c₂ c h₁ h₂)))) = true :=
    andF_wellScoped hA₃ hR₂
  have hR₄ : WellScopedChora d 0
      (andF (origSeqValidBox.{u} c₂ h₂)
        (andF (addF h₁ h₂ hTerm)
          (andF (origSeqValidBox.{u} c hTerm)
            (andF (origSeqAgreeLeftF.{u} c₁ c h₁)
              (origSeqAgreeRightF.{u} c₂ c h₁ h₂))))) = true :=
    andF_wellScoped hA₂ hR₃
  unfold origSeqConcatBodyF
  rw [andF_eval_canon M trPred (origSeqValidBox.{u} c₁ h₁) _ h hA₁ hR₄ x env cEnv,
    andF_eval_canon M trPred (origSeqValidBox.{u} c₂ h₂) _ hR₄ hA₂ hR₃ x env cEnv,
    andF_eval_canon M trPred (addF h₁ h₂ hTerm) _ hR₃ hA₃ hR₂ x env cEnv,
    andF_eval_canon M trPred (origSeqValidBox.{u} c hTerm) _ hR₂ hA₄ hR₁ x env cEnv,
    andF_eval_canon M trPred _ _ hR₁ hA₅ hA₆ x env cEnv,
    origSeqValid_eval_box M trPred c₁ h₁ hc₁ hh₁ hA₁ x env cEnv nc₁ nh₁ hc₁e hh₁e,
    origSeqValid_eval_box M trPred c₂ h₂ hc₂ hh₂ hA₂ x env cEnv nc₂ nh₂ hc₂e hh₂e,
    addF_eval_nat M trPred h₁ h₂ hTerm hh₁ hh₂ hh hA₃ x env cEnv
      nh₁ nh₂ nh hh₁e hh₂e hhe,
    origSeqValid_eval_box M trPred c hTerm hc hh hA₄ x env cEnv nc nh hce hhe,
    origSeqAgreeLeftF_eval_nat M trPred c₁ c h₁ hc₁ hc hh₁ hA₅ x env cEnv
      nc₁ nc nh₁ hc₁e hce hh₁e,
    origSeqAgreeRightF_eval_nat M trPred c₂ c h₁ h₂ hc₂ hc hh₁ hh₂ hA₆
      x env cEnv nc₂ nc nh₁ nh₂ hc₂e hce hh₁e hh₂e]

theorem origSeqConcatInnerF_eval_nat (M : UniverseModel.{u})
    (trPred : HigherObj M.Carrier → HigherObj M.Carrier → Prop)
    {d : ℕ} (c₁ c₂ c h₁ h₂ : ChoraTerm)
    (hc₁ : WellScopedChoraTerm d c₁ = true)
    (hc₂ : WellScopedChoraTerm d c₂ = true)
    (hc : WellScopedChoraTerm d c = true)
    (hh₁ : WellScopedChoraTerm d h₁ = true)
    (hh₂ : WellScopedChoraTerm d h₂ = true)
    (h : WellScopedChora d 0
      (origSeqConcatInnerF.{u} c₁ c₂ c h₁ h₂) = true)
    (x : HigherObj M.Carrier) (env : Fin d → HigherObj M.Carrier)
    (cEnv : Fin 0 → MetaClass M.Carrier)
    (nc₁ nc₂ nc nh₁ nh₂ : ℕ)
    (hc₁e : ChoraEvalTerm M c₁ hc₁ x env = baseObj M (M.natEmbed nc₁))
    (hc₂e : ChoraEvalTerm M c₂ hc₂ x env = baseObj M (M.natEmbed nc₂))
    (hce : ChoraEvalTerm M c hc x env = baseObj M (M.natEmbed nc))
    (hh₁e : ChoraEvalTerm M h₁ hh₁ x env = baseObj M (M.natEmbed nh₁))
    (hh₂e : ChoraEvalTerm M h₂ hh₂ x env = baseObj M (M.natEmbed nh₂)) :
    ChoraEvalWith M trPred
      (origSeqConcatInnerF.{u} c₁ c₂ c h₁ h₂) h x env cEnv ↔
      ∃ nh : ℕ,
        (∃ a : List ℕ, a.length = nh₁ ∧ nc₁ = origEncode a) ∧
        (∃ b : List ℕ, b.length = nh₂ ∧ nc₂ = origEncode b) ∧
        nh₁ + nh₂ = nh ∧
        (∃ e : List ℕ, e.length = nh ∧ nc = origEncode e) ∧
        (∀ k : ℕ, k < nh₁ →
          (nc₁ + 1).factorization (nthPrime (k + 1)) =
            (nc + 1).factorization (nthPrime (k + 1))) ∧
        (∀ j k : ℕ, j < nh₂ → nh₁ + j = k →
          (nc₂ + 1).factorization (nthPrime (j + 1)) =
            (nc + 1).factorization (nthPrime (k + 1))) := by
  have hvar : WellScopedChoraTerm (d + 1) (var 0) = true :=
    wellScoped_var (d := d + 1) (by omega)
  have hc₁l : WellScopedChoraTerm (d + 1) (liftTerm 1 c₁) = true :=
    wellScoped_liftTerm 1 hc₁
  have hc₂l : WellScopedChoraTerm (d + 1) (liftTerm 1 c₂) = true :=
    wellScoped_liftTerm 1 hc₂
  have hcl : WellScopedChoraTerm (d + 1) (liftTerm 1 c) = true :=
    wellScoped_liftTerm 1 hc
  have hh₁l : WellScopedChoraTerm (d + 1) (liftTerm 1 h₁) = true :=
    wellScoped_liftTerm 1 hh₁
  have hh₂l : WellScopedChoraTerm (d + 1) (liftTerm 1 h₂) = true :=
    wellScoped_liftTerm 1 hh₂
  have hstd : WellScopedChora (d + 1) 0 (stdNatF (var 0)) = true :=
    stdNatF_wellScoped hvar
  have hbody : WellScopedChora (d + 1) 0
      (origSeqConcatBodyF.{u} (liftTerm 1 c₁) (liftTerm 1 c₂)
        (liftTerm 1 c) (liftTerm 1 h₁) (liftTerm 1 h₂) (var 0)) = true :=
    origSeqConcatBodyF_wellScoped hc₁l hc₂l hcl hh₁l hh₂l hvar
  have hinner : WellScopedChora (d + 1) 0
      (andF (stdNatF (var 0))
        (origSeqConcatBodyF.{u} (liftTerm 1 c₁) (liftTerm 1 c₂)
          (liftTerm 1 c) (liftTerm 1 h₁) (liftTerm 1 h₂) (var 0))) = true :=
    andF_wellScoped hstd hbody
  unfold origSeqConcatInnerF
  rw [existsF_eval_canon M trPred _ h hinner x env cEnv]
  constructor
  · rintro ⟨y, hy⟩
    have hparts := (andF_eval_canon M trPred (stdNatF (var 0)) _
      hinner hstd hbody x (choraPushEnv y env) cEnv).1 hy
    rcases hparts with ⟨hyStd, hyBody⟩
    rcases origSeqNatWitness M trPred y x env hstd hyStd with ⟨nh, rfl⟩
    have hc₁e' : ChoraEvalTerm M (liftTerm 1 c₁) hc₁l x
        (choraPushEnv (baseObj M (M.natEmbed nh)) env) = baseObj M (M.natEmbed nc₁) := by
      rw [origSeqEvalLiftOne M c₁ hc₁l _ x env hc₁, hc₁e]
    have hc₂e' : ChoraEvalTerm M (liftTerm 1 c₂) hc₂l x
        (choraPushEnv (baseObj M (M.natEmbed nh)) env) = baseObj M (M.natEmbed nc₂) := by
      rw [origSeqEvalLiftOne M c₂ hc₂l _ x env hc₂, hc₂e]
    have hce' : ChoraEvalTerm M (liftTerm 1 c) hcl x
        (choraPushEnv (baseObj M (M.natEmbed nh)) env) = baseObj M (M.natEmbed nc) := by
      rw [origSeqEvalLiftOne M c hcl _ x env hc, hce]
    have hh₁e' : ChoraEvalTerm M (liftTerm 1 h₁) hh₁l x
        (choraPushEnv (baseObj M (M.natEmbed nh)) env) = baseObj M (M.natEmbed nh₁) := by
      rw [origSeqEvalLiftOne M h₁ hh₁l _ x env hh₁, hh₁e]
    have hh₂e' : ChoraEvalTerm M (liftTerm 1 h₂) hh₂l x
        (choraPushEnv (baseObj M (M.natEmbed nh)) env) = baseObj M (M.natEmbed nh₂) := by
      rw [origSeqEvalLiftOne M h₂ hh₂l _ x env hh₂, hh₂e]
    have hv : ChoraEvalTerm M (var 0) hvar x
        (choraPushEnv (baseObj M (M.natEmbed nh)) env) = baseObj M (M.natEmbed nh) :=
      choraEvalTerm_var_zero M _ x env hvar
    exact ⟨nh, (origSeqConcatBodyF_eval_nat M trPred
      (liftTerm 1 c₁) (liftTerm 1 c₂) (liftTerm 1 c)
      (liftTerm 1 h₁) (liftTerm 1 h₂) (var 0)
      hc₁l hc₂l hcl hh₁l hh₂l hvar hbody x _ cEnv
      nc₁ nc₂ nc nh₁ nh₂ nh hc₁e' hc₂e' hce' hh₁e' hh₂e' hv).1 hyBody⟩
  · rintro ⟨nh, hsem⟩
    refine ⟨baseObj M (M.natEmbed nh), ?_⟩
    have hv : ChoraEvalTerm M (var 0) hvar x
        (choraPushEnv (baseObj M (M.natEmbed nh)) env) = baseObj M (M.natEmbed nh) :=
      choraEvalTerm_var_zero M _ x env hvar
    have hc₁e' : ChoraEvalTerm M (liftTerm 1 c₁) hc₁l x
        (choraPushEnv (baseObj M (M.natEmbed nh)) env) = baseObj M (M.natEmbed nc₁) := by
      rw [origSeqEvalLiftOne M c₁ hc₁l _ x env hc₁, hc₁e]
    have hc₂e' : ChoraEvalTerm M (liftTerm 1 c₂) hc₂l x
        (choraPushEnv (baseObj M (M.natEmbed nh)) env) = baseObj M (M.natEmbed nc₂) := by
      rw [origSeqEvalLiftOne M c₂ hc₂l _ x env hc₂, hc₂e]
    have hce' : ChoraEvalTerm M (liftTerm 1 c) hcl x
        (choraPushEnv (baseObj M (M.natEmbed nh)) env) = baseObj M (M.natEmbed nc) := by
      rw [origSeqEvalLiftOne M c hcl _ x env hc, hce]
    have hh₁e' : ChoraEvalTerm M (liftTerm 1 h₁) hh₁l x
        (choraPushEnv (baseObj M (M.natEmbed nh)) env) = baseObj M (M.natEmbed nh₁) := by
      rw [origSeqEvalLiftOne M h₁ hh₁l _ x env hh₁, hh₁e]
    have hh₂e' : ChoraEvalTerm M (liftTerm 1 h₂) hh₂l x
        (choraPushEnv (baseObj M (M.natEmbed nh)) env) = baseObj M (M.natEmbed nh₂) := by
      rw [origSeqEvalLiftOne M h₂ hh₂l _ x env hh₂, hh₂e]
    have hbodyE : ChoraEvalWith M trPred
        (origSeqConcatBodyF.{u} (liftTerm 1 c₁) (liftTerm 1 c₂)
          (liftTerm 1 c) (liftTerm 1 h₁) (liftTerm 1 h₂) (var 0))
        hbody x (choraPushEnv (baseObj M (M.natEmbed nh)) env) cEnv :=
      (origSeqConcatBodyF_eval_nat M trPred
        (liftTerm 1 c₁) (liftTerm 1 c₂) (liftTerm 1 c)
        (liftTerm 1 h₁) (liftTerm 1 h₂) (var 0)
        hc₁l hc₂l hcl hh₁l hh₂l hvar hbody x _ cEnv
        nc₁ nc₂ nc nh₁ nh₂ nh hc₁e' hc₂e' hce' hh₁e' hh₂e' hv).2 hsem
    have hstdE : ChoraEvalWith M trPred (stdNatF (var 0)) hstd x
        (choraPushEnv (baseObj M (M.natEmbed nh)) env) cEnv :=
      (stdNatF_eval M trPred (var 0) hstd hvar x _ cEnv).2 ⟨nh, hv⟩
    exact (andF_eval_canon M trPred (stdNatF (var 0)) _ hinner hstd hbody x _ cEnv).2
      ⟨hstdE, hbodyE⟩

theorem origSeqConcatF_eval_nat (M : UniverseModel.{u})
    (trPred : HigherObj M.Carrier → HigherObj M.Carrier → Prop)
    {d : ℕ} (c₁ c₂ c : ChoraTerm)
    (hc₁ : WellScopedChoraTerm d c₁ = true)
    (hc₂ : WellScopedChoraTerm d c₂ = true)
    (hc : WellScopedChoraTerm d c = true)
    (h : WellScopedChora d 0 (origSeqConcatF.{u} c₁ c₂ c) = true)
    (x : HigherObj M.Carrier) (env : Fin d → HigherObj M.Carrier)
    (cEnv : Fin 0 → MetaClass M.Carrier)
    (nc₁ nc₂ nc : ℕ)
    (hc₁e : ChoraEvalTerm M c₁ hc₁ x env = baseObj M (M.natEmbed nc₁))
    (hc₂e : ChoraEvalTerm M c₂ hc₂ x env = baseObj M (M.natEmbed nc₂))
    (hce : ChoraEvalTerm M c hc x env = baseObj M (M.natEmbed nc)) :
    ChoraEvalWith M trPred (origSeqConcatF.{u} c₁ c₂ c) h x env cEnv ↔
      ∃ a b : List ℕ, nc₁ = origEncode a ∧ nc₂ = origEncode b ∧
        nc = origEncode (a ++ b) := by
  have hvar0₁ : WellScopedChoraTerm (d + 1) (var 0) = true :=
    wellScoped_var (d := d + 1) (by omega)
  have hstd₁ : WellScopedChora (d + 1) 0 (stdNatF (var 0)) = true :=
    stdNatF_wellScoped hvar0₁
  have hvar1₂ : WellScopedChoraTerm (d + 2) (var 1) = true :=
    wellScoped_var (d := d + 2) (k := 1) (by omega)
  have hvar0₂ : WellScopedChoraTerm (d + 2) (var 0) = true :=
    wellScoped_var (d := d + 2) (by omega)
  have hstd₂ : WellScopedChora (d + 2) 0 (stdNatF (var 0)) = true :=
    stdNatF_wellScoped hvar0₂
  have hc₁2 : WellScopedChoraTerm (d + 2) (liftTerm 2 c₁) = true :=
    wellScoped_liftTerm 2 hc₁
  have hc₂2 : WellScopedChoraTerm (d + 2) (liftTerm 2 c₂) = true :=
    wellScoped_liftTerm 2 hc₂
  have hc2 : WellScopedChoraTerm (d + 2) (liftTerm 2 c) = true :=
    wellScoped_liftTerm 2 hc
  have hInner : WellScopedChora (d + 2) 0
      (origSeqConcatInnerF.{u} (liftTerm 2 c₁) (liftTerm 2 c₂)
        (liftTerm 2 c) (var 1) (var 0)) = true :=
    origSeqConcatInnerF_wellScoped hc₁2 hc₂2 hc2 hvar1₂ hvar0₂
  have hInnerAnd : WellScopedChora (d + 2) 0
      (andF (stdNatF (var 0))
        (origSeqConcatInnerF.{u} (liftTerm 2 c₁) (liftTerm 2 c₂)
          (liftTerm 2 c) (var 1) (var 0))) = true :=
    andF_wellScoped hstd₂ hInner
  have hInnerExists : WellScopedChora (d + 1) 0
      (existsF (andF (stdNatF (var 0))
        (origSeqConcatInnerF.{u} (liftTerm 2 c₁) (liftTerm 2 c₂)
          (liftTerm 2 c) (var 1) (var 0)))) = true :=
    existsF_wellScoped hInnerAnd
  have hOuterAnd : WellScopedChora (d + 1) 0
      (andF (stdNatF (var 0))
        (existsF (andF (stdNatF (var 0))
          (origSeqConcatInnerF.{u} (liftTerm 2 c₁) (liftTerm 2 c₂)
            (liftTerm 2 c) (var 1) (var 0))))) = true :=
    andF_wellScoped hstd₁ hInnerExists
  unfold origSeqConcatF
  rw [existsF_eval_canon M trPred _ h hOuterAnd x env cEnv]
  constructor
  · rintro ⟨y₁, hy₁⟩
    have hparts₁ := (andF_eval_canon M trPred (stdNatF (var 0)) _
      hOuterAnd hstd₁ hInnerExists x (choraPushEnv y₁ env) cEnv).1 hy₁
    rcases hparts₁ with ⟨hy₁Std, hy₁Ex⟩
    rcases origSeqNatWitness M trPred y₁ x env hstd₁ hy₁Std with ⟨nh₁, rfl⟩
    have hy₁Ex' := (existsF_eval_canon M trPred _ hInnerExists hInnerAnd x
      (choraPushEnv (baseObj M (M.natEmbed nh₁)) env) cEnv).1 hy₁Ex
    rcases hy₁Ex' with ⟨y₂, hy₂⟩
    have hparts₂ := (andF_eval_canon M trPred (stdNatF (var 0)) _
      hInnerAnd hstd₂ hInner x
      (choraPushEnv y₂ (choraPushEnv (baseObj M (M.natEmbed nh₁)) env)) cEnv).1 hy₂
    rcases hparts₂ with ⟨hy₂Std, hyInnerEval⟩
    rcases origSeqNatWitness M trPred y₂ x
      (choraPushEnv (baseObj M (M.natEmbed nh₁)) env) hstd₂ hy₂Std with ⟨nh₂, rfl⟩
    have hc₁E : ChoraEvalTerm M (liftTerm 2 c₁) hc₁2 x
        (choraPushEnv (baseObj M (M.natEmbed nh₂))
          (choraPushEnv (baseObj M (M.natEmbed nh₁)) env)) =
        baseObj M (M.natEmbed nc₁) := by
      rw [origSeqEvalLiftTwo M c₁ hc₁2 _ _ x env hc₁, hc₁e]
    have hc₂E : ChoraEvalTerm M (liftTerm 2 c₂) hc₂2 x
        (choraPushEnv (baseObj M (M.natEmbed nh₂))
          (choraPushEnv (baseObj M (M.natEmbed nh₁)) env)) =
        baseObj M (M.natEmbed nc₂) := by
      rw [origSeqEvalLiftTwo M c₂ hc₂2 _ _ x env hc₂, hc₂e]
    have hcE : ChoraEvalTerm M (liftTerm 2 c) hc2 x
        (choraPushEnv (baseObj M (M.natEmbed nh₂))
          (choraPushEnv (baseObj M (M.natEmbed nh₁)) env)) =
        baseObj M (M.natEmbed nc) := by
      rw [origSeqEvalLiftTwo M c hc2 _ _ x env hc, hce]
    have hv₁ : ChoraEvalTerm M (var 1) hvar1₂ x
        (choraPushEnv (baseObj M (M.natEmbed nh₂))
          (choraPushEnv (baseObj M (M.natEmbed nh₁)) env)) =
        baseObj M (M.natEmbed nh₁) :=
      origSeqEvalVarOne M _ _ x env hvar1₂
    have hv₂ : ChoraEvalTerm M (var 0) hvar0₂ x
        (choraPushEnv (baseObj M (M.natEmbed nh₂))
          (choraPushEnv (baseObj M (M.natEmbed nh₁)) env)) =
        baseObj M (M.natEmbed nh₂) :=
      choraEvalTerm_var_zero M _ x _ hvar0₂
    have hInnerEval' := (origSeqConcatInnerF_eval_nat M trPred
      (liftTerm 2 c₁) (liftTerm 2 c₂) (liftTerm 2 c) (var 1) (var 0)
      hc₁2 hc₂2 hc2 hvar1₂ hvar0₂ hInner x _ cEnv
      nc₁ nc₂ nc nh₁ nh₂ hc₁E hc₂E hcE hv₁ hv₂).1 hyInnerEval
    rcases hInnerEval' with ⟨nh, hsem⟩
    rcases hsem with
      ⟨⟨a, haLen, haCode⟩, ⟨b, hbLen, hbCode⟩, hsum,
        ⟨e, heLen, heCode⟩, hleft, hright⟩
    have heq : e = a ++ b := by
      refine List.ext_getElem ?_ ?_
      · simp [heLen, haLen, hbLen, hsum]
      · intro i hi_e hi_ab
        by_cases hi₁ : i < a.length
        · have hfac := hleft i (by omega)
          rw [haCode, heCode] at hfac
          rw [origEncode_factorization_nthPrime a i,
            origEncode_factorization_nthPrime e i] at hfac
          have hia : i < a.length := hi₁
          have hie : i < e.length := hi_e
          simp only [hia, hie, dite_true] at hfac
          rw [← hfac]
          have hget : (a ++ b)[i] = a[i] := by
            simp [List.getElem_append, hi₁]
          rw [hget]
        · have hia : ¬ i < a.length := hi₁
          let j := i - a.length
          have hjlt : j < b.length := by
            simp only [List.length_append] at hi_ab
            omega
          have hidx : a.length + j = i := by omega
          have hfac := hright j i (by omega) (by omega)
          rw [hbCode, heCode] at hfac
          rw [origEncode_factorization_nthPrime b j,
            origEncode_factorization_nthPrime e i] at hfac
          have hie : i < e.length := hi_e
          have hjb : j < b.length := hjlt
          simp only [hie, hjb, dite_true] at hfac
          have hget : (a ++ b)[i] = b[j] := by
            simp [List.getElem_append, hia, j]
          exact hfac.symm.trans hget.symm
    exact ⟨a, b, haCode, hbCode, by rw [heCode, heq]⟩
  · rintro ⟨a, b, haCode, hbCode, hcCode⟩
    let nh₁ := a.length
    let nh₂ := b.length
    refine ⟨baseObj M (M.natEmbed nh₁), ?_⟩
    have hv₁ : ChoraEvalTerm M (var 0) hvar0₁ x
        (choraPushEnv (baseObj M (M.natEmbed nh₁)) env) =
        baseObj M (M.natEmbed nh₁) :=
      choraEvalTerm_var_zero M _ x env hvar0₁
    have hstd₁E : ChoraEvalWith M trPred (stdNatF (var 0)) hstd₁ x
        (choraPushEnv (baseObj M (M.natEmbed nh₁)) env) cEnv :=
      (stdNatF_eval M trPred (var 0) hstd₁ hvar0₁ x _ cEnv).2 ⟨nh₁, hv₁⟩
    refine (andF_eval_canon M trPred (stdNatF (var 0)) _
      hOuterAnd hstd₁ hInnerExists x _ cEnv).2 ⟨hstd₁E, ?_⟩
    refine (existsF_eval_canon M trPred _ hInnerExists hInnerAnd x _ cEnv).2 ?_
    refine ⟨baseObj M (M.natEmbed nh₂), ?_⟩
    have hv₂ : ChoraEvalTerm M (var 0) hvar0₂ x
        (choraPushEnv (baseObj M (M.natEmbed nh₂))
          (choraPushEnv (baseObj M (M.natEmbed nh₁)) env)) =
        baseObj M (M.natEmbed nh₂) :=
      choraEvalTerm_var_zero M _ x _ hvar0₂
    have hstd₂E : ChoraEvalWith M trPred (stdNatF (var 0)) hstd₂ x
        (choraPushEnv (baseObj M (M.natEmbed nh₂))
          (choraPushEnv (baseObj M (M.natEmbed nh₁)) env)) cEnv :=
      (stdNatF_eval M trPred (var 0) hstd₂ hvar0₂ x _ cEnv).2 ⟨nh₂, hv₂⟩
    refine (andF_eval_canon M trPred (stdNatF (var 0)) _
      hInnerAnd hstd₂ hInner x _ cEnv).2 ⟨hstd₂E, ?_⟩
    have hc₁E : ChoraEvalTerm M (liftTerm 2 c₁) hc₁2 x
        (choraPushEnv (baseObj M (M.natEmbed nh₂))
          (choraPushEnv (baseObj M (M.natEmbed nh₁)) env)) =
        baseObj M (M.natEmbed nc₁) := by
      rw [origSeqEvalLiftTwo M c₁ hc₁2 _ _ x env hc₁, hc₁e]
    have hc₂E : ChoraEvalTerm M (liftTerm 2 c₂) hc₂2 x
        (choraPushEnv (baseObj M (M.natEmbed nh₂))
          (choraPushEnv (baseObj M (M.natEmbed nh₁)) env)) =
        baseObj M (M.natEmbed nc₂) := by
      rw [origSeqEvalLiftTwo M c₂ hc₂2 _ _ x env hc₂, hc₂e]
    have hcE : ChoraEvalTerm M (liftTerm 2 c) hc2 x
        (choraPushEnv (baseObj M (M.natEmbed nh₂))
          (choraPushEnv (baseObj M (M.natEmbed nh₁)) env)) =
        baseObj M (M.natEmbed nc) := by
      rw [origSeqEvalLiftTwo M c hc2 _ _ x env hc, hce]
    have hv₁' : ChoraEvalTerm M (var 1) hvar1₂ x
        (choraPushEnv (baseObj M (M.natEmbed nh₂))
          (choraPushEnv (baseObj M (M.natEmbed nh₁)) env)) =
        baseObj M (M.natEmbed nh₁) :=
      origSeqEvalVarOne M _ _ x env hvar1₂
    have hleft : ∀ k : ℕ, k < nh₁ →
        (nc₁ + 1).factorization (nthPrime (k + 1)) =
          (nc + 1).factorization (nthPrime (k + 1)) := by
      intro k hk
      rw [haCode, hcCode]
      rw [origEncode_factorization_nthPrime a k,
        origEncode_factorization_nthPrime (a ++ b) k]
      have hka : k < a.length := hk
      have hkab : k < (a ++ b).length := by
        simp only [List.length_append]
        omega
      simp only [hka, hkab, dite_true]
      simp [List.getElem_append, hka]
    have hright : ∀ j k : ℕ, j < nh₂ → nh₁ + j = k →
        (nc₂ + 1).factorization (nthPrime (j + 1)) =
          (nc + 1).factorization (nthPrime (k + 1)) := by
      intro j k hj hjk
      rw [hbCode, hcCode]
      rw [origEncode_factorization_nthPrime b j,
        origEncode_factorization_nthPrime (a ++ b) k]
      have hjb : j < b.length := hj
      have hkab : k < (a ++ b).length := by
        simp only [List.length_append]
        omega
      simp only [hjb, hkab, dite_true]
      have hk : k = a.length + j := by omega
      subst k
      have hnlt : ¬ nh₁ + j < a.length := by
        dsimp [nh₁]
        omega
      have hidx : nh₁ + j - a.length = j := by
        dsimp [nh₁]
        omega
      simp [List.getElem_append, hnlt, hidx]
    have hsem :
        (∃ a' : List ℕ, a'.length = nh₁ ∧ nc₁ = origEncode a') ∧
        (∃ b' : List ℕ, b'.length = nh₂ ∧ nc₂ = origEncode b') ∧
        nh₁ + nh₂ = (a ++ b).length ∧
        (∃ e : List ℕ, e.length = (a ++ b).length ∧ nc = origEncode e) ∧
        (∀ k : ℕ, k < nh₁ →
          (nc₁ + 1).factorization (nthPrime (k + 1)) =
            (nc + 1).factorization (nthPrime (k + 1))) ∧
        (∀ j k : ℕ, j < nh₂ → nh₁ + j = k →
          (nc₂ + 1).factorization (nthPrime (j + 1)) =
            (nc + 1).factorization (nthPrime (k + 1))) :=
      ⟨⟨a, rfl, haCode⟩, ⟨b, rfl, hbCode⟩, by simp [nh₁, nh₂],
        ⟨a ++ b, rfl, hcCode⟩, hleft, hright⟩
    exact (origSeqConcatInnerF_eval_nat M trPred
      (liftTerm 2 c₁) (liftTerm 2 c₂) (liftTerm 2 c) (var 1) (var 0)
      hc₁2 hc₂2 hc2 hvar1₂ hvar0₂ hInner x _ cEnv
      nc₁ nc₂ nc nh₁ nh₂ hc₁E hc₂E hcE hv₁' hv₂).2
      ⟨(a ++ b).length, hsem⟩
