/-
Copyright (c) 2026 Project Chora. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Project Chora
-/
module

public import Chora.KuratowskiEnv
public import Chora.NatPairDef

/-!
# Block-2 five-slot records with a finite environment

This module packages five base fields together with a Layer `(1, 2)` environment
inside a Block-2 object, and proves exact construction, uniqueness and
`MetaClass` satisfaction.
-/

set_option linter.style.longLine false
set_option linter.unusedSimpArgs false
set_option linter.style.multiGoal false
@[expose] public section

universe u

/-- A term is in Block 1 when it is the target of a membership edge from Block 0. -/
def isBlock1F (t : ChoraTerm) : ChoraFormula :=
  existsF (existsF (andF (baseF (var 1)) (andF (notF (baseF (var 0)))
    (andF (.m (var 1) (var 0)) (sameBlockF (liftTerm 2 t) (var 0))))))

/-- A higher object has no base object in the members of any of its members. -/
def IsLayer12Like (M : UniverseModel.{u}) (e : HigherObj M.Carrier) : Prop :=
  ∀ s, higherMem M s e → ∀ z : M.Carrier, ¬ higherMem M (baseObj M z) s

/-- Object-language Layer `(1, 2)` isolation. -/
def isLayer12LikeF (e : ChoraTerm) : ChoraFormula :=
  forallF (impF (.m (var 0) (liftTerm 1 e))
    (forallF (impF (baseF (var 0)) (notF (.m (var 0) (var 1))))))

/-- A field lookup in a record object. -/
def recFieldF (r slot v : ChoraTerm) : ChoraFormula :=
  existsF (andF (.m (var 0) (liftTerm 1 r))
    (isKPairF (var 0) (liftTerm 1 slot) (liftTerm 1 v)))

/-- Assert the presence of the `k`-th constant record slot. -/
def recSlotF (k : ℕ) (r v : ChoraTerm) : ChoraFormula :=
  existsF (andF (constNatF k (var 0))
    (recFieldF (liftTerm 1 r) (var 0) (liftTerm 1 v)))

/-- The five permitted `(slot, value)` pairs. -/
def recKnownF (f0 f1 f2 f3 f4 s v : ChoraTerm) : ChoraFormula :=
  orF (andF (constNatF 0 s) (.e v f0))
    (orF (andF (constNatF 1 s) (.e v f1))
      (orF (andF (constNatF 2 s) (.e v f2))
        (orF (andF (constNatF 3 s) (.e v f3))
          (andF (constNatF 4 s) (.e v f4)))))

/-- Object-language five-slot record with an environment in the last slot. -/
def recTotalF (r f0 f1 f2 f3 f4 : ChoraTerm) : ChoraFormula :=
  forallF (forallF (impF
    (andF (stdNatF (var 1)) (andF (baseF (var 0))
      (recFieldF (liftTerm 2 r) (var 1) (var 0))))
    (recKnownF (liftTerm 2 f0) (liftTerm 2 f1) (liftTerm 2 f2)
      (liftTerm 2 f3) (liftTerm 2 f4) (var 1) (var 0))))

/-- All Layer `(1, 2)` members of a record are its environment slot. -/
def recUniqueF (r E : ChoraTerm) : ChoraFormula :=
  forallF (impF
    (andF (.m (var 0) (liftTerm 1 r)) (isLayer12LikeF (var 0)))
    (.e (var 0) (liftTerm 1 E)))

/-- Object-language five-slot record with an environment in the last slot. -/
def rec5F (r f0 f1 f2 f3 f4 E : ChoraTerm) : ChoraFormula :=
  andF (baseF f0) (andF (baseF f1) (andF (baseF f2) (andF (baseF f3) (andF (baseF f4)
    (andF (isBlock1F E) (andF (isLayer12LikeF E)
      (andF (recSlotF 0 r f0) (andF (recSlotF 1 r f1) (andF (recSlotF 2 r f2)
        (andF (recSlotF 3 r f3) (andF (recSlotF 4 r f4)
          (andF (.m E r)
            (andF (recTotalF r f0 f1 f2 f3 f4) (recUniqueF r E))))))))))))))

/-- Exact semantics of a five-slot record with an environment. -/
structure Rec5Sem (M : UniverseModel.{u}) (r : HigherObj M.Carrier)
    (f0 f1 f2 f3 f4 : M.Carrier) (E : HigherObj M.Carrier) : Prop where
  blockOne : E.1 = 1
  layer12 : IsLayer12Like M E
  field0 : ∃ p : HigherObj M.Carrier, higherMem M p r ∧ IsKPairSem M p (M.natEmbed 0) f0
  field1 : ∃ p : HigherObj M.Carrier, higherMem M p r ∧ IsKPairSem M p (M.natEmbed 1) f1
  field2 : ∃ p : HigherObj M.Carrier, higherMem M p r ∧ IsKPairSem M p (M.natEmbed 2) f2
  field3 : ∃ p : HigherObj M.Carrier, higherMem M p r ∧ IsKPairSem M p (M.natEmbed 3) f3
  field4 : ∃ p : HigherObj M.Carrier, higherMem M p r ∧ IsKPairSem M p (M.natEmbed 4) f4
  envMem : higherMem M E r
  total : ∀ p : HigherObj M.Carrier, higherMem M p r →
    ∀ (k : ℕ) (v : M.Carrier), IsKPairSem M p (M.natEmbed k) v →
      (k = 0 ∧ v = f0) ∨ (k = 1 ∧ v = f1) ∨ (k = 2 ∧ v = f2) ∨
        (k = 3 ∧ v = f3) ∨ (k = 4 ∧ v = f4)
  layerUnique : ∀ e : HigherObj M.Carrier, higherMem M e r →
    IsLayer12Like M e → e = E

/-- The Block-2 five-slot-plus-environment record constructor. -/
def mkRec5 (M : UniverseModel.{u}) (f0 f1 f2 f3 f4 : M.Carrier)
    (E : HigherObj M.Carrier) : HigherObj M.Carrier :=
  match E with
  | ⟨1, uE⟩ =>
      ⟨2, ⟨0, fun u =>
        u = ⟨1, kPair (M.natEmbed 0) f0⟩ ∨
        u = ⟨1, kPair (M.natEmbed 1) f1⟩ ∨
        u = ⟨1, kPair (M.natEmbed 2) f2⟩ ∨
        u = ⟨1, kPair (M.natEmbed 3) f3⟩ ∨
        u = ⟨1, kPair (M.natEmbed 4) f4⟩ ∨
        u = uE⟩⟩
  | _ => ⟨2, ⟨0, fun _ => False⟩⟩

/-- Satisfaction packaging for a five-slot record predicate. -/
def mkSatMetaClass (M : UniverseModel.{u})
    (P : M.Carrier → M.Carrier → M.Carrier → M.Carrier → M.Carrier →
      HigherObj M.Carrier → Prop) : MetaClass M.Carrier :=
  fun r => ∃ f0 f1 f2 f3 f4 E, Rec5Sem M r f0 f1 f2 f3 f4 E ∧ P f0 f1 f2 f3 f4 E

theorem isBlock1F_wellScoped {d : ℕ} {t : ChoraTerm}
    (ht : WellScopedChoraTerm d t = true) :
    WellScopedChora d 0 (isBlock1F t) = true := by
  unfold isBlock1F
  apply existsF_wellScoped
  apply existsF_wellScoped
  apply andF_wellScoped
  · exact baseF_wellScoped (wellScoped_var (d := d + 2) (k := 1) (by omega))
  apply andF_wellScoped
  · exact notF_wellScoped (baseF_wellScoped (wellScoped_var (d := d + 2) (by omega)))
  apply andF_wellScoped
  · exact memF_wellScoped (wellScoped_var (d := d + 2) (k := 1) (by omega))
      (wellScoped_var (d := d + 2) (by omega))
  · exact sameBlockF_wellScoped (wellScoped_liftTerm 2 ht)
      (wellScoped_var (d := d + 2) (by omega))

theorem isBlock1F_noTr (t : ChoraTerm) : noTr (isBlock1F t) = true := by
  simp [isBlock1F, existsF, andF, notF, noTr, baseF_noTr, sameBlockF_noTr]

theorem isBlock1F_len_le (t : ChoraTerm) :
    (isBlock1F t).len ≤ 100000 * (encodeChoraTerm t).length + 10000000 := by
  have hb1 := baseF_len_le (var 1)
  have hb0 := baseF_len_le (var 0)
  have hmem := memF_len (var 1) (var 0)
  have hsame := sameBlockF_len_le (liftTerm 2 t) (var 0)
  have ht := liftTerm_len_le 2 t
  have h0 := var_len 0
  have h1 := var_len 1
  simp only [isBlock1F, existsF_len, andF_len, notF_len]
  omega


private theorem block1_of_mem_block0 {M : UniverseModel.{u}}
    {x y : HigherObj M.Carrier} (hx : x.1 = 0) (hxy : higherMem M x y) :
    y.1 = 0 ∨ y.1 = 1 := by
  rcases x with ⟨mx, xx⟩
  have hmx : mx = 0 := hx
  subst mx
  rcases y with ⟨my, yy⟩
  cases my with
  | zero => exact Or.inl rfl
  | succ my =>
      cases my with
      | zero => exact Or.inr rfl
      | succ my =>
          rcases yy with ⟨ky, Y⟩
          cases ky <;> simp [higherMem] at hxy

theorem isBlock1F_eval (M : UniverseModel.{u})
    (trPred : HigherObj M.Carrier → HigherObj M.Carrier → Prop) {d : ℕ} (t : ChoraTerm)
    (ht : WellScopedChoraTerm d t = true)
    (h : WellScopedChora d 0 (isBlock1F t) = true)
    (x : HigherObj M.Carrier) (env : Fin d → HigherObj M.Carrier)
    (cEnv : Fin 0 → MetaClass M.Carrier) :
    ChoraEvalWith M trPred (isBlock1F t) h x env cEnv ↔
      (ChoraEvalTerm M t ht x env).1 = 1 := by
  have h' : WellScopedChora d 0
      (existsF (existsF (andF (baseF (var 1)) (andF (notF (baseF (var 0)))
        (andF (.m (var 1) (var 0)) (sameBlockF (liftTerm 2 t) (var 0))))))) = true := by
    simpa only [isBlock1F] using h
  have hb0 : WellScopedChora (d + 2) 0 (baseF (var 0)) = true :=
    baseF_wellScoped (wellScoped_var (d := d + 2) (by omega))
  rw [choraEvalWith_proof_irrel M trPred (isBlock1F t) h h' x env cEnv]
  simp only [isBlock1F, existsF, andF, notF, ChoraEvalWith,
    choraEvalWith_proof_irrel M trPred (baseF (var 0)) _ hb0 x _ cEnv,
    baseF_eval M trPred (var 1) _ (wellScoped_var (d := d + 2) (k := 1) (by omega)),
    baseF_eval M trPred (var 0) _ (wellScoped_var (d := d + 2) (by omega)),
    sameBlockF_eval M trPred (liftTerm 2 t) (var 0) _
      (wellScoped_liftTerm 2 ht) (wellScoped_var (d := d + 2) (by omega)),
    choraEvalTerm_var_zero, choraEvalTerm_var_succ_auto,
    choraEvalTerm_liftTerm_succ, choraEvalTerm_liftTerm_zero_auto,
    choraEvalTerm_proof_irrel M d t _ ht]
  simp only [sameBlock_iff M]
  constructor
  · rintro ⟨xObj, yObj, hx, hy, hmem, hsame⟩
    have hy' : yObj.1 ≠ 0 := by
      intro hy0
      apply hy
      have hcan : ChoraEvalWith M trPred (baseF (var 0)) hb0 x
          (choraPushEnv yObj (choraPushEnv xObj env)) cEnv :=
        (baseF_eval M trPred (var 0) hb0 (wellScoped_var (d := d + 2) (by omega))
          x (choraPushEnv yObj (choraPushEnv xObj env)) cEnv).2
          (by simpa [choraEvalTerm_var_zero] using hy0)
      exact (choraEvalWith_proof_irrel M trPred (baseF (var 0)) _
        hb0 x (choraPushEnv yObj (choraPushEnv xObj env)) cEnv).2 hcan
    have hy01 := block1_of_mem_block0 hx hmem
    rcases hy01 with hy0 | hy1
    · exact absurd hy0 hy'
    · exact hsame.trans hy1
  · intro ht1
    refine ⟨baseObj M (M.natEmbed 0), ⟨1, ⟨0, fun _ => True⟩⟩, rfl, ?_, ?_, ht1⟩
    · intro hev
      have hcan : ChoraEvalWith M trPred (baseF (var 0)) hb0 x
          (choraPushEnv ⟨1, ⟨0, fun _ => True⟩⟩
            (choraPushEnv (baseObj M (M.natEmbed 0)) env)) cEnv :=
        (choraEvalWith_proof_irrel M trPred (baseF (var 0)) _ hb0 x _ cEnv).1 hev
      have h0 := (baseF_eval M trPred (var 0) hb0 (wellScoped_var (d := d + 2) (by omega))
        x _ cEnv).1 hcan
      simp [choraEvalTerm_var_zero] at h0
    exact (higherMem_lift M (m := 0) (x := M.natEmbed 0) (fun _ => True)).2 trivial

theorem isLayer12LikeF_wellScoped {d : ℕ} {e : ChoraTerm}
    (he : WellScopedChoraTerm d e = true) :
    WellScopedChora d 0 (isLayer12LikeF e) = true := by
  unfold isLayer12LikeF
  apply forallF_wellScoped
  apply impF_wellScoped
  · exact memF_wellScoped (wellScoped_var (d := d + 1) (by omega))
      (wellScoped_liftTerm 1 he)
  apply forallF_wellScoped
  apply impF_wellScoped
  · exact baseF_wellScoped (wellScoped_var (d := d + 2) (by omega))
  · exact notF_wellScoped (memF_wellScoped (wellScoped_var (d := d + 2) (by omega))
      (wellScoped_var (d := d + 2) (k := 1) (by omega)))

theorem isLayer12LikeF_noTr (e : ChoraTerm) : noTr (isLayer12LikeF e) = true := by
  simp [isLayer12LikeF, forallF, impF, notF, noTr, baseF_noTr]

theorem isLayer12LikeF_len_le (e : ChoraTerm) :
    (isLayer12LikeF e).len ≤ 100000 * (encodeChoraTerm e).length + 10000000 := by
  have hb := baseF_len_le (var 0)
  have hm1 := memF_len (var 0) (var 1)
  have hm2 := memF_len (var 0) (liftTerm 1 e)
  have hl := liftTerm_len_le 1 e
  have h0 := var_len 0
  have h1 := var_len 1
  simp only [isLayer12LikeF, forallF_len, impF_len, notF_len]
  omega

private theorem layer12Like_iff_pointwise (M : UniverseModel.{u}) (e : HigherObj M.Carrier) :
    (∀ s : HigherObj M.Carrier, higherMem M s e → ∀ z : HigherObj M.Carrier,
      z.1 = 0 → ¬ higherMem M z s) ↔ IsLayer12Like M e := by
  constructor
  · intro H s hs z
    exact H s hs (baseObj M z) rfl
  · intro H s hs z hz
    rcases exists_baseObj_of_zero hz with ⟨c, rfl⟩
    exact H s hs c

theorem isLayer12LikeF_eval (M : UniverseModel.{u})
    (trPred : HigherObj M.Carrier → HigherObj M.Carrier → Prop) {d : ℕ} (e : ChoraTerm)
    (he : WellScopedChoraTerm d e = true)
    (h : WellScopedChora d 0 (isLayer12LikeF e) = true)
    (x : HigherObj M.Carrier) (env : Fin d → HigherObj M.Carrier)
    (cEnv : Fin 0 → MetaClass M.Carrier) :
    ChoraEvalWith M trPred (isLayer12LikeF e) h x env cEnv ↔
      IsLayer12Like M (ChoraEvalTerm M e he x env) := by
  have h' : WellScopedChora d 0
      (forallF (impF (.m (var 0) (liftTerm 1 e))
        (forallF (impF (baseF (var 0)) (notF (.m (var 0) (var 1))))))) = true := by
    simpa only [isLayer12LikeF] using h
  rw [choraEvalWith_proof_irrel M trPred (isLayer12LikeF e) h h' x env cEnv]
  simp only [isLayer12LikeF, forallF, impF, notF, ChoraEvalWith,
    baseF_eval M trPred (var 0) _ (wellScoped_var (d := d + 2) (by omega)),
    choraEvalTerm_var_zero, choraEvalTerm_var_succ_auto,
    choraEvalTerm_liftTerm_succ, choraEvalTerm_liftTerm_zero_auto,
    choraEvalTerm_proof_irrel M d e _ he]
  classical
  simp only [not_not, not_exists, not_and]
  rw [layer12Like_iff_pointwise M]

theorem isLayer12Like_envObj (M : UniverseModel.{u}) {d : ℕ} (env : Fin d → M.Carrier) :
    IsLayer12Like M (envObj M env) := by
  intro s hs z
  rcases (mem_envObj_iff M env s).1 hs with ⟨i, rfl⟩
  simp [baseObj, kPairObj, higherMem]

theorem not_isLayer12Like_of_isKPairSem (M : UniverseModel.{u})
    {p : HigherObj M.Carrier} {a b : M.Carrier} (h : IsKPairSem M p a b) :
    ¬ IsLayer12Like M p := by
  intro hlayer
  rcases h.2.1 with ⟨s, hs, hshape⟩
  exact hlayer s hs a ((hshape (baseObj M a) rfl).2 (Or.inl rfl))

private theorem recFieldF_wellScoped {d : ℕ} {r slot v : ChoraTerm}
    (hr : WellScopedChoraTerm d r = true) (hs : WellScopedChoraTerm d slot = true)
    (hv : WellScopedChoraTerm d v = true) :
    WellScopedChora d 0 (recFieldF r slot v) = true := by
  unfold recFieldF
  apply existsF_wellScoped
  apply andF_wellScoped
  · exact memF_wellScoped (wellScoped_var (d := d + 1) (by omega)) (wellScoped_liftTerm 1 hr)
  · exact isKPairF_wellScoped (wellScoped_var (d := d + 1) (by omega))
      (wellScoped_liftTerm 1 hs) (wellScoped_liftTerm 1 hv)

private theorem recFieldF_noTr (r slot v : ChoraTerm) : noTr (recFieldF r slot v) = true := by
  simp [recFieldF, existsF, andF, noTr, isKPairF_noTr]

private theorem recFieldF_len_le (r slot v : ChoraTerm) :
    (recFieldF r slot v).len ≤ 400000 * ((encodeChoraTerm r).length +
      (encodeChoraTerm slot).length + (encodeChoraTerm v).length) + 40000000 := by
  have hm := memF_len (var 0) (liftTerm 1 r)
  have hk := isKPairF_len_le (var 0) (liftTerm 1 slot) (liftTerm 1 v)
  have hr := liftTerm_len_le 1 r
  have hs := liftTerm_len_le 1 slot
  have hv := liftTerm_len_le 1 v
  have h0 := var_len 0
  simp only [recFieldF, existsF_len, andF_len]
  omega

private theorem recFieldF_eval (M : UniverseModel.{u})
    (trPred : HigherObj M.Carrier → HigherObj M.Carrier → Prop) {d : ℕ}
    (r slot v : ChoraTerm)
    (hr : WellScopedChoraTerm d r = true) (hs : WellScopedChoraTerm d slot = true)
    (hv : WellScopedChoraTerm d v = true)
    (h : WellScopedChora d 0 (recFieldF r slot v) = true)
    (x : HigherObj M.Carrier) (env : Fin d → HigherObj M.Carrier)
    (cEnv : Fin 0 → MetaClass M.Carrier) :
    ChoraEvalWith M trPred (recFieldF r slot v) h x env cEnv ↔
      ∃ p : HigherObj M.Carrier, higherMem M p (ChoraEvalTerm M r hr x env) ∧
        ∃ av bv : M.Carrier,
          ChoraEvalTerm M slot hs x env = baseObj M av ∧
          ChoraEvalTerm M v hv x env = baseObj M bv ∧
          IsKPairSem M p av bv := by
  have h' : WellScopedChora d 0
      (existsF (andF (.m (var 0) (liftTerm 1 r))
        (isKPairF (var 0) (liftTerm 1 slot) (liftTerm 1 v)))) = true := by
    simpa only [recFieldF] using h
  rw [choraEvalWith_proof_irrel M trPred (recFieldF r slot v) h h' x env cEnv]
  delta recFieldF
  have hand : WellScopedChora (d + 1) 0
      (andF (.m (var 0) (liftTerm 1 r))
        (isKPairF (var 0) (liftTerm 1 slot) (liftTerm 1 v))) = true := h'
  simp only [existsF_eval M trPred]
  change (∃ y : HigherObj M.Carrier, ChoraEvalWith M trPred
    (andF (.m (var 0) (liftTerm 1 r))
      (isKPairF (var 0) (liftTerm 1 slot) (liftTerm 1 v))) hand x
      (choraPushEnv y env) cEnv) ↔ _
  simp only [andF_eval M trPred,
    isKPairF_eval M trPred (var 0) (liftTerm 1 slot) (liftTerm 1 v)
      (wellScoped_var (d := d + 1) (by omega)) (wellScoped_liftTerm 1 hs)
      (wellScoped_liftTerm 1 hv),
    choraEvalTerm_var_zero, choraEvalTerm_liftTerm_succ,
    choraEvalTerm_liftTerm_zero_auto,
    choraEvalTerm_proof_irrel M d slot _ hs, choraEvalTerm_proof_irrel M d v _ hv]
  constructor
  · rintro ⟨p, hp, av, bv, hs', hv', hk⟩
    refine ⟨p, ?_, av, bv, hs', hv', hk⟩
    simpa [ChoraEvalWith, choraEvalTerm_var_zero, choraEvalTerm_liftTerm_succ,
      choraEvalTerm_liftTerm_zero_auto,
      choraEvalTerm_proof_irrel M d r _ hr] using hp
  · rintro ⟨p, hp, av, bv, hs', hv', hk⟩
    refine ⟨p, ?_, av, bv, hs', hv', hk⟩
    simpa [ChoraEvalWith, choraEvalTerm_var_zero, choraEvalTerm_liftTerm_succ,
      choraEvalTerm_liftTerm_zero_auto,
      choraEvalTerm_proof_irrel M d r _ hr] using hp

private theorem recSlotF_wellScoped {d : ℕ} {k : ℕ} {r v : ChoraTerm}
    (hr : WellScopedChoraTerm d r = true) (hv : WellScopedChoraTerm d v = true) :
    WellScopedChora d 0 (recSlotF k r v) = true := by
  unfold recSlotF
  apply existsF_wellScoped
  apply andF_wellScoped
  · exact constNatF_wellScoped k (wellScoped_var (d := d + 1) (by omega))
  · exact recFieldF_wellScoped (wellScoped_liftTerm 1 hr)
      (wellScoped_var (d := d + 1) (by omega)) (wellScoped_liftTerm 1 hv)

private theorem recSlotF_noTr (k : ℕ) (r v : ChoraTerm) :
    noTr (recSlotF k r v) = true := by
  simp [recSlotF, existsF, andF, noTr, constNatF_noTr, recFieldF_noTr]

private theorem recSlotF_len_le (k : ℕ) (r v : ChoraTerm) :
    (recSlotF k r v).len ≤ 1000000 * ((encodeChoraTerm r).length +
      (encodeChoraTerm v).length) + 1000 * k + 200000000 := by
  have hc := constNatF_len_le k (var 0)
  have hf := recFieldF_len_le (liftTerm 1 r) (var 0) (liftTerm 1 v)
  have hr := liftTerm_len_le 1 r
  have hv := liftTerm_len_le 1 v
  have h0 := var_len 0
  simp only [recSlotF, existsF_len, andF_len]
  omega

private theorem recSlotF_eval (M : UniverseModel.{u})
    (trPred : HigherObj M.Carrier → HigherObj M.Carrier → Prop) {d : ℕ} (k : ℕ)
    (r v : ChoraTerm) (hr : WellScopedChoraTerm d r = true)
    (hv : WellScopedChoraTerm d v = true)
    (h : WellScopedChora d 0 (recSlotF k r v) = true)
    (x : HigherObj M.Carrier) (env : Fin d → HigherObj M.Carrier)
    (cEnv : Fin 0 → MetaClass M.Carrier) :
    ChoraEvalWith M trPred (recSlotF k r v) h x env cEnv ↔
      ∃ p : HigherObj M.Carrier, higherMem M p (ChoraEvalTerm M r hr x env) ∧
        ∃ vv : M.Carrier, ChoraEvalTerm M v hv x env = baseObj M vv ∧
          IsKPairSem M p (M.natEmbed k) vv := by
  have h' : WellScopedChora d 0
      (existsF (andF (constNatF k (var 0))
        (recFieldF (liftTerm 1 r) (var 0) (liftTerm 1 v)))) = true := by
    simpa only [recSlotF] using h
  rw [choraEvalWith_proof_irrel M trPred (recSlotF k r v) h h' x env cEnv]
  delta recSlotF
  have hand : WellScopedChora (d + 1) 0
      (andF (constNatF k (var 0))
        (recFieldF (liftTerm 1 r) (var 0) (liftTerm 1 v))) = true := h'
  simp only [existsF_eval M trPred]
  change (∃ y : HigherObj M.Carrier, ChoraEvalWith M trPred
    (andF (constNatF k (var 0))
      (recFieldF (liftTerm 1 r) (var 0) (liftTerm 1 v))) hand x
      (choraPushEnv y env) cEnv) ↔ _
  simp only [andF_eval M trPred,
    constNatF_eval M trPred k (var 0) _ (wellScoped_var (d := d + 1) (by omega)),
    recFieldF_eval M trPred (liftTerm 1 r) (var 0) (liftTerm 1 v)
      (wellScoped_liftTerm 1 hr) (wellScoped_var (d := d + 1) (by omega))
      (wellScoped_liftTerm 1 hv),
    choraEvalTerm_var_zero, choraEvalTerm_liftTerm_succ,
    choraEvalTerm_liftTerm_zero_auto,
    choraEvalTerm_proof_irrel M d r _ hr, choraEvalTerm_proof_irrel M d v _ hv]
  constructor
  · rintro ⟨y, hy, p, hp, av, bv, hsy, hv', hk⟩
    have hav : av = M.natEmbed k := by
      have hy' : y = baseObj M (M.natEmbed k) := by simpa using hy
      exact (baseObj_injective M (hy'.symm.trans hsy)).symm
    refine ⟨p, hp, bv, hv', ?_⟩
    simpa [hav] using hk
  · rintro ⟨p, hp, vv, hvE, hk⟩
    refine ⟨baseObj M (M.natEmbed k), ?_, p, hp, M.natEmbed k, vv, ?_, ?_, hk⟩
    · simp [choraEvalTerm_var_zero]
    · simp [choraEvalTerm_var_zero]
    · simpa [choraEvalTerm_liftTerm_succ, choraEvalTerm_liftTerm_zero_auto,
        choraEvalTerm_proof_irrel M d v _ hv] using hvE


/-- Pure propositional skeleton of the five permitted record slots. -/
private theorem recKnownF_logic {A0 B0 A1 B1 A2 B2 A3 B3 A4 B4 : Prop} :
    ((A0 → ¬B0) → (A1 → ¬B1) → (A2 → ¬B2) → (A3 → ¬B3) → ¬(A4 → ¬B4)) ↔
      (A0 ∧ B0) ∨ (A1 ∧ B1) ∨ (A2 ∧ B2) ∨ (A3 ∧ B3) ∨ (A4 ∧ B4) := by
  constructor
  · intro H
    by_cases h0 : A0 ∧ B0
    · exact Or.inl h0
    by_cases h1 : A1 ∧ B1
    · exact Or.inr (Or.inl h1)
    by_cases h2 : A2 ∧ B2
    · exact Or.inr (Or.inr (Or.inl h2))
    by_cases h3 : A3 ∧ B3
    · exact Or.inr (Or.inr (Or.inr (Or.inl h3)))
    have hp0 : A0 → ¬B0 := fun ha hb => h0 ⟨ha, hb⟩
    have hp1 : A1 → ¬B1 := fun ha hb => h1 ⟨ha, hb⟩
    have hp2 : A2 → ¬B2 := fun ha hb => h2 ⟨ha, hb⟩
    have hp3 : A3 → ¬B3 := fun ha hb => h3 ⟨ha, hb⟩
    have hneg := H hp0 hp1 hp2 hp3
    by_cases hA4 : A4
    · by_cases hB4 : B4
      · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨hA4, hB4⟩)))
      · exfalso
        exact hneg (fun _ => hB4)
    · exfalso
      exact hneg (fun h _ => absurd h hA4)
  · intro D hp0 hp1 hp2 hp3 h4
    rcases D with ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩
    · exact hp0 ha hb
    · exact hp1 ha hb
    · exact hp2 ha hb
    · exact hp3 ha hb
    · exact h4 ha hb

private theorem recKnownF_eval (M : UniverseModel.{u})
    (trPred : HigherObj M.Carrier → HigherObj M.Carrier → Prop) {d : ℕ}
    (f0 f1 f2 f3 f4 s v : ChoraTerm)
    (hf0 : WellScopedChoraTerm d f0 = true) (hf1 : WellScopedChoraTerm d f1 = true)
    (hf2 : WellScopedChoraTerm d f2 = true) (hf3 : WellScopedChoraTerm d f3 = true)
    (hf4 : WellScopedChoraTerm d f4 = true) (hs : WellScopedChoraTerm d s = true)
    (hv : WellScopedChoraTerm d v = true)
    (h : WellScopedChora d 0 (recKnownF f0 f1 f2 f3 f4 s v) = true)
    (x : HigherObj M.Carrier) (env : Fin d → HigherObj M.Carrier)
    (cEnv : Fin 0 → MetaClass M.Carrier) :
    ChoraEvalWith M trPred (recKnownF f0 f1 f2 f3 f4 s v) h x env cEnv ↔
      (ChoraEvalTerm M s hs x env = baseObj M (M.natEmbed 0) ∧
          ChoraEvalTerm M v hv x env = ChoraEvalTerm M f0 hf0 x env) ∨
      (ChoraEvalTerm M s hs x env = baseObj M (M.natEmbed 1) ∧
          ChoraEvalTerm M v hv x env = ChoraEvalTerm M f1 hf1 x env) ∨
      (ChoraEvalTerm M s hs x env = baseObj M (M.natEmbed 2) ∧
          ChoraEvalTerm M v hv x env = ChoraEvalTerm M f2 hf2 x env) ∨
      (ChoraEvalTerm M s hs x env = baseObj M (M.natEmbed 3) ∧
          ChoraEvalTerm M v hv x env = ChoraEvalTerm M f3 hf3 x env) ∨
      (ChoraEvalTerm M s hs x env = baseObj M (M.natEmbed 4) ∧
          ChoraEvalTerm M v hv x env = ChoraEvalTerm M f4 hf4 x env) := by
  have h' : WellScopedChora d 0
      (orF (andF (constNatF 0 s) (.e v f0))
        (orF (andF (constNatF 1 s) (.e v f1))
          (orF (andF (constNatF 2 s) (.e v f2))
            (orF (andF (constNatF 3 s) (.e v f3))
              (andF (constNatF 4 s) (.e v f4)))))) = true := by
    simpa only [recKnownF] using h
  rw [choraEvalWith_proof_irrel M trPred (recKnownF f0 f1 f2 f3 f4 s v) h h' x env cEnv]
  delta recKnownF
  simp only [orF, andF, ChoraEvalWith,
    constNatF_eval M trPred 0 s _ hs, constNatF_eval M trPred 1 s _ hs,
    constNatF_eval M trPred 2 s _ hs, constNatF_eval M trPred 3 s _ hs,
    constNatF_eval M trPred 4 s _ hs,
    choraEvalTerm_proof_irrel M d s _ hs,
    choraEvalTerm_proof_irrel M d v _ hv,
    choraEvalTerm_proof_irrel M d f0 _ hf0,
    choraEvalTerm_proof_irrel M d f1 _ hf1,
    choraEvalTerm_proof_irrel M d f2 _ hf2,
    choraEvalTerm_proof_irrel M d f3 _ hf3,
    choraEvalTerm_proof_irrel M d f4 _ hf4]
  classical
  simp only [not_and, not_not]
  exact recKnownF_logic

private theorem recKnownF_wellScoped {d : ℕ} {f0 f1 f2 f3 f4 s v : ChoraTerm}
    (hf0 : WellScopedChoraTerm d f0 = true) (hf1 : WellScopedChoraTerm d f1 = true)
    (hf2 : WellScopedChoraTerm d f2 = true) (hf3 : WellScopedChoraTerm d f3 = true)
    (hf4 : WellScopedChoraTerm d f4 = true) (hs : WellScopedChoraTerm d s = true)
    (hv : WellScopedChoraTerm d v = true) :
    WellScopedChora d 0 (recKnownF f0 f1 f2 f3 f4 s v) = true := by
  unfold recKnownF
  apply orF_wellScoped
  · apply andF_wellScoped
    · exact constNatF_wellScoped 0 hs
    · exact eqF_wellScoped hv hf0
  apply orF_wellScoped
  · apply andF_wellScoped
    · exact constNatF_wellScoped 1 hs
    · exact eqF_wellScoped hv hf1
  apply orF_wellScoped
  · apply andF_wellScoped
    · exact constNatF_wellScoped 2 hs
    · exact eqF_wellScoped hv hf2
  apply orF_wellScoped
  · apply andF_wellScoped
    · exact constNatF_wellScoped 3 hs
    · exact eqF_wellScoped hv hf3
  · apply andF_wellScoped
    · exact constNatF_wellScoped 4 hs
    · exact eqF_wellScoped hv hf4

private theorem recKnownF_noTr (f0 f1 f2 f3 f4 s v : ChoraTerm) :
    noTr (recKnownF f0 f1 f2 f3 f4 s v) = true := by
  simp [recKnownF, orF, andF, noTr, constNatF_noTr]

private theorem recKnownF_len_le (f0 f1 f2 f3 f4 s v : ChoraTerm) :
    (recKnownF f0 f1 f2 f3 f4 s v).len ≤ 1000000 *
      ((encodeChoraTerm f0).length + (encodeChoraTerm f1).length +
        (encodeChoraTerm f2).length + (encodeChoraTerm f3).length +
        (encodeChoraTerm f4).length + (encodeChoraTerm s).length +
        (encodeChoraTerm v).length) + 100000000 := by
  have hc0 := constNatF_len_le 0 s
  have hc1 := constNatF_len_le 1 s
  have hc2 := constNatF_len_le 2 s
  have hc3 := constNatF_len_le 3 s
  have hc4 := constNatF_len_le 4 s
  have he0 := eqF_len v f0
  have he1 := eqF_len v f1
  have he2 := eqF_len v f2
  have he3 := eqF_len v f3
  have he4 := eqF_len v f4
  simp only [recKnownF, orF_len, andF_len]
  omega

theorem rec5F_wellScoped {d : ℕ} {r f0 f1 f2 f3 f4 E : ChoraTerm}
    (hr : WellScopedChoraTerm d r = true)
    (hf0 : WellScopedChoraTerm d f0 = true) (hf1 : WellScopedChoraTerm d f1 = true)
    (hf2 : WellScopedChoraTerm d f2 = true) (hf3 : WellScopedChoraTerm d f3 = true)
    (hf4 : WellScopedChoraTerm d f4 = true) (hE : WellScopedChoraTerm d E = true) :
    WellScopedChora d 0 (rec5F r f0 f1 f2 f3 f4 E) = true := by
  unfold rec5F recTotalF recUniqueF
  apply andF_wellScoped
  · exact baseF_wellScoped hf0
  apply andF_wellScoped
  · exact baseF_wellScoped hf1
  apply andF_wellScoped
  · exact baseF_wellScoped hf2
  apply andF_wellScoped
  · exact baseF_wellScoped hf3
  apply andF_wellScoped
  · exact baseF_wellScoped hf4
  apply andF_wellScoped
  · exact isBlock1F_wellScoped hE
  apply andF_wellScoped
  · exact isLayer12LikeF_wellScoped hE
  apply andF_wellScoped
  · exact recSlotF_wellScoped (k := 0) hr hf0
  apply andF_wellScoped
  · exact recSlotF_wellScoped (k := 1) hr hf1
  apply andF_wellScoped
  · exact recSlotF_wellScoped (k := 2) hr hf2
  apply andF_wellScoped
  · exact recSlotF_wellScoped (k := 3) hr hf3
  apply andF_wellScoped
  · exact recSlotF_wellScoped (k := 4) hr hf4
  apply andF_wellScoped
  · exact memF_wellScoped hE hr
  apply andF_wellScoped
  · apply forallF_wellScoped; apply forallF_wellScoped; apply impF_wellScoped
    · apply andF_wellScoped
      · exact stdNatF_wellScoped (wellScoped_var (d := d + 2) (k := 1) (by omega))
      apply andF_wellScoped
      · exact baseF_wellScoped (wellScoped_var (d := d + 2) (by omega))
      · exact recFieldF_wellScoped (wellScoped_liftTerm 2 hr)
          (wellScoped_var (d := d + 2) (k := 1) (by omega))
          (wellScoped_var (d := d + 2) (by omega))
    · exact recKnownF_wellScoped (wellScoped_liftTerm 2 hf0) (wellScoped_liftTerm 2 hf1)
        (wellScoped_liftTerm 2 hf2) (wellScoped_liftTerm 2 hf3) (wellScoped_liftTerm 2 hf4)
        (wellScoped_var (d := d + 2) (k := 1) (by omega))
        (wellScoped_var (d := d + 2) (by omega))
  · apply forallF_wellScoped; apply impF_wellScoped
    · apply andF_wellScoped
      · exact memF_wellScoped (wellScoped_var (d := d + 1) (by omega)) (wellScoped_liftTerm 1 hr)
      · exact isLayer12LikeF_wellScoped (wellScoped_var (d := d + 1) (by omega))
    · exact eqF_wellScoped (wellScoped_var (d := d + 1) (by omega)) (wellScoped_liftTerm 1 hE)


theorem rec5F_noTr (r f0 f1 f2 f3 f4 E : ChoraTerm) :
    noTr (rec5F r f0 f1 f2 f3 f4 E) = true := by
  simp [rec5F, recTotalF, recUniqueF, andF, forallF, impF, orF, existsF, noTr, baseF_noTr,
    stdNatF_noTr, isBlock1F_noTr, isLayer12LikeF_noTr, recFieldF_noTr,
    recSlotF_noTr, recKnownF_noTr]

theorem rec5F_len_le (r f0 f1 f2 f3 f4 E : ChoraTerm) :
    (rec5F r f0 f1 f2 f3 f4 E).len ≤ 100000000 *
      ((encodeChoraTerm r).length + (encodeChoraTerm f0).length +
        (encodeChoraTerm f1).length + (encodeChoraTerm f2).length +
        (encodeChoraTerm f3).length + (encodeChoraTerm f4).length +
        (encodeChoraTerm E).length) + 2000000000 := by
  have hb0 := baseF_len_le f0
  have hb1 := baseF_len_le f1
  have hb2 := baseF_len_le f2
  have hb3 := baseF_len_le f3
  have hb4 := baseF_len_le f4
  have hblk := isBlock1F_len_le E
  have hlay := isLayer12LikeF_len_le E
  have hs0 := recSlotF_len_le 0 r f0
  have hs1 := recSlotF_len_le 1 r f1
  have hs2 := recSlotF_len_le 2 r f2
  have hs3 := recSlotF_len_le 3 r f3
  have hs4 := recSlotF_len_le 4 r f4
  have hmem := memF_len E r
  have hfield := recFieldF_len_le (liftTerm 2 r) (var 1) (var 0)
  have hknown := recKnownF_len_le (liftTerm 2 f0) (liftTerm 2 f1) (liftTerm 2 f2)
    (liftTerm 2 f3) (liftTerm 2 f4) (var 1) (var 0)
  have hlr := liftTerm_len_le 2 r
  have hlr1 := liftTerm_len_le 1 r
  have hl0 := liftTerm_len_le 2 f0
  have hl1 := liftTerm_len_le 2 f1
  have hl2 := liftTerm_len_le 2 f2
  have hl3 := liftTerm_len_le 2 f3
  have hl4 := liftTerm_len_le 2 f4
  have hle := liftTerm_len_le 1 E
  have hle2 := liftTerm_len_le 2 E
  have h0 := var_len 0
  have h1 := var_len 1
  have hstdv := stdNatF_len_le (var 1)
  have hbv := baseF_len_le (var 0)
  have hm1 := memF_len (var 0) (liftTerm 1 r)
  have he1 := eqF_len (var 0) (liftTerm 1 E)
  have hlayv := isLayer12LikeF_len_le (var 0)
  simp only [rec5F, recTotalF, recUniqueF, andF_len, forallF_len, impF_len, memF_len E r]
  omega

private theorem recUniqueF_eval (M : UniverseModel.{u})
    (trPred : HigherObj M.Carrier → HigherObj M.Carrier → Prop) {d : ℕ} (r E : ChoraTerm)
    (hr : WellScopedChoraTerm d r = true) (hE : WellScopedChoraTerm d E = true)
    (h : WellScopedChora d 0 (recUniqueF r E) = true)
    (x : HigherObj M.Carrier) (env : Fin d → HigherObj M.Carrier)
    (cEnv : Fin 0 → MetaClass M.Carrier) :
    ChoraEvalWith M trPred (recUniqueF r E) h x env cEnv ↔
      ∀ e : HigherObj M.Carrier, higherMem M e (ChoraEvalTerm M r hr x env) →
        IsLayer12Like M e → e = ChoraEvalTerm M E hE x env := by
  let body : ChoraFormula := impF
    (andF (.m (var 0) (liftTerm 1 r)) (isLayer12LikeF (var 0)))
    (.e (var 0) (liftTerm 1 E))
  have hBody : WellScopedChora (d + 1) 0 body = true := by
    dsimp only [body]
    apply impF_wellScoped
    · apply andF_wellScoped
      · exact memF_wellScoped (wellScoped_var (d := d + 1) (by omega)) (wellScoped_liftTerm 1 hr)
      · exact isLayer12LikeF_wellScoped (wellScoped_var (d := d + 1) (by omega))
    · exact eqF_wellScoped (wellScoped_var (d := d + 1) (by omega)) (wellScoped_liftTerm 1 hE)
  have hFor : WellScopedChora d 0 (forallF body) = true := forallF_wellScoped hBody
  rw [choraEvalWith_proof_irrel M trPred (recUniqueF r E) h hFor x env cEnv]
  change ChoraEvalWith M trPred (forallF body) hFor x env cEnv ↔ _
  rw [forallF_eval M trPred]
  change (∀ e : HigherObj M.Carrier, ChoraEvalWith M trPred body hBody x
    (choraPushEnv e env) cEnv) ↔ _
  simp only [body, impF_eval M trPred, andF_eval M trPred,
    isLayer12LikeF_eval M trPred (d := d + 1) (var 0) _
      (isLayer12LikeF_wellScoped (wellScoped_var (d := d + 1) (by omega))),
    ChoraEvalWith, choraEvalTerm_var_zero, choraEvalTerm_var_succ_auto,
    choraEvalTerm_liftTerm_succ, choraEvalTerm_liftTerm_zero_auto,
    choraEvalTerm_proof_irrel M d r _ hr, choraEvalTerm_proof_irrel M d E _ hE]
  have hlayer : WellScopedChora (d + 1) 0 (isLayer12LikeF (var 0)) = true :=
    isLayer12LikeF_wellScoped (wellScoped_var (d := d + 1) (by omega))
  constructor
  · intro H e he hl
    apply H e
    refine ⟨he, ?_⟩
    have hcan : ChoraEvalWith M trPred (isLayer12LikeF (var 0)) hlayer x
        (choraPushEnv e env) cEnv :=
      (isLayer12LikeF_eval M trPred (d := d + 1) (var 0)
        (wellScoped_var (d := d + 1) (by omega)) hlayer x (choraPushEnv e env) cEnv).2
        (by simpa [choraEvalTerm_var_zero] using hl)
    exact (choraEvalWith_proof_irrel M trPred (isLayer12LikeF (var 0)) _ hlayer x
      (choraPushEnv e env) cEnv).2 hcan
  · intro H e hboth
    apply H e hboth.1
    have hcan : ChoraEvalWith M trPred (isLayer12LikeF (var 0)) hlayer x
        (choraPushEnv e env) cEnv :=
      (choraEvalWith_proof_irrel M trPred (isLayer12LikeF (var 0)) _ hlayer x
        (choraPushEnv e env) cEnv).1 hboth.2
    exact (isLayer12LikeF_eval M trPred (d := d + 1) (var 0)
      (wellScoped_var (d := d + 1) (by omega)) hlayer x (choraPushEnv e env) cEnv).1 hcan

private theorem recTotalF_eval (M : UniverseModel.{u})
    (trPred : HigherObj M.Carrier → HigherObj M.Carrier → Prop) {d : ℕ}
    (r f0 f1 f2 f3 f4 : ChoraTerm)
    (hr : WellScopedChoraTerm d r = true)
    (hf0 : WellScopedChoraTerm d f0 = true) (hf1 : WellScopedChoraTerm d f1 = true)
    (hf2 : WellScopedChoraTerm d f2 = true) (hf3 : WellScopedChoraTerm d f3 = true)
    (hf4 : WellScopedChoraTerm d f4 = true)
    (h : WellScopedChora d 0 (recTotalF r f0 f1 f2 f3 f4) = true)
    (x : HigherObj M.Carrier) (env : Fin d → HigherObj M.Carrier)
    (cEnv : Fin 0 → MetaClass M.Carrier) :
    ChoraEvalWith M trPred (recTotalF r f0 f1 f2 f3 f4) h x env cEnv ↔
      ∀ (k : ℕ) (v : M.Carrier),
        (∃ p : HigherObj M.Carrier, higherMem M p (ChoraEvalTerm M r hr x env) ∧
          IsKPairSem M p (M.natEmbed k) v) →
        (k = 0 ∧ baseObj M v = ChoraEvalTerm M f0 hf0 x env) ∨
        (k = 1 ∧ baseObj M v = ChoraEvalTerm M f1 hf1 x env) ∨
        (k = 2 ∧ baseObj M v = ChoraEvalTerm M f2 hf2 x env) ∨
        (k = 3 ∧ baseObj M v = ChoraEvalTerm M f3 hf3 x env) ∨
        (k = 4 ∧ baseObj M v = ChoraEvalTerm M f4 hf4 x env) := by
  let body : ChoraFormula := impF
    (andF (stdNatF (var 1)) (andF (baseF (var 0))
      (recFieldF (liftTerm 2 r) (var 1) (var 0))))
    (recKnownF (liftTerm 2 f0) (liftTerm 2 f1) (liftTerm 2 f2)
      (liftTerm 2 f3) (liftTerm 2 f4) (var 1) (var 0))
  have hAnt : WellScopedChora (d + 2) 0
      (andF (stdNatF (var 1)) (andF (baseF (var 0))
        (recFieldF (liftTerm 2 r) (var 1) (var 0)))) = true := by
    apply andF_wellScoped
    · exact stdNatF_wellScoped (wellScoped_var (d := d + 2) (k := 1) (by omega))
    apply andF_wellScoped
    · exact baseF_wellScoped (wellScoped_var (d := d + 2) (by omega))
    · exact recFieldF_wellScoped (wellScoped_liftTerm 2 hr)
        (wellScoped_var (d := d + 2) (k := 1) (by omega))
        (wellScoped_var (d := d + 2) (by omega))
  have hCon : WellScopedChora (d + 2) 0
      (recKnownF (liftTerm 2 f0) (liftTerm 2 f1) (liftTerm 2 f2)
        (liftTerm 2 f3) (liftTerm 2 f4) (var 1) (var 0)) = true :=
    recKnownF_wellScoped (wellScoped_liftTerm 2 hf0) (wellScoped_liftTerm 2 hf1)
      (wellScoped_liftTerm 2 hf2) (wellScoped_liftTerm 2 hf3) (wellScoped_liftTerm 2 hf4)
      (wellScoped_var (d := d + 2) (k := 1) (by omega))
      (wellScoped_var (d := d + 2) (by omega))
  have hBody : WellScopedChora (d + 2) 0 body = true := by
    dsimp only [body]
    exact impF_wellScoped hAnt hCon
  have hFor1 : WellScopedChora (d + 1) 0 (forallF body) = true := forallF_wellScoped hBody
  have hFor : WellScopedChora d 0 (forallF (forallF body)) = true := forallF_wellScoped hFor1
  rw [choraEvalWith_proof_irrel M trPred (recTotalF r f0 f1 f2 f3 f4) h hFor x env cEnv]
  change ChoraEvalWith M trPred (forallF (forallF body)) hFor x env cEnv ↔ _
  rw [forallF_eval M trPred]
  change (∀ i : HigherObj M.Carrier, ChoraEvalWith M trPred (forallF body) hFor1 x
    (choraPushEnv i env) cEnv) ↔ _
  simp only [forallF_eval M trPred]
  change (∀ i i' : HigherObj M.Carrier, ChoraEvalWith M trPred body hBody x
    (choraPushEnv i' (choraPushEnv i env)) cEnv) ↔ _
  simp only [body, impF_eval M trPred]
  change (∀ i i' : HigherObj M.Carrier, ChoraEvalWith M trPred
    (andF (stdNatF (var 1)) (andF (baseF (var 0))
      (recFieldF (liftTerm 2 r) (var 1) (var 0)))) hAnt x
      (choraPushEnv i' (choraPushEnv i env)) cEnv →
    ChoraEvalWith M trPred
      (recKnownF (liftTerm 2 f0) (liftTerm 2 f1) (liftTerm 2 f2)
        (liftTerm 2 f3) (liftTerm 2 f4) (var 1) (var 0)) hCon x
      (choraPushEnv i' (choraPushEnv i env)) cEnv) ↔ _
  simp only [andF_eval M trPred,
    stdNatF_eval M trPred (var 1) _ (wellScoped_var (d := d + 2) (k := 1) (by omega)),
    baseF_eval M trPred (var 0) _ (wellScoped_var (d := d + 2) (by omega)),
    recFieldF_eval M trPred (liftTerm 2 r) (var 1) (var 0)
      (wellScoped_liftTerm 2 hr) (wellScoped_var (d := d + 2) (k := 1) (by omega))
      (wellScoped_var (d := d + 2) (by omega)),
    recKnownF_eval M trPred (liftTerm 2 f0) (liftTerm 2 f1) (liftTerm 2 f2)
      (liftTerm 2 f3) (liftTerm 2 f4) (var 1) (var 0)
      (wellScoped_liftTerm 2 hf0) (wellScoped_liftTerm 2 hf1)
      (wellScoped_liftTerm 2 hf2) (wellScoped_liftTerm 2 hf3) (wellScoped_liftTerm 2 hf4)
      (wellScoped_var (d := d + 2) (k := 1) (by omega))
      (wellScoped_var (d := d + 2) (by omega)),
    choraEvalTerm_var_zero, choraEvalTerm_var_succ_auto,
    choraEvalTerm_liftTerm_succ, choraEvalTerm_liftTerm_zero_auto,
    choraEvalTerm_proof_irrel M d r _ hr,
    choraEvalTerm_proof_irrel M d f0 _ hf0, choraEvalTerm_proof_irrel M d f1 _ hf1,
    choraEvalTerm_proof_irrel M d f2 _ hf2, choraEvalTerm_proof_irrel M d f3 _ hf3,
    choraEvalTerm_proof_irrel M d f4 _ hf4]
  constructor
  · intro H k v hkv
    have hL := H (baseObj M (M.natEmbed k)) (baseObj M v) ⟨⟨k, rfl⟩, rfl, by
      rcases hkv with ⟨p, hp, hsem⟩
      exact ⟨p, hp, M.natEmbed k, v, rfl, rfl, hsem⟩⟩
    rcases hL with ⟨hbase, hv⟩ | ⟨hbase, hv⟩ | ⟨hbase, hv⟩ | ⟨hbase, hv⟩ | ⟨hbase, hv⟩
    · exact Or.inl ⟨M.natEmbed_inj (baseObj_injective M hbase), hv⟩
    · exact Or.inr (Or.inl ⟨M.natEmbed_inj (baseObj_injective M hbase), hv⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨M.natEmbed_inj (baseObj_injective M hbase), hv⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨M.natEmbed_inj (baseObj_injective M hbase), hv⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨M.natEmbed_inj (baseObj_injective M hbase), hv⟩)))
  · intro H i i' hant
    rcases hant with ⟨⟨k, hik⟩, _hi0, p, hp, av, bv, hiav, hi'bv, hksem⟩
    have hav : av = M.natEmbed k := (baseObj_injective M (hik.symm.trans hiav)).symm
    have hksem' : IsKPairSem M p (M.natEmbed k) bv := by
      simpa [hav] using hksem
    rcases H k bv ⟨p, hp, hksem'⟩ with ⟨hk, hv⟩ | ⟨hk, hv⟩ | ⟨hk, hv⟩ | ⟨hk, hv⟩ | ⟨hk, hv⟩
    · left
      exact ⟨by simpa [hk] using hik, hi'bv.trans hv⟩
    · right; left
      exact ⟨by simpa [hk] using hik, hi'bv.trans hv⟩
    · right; right; left
      exact ⟨by simpa [hk] using hik, hi'bv.trans hv⟩
    · right; right; right; left
      exact ⟨by simpa [hk] using hik, hi'bv.trans hv⟩
    · right; right; right; right
      exact ⟨by simpa [hk] using hik, hi'bv.trans hv⟩

theorem rec5F_eval (M : UniverseModel.{u})
    (trPred : HigherObj M.Carrier → HigherObj M.Carrier → Prop) {d : ℕ}
    (r f0 f1 f2 f3 f4 E : ChoraTerm)
    (hr : WellScopedChoraTerm d r = true)
    (hf0 : WellScopedChoraTerm d f0 = true) (hf1 : WellScopedChoraTerm d f1 = true)
    (hf2 : WellScopedChoraTerm d f2 = true) (hf3 : WellScopedChoraTerm d f3 = true)
    (hf4 : WellScopedChoraTerm d f4 = true) (hE : WellScopedChoraTerm d E = true)
    (h : WellScopedChora d 0 (rec5F r f0 f1 f2 f3 f4 E) = true)
    (x : HigherObj M.Carrier) (env : Fin d → HigherObj M.Carrier)
    (cEnv : Fin 0 → MetaClass M.Carrier) :
    ChoraEvalWith M trPred (rec5F r f0 f1 f2 f3 f4 E) h x env cEnv ↔
      ∃ a0 a1 a2 a3 a4 : M.Carrier,
        ChoraEvalTerm M f0 hf0 x env = baseObj M a0 ∧
        ChoraEvalTerm M f1 hf1 x env = baseObj M a1 ∧
        ChoraEvalTerm M f2 hf2 x env = baseObj M a2 ∧
        ChoraEvalTerm M f3 hf3 x env = baseObj M a3 ∧
        ChoraEvalTerm M f4 hf4 x env = baseObj M a4 ∧
        Rec5Sem M (ChoraEvalTerm M r hr x env) a0 a1 a2 a3 a4
          (ChoraEvalTerm M E hE x env) := by
  have hTot : WellScopedChora d 0 (recTotalF r f0 f1 f2 f3 f4) = true := by
    unfold recTotalF
    apply forallF_wellScoped; apply forallF_wellScoped; apply impF_wellScoped
    · apply andF_wellScoped
      · exact stdNatF_wellScoped (wellScoped_var (d := d + 2) (k := 1) (by omega))
      apply andF_wellScoped
      · exact baseF_wellScoped (wellScoped_var (d := d + 2) (by omega))
      · exact recFieldF_wellScoped (wellScoped_liftTerm 2 hr)
          (wellScoped_var (d := d + 2) (k := 1) (by omega))
          (wellScoped_var (d := d + 2) (by omega))
    · exact recKnownF_wellScoped (wellScoped_liftTerm 2 hf0) (wellScoped_liftTerm 2 hf1)
        (wellScoped_liftTerm 2 hf2) (wellScoped_liftTerm 2 hf3) (wellScoped_liftTerm 2 hf4)
        (wellScoped_var (d := d + 2) (k := 1) (by omega))
        (wellScoped_var (d := d + 2) (by omega))
  have hUniq : WellScopedChora d 0 (recUniqueF r E) = true := by
    unfold recUniqueF
    apply forallF_wellScoped; apply impF_wellScoped
    · apply andF_wellScoped
      · exact memF_wellScoped (wellScoped_var (d := d + 1) (by omega)) (wellScoped_liftTerm 1 hr)
      · exact isLayer12LikeF_wellScoped (wellScoped_var (d := d + 1) (by omega))
    · exact eqF_wellScoped (wellScoped_var (d := d + 1) (by omega)) (wellScoped_liftTerm 1 hE)
  have hExp : WellScopedChora d 0 (rec5F r f0 f1 f2 f3 f4 E) = true := h
  unfold rec5F at hExp
  rw [choraEvalWith_proof_irrel M trPred (rec5F r f0 f1 f2 f3 f4 E) h hExp x env cEnv]
  unfold rec5F
  simp only [andF_eval M trPred,
    baseF_eval M trPred f0 _ hf0, baseF_eval M trPred f1 _ hf1,
    baseF_eval M trPred f2 _ hf2, baseF_eval M trPred f3 _ hf3,
    baseF_eval M trPred f4 _ hf4,
    isBlock1F_eval M trPred E hE _, isLayer12LikeF_eval M trPred E hE _,
    recSlotF_eval M trPred 0 r f0 hr hf0 _,
    recSlotF_eval M trPred 1 r f1 hr hf1 _,
    recSlotF_eval M trPred 2 r f2 hr hf2 _,
    recSlotF_eval M trPred 3 r f3 hr hf3 _,
    recSlotF_eval M trPred 4 r f4 hr hf4 _,
    choraEvalWith_proof_irrel M trPred (recTotalF r f0 f1 f2 f3 f4) _ hTot x env cEnv,
    recTotalF_eval M trPred r f0 f1 f2 f3 f4 hr hf0 hf1 hf2 hf3 hf4 hTot x env cEnv,
    choraEvalWith_proof_irrel M trPred (recUniqueF r E) _ hUniq x env cEnv,
    recUniqueF_eval M trPred r E hr hE hUniq x env cEnv]
  simp only [ChoraEvalWith, choraEvalTerm_proof_irrel M d E _ hE,
    choraEvalTerm_proof_irrel M d r _ hr]
  constructor
  · rintro ⟨hb0, hb1, hb2, hb3, hb4, hE1, hElay, hs0, hs1, hs2, hs3, hs4,
      hEmem, hTot, hUniq⟩
    rcases exists_baseObj_of_zero hb0 with ⟨a0, hf0eq⟩
    rcases exists_baseObj_of_zero hb1 with ⟨a1, hf1eq⟩
    rcases exists_baseObj_of_zero hb2 with ⟨a2, hf2eq⟩
    rcases exists_baseObj_of_zero hb3 with ⟨a3, hf3eq⟩
    rcases exists_baseObj_of_zero hb4 with ⟨a4, hf4eq⟩
    refine ⟨a0, a1, a2, a3, a4, hf0eq, hf1eq, hf2eq, hf3eq, hf4eq, ?_⟩
    refine ⟨hE1, hElay, ?_, ?_, ?_, ?_, ?_, hEmem, ?_, hUniq⟩
    · rcases hs0 with ⟨p, hp, vv, hvv, hsem⟩
      have hvva : vv = a0 := (baseObj_injective M (hf0eq.symm.trans hvv)).symm
      exact ⟨p, hp, by simpa [hvva] using hsem⟩
    · rcases hs1 with ⟨p, hp, vv, hvv, hsem⟩
      have hvva : vv = a1 := (baseObj_injective M (hf1eq.symm.trans hvv)).symm
      exact ⟨p, hp, by simpa [hvva] using hsem⟩
    · rcases hs2 with ⟨p, hp, vv, hvv, hsem⟩
      have hvva : vv = a2 := (baseObj_injective M (hf2eq.symm.trans hvv)).symm
      exact ⟨p, hp, by simpa [hvva] using hsem⟩
    · rcases hs3 with ⟨p, hp, vv, hvv, hsem⟩
      have hvva : vv = a3 := (baseObj_injective M (hf3eq.symm.trans hvv)).symm
      exact ⟨p, hp, by simpa [hvva] using hsem⟩
    · rcases hs4 with ⟨p, hp, vv, hvv, hsem⟩
      have hvva : vv = a4 := (baseObj_injective M (hf4eq.symm.trans hvv)).symm
      exact ⟨p, hp, by simpa [hvva] using hsem⟩
    · intro p hp k v hsem
      rcases hTot k v ⟨p, hp, hsem⟩ with ⟨hk, hv⟩ | ⟨hk, hv⟩ | ⟨hk, hv⟩ | ⟨hk, hv⟩ | ⟨hk, hv⟩
      · exact Or.inl ⟨hk, baseObj_injective M (hv.trans hf0eq)⟩
      · exact Or.inr (Or.inl ⟨hk, baseObj_injective M (hv.trans hf1eq)⟩)
      · exact Or.inr (Or.inr (Or.inl ⟨hk, baseObj_injective M (hv.trans hf2eq)⟩))
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hk, baseObj_injective M (hv.trans hf3eq)⟩)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨hk, baseObj_injective M (hv.trans hf4eq)⟩)))
  · rintro ⟨a0, a1, a2, a3, a4, hf0eq, hf1eq, hf2eq, hf3eq, hf4eq, hrec⟩
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hf0eq]; rfl
    · rw [hf1eq]; rfl
    · rw [hf2eq]; rfl
    · rw [hf3eq]; rfl
    · rw [hf4eq]; rfl
    · exact hrec.blockOne
    · exact hrec.layer12
    · rcases hrec.field0 with ⟨p, hp, hsem⟩
      exact ⟨p, hp, a0, hf0eq, hsem⟩
    · rcases hrec.field1 with ⟨p, hp, hsem⟩
      exact ⟨p, hp, a1, hf1eq, hsem⟩
    · rcases hrec.field2 with ⟨p, hp, hsem⟩
      exact ⟨p, hp, a2, hf2eq, hsem⟩
    · rcases hrec.field3 with ⟨p, hp, hsem⟩
      exact ⟨p, hp, a3, hf3eq, hsem⟩
    · rcases hrec.field4 with ⟨p, hp, hsem⟩
      exact ⟨p, hp, a4, hf4eq, hsem⟩
    · exact hrec.envMem
    · intro k v hkv
      rcases hkv with ⟨p, hp, hsem⟩
      rcases hrec.total p hp k v hsem with ⟨hk, hv⟩ | ⟨hk, hv⟩ | ⟨hk, hv⟩ | ⟨hk, hv⟩ | ⟨hk, hv⟩
      · exact Or.inl ⟨hk, by simp [hv, hf0eq]⟩
      · exact Or.inr (Or.inl ⟨hk, by simp [hv, hf1eq]⟩)
      · exact Or.inr (Or.inr (Or.inl ⟨hk, by simp [hv, hf2eq]⟩))
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hk, by simp [hv, hf3eq]⟩)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨hk, by simp [hv, hf4eq]⟩)))
    · exact hrec.layerUnique

private theorem mem_mkRec5_iff (M : UniverseModel.{u})
    (f0 f1 f2 f3 f4 : M.Carrier) (uE : Order2 M.Carrier 1)
    (p : HigherObj M.Carrier) :
    higherMem M p (mkRec5 M f0 f1 f2 f3 f4 ⟨1, uE⟩) ↔
      p = kPairObj M (M.natEmbed 0) f0 ∨ p = kPairObj M (M.natEmbed 1) f1 ∨
      p = kPairObj M (M.natEmbed 2) f2 ∨ p = kPairObj M (M.natEmbed 3) f3 ∨
      p = kPairObj M (M.natEmbed 4) f4 ∨ p = ⟨1, uE⟩ := by
  rcases p with ⟨mp, p2⟩
  cases mp with
  | zero => simp [mkRec5, higherMem, kPairObj]
  | succ mp =>
      cases mp with
      | zero =>
          change higherMem M ⟨1, p2⟩
            ⟨2, ⟨0, fun u => u = ⟨1, kPair (M.natEmbed 0) f0⟩ ∨
              u = ⟨1, kPair (M.natEmbed 1) f1⟩ ∨
              u = ⟨1, kPair (M.natEmbed 2) f2⟩ ∨
              u = ⟨1, kPair (M.natEmbed 3) f3⟩ ∨
              u = ⟨1, kPair (M.natEmbed 4) f4⟩ ∨ u = uE⟩⟩ ↔ _
          rw [higherMem_lift M (m := 1) p2]
          simp [kPairObj]
      | succ mp => simp [mkRec5, higherMem, kPairObj]

theorem rec5Sem_mkRec5 (M : UniverseModel.{u}) (f0 f1 f2 f3 f4 : M.Carrier)
    (E : HigherObj M.Carrier) (hE : E.1 = 1) (hL : IsLayer12Like M E) :
    Rec5Sem M (mkRec5 M f0 f1 f2 f3 f4 E) f0 f1 f2 f3 f4 E := by
  rcases E with ⟨m, uE⟩
  cases m with
  | zero => simp at hE
  | succ m =>
      cases m with
      | succ m => simp at hE
      | zero =>
          refine ⟨rfl, hL, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
          · exact ⟨kPairObj M (M.natEmbed 0) f0,
              (mem_mkRec5_iff M f0 f1 f2 f3 f4 uE _).2 (Or.inl rfl),
              isKPairSem_kPairObj M (M.natEmbed 0) f0⟩
          · exact ⟨kPairObj M (M.natEmbed 1) f1,
              (mem_mkRec5_iff M f0 f1 f2 f3 f4 uE _).2 (Or.inr (Or.inl rfl)),
              isKPairSem_kPairObj M (M.natEmbed 1) f1⟩
          · exact ⟨kPairObj M (M.natEmbed 2) f2,
              (mem_mkRec5_iff M f0 f1 f2 f3 f4 uE _).2
                (Or.inr (Or.inr (Or.inl rfl))),
              isKPairSem_kPairObj M (M.natEmbed 2) f2⟩
          · exact ⟨kPairObj M (M.natEmbed 3) f3,
              (mem_mkRec5_iff M f0 f1 f2 f3 f4 uE _).2
                (Or.inr (Or.inr (Or.inr (Or.inl rfl)))),
              isKPairSem_kPairObj M (M.natEmbed 3) f3⟩
          · exact ⟨kPairObj M (M.natEmbed 4) f4,
              (mem_mkRec5_iff M f0 f1 f2 f3 f4 uE _).2
                (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))),
              isKPairSem_kPairObj M (M.natEmbed 4) f4⟩
          · exact (mem_mkRec5_iff M f0 f1 f2 f3 f4 uE _).2
              (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))
          · intro p hp k v hsem
            rcases (mem_mkRec5_iff M f0 f1 f2 f3 f4 uE p).1 hp with
              rfl | rfl | rfl | rfl | rfl | rfl
            · have hu := isKPairSem_unique M hsem (isKPairSem_kPairObj M (M.natEmbed 0) f0)
              left
              exact ⟨M.natEmbed_inj hu.1, hu.2⟩
            · have hu := isKPairSem_unique M hsem (isKPairSem_kPairObj M (M.natEmbed 1) f1)
              right; left
              exact ⟨M.natEmbed_inj hu.1, hu.2⟩
            · have hu := isKPairSem_unique M hsem (isKPairSem_kPairObj M (M.natEmbed 2) f2)
              right; right; left
              exact ⟨M.natEmbed_inj hu.1, hu.2⟩
            · have hu := isKPairSem_unique M hsem (isKPairSem_kPairObj M (M.natEmbed 3) f3)
              right; right; right; left
              exact ⟨M.natEmbed_inj hu.1, hu.2⟩
            · have hu := isKPairSem_unique M hsem (isKPairSem_kPairObj M (M.natEmbed 4) f4)
              right; right; right; right
              exact ⟨M.natEmbed_inj hu.1, hu.2⟩
            · exact absurd hL (not_isLayer12Like_of_isKPairSem M hsem)
          · intro e he hle
            rcases (mem_mkRec5_iff M f0 f1 f2 f3 f4 uE e).1 he with
              rfl | rfl | rfl | rfl | rfl | rfl
            · exact absurd hle (not_isLayer12Like_of_isKPairSem M
                (isKPairSem_kPairObj M (M.natEmbed 0) f0))
            · exact absurd hle (not_isLayer12Like_of_isKPairSem M
                (isKPairSem_kPairObj M (M.natEmbed 1) f1))
            · exact absurd hle (not_isLayer12Like_of_isKPairSem M
                (isKPairSem_kPairObj M (M.natEmbed 2) f2))
            · exact absurd hle (not_isLayer12Like_of_isKPairSem M
                (isKPairSem_kPairObj M (M.natEmbed 3) f3))
            · exact absurd hle (not_isLayer12Like_of_isKPairSem M
                (isKPairSem_kPairObj M (M.natEmbed 4) f4))
            · rfl

theorem rec5Sem_unique (M : UniverseModel.{u}) {r : HigherObj M.Carrier}
    {f0 f1 f2 f3 f4 g0 g1 g2 g3 g4 : M.Carrier}
    {E E' : HigherObj M.Carrier}
    (h1 : Rec5Sem M r f0 f1 f2 f3 f4 E)
    (h2 : Rec5Sem M r g0 g1 g2 g3 g4 E') :
    f0 = g0 ∧ f1 = g1 ∧ f2 = g2 ∧ f3 = g3 ∧ f4 = g4 ∧ E = E' := by
  have hf0 : f0 = g0 := by
    rcases h2.field0 with ⟨p, hp, hsem⟩
    rcases h1.total p hp 0 g0 hsem with ⟨_, hv⟩ | ⟨hk, _⟩ | ⟨hk, _⟩ | ⟨hk, _⟩ | ⟨hk, _⟩
    · exact hv.symm
    all_goals omega
  have hf1 : f1 = g1 := by
    rcases h2.field1 with ⟨p, hp, hsem⟩
    rcases h1.total p hp 1 g1 hsem with ⟨hk, _⟩ | ⟨_, hv⟩ | ⟨hk, _⟩ | ⟨hk, _⟩ | ⟨hk, _⟩
    · omega
    · exact hv.symm
    all_goals omega
  have hf2 : f2 = g2 := by
    rcases h2.field2 with ⟨p, hp, hsem⟩
    rcases h1.total p hp 2 g2 hsem with ⟨hk, _⟩ | ⟨hk, _⟩ | ⟨_, hv⟩ | ⟨hk, _⟩ | ⟨hk, _⟩
    · omega
    · omega
    · exact hv.symm
    all_goals omega
  have hf3 : f3 = g3 := by
    rcases h2.field3 with ⟨p, hp, hsem⟩
    rcases h1.total p hp 3 g3 hsem with ⟨hk, _⟩ | ⟨hk, _⟩ | ⟨hk, _⟩ | ⟨_, hv⟩ | ⟨hk, _⟩
    · omega
    · omega
    · omega
    · exact hv.symm
    omega
  have hf4 : f4 = g4 := by
    rcases h2.field4 with ⟨p, hp, hsem⟩
    rcases h1.total p hp 4 g4 hsem with ⟨hk, _⟩ | ⟨hk, _⟩ | ⟨hk, _⟩ | ⟨hk, _⟩ | ⟨_, hv⟩
    · omega
    · omega
    · omega
    · omega
    · exact hv.symm
  refine ⟨hf0, hf1, hf2, hf3, hf4, ?_⟩
  exact (h1.layerUnique E' h2.envMem h2.layer12).symm

theorem exists_rec5_mkSatMetaClass_iff (M : UniverseModel.{u})
    (P : M.Carrier → M.Carrier → M.Carrier → M.Carrier → M.Carrier →
      HigherObj M.Carrier → Prop)
    (f0 f1 f2 f3 f4 : M.Carrier) (E : HigherObj M.Carrier)
    (hE : E.1 = 1) (hL : IsLayer12Like M E) :
    (∃ r : HigherObj M.Carrier,
      Rec5Sem M r f0 f1 f2 f3 f4 E ∧ mkSatMetaClass M P r) ↔
        P f0 f1 f2 f3 f4 E := by
  constructor
  · rintro ⟨r, hrec, g0, g1, g2, g3, g4, E', hrec', hP⟩
    rcases rec5Sem_unique M hrec hrec' with ⟨h0, h1, h2, h3, h4, hEE⟩
    simpa [h0, h1, h2, h3, h4, hEE] using hP
  · intro hP
    refine ⟨mkRec5 M f0 f1 f2 f3 f4 E,
      rec5Sem_mkRec5 M f0 f1 f2 f3 f4 E hE hL, ?_⟩
    exact ⟨f0, f1, f2, f3, f4, E,
      rec5Sem_mkRec5 M f0 f1 f2 f3 f4 E hE hL, hP⟩
