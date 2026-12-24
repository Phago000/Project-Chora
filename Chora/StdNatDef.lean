/-
Copyright (c) 2026 Project Chora. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Project Chora
-/
module
public import Chora.ChoraDSL
/-!
# Internal finite ordinals and the standard natural-number predicate
The four inductive clauses are represented in Chora's first-order language:
same membership block, base block, empty base object, successor by adjoining
the object itself, and the least inductive set.  All formulas are `noTr`.
-/
set_option linter.style.longLine false
@[expose] public section
universe u
/-- Two objects share a container. -/
def sameBlockF (t₁ t₂ : ChoraTerm) : ChoraFormula := existsF (andF (.m (liftTerm 1 t₁) (var 0)) (.m (liftTerm 1 t₂) (var 0)))
/-- The base block is witnessed by an internal membership triangle. -/
def baseF (t : ChoraTerm) : ChoraFormula := existsF (existsF (existsF ( andF (sameBlockF (liftTerm 3 t) (var 2)) (andF (sameBlockF (liftTerm 3 t) (var 1)) (andF (sameBlockF (liftTerm 3 t) (var 0)) (andF (.m (var 2) (var 1)) (andF (.m (var 1) (var 0)) (.m (var 2) (var 0)))))))))
/-- The empty base object. -/
def zeroF (t : ChoraTerm) : ChoraFormula := andF (baseF t) (forallF (notF (.m (var 0) (liftTerm 1 t))))
/-- A base object and its successor obtained by adjoining itself. -/
def succF (u v : ChoraTerm) : ChoraFormula := andF (baseF u) (andF (baseF v) (forallF ( iffF (.m (var 0) (liftTerm 1 v)) (orF (.m (var 0) (liftTerm 1 u)) (.e (var 0) (liftTerm 1 u))))))
def stdZeroMemberF : ChoraFormula := existsF (andF (zeroF (var 0)) (.m (var 0) (var 1)))
def stdClosedBodyF : ChoraFormula := impF (andF (baseF (var 1)) (andF (baseF (var 0)) (andF (.m (var 1) (var 2)) (succF (var 1) (var 0))))) (.m (var 0) (var 2))
def stdClosedF : ChoraFormula := forallF (forallF stdClosedBodyF)
/-- The least inductive class containing zero and closed under successor. -/
def stdNatF (t : ChoraTerm) : ChoraFormula := andF (baseF t) (forallF ( impF (andF stdZeroMemberF stdClosedF) (.m (liftTerm 1 t) (var 0))))
/-- Membership of one embedded finite ordinal in another is strict order. -/
def natLtF (u v : ChoraTerm) : ChoraFormula := .m u v
/-- Non-strict order on embedded finite ordinals. -/
def natLeF (u v : ChoraTerm) : ChoraFormula := orF (.m u v) (.e u v)
theorem memF_wellScoped {d cd : ℕ} {u v : ChoraTerm} (hu : WellScopedChoraTerm d u = true) (hv : WellScopedChoraTerm d v = true) : WellScopedChora d cd (.m u v) = true := by
  simp [WellScopedChora, hu, hv]
theorem eqF_wellScoped {d cd : ℕ} {u v : ChoraTerm} (hu : WellScopedChoraTerm d u = true) (hv : WellScopedChoraTerm d v = true) : WellScopedChora d cd (.e u v) = true := by
  simp [WellScopedChora, hu, hv]
theorem sameBlockF_wellScoped {d : ℕ} {t₁ t₂ : ChoraTerm} (h₁ : WellScopedChoraTerm d t₁ = true) (h₂ : WellScopedChoraTerm d t₂ = true) : WellScopedChora d 0 (sameBlockF t₁ t₂) = true := by
  unfold sameBlockF; apply existsF_wellScoped
  apply andF_wellScoped
  · exact memF_wellScoped (wellScoped_liftTerm 1 h₁) (wellScoped_var (by omega))
  · exact memF_wellScoped (wellScoped_liftTerm 1 h₂) (wellScoped_var (by omega))
theorem baseF_wellScoped {d : ℕ} {t : ChoraTerm} (ht : WellScopedChoraTerm d t = true) : WellScopedChora d 0 (baseF t) = true := by
  unfold baseF; apply existsF_wellScoped; apply existsF_wellScoped; apply existsF_wellScoped; have ht3 : WellScopedChoraTerm (d + 3) (liftTerm 3 t) = true :=
    wellScoped_liftTerm 3 ht
  have ha : WellScopedChoraTerm (d + 3) (var 2) = true := wellScoped_var (by omega); have hb : WellScopedChoraTerm (d + 3) (var 1) = true := wellScoped_var (by omega); have hc : WellScopedChoraTerm (d + 3) (var 0) = true := wellScoped_var (by omega)
  apply andF_wellScoped
  · exact sameBlockF_wellScoped ht3 ha
  apply andF_wellScoped
  · exact sameBlockF_wellScoped ht3 hb
  apply andF_wellScoped
  · exact sameBlockF_wellScoped ht3 hc
  apply andF_wellScoped
  · exact memF_wellScoped ha hb
  apply andF_wellScoped
  · exact memF_wellScoped hb hc
  · exact memF_wellScoped ha hc
theorem zeroF_wellScoped {d : ℕ} {t : ChoraTerm} (ht : WellScopedChoraTerm d t = true) : WellScopedChora d 0 (zeroF t) = true := by
  unfold zeroF
  apply andF_wellScoped
  · exact baseF_wellScoped ht
  apply forallF_wellScoped; apply notF_wellScoped; exact memF_wellScoped (wellScoped_var (d := d + 1) (by omega))
    (wellScoped_liftTerm (d := d) 1 ht)
theorem succF_wellScoped {d : ℕ} {u v : ChoraTerm} (hu : WellScopedChoraTerm d u = true) (hv : WellScopedChoraTerm d v = true) : WellScopedChora d 0 (succF u v) = true := by
  unfold succF
  apply andF_wellScoped
  · exact baseF_wellScoped hu
  apply andF_wellScoped
  · exact baseF_wellScoped hv
  apply forallF_wellScoped; have hz : WellScopedChoraTerm (d + 1) (var 0) = true := wellScoped_var (by omega); have hu1 : WellScopedChoraTerm (d + 1) (liftTerm 1 u) = true :=
    wellScoped_liftTerm 1 hu
  have hv1 : WellScopedChoraTerm (d + 1) (liftTerm 1 v) = true :=
    wellScoped_liftTerm 1 hv
  apply iffF_wellScoped
  · exact memF_wellScoped hz hv1
  apply orF_wellScoped
  · exact memF_wellScoped hz hu1
  · exact eqF_wellScoped hz hu1
theorem stdZeroMemberF_wellScoped {d : ℕ} (hd : 0 < d) : WellScopedChora d 0 stdZeroMemberF = true := by
  unfold stdZeroMemberF; apply existsF_wellScoped
  apply andF_wellScoped
  · exact zeroF_wellScoped (wellScoped_var (d := d + 1) (by omega))
  · exact memF_wellScoped (wellScoped_var (d := d + 1) (by omega))
      (wellScoped_var (d := d + 1) (k := 1) (by omega))
theorem stdClosedF_wellScoped (d : ℕ) : WellScopedChora (d + 1) 0 stdClosedF = true := by
  unfold stdClosedF; apply forallF_wellScoped; apply forallF_wellScoped; unfold stdClosedBodyF
  apply impF_wellScoped
  · apply andF_wellScoped
    · exact baseF_wellScoped (wellScoped_var (d := d + 3) (k := 1) (by omega))
    apply andF_wellScoped
    · exact baseF_wellScoped (wellScoped_var (d := d + 3) (k := 0) (by omega))
    apply andF_wellScoped
    · exact memF_wellScoped (wellScoped_var (d := d + 3) (k := 1) (by omega))
        (wellScoped_var (d := d + 3) (k := 2) (by omega))
    · exact succF_wellScoped (wellScoped_var (d := d + 3) (k := 1) (by omega))
        (wellScoped_var (d := d + 3) (k := 0) (by omega))
  · exact memF_wellScoped (wellScoped_var (d := d + 3) (k := 0) (by omega))
      (wellScoped_var (d := d + 3) (k := 2) (by omega))
theorem stdNatF_wellScoped {d : ℕ} {t : ChoraTerm} (ht : WellScopedChoraTerm d t = true) : WellScopedChora d 0 (stdNatF t) = true := by
  unfold stdNatF
  apply andF_wellScoped
  · exact baseF_wellScoped ht
  apply forallF_wellScoped
  apply impF_wellScoped
  · apply andF_wellScoped
    · exact stdZeroMemberF_wellScoped (by omega)
    · exact stdClosedF_wellScoped d
  · exact memF_wellScoped (wellScoped_liftTerm (d := d) 1 ht)
      (wellScoped_var (d := d + 1) (by omega))
theorem natLtF_wellScoped {d : ℕ} {u v : ChoraTerm} (hu : WellScopedChoraTerm d u = true) (hv : WellScopedChoraTerm d v = true) : WellScopedChora d 0 (natLtF u v) = true := memF_wellScoped hu hv
theorem natLeF_wellScoped {d : ℕ} {u v : ChoraTerm} (hu : WellScopedChoraTerm d u = true) (hv : WellScopedChoraTerm d v = true) : WellScopedChora d 0 (natLeF u v) = true := by
  unfold natLeF; exact orF_wellScoped (memF_wellScoped hu hv) (eqF_wellScoped hu hv)
theorem sameBlockF_noTr (t₁ t₂ : ChoraTerm) : noTr (sameBlockF t₁ t₂) = true := rfl
theorem baseF_noTr (t : ChoraTerm) : noTr (baseF t) = true := rfl
theorem zeroF_noTr (t : ChoraTerm) : noTr (zeroF t) = true := rfl
theorem succF_noTr (u v : ChoraTerm) : noTr (succF u v) = true := rfl
theorem stdNatF_noTr (t : ChoraTerm) : noTr (stdNatF t) = true := by
  simp [stdNatF, stdZeroMemberF, stdClosedF, stdClosedBodyF, andF, forallF, impF,
    existsF, noTr, baseF_noTr, zeroF_noTr, succF_noTr]
theorem natLtF_noTr (u v : ChoraTerm) : noTr (natLtF u v) = true := rfl
theorem natLeF_noTr (u v : ChoraTerm) : noTr (natLeF u v) = true := rfl
theorem memF_len (u v : ChoraTerm) : (ChoraFormula.m u v).len = (encodeChoraTerm u).length + (encodeChoraTerm v).length + 1 := by
  simp [ChoraFormula.len, ChoraFormula.encode]
theorem eqF_len (u v : ChoraTerm) : (ChoraFormula.e u v).len = (encodeChoraTerm u).length + (encodeChoraTerm v).length + 1 := by
  simp [ChoraFormula.len, ChoraFormula.encode]
theorem sameBlockF_len_le (t₁ t₂ : ChoraTerm) : (sameBlockF t₁ t₂).len ≤ (encodeChoraTerm t₁).length + (encodeChoraTerm t₂).length + 12 := by
  have h₁ := liftTerm_len_le 1 t₁; have h₂ := liftTerm_len_le 1 t₂; have hz := var_len 0; simp only [sameBlockF, existsF_len, andF_len, memF_len, hz]; omega
theorem baseF_len_le (t : ChoraTerm) : (baseF t).len ≤ 4 * (encodeChoraTerm t).length + 100 := by
  have ht := liftTerm_len_le 3 t; have h2 := var_len 2; have h1 := var_len 1; have h0 := var_len 0; have ha := sameBlockF_len_le (liftTerm 3 t) (var 2); have hb := sameBlockF_len_le (liftTerm 3 t) (var 1); have hc := sameBlockF_len_le (liftTerm 3 t) (var 0); simp only [baseF, existsF_len, andF_len, memF_len, h2, h1, h0] at ha hb hc ⊢; omega
theorem zeroF_len_le (t : ChoraTerm) : (zeroF t).len ≤ 6 * (encodeChoraTerm t).length + 140 := by
  have hb := baseF_len_le t; have ht := liftTerm_len_le 1 t; have hz := var_len 0; simp only [zeroF, andF_len, forallF_len, notF_len, memF_len, hz]; omega
theorem succF_len_le (u v : ChoraTerm) : (succF u v).len ≤ 10 * (encodeChoraTerm u).length + 10 * (encodeChoraTerm v).length + 300 := by
  have hu := baseF_len_le u; have hv := baseF_len_le v; have hhu := liftTerm_len_le 1 u; have hhv := liftTerm_len_le 1 v; have hz := var_len 0; simp only [succF, andF_len, forallF_len, iffF_len, orF_len, memF_len, eqF_len, hz]; omega
theorem stdNatF_len_le (t : ChoraTerm) : (stdNatF t).len ≤ 40 * (encodeChoraTerm t).length + 1400 := by
  have ht := liftTerm_len_le 1 t; have htb := baseF_len_le t; have hz2 := var_len 0; have hz3 := var_len 1
  -- Bound the zero-member clause.
  have hzeroVar := zeroF_len_le (var 0); rw [hz2] at hzeroVar; have hzeroMember : stdZeroMemberF.len ≤ 170 := by
    simp only [stdZeroMemberF, existsF_len, andF_len, memF_len, hz2, hz3]; omega
  -- Bound the closed-under-successor clause using three free context variables.
  have hamb := var_len 2; have hbase1 := baseF_len_le (var 1); have hbase0 := baseF_len_le (var 0); have hsucc := succF_len_le (var 1) (var 0); rw [hz3] at hbase1; rw [hz2] at hbase0; rw [hz3, hz2] at hsucc; have hclosedBody : stdClosedBodyF.len ≤ 610 := by
    simp only [stdClosedBodyF, impF_len, andF_len, memF_len, hamb, hz3, hz2]; omega
  have hclosed : stdClosedF.len ≤ 620 := by
    simp only [stdClosedF, forallF_len]; omega
  have hbody := andF_len stdZeroMemberF stdClosedF; have hm := memF_len (liftTerm 1 t) (var 0); simp only [stdNatF, andF_len, forallF_len, impF_len, hbody, hm]; omega
theorem natLtF_len (u v : ChoraTerm) : (natLtF u v).len ≤ (encodeChoraTerm u).length + (encodeChoraTerm v).length + 2 := by
  unfold natLtF; rw [memF_len]; omega
theorem natLeF_len_le (u v : ChoraTerm) : (natLeF u v).len ≤ 2 * (encodeChoraTerm u).length + 2 * (encodeChoraTerm v).length + 10 := by
  unfold natLeF; rw [orF_len, memF_len, eqF_len]; omega
theorem sameBlockF_eval (M : UniverseModel.{u}) (trPred : HigherObj M.Carrier → HigherObj M.Carrier → Prop) {d : ℕ} (t₁ t₂ : ChoraTerm) (h : WellScopedChora d 0 (sameBlockF t₁ t₂) = true) (h₁ : WellScopedChoraTerm d t₁ = true) (h₂ : WellScopedChoraTerm d t₂ = true) (a : HigherObj M.Carrier) (env : Fin d → HigherObj M.Carrier) (cEnv : Fin 0 → MetaClass M.Carrier) : ChoraEvalWith M trPred (sameBlockF t₁ t₂) h a env cEnv ↔ SameBlockPred M (ChoraEvalTerm M t₁ h₁ a env) (ChoraEvalTerm M t₂ h₂ a env) := by
  simp only [sameBlockF, existsF, andF, ChoraEvalWith,
    choraEvalTerm_liftTerm_succ, choraEvalTerm_var_zero,
    choraEvalTerm_liftTerm_zero_auto]
  simp only [choraEvalTerm_proof_irrel M d t₁ _ h₁,
    choraEvalTerm_proof_irrel M d t₂ _ h₂]
  rfl
theorem baseF_eval (M : UniverseModel.{u}) (trPred : HigherObj M.Carrier → HigherObj M.Carrier → Prop) {d : ℕ} (t : ChoraTerm) (h : WellScopedChora d 0 (baseF t) = true) (ht : WellScopedChoraTerm d t = true) (a : HigherObj M.Carrier) (env : Fin d → HigherObj M.Carrier) (cEnv : Fin 0 → MetaClass M.Carrier) : ChoraEvalWith M trPred (baseF t) h a env cEnv ↔ (ChoraEvalTerm M t ht a env).1 = 0 := by
  simp only [baseF, sameBlockF, existsF, andF, ChoraEvalWith,
    choraEvalTerm_liftTerm_succ, choraEvalTerm_var_succ_auto,
    choraEvalTerm_var_zero, choraEvalTerm_liftTerm_zero_auto]
  simp only [choraEvalTerm_proof_irrel M d t _ ht]; exact baseFormula_iff M _
theorem zeroF_eval (M : UniverseModel.{u}) (trPred : HigherObj M.Carrier → HigherObj M.Carrier → Prop) {d : ℕ} (t : ChoraTerm) (h : WellScopedChora d 0 (zeroF t) = true) (ht : WellScopedChoraTerm d t = true) (a : HigherObj M.Carrier) (env : Fin d → HigherObj M.Carrier) (cEnv : Fin 0 → MetaClass M.Carrier) : ChoraEvalWith M trPred (zeroF t) h a env cEnv ↔ ChoraEvalTerm M t ht a env = baseObj M (M.natEmbed 0) := by
  simp only [zeroF, forallF, notF, ChoraEvalWith, baseF, sameBlockF,
    existsF, andF, choraEvalTerm_liftTerm_succ, choraEvalTerm_var_succ_auto,
    choraEvalTerm_var_zero, choraEvalTerm_liftTerm_zero_auto]
  simp only [choraEvalTerm_proof_irrel M d t _ ht]
  generalize hx : ChoraEvalTerm M t ht a env = x
  change (BasePred M x ∧ ¬∃ y : HigherObj M.Carrier, ¬¬higherMem M y x) ↔
    x = baseObj M (M.natEmbed 0)
  rw [baseFormula_iff M]
  constructor
  · rintro ⟨h0, hno⟩
    rcases x with ⟨m, c⟩; simp only at h0; subst m; have hempty : ∀ z : M.Carrier, ¬M.mem z c := by
      intro z hz; exact hno ⟨baseObj M z, fun hneg => hneg hz⟩
    have hc := M.natEmbed_zero_uniq c hempty
    simp [baseObj, hc]
  · intro hx
    rw [hx]
    constructor
    · rfl
    · intro hne
      rcases hne with ⟨y, hy⟩; rcases y with ⟨m, c⟩
      cases m with
      | zero => exact hy (M.natEmbed_zero_empty c)
      | succ m => exact hy (by simp [baseObj, higherMem])
theorem succF_eval (M : UniverseModel.{u}) (trPred : HigherObj M.Carrier → HigherObj M.Carrier → Prop) {d : ℕ} (u v : ChoraTerm) (h : WellScopedChora d 0 (succF u v) = true) (hu : WellScopedChoraTerm d u = true) (hv : WellScopedChoraTerm d v = true) (a : HigherObj M.Carrier) (env : Fin d → HigherObj M.Carrier) (cEnv : Fin 0 → MetaClass M.Carrier) : ChoraEvalWith M trPred (succF u v) h a env cEnv ↔ (ChoraEvalTerm M u hu a env).1 = 0 ∧ (ChoraEvalTerm M v hv a env).1 = 0 ∧ ∀ z : HigherObj M.Carrier, higherMem M z (ChoraEvalTerm M v hv a env) ↔ higherMem M z (ChoraEvalTerm M u hu a env) ∨ z = ChoraEvalTerm M u hu a env := by
  simp only [succF, forallF, iffF, impF, orF, andF, ChoraEvalWith, baseF,
    sameBlockF, existsF, choraEvalTerm_liftTerm_succ, choraEvalTerm_var_succ_auto,
    choraEvalTerm_var_zero, choraEvalTerm_liftTerm_zero_auto]
  simp only [choraEvalTerm_proof_irrel M d u _ hu,
    choraEvalTerm_proof_irrel M d v _ hv]
  generalize hx : ChoraEvalTerm M u hu a env = x
  generalize hy : ChoraEvalTerm M v hv a env = y
  classical
  simp only [not_exists, not_not]; change (BasePred M x ∧ BasePred M y ∧ _) ↔ _; rw [baseFormula_iff M, baseFormula_iff M]; simp only [not_and, not_not]
  constructor
  · rintro ⟨hx0, hy0, h⟩
    refine ⟨hx0, hy0, ?_⟩; intro z; rcases h z with ⟨h1, h2⟩
    constructor
    · intro hp
      by_contra hq; have hnx : ¬higherMem M z x := fun hx' => hq (Or.inl hx'); have hne : z ≠ x := fun hz => hq (Or.inr hz)
      exact hne (h1 hp hnx)
    · intro hq
      apply h2; intro hnx
      rcases hq with hx' | hz
      · exact absurd hx' hnx
      · exact hz
  · rintro ⟨hx0, hy0, h⟩
    refine ⟨hx0, hy0, ?_⟩; intro z
    constructor
    · intro hp hnx
      rcases (h z).1 hp with hx' | hz
      · exact absurd hx' hnx
      · exact hz
    · intro hnxeq
      by_contra hp; have hq : higherMem M z x ∨ z = x := by
        by_contra hq; have hnx : ¬higherMem M z x := fun hx' => hq (Or.inl hx'); exact (fun hz => hq (Or.inr hz)) (hnxeq hnx)
      exact hp ((h z).2 hq)
private theorem baseF_term_scope {d : ℕ} {t : ChoraTerm} (h : WellScopedChora d 0 (baseF t) = true) : WellScopedChoraTerm d t = true := by
  simp [baseF, sameBlockF, existsF, andF, WellScopedChora, WellScopedChoraTerm,
    liftTerm, liftIdx, var, idxOfNat] at h
  have hA : WellScopedChoraTerm (d + 4) (liftTerm 1 (liftTerm 3 t)) = true := by
    simpa [WellScopedChoraTerm, liftTerm, liftIdx] using h.1.1.1
  have h1 : WellScopedChoraTerm (d + 3) (liftTerm 3 t) = true := by
    have hh := wellScoped_of_liftTerm_succ (d := d + 3) 0 hA; simpa [liftTerm_zero] using hh
  have h2 := wellScoped_of_liftTerm_succ (d := d + 2) 2 h1; have h3 := wellScoped_of_liftTerm_succ (d := d + 1) 1 h2; have h4 := wellScoped_of_liftTerm_succ (d := d) 0 h3; simpa [liftTerm_zero] using h4
theorem zeroF_term_scope {d : ℕ} {t : ChoraTerm} (h : WellScopedChora d 0 (zeroF t) = true) : WellScopedChoraTerm d t = true := by
  simp only [zeroF, andF, WellScopedChora] at h; exact baseF_term_scope ((Bool.and_eq_true _ _).mp h).1
theorem succF_terms_scope {d : ℕ} {u v : ChoraTerm} (h : WellScopedChora d 0 (succF u v) = true) : WellScopedChoraTerm d u = true ∧ WellScopedChoraTerm d v = true := by
  simp only [succF, andF, WellScopedChora] at h; have hrest := (Bool.and_eq_true _ _).mp h; have hinner := (Bool.and_eq_true _ _).mp hrest.2; exact ⟨baseF_term_scope hrest.1, baseF_term_scope hinner.1⟩
theorem stdNatF_term_scope {d : ℕ} {t : ChoraTerm} (h : WellScopedChora d 0 (stdNatF t) = true) : WellScopedChoraTerm d t = true := by
  simp only [stdNatF, andF, WellScopedChora] at h; exact baseF_term_scope ((Bool.and_eq_true _ _).mp h).1
private theorem baseF_eval_auto (M : UniverseModel.{u}) (trPred : HigherObj M.Carrier → HigherObj M.Carrier → Prop) {d : ℕ} (t : ChoraTerm) (h : WellScopedChora d 0 (baseF t) = true) (a : HigherObj M.Carrier) (env : Fin d → HigherObj M.Carrier) (cEnv : Fin 0 → MetaClass M.Carrier) : ChoraEvalWith M trPred (baseF t) h a env cEnv ↔ (ChoraEvalTerm M t (baseF_term_scope h) a env).1 = 0 :=
  baseF_eval M trPred t h (baseF_term_scope h) a env cEnv
theorem zeroF_eval_auto (M : UniverseModel.{u}) (trPred : HigherObj M.Carrier → HigherObj M.Carrier → Prop) {d : ℕ} (t : ChoraTerm) (h : WellScopedChora d 0 (zeroF t) = true) (a : HigherObj M.Carrier) (env : Fin d → HigherObj M.Carrier) (cEnv : Fin 0 → MetaClass M.Carrier) : ChoraEvalWith M trPred (zeroF t) h a env cEnv ↔ ChoraEvalTerm M t (zeroF_term_scope h) a env = baseObj M (M.natEmbed 0) :=
  zeroF_eval M trPred t h (zeroF_term_scope h) a env cEnv
theorem zeroF_eval_notF_auto (M : UniverseModel.{u}) (trPred : HigherObj M.Carrier → HigherObj M.Carrier → Prop) {d : ℕ} (t : ChoraTerm) (h : WellScopedChora d 0 (notF (zeroF t)) = true) (a : HigherObj M.Carrier) (env : Fin d → HigherObj M.Carrier) (cEnv : Fin 0 → MetaClass M.Carrier) : ChoraEvalWith M trPred (zeroF t) h a env cEnv ↔ ChoraEvalTerm M t (zeroF_term_scope (by exact h)) a env = baseObj M (M.natEmbed 0) := by
  have h' : WellScopedChora d 0 (zeroF t) = true := h; rw [choraEvalWith_proof_irrel M trPred (zeroF t) h h']; exact zeroF_eval_auto M trPred t h' a env cEnv
theorem notF_zeroF_eval_auto (M : UniverseModel.{u}) (trPred : HigherObj M.Carrier → HigherObj M.Carrier → Prop) {d : ℕ} (t : ChoraTerm) (h : WellScopedChora d 0 (notF (zeroF t)) = true) (a : HigherObj M.Carrier) (env : Fin d → HigherObj M.Carrier) (cEnv : Fin 0 → MetaClass M.Carrier) : ChoraEvalWith M trPred (notF (zeroF t)) h a env cEnv ↔ ChoraEvalTerm M t (zeroF_term_scope (by exact h)) a env ≠ baseObj M (M.natEmbed 0) := by
  have he := zeroF_eval_notF_auto M trPred t h a env cEnv; simp only [notF, ChoraEvalWith]; exact not_congr he
theorem succF_eval_auto (M : UniverseModel.{u}) (trPred : HigherObj M.Carrier → HigherObj M.Carrier → Prop) {d : ℕ} (u v : ChoraTerm) (h : WellScopedChora d 0 (succF u v) = true) (a : HigherObj M.Carrier) (env : Fin d → HigherObj M.Carrier) (cEnv : Fin 0 → MetaClass M.Carrier) : ChoraEvalWith M trPred (succF u v) h a env cEnv ↔ (ChoraEvalTerm M u (succF_terms_scope h).1 a env).1 = 0 ∧ (ChoraEvalTerm M v (succF_terms_scope h).2 a env).1 = 0 ∧ ∀ z : HigherObj M.Carrier, higherMem M z (ChoraEvalTerm M v (succF_terms_scope h).2 a env) ↔ higherMem M z (ChoraEvalTerm M u (succF_terms_scope h).1 a env) ∨ z = ChoraEvalTerm M u (succF_terms_scope h).1 a env :=
  succF_eval M trPred u v h (succF_terms_scope h).1 (succF_terms_scope h).2 a env cEnv
theorem natEmbed_mem_iff (M : UniverseModel.{u}) (m n : ℕ) : M.mem (M.natEmbed m) (M.natEmbed n) ↔ m < n := by
  induction n generalizing m with
  | zero =>
      constructor
      · intro h
        exact absurd h (M.natEmbed_zero_empty (M.natEmbed m))
      · intro h
        omega
  | succ n ih =>
      rw [M.natEmbed_succ_iff n (M.natEmbed m), ih, M.natEmbed_inj.eq_iff]; omega
theorem natEmbed_le_iff (M : UniverseModel.{u}) (m n : ℕ) : (M.mem (M.natEmbed m) (M.natEmbed n) ∨ M.natEmbed m = M.natEmbed n) ↔ m ≤ n := by
  rw [natEmbed_mem_iff M, M.natEmbed_inj.eq_iff]; omega
private theorem higherMem_natEmbed_succ (M : UniverseModel.{u}) (k : ℕ) (z : HigherObj M.Carrier) : higherMem M z (baseObj M (M.natEmbed (k + 1))) ↔ higherMem M z (baseObj M (M.natEmbed k)) ∨ z = baseObj M (M.natEmbed k) := by
  rcases z with ⟨m, c⟩
  cases m with
  | zero => simp [baseObj, higherMem, M.natEmbed_succ_iff]
  | succ m => simp [baseObj, higherMem]
theorem stdNatF_eval (M : UniverseModel.{u}) (trPred : HigherObj M.Carrier → HigherObj M.Carrier → Prop) {d : ℕ} (t : ChoraTerm) (h : WellScopedChora d 0 (stdNatF t) = true) (ht : WellScopedChoraTerm d t = true) (a : HigherObj M.Carrier) (env : Fin d → HigherObj M.Carrier) (cEnv : Fin 0 → MetaClass M.Carrier) : ChoraEvalWith M trPred (stdNatF t) h a env cEnv ↔ ∃ k : ℕ, ChoraEvalTerm M t ht a env = baseObj M (M.natEmbed k) := by
  simp only [stdNatF, stdZeroMemberF, stdClosedF, stdClosedBodyF,
    forallF, impF, andF, existsF, ChoraEvalWith,
    choraEvalTerm_liftTerm_succ, choraEvalTerm_var_succ_auto,
    choraEvalTerm_var_zero, choraEvalTerm_liftTerm_zero_auto,
    baseF_eval_auto, zeroF_eval_auto, succF_eval_auto]
  simp only [choraEvalTerm_proof_irrel M d t _ ht]
  generalize hx : ChoraEvalTerm M t ht a env = x
  classical
  simp only [not_exists, not_not]
  constructor
  · rintro ⟨hx0, hind⟩
    rcases x with ⟨mx, cx⟩; simp only at hx0; subst mx; let P : M.Carrier → Prop := fun c => ∃ k : ℕ, c = M.natEmbed k; let S0 : HigherObj M.Carrier := ⟨1, ⟨0, P⟩⟩; have hA0 : ∃ z : HigherObj M.Carrier,
        z = baseObj M (M.natEmbed 0) ∧ higherMem M z S0 := by
      refine ⟨baseObj M (M.natEmbed 0), rfl, ?_⟩; change higherMem M (baseObj M (M.natEmbed 0)) ⟨0 + 1, ⟨0, P⟩⟩; exact (higherMem_lift M (m := 0) (M.natEmbed 0) P).mpr
        (⟨0, rfl⟩ : ∃ k : ℕ, M.natEmbed 0 = M.natEmbed k)
    have hB0 : ∀ u v : HigherObj M.Carrier,
        ¬((u.fst = 0 ∧ v.fst = 0 ∧ higherMem M u S0 ∧ u.fst = 0 ∧ v.fst = 0 ∧
            ∀ z : HigherObj M.Carrier,
              higherMem M z v ↔ higherMem M z u ∨ z = u) ∧ ¬higherMem M v S0) := by
      intro u v hcon; rcases hcon with ⟨hC, hnotv⟩; rcases hC with ⟨hu0, hv0, huS, _, _, hstep⟩; rcases u with ⟨mu, cu⟩; simp only at hu0; subst mu; have huP : P cu := by
        change higherMem M (baseObj M cu) ⟨0 + 1, ⟨0, P⟩⟩ at huS; exact (higherMem_lift M cu P).mp huS
      rcases huP with ⟨n, rfl⟩; rcases v with ⟨mv, cv⟩; simp only at hv0; subst mv; have hrel : ∀ z : M.Carrier,
          M.mem z cv ↔ M.mem z (M.natEmbed n) ∨ z = M.natEmbed n := by
        intro z; have hz := hstep (baseObj M z); simpa [baseObj, higherMem, M.natEmbed_inj.eq_iff] using hz
      have hcv := M.natEmbed_succ_uniq n cv hrel; apply hnotv; rw [hcv]; change higherMem M (baseObj M (M.natEmbed (n + 1))) ⟨0 + 1, ⟨0, P⟩⟩; exact (higherMem_lift M (m := 0) (M.natEmbed (n + 1)) P).mpr
        (⟨n + 1, rfl⟩ : ∃ k : ℕ, M.natEmbed (n + 1) = M.natEmbed k)
    have hxS : higherMem M (baseObj M cx) S0 := by
      by_contra hnot; exact hind S0 ⟨⟨hA0, hB0⟩, hnot⟩
    have hxP : P cx := by
      change higherMem M (baseObj M cx) ⟨0 + 1, ⟨0, P⟩⟩ at hxS; exact (higherMem_lift M cx P).mp hxS
    rcases hxP with ⟨k, hk⟩; refine ⟨k, ?_⟩
    simp [baseObj, hk]
  · rintro ⟨k, hk⟩
    rw [hk]
    constructor
    · rfl
    · intro S hcontra
      rcases hcontra with ⟨⟨hA, hB⟩, hnotS⟩; rcases hA with ⟨z, hzero, hzS⟩; subst z; have hmem : ∀ n : ℕ, higherMem M (baseObj M (M.natEmbed n)) S := by
        intro n
        induction n with
        | zero => exact hzS
        | succ n ih =>
            by_contra hnot; exact hB (baseObj M (M.natEmbed n)) (baseObj M (M.natEmbed (n + 1)))
              ⟨⟨rfl, rfl, ih, rfl, rfl, fun z => higherMem_natEmbed_succ M n z⟩, hnot⟩
      exact hnotS (hmem k)
theorem succF_eval_nat_left (M : UniverseModel.{u}) (trPred : HigherObj M.Carrier → HigherObj M.Carrier → Prop) {d : ℕ} (u v : ChoraTerm) (h : WellScopedChora d 0 (succF u v) = true) (hu : WellScopedChoraTerm d u = true) (hv : WellScopedChoraTerm d v = true) (a : HigherObj M.Carrier) (env : Fin d → HigherObj M.Carrier) (cEnv : Fin 0 → MetaClass M.Carrier) (k : ℕ) (hk : ChoraEvalTerm M u hu a env = baseObj M (M.natEmbed k)) : ChoraEvalWith M trPred (succF u v) h a env cEnv ↔ ChoraEvalTerm M v hv a env = baseObj M (M.natEmbed (k + 1)) := by
  rw [succF_eval M trPred u v h hu hv]; rw [hk]
  generalize hy : ChoraEvalTerm M v hv a env = y
  constructor
  · rintro ⟨_, hy0, hstep⟩
    rcases y with ⟨my, cy⟩; simp only at hy0; subst my; have hpred : ∀ z : M.Carrier,
        M.mem z cy ↔ M.mem z (M.natEmbed k) ∨ z = M.natEmbed k := by
      intro z; have h := hstep (baseObj M z); simpa [baseObj, higherMem] using h
    have hc := M.natEmbed_succ_uniq k cy hpred; rw [hc]
    rfl
  · intro hyv
    rw [hyv]; refine ⟨rfl, rfl, ?_⟩; intro z; rcases z with ⟨m, c⟩
    cases m with
    | zero => simp [baseObj, higherMem, M.natEmbed_succ_iff]
    | succ m => simp [baseObj, higherMem]
theorem natLtF_eval_nat (M : UniverseModel.{u}) (trPred : HigherObj M.Carrier → HigherObj M.Carrier → Prop) {d : ℕ} (u v : ChoraTerm) (h : WellScopedChora d 0 (natLtF u v) = true) (hu : WellScopedChoraTerm d u = true) (hv : WellScopedChoraTerm d v = true) (a : HigherObj M.Carrier) (env : Fin d → HigherObj M.Carrier) (cEnv : Fin 0 → MetaClass M.Carrier) (m n : ℕ) (hm : ChoraEvalTerm M u hu a env = baseObj M (M.natEmbed m)) (hn : ChoraEvalTerm M v hv a env = baseObj M (M.natEmbed n)) : ChoraEvalWith M trPred (natLtF u v) h a env cEnv ↔ m < n := by
  simp only [natLtF, ChoraEvalWith]; simp only [choraEvalTerm_proof_irrel M d u _ hu,
    choraEvalTerm_proof_irrel M d v _ hv, hm, hn]
  simp [baseObj, higherMem, natEmbed_mem_iff]
theorem natLeF_eval_nat (M : UniverseModel.{u}) (trPred : HigherObj M.Carrier → HigherObj M.Carrier → Prop) {d : ℕ} (u v : ChoraTerm) (h : WellScopedChora d 0 (natLeF u v) = true) (hu : WellScopedChoraTerm d u = true) (hv : WellScopedChoraTerm d v = true) (a : HigherObj M.Carrier) (env : Fin d → HigherObj M.Carrier) (cEnv : Fin 0 → MetaClass M.Carrier) (m n : ℕ) (hm : ChoraEvalTerm M u hu a env = baseObj M (M.natEmbed m)) (hn : ChoraEvalTerm M v hv a env = baseObj M (M.natEmbed n)) : ChoraEvalWith M trPred (natLeF u v) h a env cEnv ↔ m ≤ n := by
  simp only [natLeF, orF, ChoraEvalWith]
  simp only [choraEvalTerm_proof_irrel M d u _ hu,
    choraEvalTerm_proof_irrel M d v _ hv, hm, hn, baseObj, higherMem,
    natEmbed_mem_iff]
  classical
  constructor
  · intro hle
    by_contra hgt
    apply hle
    constructor
    · intro hlt
      exact absurd hlt (by omega)
    · intro heq
      have hmn : m = n := M.natEmbed_inj (baseObj_injective M heq)
      omega
  · intro hle
    rintro ⟨hlt, heq⟩
    have hmn : m ≠ n := fun h => heq (by rw [h])
    omega
theorem stdNatF_eval_auto (M : UniverseModel.{u}) (trPred : HigherObj M.Carrier → HigherObj M.Carrier → Prop) {d : ℕ} (t : ChoraTerm) (h : WellScopedChora d 0 (stdNatF t) = true) (a : HigherObj M.Carrier) (env : Fin d → HigherObj M.Carrier) (cEnv : Fin 0 → MetaClass M.Carrier) : ChoraEvalWith M trPred (stdNatF t) h a env cEnv ↔ ∃ k : ℕ, ChoraEvalTerm M t (stdNatF_term_scope h) a env = baseObj M (M.natEmbed k) :=
  stdNatF_eval M trPred t h (stdNatF_term_scope h) a env cEnv
theorem natLtF_terms_scope {d : ℕ} {u v : ChoraTerm} (h : WellScopedChora d 0 (natLtF u v) = true) : WellScopedChoraTerm d u = true ∧ WellScopedChoraTerm d v = true := by
  simp only [natLtF, WellScopedChora] at h
  exact (Bool.and_eq_true _ _).mp h
theorem natLeF_terms_scope {d : ℕ} {u v : ChoraTerm} (h : WellScopedChora d 0 (natLeF u v) = true) : WellScopedChoraTerm d u = true ∧ WellScopedChoraTerm d v = true := by
  simp only [natLeF, orF, WellScopedChora] at h
  have hleft := (Bool.and_eq_true _ _).mp h |>.1
  exact (Bool.and_eq_true _ _).mp hleft
theorem natLtF_eval_auto (M : UniverseModel.{u}) (trPred : HigherObj M.Carrier → HigherObj M.Carrier → Prop) {d : ℕ} (u v : ChoraTerm) (h : WellScopedChora d 0 (natLtF u v) = true) (a : HigherObj M.Carrier) (env : Fin d → HigherObj M.Carrier) (cEnv : Fin 0 → MetaClass M.Carrier) : ChoraEvalWith M trPred (natLtF u v) h a env cEnv ↔ higherMem M (ChoraEvalTerm M u (natLtF_terms_scope h).1 a env) (ChoraEvalTerm M v (natLtF_terms_scope h).2 a env) := by
  simp only [natLtF, ChoraEvalWith]
theorem natLeF_eval_auto (M : UniverseModel.{u}) (trPred : HigherObj M.Carrier → HigherObj M.Carrier → Prop) {d : ℕ} (u v : ChoraTerm) (h : WellScopedChora d 0 (natLeF u v) = true) (a : HigherObj M.Carrier) (env : Fin d → HigherObj M.Carrier) (cEnv : Fin 0 → MetaClass M.Carrier) : ChoraEvalWith M trPred (natLeF u v) h a env cEnv ↔ higherMem M (ChoraEvalTerm M u (natLeF_terms_scope h).1 a env) (ChoraEvalTerm M v (natLeF_terms_scope h).2 a env) ∨ ChoraEvalTerm M u (natLeF_terms_scope h).1 a env = ChoraEvalTerm M v (natLeF_terms_scope h).2 a env := by
  simp only [natLeF, orF, ChoraEvalWith]
  simp only [choraEvalTerm_proof_irrel M d u _ (natLeF_terms_scope h).1,
    choraEvalTerm_proof_irrel M d v _ (natLeF_terms_scope h).2]
  classical
  tauto
