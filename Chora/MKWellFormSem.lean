/-
Copyright (c) 2026 Project Chora. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Project Chora
-/
module

public import Chora.MKWellFormDefs

/-!
# Semantics of the mirrored MK grammar closure

The six closure rules have the same shape as the Stage 3C Chora rules.  The
truth-jump atom is admitted only in the `allowTr` branch.
-/

set_option linter.style.longLine false
set_option linter.unusedSimpArgs false
set_option linter.style.multiGoal false
set_option linter.longDeclaration false
@[expose] public section

universe u

private theorem code4_congr {k a b r k' a' b' r' : ℕ}
    (hk : k = k') (ha : a = a') (hb : b = b') (hr : r = r') :
    code4 k a b r = code4 k' a' b' r' := by
  rw [hk, ha, hb, hr]

/-- Semantic closure under the MK variable/atomic rule. -/
def MkFormClosedBinTerm (allowTr : Bool) (M : UniverseModel.{u})
    (S : HigherObj M.Carrier) : Prop :=
  ∀ (tag t₁ t₂ d cd l₁ l₂ : ℕ),
    (tag = 0 ∨ tag = 1 ∨ (allowTr = true ∧ tag = 5)) →
    t₁ ≤ d → t₂ ≤ d → l₁ = choraTermLen t₁ → l₂ = choraTermLen t₂ →
    higherMem M (baseObj M (M.natEmbed
      (code4 (1 + Nat.pair tag (Nat.pair t₁ t₂)) d cd
        (l₁ + l₂ + 1)))) S

/-- All six semantic closure conditions for the mirrored MK syntax. -/
def MkFormClosed (allowTr : Bool) (M : UniverseModel.{u})
    (S : HigherObj M.Carrier) : Prop :=
  MkFormClosedBinTerm allowTr M S ∧ ChoraFormClosedCMem M S ∧
    ChoraFormClosedN M S ∧ ChoraFormClosedC M S ∧
    ChoraFormClosedQ M S ∧ ChoraFormClosedQClass M S

/-- The canonical semantic set of well-scoped MK formula codes. -/
def goodMkFormS (allowTr : Bool) (M : UniverseModel.{u}) : HigherObj M.Carrier :=
  ⟨1, ⟨0, fun n => ∃ (φ : SDMKFormula) (dv cdv : ℕ),
    SDMKFormula.WellScoped dv cdv φ = true ∧
      (allowTr = true ∨ φ.noTr = true) ∧
      n = M.natEmbed (code4 (sdMkAstNat φ) dv cdv φ.len)⟩⟩

theorem goodMkFormS_mem_iff (M : UniverseModel.{u}) (allowTr : Bool) (code : ℕ) :
    higherMem M (baseObj M (M.natEmbed code)) (goodMkFormS allowTr M) ↔
      ∃ (φ : SDMKFormula) (dv cdv : ℕ),
        SDMKFormula.WellScoped dv cdv φ = true ∧
          (allowTr = true ∨ φ.noTr = true) ∧
          code = code4 (sdMkAstNat φ) dv cdv φ.len := by
  unfold goodMkFormS
  simp only [baseObj]
  rw [higherMem_lift M (m := 0) (x := M.natEmbed code)]
  constructor
  · rintro ⟨φ, dv, cdv, hws, hno, hcode⟩
    exact ⟨φ, dv, cdv, hws, hno, M.natEmbed_inj hcode⟩
  · rintro ⟨φ, dv, cdv, hws, hno, hcode⟩
    exact ⟨φ, dv, cdv, hws, hno, by rw [hcode]⟩

private def sdVarOfNat : ℕ → SDVar
  | 0 => .x
  | k + 1 => .b (SDIdx.ofNat k)

private theorem sdVarNat_ofNat (k : ℕ) : sdVarNat (sdVarOfNat k) = k := by
  cases k with
  | zero => rfl
  | succ k => simp [sdVarOfNat, sdVarNat, SDIdx.toNat_ofNat]

private theorem sdVarOfNat_wellScoped {k d : ℕ} (hk : k ≤ d) :
    sdWellScopedVar d (sdVarOfNat k) = true := by
  rw [← sdVarNat_le_iff, sdVarNat_ofNat]
  exact hk

private theorem sdVarOfNat_encode_len (k : ℕ) :
    (sdEncodeVar (sdVarOfNat k)).length = choraTermLen k := by
  rw [← choraTermLen_sdVarNat, sdVarNat_ofNat]

theorem mkForm_closed_good (M : UniverseModel.{u}) (allowTr : Bool) :
    MkFormClosed allowTr M (goodMkFormS allowTr M) := by
  unfold MkFormClosed
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- variable/atomic rule
    intro tag t₁ t₂ d cd l₁ l₂ hall ht₁ ht₂ hl₁ hl₂
    rw [goodMkFormS_mem_iff]
    let u := sdVarOfNat t₁
    let v := sdVarOfNat t₂
    have hu : sdVarNat u = t₁ := sdVarNat_ofNat t₁
    have hv : sdVarNat v = t₂ := sdVarNat_ofNat t₂
    have hlenu : (sdEncodeVar u).length = choraTermLen t₁ :=
      sdVarOfNat_encode_len t₁
    have hlenv : (sdEncodeVar v).length = choraTermLen t₂ :=
      sdVarOfNat_encode_len t₂
    have hwsU : sdWellScopedVar d u = true := sdVarOfNat_wellScoped ht₁
    have hwsV : sdWellScopedVar d v = true := sdVarOfNat_wellScoped ht₂
    rcases hall with htag0 | htag1 | ⟨htr, htag5⟩
    · subst tag
      refine ⟨.e u v, d, cd, ?_, Or.inr rfl, ?_⟩
      · simp [SDMKFormula.WellScoped, hwsU, hwsV]
      · simp only [sdMkAstNat_e, hu, hv, sdMkLen_e, hlenu, hlenv, hl₁, hl₂]
        exact code4_congr rfl rfl rfl (by omega)
    · subst tag
      refine ⟨.m u v, d, cd, ?_, Or.inr rfl, ?_⟩
      · simp [SDMKFormula.WellScoped, hwsU, hwsV]
      · simp only [sdMkAstNat_m, hu, hv, sdMkLen_m, hlenu, hlenv, hl₁, hl₂]
        exact code4_congr rfl rfl rfl (by omega)
    · subst tag
      refine ⟨.tr u v, d, cd, ?_, Or.inl htr, ?_⟩
      · simp [SDMKFormula.WellScoped, hwsU, hwsV]
      · simp only [sdMkAstNat_tr, hu, hv, sdMkLen_tr, hlenu, hlenv, hl₁, hl₂]
        exact code4_congr rfl rfl rfl (by omega)
  · -- class-membership rule
    intro i t d cd lt hi ht hlt
    rw [goodMkFormS_mem_iff]
    let u := sdVarOfNat t
    let c := SDIdx.ofNat i
    have hu : sdVarNat u = t := sdVarNat_ofNat t
    have hc : c.toNat = i := SDIdx.toNat_ofNat i
    have hlenu : (sdEncodeVar u).length = choraTermLen t :=
      sdVarOfNat_encode_len t
    have hwsU : sdWellScopedVar d u = true := sdVarOfNat_wellScoped ht
    refine ⟨.mc u c, d, cd, ?_, Or.inr rfl, ?_⟩
    · simp only [SDMKFormula.WellScoped, Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨hwsU, by simpa [hc] using hi⟩
    · simp only [sdMkAstNat_mc, hu, hc, sdMkLen_mc, hlenu, hlt]
      exact code4_congr rfl rfl rfl (by omega)
  · -- negation rule
    intro c d cd l hmem
    rw [goodMkFormS_mem_iff] at hmem ⊢
    rcases hmem with ⟨φ, dv, cdv, hws, hall, hcode⟩
    rcases code4_injective hcode with ⟨hc, hd, hcd, hl⟩
    refine ⟨.n φ, d, cd, ?_, ?_, ?_⟩
    · have hws' : SDMKFormula.WellScoped d cd φ = true := by
        simpa only [hd, hcd] using hws
      simp only [SDMKFormula.WellScoped]
      exact hws'
    · rcases hall with hleft | hright
      · exact Or.inl hleft
      · exact Or.inr (by simpa [SDMKFormula.noTr] using hright)
    · simp only [sdMkAstNat_n, sdMkLen_n]
      rw [hc, hl]
      rw [show SDMKFormula.len φ + 1 = 1 + SDMKFormula.len φ by omega]
  · -- conjunction rule
    intro c₁ c₂ d cd l₁ l₂ hmem₁ hmem₂
    rw [goodMkFormS_mem_iff] at hmem₁ hmem₂ ⊢
    rcases hmem₁ with ⟨φ₁, dv₁, cdv₁, hws₁, hall₁, hcode₁⟩
    rcases hmem₂ with ⟨φ₂, dv₂, cdv₂, hws₂, hall₂, hcode₂⟩
    rcases code4_injective hcode₁ with ⟨hc₁, hd₁, hcd₁, hl₁⟩
    rcases code4_injective hcode₂ with ⟨hc₂, hd₂, hcd₂, hl₂⟩
    have hdv : dv₂ = dv₁ := hd₂.symm.trans hd₁
    have hcdv : cdv₂ = cdv₁ := hcd₂.symm.trans hcd₁
    have hws₂' : SDMKFormula.WellScoped dv₁ cdv₁ φ₂ = true := by
      rw [← hdv, ← hcdv]
      exact hws₂
    have hws₁' : SDMKFormula.WellScoped d cd φ₁ = true := by
      simpa only [hd₁, hcd₁] using hws₁
    have hws₂'' : SDMKFormula.WellScoped d cd φ₂ = true := by
      simpa only [hd₁, hcd₁] using hws₂'
    refine ⟨.c φ₁ φ₂, d, cd, ?_, ?_, ?_⟩
    · simp [SDMKFormula.WellScoped, hws₁', hws₂'']
    · rcases hall₁ with hleft | hright
      · exact Or.inl hleft
      · rcases hall₂ with hleft | hno₂
        · exact Or.inl hleft
        · exact Or.inr (by simp [SDMKFormula.noTr, hright, hno₂])
    · simp only [sdMkAstNat_c, sdMkLen_c]
      rw [hc₁, hc₂, hl₁, hl₂]
  · -- set-variable existential rule
    intro c d cd l hmem
    rw [goodMkFormS_mem_iff] at hmem ⊢
    rcases hmem with ⟨φ, dv, cdv, hws, hall, hcode⟩
    rcases code4_injective hcode with ⟨hc, hd, hcd, hl⟩
    have hws' : SDMKFormula.WellScoped (d + 1) cd φ = true := by
      simpa only [hd, hcd] using hws
    refine ⟨.q φ, d, cd, ?_, ?_, ?_⟩
    · simp only [SDMKFormula.WellScoped]
      exact hws'
    · rcases hall with hleft | hright
      · exact Or.inl hleft
      · exact Or.inr (by simpa [SDMKFormula.noTr] using hright)
    · simp only [sdMkAstNat_q, sdMkLen_q]
      rw [hc, hl]
      rw [show SDMKFormula.len φ + 1 = 1 + SDMKFormula.len φ by omega]
  · -- class-variable existential rule
    intro c d cd l hmem
    rw [goodMkFormS_mem_iff] at hmem ⊢
    rcases hmem with ⟨φ, dv, cdv, hws, hall, hcode⟩
    rcases code4_injective hcode with ⟨hc, hd, hcd, hl⟩
    have hws' : SDMKFormula.WellScoped d (cd + 1) φ = true := by
      simpa only [hd, hcd] using hws
    refine ⟨.qc φ, d, cd, ?_, ?_, ?_⟩
    · simp only [SDMKFormula.WellScoped]
      exact hws'
    · rcases hall with hleft | hright
      · exact Or.inl hleft
      · exact Or.inr (by simpa [SDMKFormula.noTr] using hright)
    · simp only [sdMkAstNat_qc, sdMkLen_qc]
      rw [hc, hl]
      rw [show SDMKFormula.len φ + 1 = 1 + SDMKFormula.len φ by omega]

/-- Every well-scoped MK formula code belongs to every closed semantic set. -/
theorem mkForm_closed_mem (M : UniverseModel.{u}) (allowTr : Bool)
    (S : HigherObj M.Carrier) (hS : MkFormClosed allowTr M S) :
    ∀ (φ : SDMKFormula) (dv cdv : ℕ),
      SDMKFormula.WellScoped dv cdv φ = true →
        (allowTr = true ∨ φ.noTr = true) →
        higherMem M (baseObj M (M.natEmbed
          (code4 (sdMkAstNat φ) dv cdv φ.len))) S := by
  rcases hS with ⟨hBin, hCMem, hN, hC, hQ, hQClass⟩
  intro φ
  induction φ with
  | e u v =>
      intro dv cdv hws _
      have hh := (Bool.and_eq_true _ _).mp hws
      have hu : sdVarNat u ≤ dv := (sdVarNat_le_iff dv u).2 hh.1
      have hv : sdVarNat v ≤ dv := (sdVarNat_le_iff dv v).2 hh.2
      have h := hBin 0 (sdVarNat u) (sdVarNat v) dv cdv
        (choraTermLen (sdVarNat u)) (choraTermLen (sdVarNat v))
        (Or.inl rfl) hu hv rfl rfl
      simpa only [sdMkAstNat_e, sdMkLen_e, choraTermLen_sdVarNat,
        Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using h
  | m u v =>
      intro dv cdv hws _
      have hh := (Bool.and_eq_true _ _).mp hws
      have hu : sdVarNat u ≤ dv := (sdVarNat_le_iff dv u).2 hh.1
      have hv : sdVarNat v ≤ dv := (sdVarNat_le_iff dv v).2 hh.2
      have h := hBin 1 (sdVarNat u) (sdVarNat v) dv cdv
        (choraTermLen (sdVarNat u)) (choraTermLen (sdVarNat v))
        (Or.inr (Or.inl rfl)) hu hv rfl rfl
      simpa only [sdMkAstNat_m, sdMkLen_m, choraTermLen_sdVarNat,
        Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using h
  | mc u c =>
      intro dv cdv hws _
      have hh := (Bool.and_eq_true _ _).mp hws
      have hi : c.toNat < cdv := of_decide_eq_true hh.2
      have hu : sdVarNat u ≤ dv := (sdVarNat_le_iff dv u).2 hh.1
      have h := hCMem c.toNat (sdVarNat u) dv cdv
        ((sdEncodeVar u).length) hi hu
        (choraTermLen_sdVarNat u).symm
      simpa only [sdMkAstNat_mc, sdMkLen_mc, choraTermLen_sdVarNat,
        Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using h
  | n φ ih =>
      intro dv cdv hws hno
      have hnoφ : allowTr = true ∨ φ.noTr = true := by
        rcases hno with hleft | hright
        · exact Or.inl hleft
        · exact Or.inr (by simpa [SDMKFormula.noTr] using hright)
      have h := hN (sdMkAstNat φ) dv cdv φ.len (ih dv cdv hws hnoφ)
      simpa only [sdMkAstNat_n, sdMkLen_n, Nat.add_comm,
        Nat.add_left_comm, Nat.add_assoc] using h
  | c φ ψ ihφ ihψ =>
      intro dv cdv hws hno
      have hh := (Bool.and_eq_true _ _).mp hws
      have hnoφ : allowTr = true ∨ φ.noTr = true := by
        rcases hno with hleft | hright
        · exact Or.inl hleft
        · exact Or.inr ((Bool.and_eq_true _ _).mp hright).1
      have hnoψ : allowTr = true ∨ ψ.noTr = true := by
        rcases hno with hleft | hright
        · exact Or.inl hleft
        · exact Or.inr ((Bool.and_eq_true _ _).mp hright).2
      have h := hC (sdMkAstNat φ) (sdMkAstNat ψ) dv cdv φ.len ψ.len
        (ihφ dv cdv hh.1 hnoφ) (ihψ dv cdv hh.2 hnoψ)
      simpa only [sdMkAstNat_c, sdMkLen_c, Nat.add_comm,
        Nat.add_left_comm, Nat.add_assoc] using h
  | q φ ih =>
      intro dv cdv hws hno
      have hnoφ : allowTr = true ∨ φ.noTr = true := by
        rcases hno with hleft | hright
        · exact Or.inl hleft
        · exact Or.inr (by simpa [SDMKFormula.noTr] using hright)
      have h := hQ (sdMkAstNat φ) dv cdv φ.len
        (ih (dv + 1) cdv hws hnoφ)
      simpa only [sdMkAstNat_q, sdMkLen_q, Nat.add_comm,
        Nat.add_left_comm, Nat.add_assoc] using h
  | qc φ ih =>
      intro dv cdv hws hno
      have hnoφ : allowTr = true ∨ φ.noTr = true := by
        rcases hno with hleft | hright
        · exact Or.inl hleft
        · exact Or.inr (by simpa [SDMKFormula.noTr] using hright)
      have h := hQClass (sdMkAstNat φ) dv cdv φ.len
        (ih dv (cdv + 1) hws hnoφ)
      simpa only [sdMkAstNat_qc, sdMkLen_qc, Nat.add_comm,
        Nat.add_left_comm, Nat.add_assoc] using h
  | tr u v =>
      intro dv cdv hws hno
      have hh := (Bool.and_eq_true _ _).mp hws
      have hu : sdVarNat u ≤ dv := (sdVarNat_le_iff dv u).2 hh.1
      have hv : sdVarNat v ≤ dv := (sdVarNat_le_iff dv v).2 hh.2
      rcases hno with htr | hnoTr
      · have h := hBin 5 (sdVarNat u) (sdVarNat v) dv cdv
          (choraTermLen (sdVarNat u)) (choraTermLen (sdVarNat v))
          (Or.inr (Or.inr ⟨htr, rfl⟩)) hu hv rfl rfl
        simpa only [sdMkAstNat_tr, sdMkLen_tr, choraTermLen_sdVarNat,
          Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using h
      · simp [SDMKFormula.noTr] at hnoTr
