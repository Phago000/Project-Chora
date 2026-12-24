/-
Copyright (c) 2026 Project Chora. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Project Chora
-/
module

public import Chora.ChoraAstLenDefs

/-!
# Semantics of the Chora grammar closure and length-bound formulas
-/

set_option linter.style.longLine false
set_option linter.unusedSimpArgs false
set_option linter.style.multiGoal false
set_option linter.longDeclaration false
@[expose] public section

universe u

private theorem choraTermLen_astNatTerm (t : ChoraTerm) :
    choraTermLen (astNatTerm t) = (encodeChoraTerm t).length := by
  unfold choraTermLen
  rw [choraTermOfNat_astNatTerm]

private theorem le_of_wellScopedChoraTerm {d : ℕ} {t : ChoraTerm}
    (h : WellScopedChoraTerm d t = true) : astNatTerm t ≤ d := by
  have h2 : WellScopedChoraTerm d (choraTermOfNat (astNatTerm t)) = true := by
    simpa only [choraTermOfNat_astNatTerm] using h
  exact (wellScopedChoraTerm_choraTermOfNat_iff d (astNatTerm t)).1 h2

private theorem wellScopedChoraTerm_of_le {d : ℕ} {t : ChoraTerm}
    (h : astNatTerm t ≤ d) : WellScopedChoraTerm d t = true := by
  have h2 : WellScopedChoraTerm d (choraTermOfNat (astNatTerm t)) = true :=
    (wellScopedChoraTerm_choraTermOfNat_iff d (astNatTerm t)).2 h
  simpa only [choraTermOfNat_astNatTerm] using h2

def goodChoraFormS (M : UniverseModel.{u}) : HigherObj M.Carrier :=
  ⟨1, ⟨0, fun n => ∃ (φ : ChoraFormula) (dv cdv : ℕ),
    WellScopedChora dv cdv φ = true ∧
      n = M.natEmbed (code4 (astNat φ) dv cdv φ.len)⟩⟩

theorem goodChoraFormS_mem_iff (M : UniverseModel.{u}) (code : ℕ) :
    higherMem M (baseObj M (M.natEmbed code)) (goodChoraFormS M) ↔
      ∃ (φ : ChoraFormula) (dv cdv : ℕ),
        WellScopedChora dv cdv φ = true ∧
          code = code4 (astNat φ) dv cdv φ.len := by
  unfold goodChoraFormS
  simp only [baseObj]
  rw [higherMem_lift M (m := 0) (x := M.natEmbed code)]
  constructor
  · rintro ⟨φ, dv, cdv, hws, hcode⟩
    exact ⟨φ, dv, cdv, hws, M.natEmbed_inj hcode⟩
  · rintro ⟨φ, dv, cdv, hws, hcode⟩
    exact ⟨φ, dv, cdv, hws, by rw [hcode]⟩

theorem goodChoraFormS_closed (M : UniverseModel.{u}) :
    ChoraFormClosed M (goodChoraFormS M) := by
  unfold ChoraFormClosed
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- BinTerm
    intro tag t1 t2 d cd l1 l2 htag5 htag4 ht1 ht2 hl1 hl2
    have hcases : tag = 0 ∨ tag = 1 ∨ tag = 2 ∨ tag = 3 ∨ tag = 5 := by omega
    have hu1 : WellScopedChoraTerm d (choraTermOfNat t1) = true :=
      (wellScopedChoraTerm_choraTermOfNat_iff d t1).2 ht1
    have hu2 : WellScopedChoraTerm d (choraTermOfNat t2) = true :=
      (wellScopedChoraTerm_choraTermOfNat_iff d t2).2 ht2
    have hl1' : l1 = (encodeChoraTerm (choraTermOfNat t1)).length := by
      simpa only [choraTermLen] using hl1
    have hl2' : l2 = (encodeChoraTerm (choraTermOfNat t2)).length := by
      simpa only [choraTermLen] using hl2
    rw [goodChoraFormS_mem_iff]
    rcases hcases with rfl | rfl | rfl | rfl | rfl
    · refine ⟨ChoraFormula.e (choraTermOfNat t1) (choraTermOfNat t2),
        d, cd, ?_, ?_⟩
      · simp [WellScopedChora, hu1, hu2]
      · simp only [astNat, choraLen_e, astNatTerm_choraTermOfNat, hl1', hl2']
    · refine ⟨ChoraFormula.m (choraTermOfNat t1) (choraTermOfNat t2),
        d, cd, ?_, ?_⟩
      · simp [WellScopedChora, hu1, hu2]
      · simp only [astNat, choraLen_m, astNatTerm_choraTermOfNat, hl1', hl2']
    · refine ⟨ChoraFormula.u (choraTermOfNat t1) (choraTermOfNat t2),
        d, cd, ?_, ?_⟩
      · simp [WellScopedChora, hu1, hu2]
      · simp only [astNat, choraLen_u, astNatTerm_choraTermOfNat, hl1', hl2']
    · refine ⟨ChoraFormula.h (choraTermOfNat t1) (choraTermOfNat t2),
        d, cd, ?_, ?_⟩
      · simp [WellScopedChora, hu1, hu2]
      · simp only [astNat, choraLen_h, astNatTerm_choraTermOfNat, hl1', hl2']
    · refine ⟨ChoraFormula.tr (choraTermOfNat t1) (choraTermOfNat t2),
        d, cd, ?_, ?_⟩
      · simp [WellScopedChora, hu1, hu2]
      · simp only [astNat, choraLen_tr, astNatTerm_choraTermOfNat, hl1', hl2']
  · -- CMem
    intro i t d cd lt hi ht hlt
    have hu : WellScopedChoraTerm d (choraTermOfNat t) = true :=
      (wellScopedChoraTerm_choraTermOfNat_iff d t).2 ht
    have hlt' : lt = (encodeChoraTerm (choraTermOfNat t)).length := by
      simpa only [choraTermLen] using hlt
    rw [goodChoraFormS_mem_iff]
    refine ⟨ChoraFormula.cMem (idxOfNat i) (choraTermOfNat t), d, cd, ?_, ?_⟩
    · simp [WellScopedChora, idxOfNat_toNat, hu, hi]
    · simp only [astNat, choraLen_cMem, idxOfNat_toNat,
        astNatTerm_choraTermOfNat, hlt']
  · -- N
    intro c d cd l hmem
    rw [goodChoraFormS_mem_iff] at hmem ⊢
    rcases hmem with ⟨φ, dv, cdv, hws, hcode⟩
    rcases code4_injective hcode with ⟨hc, hd, hcd, hl⟩
    have hws' : WellScopedChora d cd φ = true := by
      simpa only [hd, hcd] using hws
    refine ⟨ChoraFormula.n φ, d, cd, ?_, ?_⟩
    · simpa [WellScopedChora] using hws'
    · rw [hc, hd, hcd, hl]
      simp [astNat, choraLen_n]
  · -- C
    intro c1 c2 d cd l1 l2 hmem1 hmem2
    rw [goodChoraFormS_mem_iff] at hmem1 hmem2 ⊢
    rcases hmem1 with ⟨φ1, dv1, cdv1, hws1, hcode1⟩
    rcases hmem2 with ⟨φ2, dv2, cdv2, hws2, hcode2⟩
    rcases code4_injective hcode1 with ⟨hc1, hd1, hcd1, hl1⟩
    rcases code4_injective hcode2 with ⟨hc2, hd2, hcd2, hl2⟩
    have hdv : dv2 = dv1 := hd2.symm.trans hd1
    have hcdv : cdv2 = cdv1 := hcd2.symm.trans hcd1
    have hws2' : WellScopedChora dv1 cdv1 φ2 = true := by
      rw [← hdv, ← hcdv]
      exact hws2
    have hws1' : WellScopedChora d cd φ1 = true := by
      simpa only [hd1, hcd1] using hws1
    have hws2'' : WellScopedChora d cd φ2 = true := by
      simpa only [hd1, hcd1] using hws2'
    refine ⟨ChoraFormula.c φ1 φ2, d, cd, ?_, ?_⟩
    · simp [WellScopedChora, hws1', hws2'']
    · rw [hc1, hc2, hd1, hcd1, hl1, hl2]
      simp [astNat, choraLen_c]
  · -- Q
    intro c d cd l hmem
    rw [goodChoraFormS_mem_iff] at hmem ⊢
    rcases hmem with ⟨φ, dv, cdv, hws, hcode⟩
    rcases code4_injective hcode with ⟨hc, hd, hcd, hl⟩
    have hws' : WellScopedChora (d + 1) cd φ = true := by
      simpa only [← hd, hcd] using hws
    refine ⟨ChoraFormula.q φ, d, cd, ?_, ?_⟩
    · simpa [WellScopedChora] using hws'
    · rw [hc, hcd, hl]
      simp [astNat, choraLen_q]
  · -- QClass
    intro c d cd l hmem
    rw [goodChoraFormS_mem_iff] at hmem ⊢
    rcases hmem with ⟨φ, dv, cdv, hws, hcode⟩
    rcases code4_injective hcode with ⟨hc, hd, hcd, hl⟩
    have hws' : WellScopedChora d (cd + 1) φ = true := by
      simpa only [hd, ← hcd] using hws
    refine ⟨ChoraFormula.qClass φ, d, cd, ?_, ?_⟩
    · simpa [WellScopedChora] using hws'
    · rw [hc, hl]
      simp [astNat, choraLen_qClass]

theorem choraForm_closed_mem (M : UniverseModel.{u})
    (S : HigherObj M.Carrier) (hS : ChoraFormClosed M S) :
    ∀ (φ : ChoraFormula) (dv cdv : ℕ),
      WellScopedChora dv cdv φ = true →
      higherMem M (baseObj M (M.natEmbed (code4 (astNat φ) dv cdv φ.len))) S := by
  rcases hS with ⟨hBin, hCMem, hN, hC, hQ, hQClass⟩
  intro φ
  induction φ with
  | e t1 t2 =>
      intro dv cdv hws
      have hh := (Bool.and_eq_true _ _).mp (by simpa only [WellScopedChora] using hws)
      have ht1 : WellScopedChoraTerm dv t1 = true := hh.1
      have ht2 : WellScopedChoraTerm dv t2 = true := hh.2
      have h := hBin 0 (astNatTerm t1) (astNatTerm t2) dv cdv
        (encodeChoraTerm t1).length (encodeChoraTerm t2).length
        (by omega) (by omega)
        (le_of_wellScopedChoraTerm ht1) (le_of_wellScopedChoraTerm ht2)
        (choraTermLen_astNatTerm t1).symm (choraTermLen_astNatTerm t2).symm
      simpa [astNat, choraLen_e] using h
  | m t1 t2 =>
      intro dv cdv hws
      have hh := (Bool.and_eq_true _ _).mp (by simpa only [WellScopedChora] using hws)
      have ht1 : WellScopedChoraTerm dv t1 = true := hh.1
      have ht2 : WellScopedChoraTerm dv t2 = true := hh.2
      have h := hBin 1 (astNatTerm t1) (astNatTerm t2) dv cdv
        (encodeChoraTerm t1).length (encodeChoraTerm t2).length
        (by omega) (by omega)
        (le_of_wellScopedChoraTerm ht1) (le_of_wellScopedChoraTerm ht2)
        (choraTermLen_astNatTerm t1).symm (choraTermLen_astNatTerm t2).symm
      simpa [astNat, choraLen_m] using h
  | u t1 t2 =>
      intro dv cdv hws
      have hh := (Bool.and_eq_true _ _).mp (by simpa only [WellScopedChora] using hws)
      have ht1 : WellScopedChoraTerm dv t1 = true := hh.1
      have ht2 : WellScopedChoraTerm dv t2 = true := hh.2
      have h := hBin 2 (astNatTerm t1) (astNatTerm t2) dv cdv
        (encodeChoraTerm t1).length (encodeChoraTerm t2).length
        (by omega) (by omega)
        (le_of_wellScopedChoraTerm ht1) (le_of_wellScopedChoraTerm ht2)
        (choraTermLen_astNatTerm t1).symm (choraTermLen_astNatTerm t2).symm
      simpa [astNat, choraLen_u] using h
  | h t1 t2 =>
      intro dv cdv hws
      have hh := (Bool.and_eq_true _ _).mp (by simpa only [WellScopedChora] using hws)
      have ht1 : WellScopedChoraTerm dv t1 = true := hh.1
      have ht2 : WellScopedChoraTerm dv t2 = true := hh.2
      have h := hBin 3 (astNatTerm t1) (astNatTerm t2) dv cdv
        (encodeChoraTerm t1).length (encodeChoraTerm t2).length
        (by omega) (by omega)
        (le_of_wellScopedChoraTerm ht1) (le_of_wellScopedChoraTerm ht2)
        (choraTermLen_astNatTerm t1).symm (choraTermLen_astNatTerm t2).symm
      simpa [astNat, choraLen_h] using h
  | cMem i t =>
      intro dv cdv hws
      have hh := (Bool.and_eq_true _ _).mp (by simpa only [WellScopedChora] using hws)
      have hi : i.toNat < cdv := of_decide_eq_true hh.1
      have ht : WellScopedChoraTerm dv t = true := hh.2
      have h := hCMem i.toNat (astNatTerm t) dv cdv
        (encodeChoraTerm t).length hi (le_of_wellScopedChoraTerm ht)
        (choraTermLen_astNatTerm t).symm
      simpa [astNat, choraLen_cMem] using h
  | tr t1 t2 =>
      intro dv cdv hws
      have hh := (Bool.and_eq_true _ _).mp (by simpa only [WellScopedChora] using hws)
      have ht1 : WellScopedChoraTerm dv t1 = true := hh.1
      have ht2 : WellScopedChoraTerm dv t2 = true := hh.2
      have h := hBin 5 (astNatTerm t1) (astNatTerm t2) dv cdv
        (encodeChoraTerm t1).length (encodeChoraTerm t2).length
        (by omega) (by omega)
        (le_of_wellScopedChoraTerm ht1) (le_of_wellScopedChoraTerm ht2)
        (choraTermLen_astNatTerm t1).symm (choraTermLen_astNatTerm t2).symm
      simpa [astNat, choraLen_tr] using h
  | n p ih =>
      intro dv cdv hws
      have h := hN (astNat p) dv cdv p.len (ih dv cdv hws)
      simpa [astNat, choraLen_n] using h
  | c p q ihp ihq =>
      intro dv cdv hws
      have hh := (Bool.and_eq_true _ _).mp
        (by simpa only [WellScopedChora] using hws)
      have h := hC (astNat p) (astNat q) dv cdv p.len q.len
        (ihp dv cdv hh.1) (ihq dv cdv hh.2)
      simpa [astNat, choraLen_c] using h
  | q p ih =>
      intro dv cdv hws
      have h := hQ (astNat p) dv cdv p.len (ih (dv + 1) cdv hws)
      simpa [astNat, choraLen_q] using h
  | qClass p ih =>
      intro dv cdv hws
      have h := hQClass (astNat p) dv cdv p.len (ih dv (cdv + 1) hws)
      simpa [astNat, choraLen_qClass] using h
