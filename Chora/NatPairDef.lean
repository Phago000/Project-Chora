/-
Copyright (c) 2026 Project Chora. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Project Chora
-/
module

public import Chora.ArithBootstrap
public import Mathlib.Data.Nat.Pairing

/-!
# Natural pairing, four-tuples, and lightweight numeral formulas

This module mirrors Mathlib's `Nat.pair` in the Chora language, codes
four-tuples with three nested pairs, and builds short closed numeral names.
-/

set_option linter.style.longLine false
set_option linter.unusedSimpArgs false
set_option linter.style.multiGoal false
@[expose] public section
universe u
/-- The Chora translation of Mathlib's `Nat.pair`. -/
def natPairF (a b p : ChoraTerm) : ChoraFormula := andF (stdNatF a) (andF (stdNatF b) (andF (stdNatF p) (orF (andF (natLtF a b) (existsF (andF (mulF (liftTerm 1 b) (liftTerm 1 b) (var 0)) (addF (var 0) (liftTerm 1 a) (liftTerm 1 p))))) (andF (notF (natLtF a b)) (existsF (existsF (andF (mulF (liftTerm 2 a) (liftTerm 2 a) (var 1)) (andF (addF (var 1) (liftTerm 2 a) (var 0)) (addF (var 0) (liftTerm 2 b) (liftTerm 2 p))))))))))
theorem mulF_terms_scope {d : ℕ} {a b c : ChoraTerm} (h : WellScopedChora d 0 (mulF a b c) = true) : WellScopedChoraTerm d a = true ∧ WellScopedChoraTerm d b = true ∧ WellScopedChoraTerm d c = true := by
  unfold mulF at h; simp only [andF, WellScopedChora] at h; have h1 := (Bool.and_eq_true _ _).mp h; have h2 := (Bool.and_eq_true _ _).mp h1.2; have h3 := (Bool.and_eq_true _ _).mp h2.2; exact ⟨stdNatF_term_scope h1.1, stdNatF_term_scope h2.1, stdNatF_term_scope h3.1⟩
theorem mulF_eval_auto (M : UniverseModel.{u}) (trPred : HigherObj M.Carrier → HigherObj M.Carrier → Prop) {d : ℕ} (a b c : ChoraTerm) (h : WellScopedChora d 0 (mulF a b c) = true) (x : HigherObj M.Carrier) (env : Fin d → HigherObj M.Carrier) (cEnv : Fin 0 → MetaClass M.Carrier) : ChoraEvalWith M trPred (mulF a b c) h x env cEnv ↔ ∃ m n p : ℕ, ChoraEvalTerm M a (mulF_terms_scope h).1 x env = baseObj M (M.natEmbed m) ∧ ChoraEvalTerm M b (mulF_terms_scope h).2.1 x env = baseObj M (M.natEmbed n) ∧ ChoraEvalTerm M c (mulF_terms_scope h).2.2 x env = baseObj M (M.natEmbed p) ∧ m * n = p := mulF_eval M trPred a b c (mulF_terms_scope h).1 (mulF_terms_scope h).2.1 (mulF_terms_scope h).2.2 h x env cEnv
private theorem not_and_not (P Q : Prop) : ¬(¬P ∧ ¬Q) ↔ P ∨ Q := by tauto
theorem natPairF_terms_scope {d : ℕ} {a b p : ChoraTerm} (h : WellScopedChora d 0 (natPairF a b p) = true) : WellScopedChoraTerm d a = true ∧ WellScopedChoraTerm d b = true ∧ WellScopedChoraTerm d p = true := by
  unfold natPairF at h; simp only [andF, WellScopedChora] at h; have h1 := (Bool.and_eq_true _ _).mp h; have h2 := (Bool.and_eq_true _ _).mp h1.2; have h3 := (Bool.and_eq_true _ _).mp h2.2; exact ⟨stdNatF_term_scope h1.1, stdNatF_term_scope h2.1, stdNatF_term_scope h3.1⟩
theorem natPairF_wellScoped {d : ℕ} {a b p : ChoraTerm} (ha : WellScopedChoraTerm d a = true) (hb : WellScopedChoraTerm d b = true) (hp : WellScopedChoraTerm d p = true) : WellScopedChora d 0 (natPairF a b p) = true := by
  unfold natPairF; apply andF_wellScoped
  · exact stdNatF_wellScoped ha
  apply andF_wellScoped
  · exact stdNatF_wellScoped hb
  apply andF_wellScoped
  · exact stdNatF_wellScoped hp
  apply orF_wellScoped
  · apply andF_wellScoped
    · exact natLtF_wellScoped ha hb
    · apply existsF_wellScoped; apply andF_wellScoped
      · exact mulF_wellScoped (wellScoped_liftTerm 1 hb) (wellScoped_liftTerm 1 hb) (wellScoped_var (d := d + 1) (by omega))
      · exact addF_wellScoped (wellScoped_var (d := d + 1) (by omega)) (wellScoped_liftTerm 1 ha) (wellScoped_liftTerm 1 hp)
  · apply andF_wellScoped
    · exact notF_wellScoped (natLtF_wellScoped ha hb)
    · apply existsF_wellScoped; apply existsF_wellScoped; apply andF_wellScoped
      · exact mulF_wellScoped (wellScoped_liftTerm 2 ha) (wellScoped_liftTerm 2 ha) (wellScoped_var (d := d + 2) (by omega))
      apply andF_wellScoped
      · exact addF_wellScoped (wellScoped_var (d := d + 2) (by omega)) (wellScoped_liftTerm 2 ha) (wellScoped_var (d := d + 2) (by omega))
      · exact addF_wellScoped (wellScoped_var (d := d + 2) (by omega)) (wellScoped_liftTerm 2 hb) (wellScoped_liftTerm 2 hp)
theorem natPairF_noTr (a b p : ChoraTerm) : noTr (natPairF a b p) = true := by
  simp [natPairF, orF, notF, existsF, andF, noTr, stdNatF_noTr, natLtF_noTr, mulF_noTr, addF_noTr]
theorem natPairF_len_le (a b p : ChoraTerm) : (natPairF a b p).len ≤ 5000 * ((encodeChoraTerm a).length + (encodeChoraTerm b).length + (encodeChoraTerm p).length) + 500000 := by
  have ha := stdNatF_len_le a; have hb := stdNatF_len_le b; have hp := stdNatF_len_le p; have hlt := natLtF_len a b; have hnot := notF_len (natLtF a b); have hmul1 := mulF_len_le (liftTerm 1 b) (liftTerm 1 b) (var 0); have hadd1 := addF_len_le (var 0) (liftTerm 1 a) (liftTerm 1 p); have hmul2 := mulF_len_le (liftTerm 2 a) (liftTerm 2 a) (var 1); have hadd2 := addF_len_le (var 1) (liftTerm 2 a) (var 0); have hadd3 := addF_len_le (var 0) (liftTerm 2 b) (liftTerm 2 p); have hla1 := liftTerm_len_le 1 a; have hlb1 := liftTerm_len_le 1 b; have hlp1 := liftTerm_len_le 1 p; have hla2 := liftTerm_len_le 2 a; have hlb2 := liftTerm_len_le 2 b; have hlp2 := liftTerm_len_le 2 p; have hv0 := var_len 0; have hv1 := var_len 1; simp only [natPairF, andF_len, orF_len, existsF_len, hnot]; omega
private theorem natPairF_left_wellScoped {d : ℕ} {a b p : ChoraTerm} (ha : WellScopedChoraTerm d a = true) (hb : WellScopedChoraTerm d b = true) (hp : WellScopedChoraTerm d p = true) : WellScopedChora d 0 (andF (natLtF a b) (existsF (andF (mulF (liftTerm 1 b) (liftTerm 1 b) (var 0)) (addF (var 0) (liftTerm 1 a) (liftTerm 1 p))))) = true := by
  apply andF_wellScoped
  · exact natLtF_wellScoped ha hb
  apply existsF_wellScoped; apply andF_wellScoped
  · exact mulF_wellScoped (wellScoped_liftTerm 1 hb) (wellScoped_liftTerm 1 hb) (wellScoped_var (d := d + 1) (by omega))
  · exact addF_wellScoped (wellScoped_var (d := d + 1) (by omega)) (wellScoped_liftTerm 1 ha) (wellScoped_liftTerm 1 hp)
private theorem natPairF_right_wellScoped {d : ℕ} {a b p : ChoraTerm} (ha : WellScopedChoraTerm d a = true) (hb : WellScopedChoraTerm d b = true) (hp : WellScopedChoraTerm d p = true) : WellScopedChora d 0 (andF (notF (natLtF a b)) (existsF (existsF (andF (mulF (liftTerm 2 a) (liftTerm 2 a) (var 1)) (andF (addF (var 1) (liftTerm 2 a) (var 0)) (addF (var 0) (liftTerm 2 b) (liftTerm 2 p))))))) = true := by
  apply andF_wellScoped
  · exact notF_wellScoped (natLtF_wellScoped ha hb)
  apply existsF_wellScoped; apply existsF_wellScoped; apply andF_wellScoped
  · exact mulF_wellScoped (wellScoped_liftTerm 2 ha) (wellScoped_liftTerm 2 ha) (wellScoped_var (d := d + 2) (by omega))
  apply andF_wellScoped
  · exact addF_wellScoped (wellScoped_var (d := d + 2) (by omega)) (wellScoped_liftTerm 2 ha) (wellScoped_var (d := d + 2) (by omega))
  · exact addF_wellScoped (wellScoped_var (d := d + 2) (by omega)) (wellScoped_liftTerm 2 hb) (wellScoped_liftTerm 2 hp)
private theorem natPairF_body1_wellScoped {d : ℕ} {a b p : ChoraTerm} (ha : WellScopedChoraTerm d a = true) (hb : WellScopedChoraTerm d b = true) (hp : WellScopedChoraTerm d p = true) : WellScopedChora (d + 1) 0 (andF (mulF (liftTerm 1 b) (liftTerm 1 b) (var 0)) (addF (var 0) (liftTerm 1 a) (liftTerm 1 p))) = true := by
  apply andF_wellScoped
  · exact mulF_wellScoped (wellScoped_liftTerm 1 hb) (wellScoped_liftTerm 1 hb) (wellScoped_var (d := d + 1) (by omega))
  · exact addF_wellScoped (wellScoped_var (d := d + 1) (by omega)) (wellScoped_liftTerm 1 ha) (wellScoped_liftTerm 1 hp)
private theorem natPairF_body2_wellScoped {d : ℕ} {a b p : ChoraTerm} (ha : WellScopedChoraTerm d a = true) (hb : WellScopedChoraTerm d b = true) (hp : WellScopedChoraTerm d p = true) : WellScopedChora (d + 2) 0 (andF (mulF (liftTerm 2 a) (liftTerm 2 a) (var 1)) (andF (addF (var 1) (liftTerm 2 a) (var 0)) (addF (var 0) (liftTerm 2 b) (liftTerm 2 p)))) = true := by
  apply andF_wellScoped
  · exact mulF_wellScoped (wellScoped_liftTerm 2 ha) (wellScoped_liftTerm 2 ha) (wellScoped_var (d := d + 2) (by omega))
  apply andF_wellScoped
  · exact addF_wellScoped (wellScoped_var (d := d + 2) (by omega)) (wellScoped_liftTerm 2 ha) (wellScoped_var (d := d + 2) (by omega))
  · exact addF_wellScoped (wellScoped_var (d := d + 2) (by omega)) (wellScoped_liftTerm 2 hb) (wellScoped_liftTerm 2 hp)
theorem natPairF_eval (M : UniverseModel.{u}) (trPred : HigherObj M.Carrier → HigherObj M.Carrier → Prop) {d : ℕ} (a b p : ChoraTerm) (ha : WellScopedChoraTerm d a = true) (hb : WellScopedChoraTerm d b = true) (hp : WellScopedChoraTerm d p = true) (h : WellScopedChora d 0 (natPairF a b p) = true) (x : HigherObj M.Carrier) (env : Fin d → HigherObj M.Carrier) (cEnv : Fin 0 → MetaClass M.Carrier) : ChoraEvalWith M trPred (natPairF a b p) h x env cEnv ↔ ∃ m n q : ℕ, ChoraEvalTerm M a ha x env = baseObj M (M.natEmbed m) ∧ ChoraEvalTerm M b hb x env = baseObj M (M.natEmbed n) ∧ ChoraEvalTerm M p hp x env = baseObj M (M.natEmbed q) ∧ Nat.pair m n = q := by
  have h' : WellScopedChora d 0 (andF (stdNatF a) (andF (stdNatF b) (andF (stdNatF p) (orF (andF (natLtF a b) (existsF (andF (mulF (liftTerm 1 b) (liftTerm 1 b) (var 0)) (addF (var 0) (liftTerm 1 a) (liftTerm 1 p))))) (andF (notF (natLtF a b)) (existsF (existsF (andF (mulF (liftTerm 2 a) (liftTerm 2 a) (var 1)) (andF (addF (var 1) (liftTerm 2 a) (var 0)) (addF (var 0) (liftTerm 2 b) (liftTerm 2 p))))))))))) = true := (by simpa only [natPairF] using h); rw [choraEvalWith_proof_irrel M trPred (natPairF a b p) h h' x env cEnv]; delta natPairF; rw [andF_eval M trPred]; constructor
  · rintro ⟨haE, hrest⟩; rw [stdNatF_eval_auto M trPred] at haE; rcases haE with ⟨m, hm0⟩; rw [andF_eval M trPred] at hrest; rcases hrest with ⟨hbE, hrest⟩; rw [stdNatF_eval_auto M trPred] at hbE; rcases hbE with ⟨n, hn0⟩; rw [andF_eval M trPred] at hrest; rcases hrest with ⟨hpE, hrest⟩; rw [stdNatF_eval_auto M trPred] at hpE; rcases hpE with ⟨q, hq0⟩; have hm : ChoraEvalTerm M a ha x env = baseObj M (M.natEmbed m) := (by simpa [choraEvalTerm_proof_irrel M d a _ ha] using hm0); have hn : ChoraEvalTerm M b hb x env = baseObj M (M.natEmbed n) := (by simpa [choraEvalTerm_proof_irrel M d b _ hb] using hn0); have hq : ChoraEvalTerm M p hp x env = baseObj M (M.natEmbed q) := (by simpa [choraEvalTerm_proof_irrel M d p _ hp] using hq0); rw [orF_eval M trPred] at hrest; refine ⟨m, n, q, hm, hn, hq, ?_⟩; rcases hrest with hleft | hright
    · have hLcan := natPairF_left_wellScoped (d := d) ha hb hp; change ChoraEvalWith M trPred (andF (natLtF a b) (existsF (andF (mulF (liftTerm 1 b) (liftTerm 1 b) (var 0)) (addF (var 0) (liftTerm 1 a) (liftTerm 1 p))))) hLcan x env cEnv at hleft; rw [andF_eval M trPred] at hleft; rcases hleft with ⟨hltE, hexE⟩; rw [natLtF_eval_auto M trPred] at hltE; rw [existsF_eval M trPred] at hexE; rcases hexE with ⟨y, hy⟩; have hbody1 := natPairF_body1_wellScoped (d := d) ha hb hp; change ChoraEvalWith M trPred (andF (mulF (liftTerm 1 b) (liftTerm 1 b) (var 0)) (addF (var 0) (liftTerm 1 a) (liftTerm 1 p))) hbody1 x (choraPushEnv y env) cEnv at hy; rw [andF_eval M trPred] at hy; rcases hy with ⟨hmulE, haddE⟩; rw [mulF_eval_auto M trPred] at hmulE; rw [addF_eval_auto M trPred] at haddE; simp only [choraEvalTerm_liftTerm_succ, choraEvalTerm_var_succ_auto, choraEvalTerm_var_zero, choraEvalTerm_liftTerm_zero_auto, choraEvalTerm_proof_irrel M d a _ ha, choraEvalTerm_proof_irrel M d b _ hb, choraEvalTerm_proof_irrel M d p _ hp] at hltE hmulE haddE; have hmn : m < n := (by simpa [baseObj, higherMem, natEmbed_mem_iff, hm, hn] using hltE); rcases hmulE with ⟨mb, nb, pb, hb1, hb2, hy1, hrel⟩; rcases haddE with ⟨a1, b1, c1, ha1, hy2, hq2, hrel2⟩; have hmb : mb = n := (M.natEmbed_inj (baseObj_injective M (by simpa [hn] using hb1))).symm; have hnb : nb = n := (M.natEmbed_inj (baseObj_injective M (by simpa [hn] using hb2))).symm; have ha1' : a1 = pb := M.natEmbed_inj (baseObj_injective M (ha1.symm.trans (by simpa [choraEvalTerm_var_zero] using hy1))); have hb1' : b1 = m := (M.natEmbed_inj (baseObj_injective M (by simpa [hm] using hy2))).symm; have hq2' : c1 = q := (M.natEmbed_inj (baseObj_injective M (by simpa [hq] using hq2))).symm; rw [hmb, hnb] at hrel; rw [ha1', hb1', hq2'] at hrel2; have hpd : Nat.pair m n = n * n + m := (by simp [Nat.pair, hmn]); rw [hpd, hrel]; exact hrel2
    · have hRcan := natPairF_right_wellScoped (d := d) ha hb hp; change ChoraEvalWith M trPred (andF (notF (natLtF a b)) (existsF (existsF (andF (mulF (liftTerm 2 a) (liftTerm 2 a) (var 1)) (andF (addF (var 1) (liftTerm 2 a) (var 0)) (addF (var 0) (liftTerm 2 b) (liftTerm 2 p))))))) hRcan x env cEnv at hright; rw [andF_eval M trPred] at hright; rcases hright with ⟨hltE, hexE⟩; rw [notF_eval M trPred] at hltE; have hnatlt := natLtF_wellScoped ha hb; change ¬ ChoraEvalWith M trPred (natLtF a b) hnatlt x env cEnv at hltE; rw [natLtF_eval_auto M trPred] at hltE; rw [existsF_eval M trPred] at hexE; rcases hexE with ⟨y, hexE⟩; have hbody2 := natPairF_body2_wellScoped (d := d) ha hb hp; have hE1can : WellScopedChora (d + 1) 0 (existsF (andF (mulF (liftTerm 2 a) (liftTerm 2 a) (var 1)) (andF (addF (var 1) (liftTerm 2 a) (var 0)) (addF (var 0) (liftTerm 2 b) (liftTerm 2 p))))) = true := existsF_wellScoped hbody2; change ChoraEvalWith M trPred (existsF (andF (mulF (liftTerm 2 a) (liftTerm 2 a) (var 1)) (andF (addF (var 1) (liftTerm 2 a) (var 0)) (addF (var 0) (liftTerm 2 b) (liftTerm 2 p))))) hE1can x (choraPushEnv y env) cEnv at hexE; rw [existsF_eval M trPred] at hexE; rcases hexE with ⟨z, hz⟩; change ChoraEvalWith M trPred (andF (mulF (liftTerm 2 a) (liftTerm 2 a) (var 1)) (andF (addF (var 1) (liftTerm 2 a) (var 0)) (addF (var 0) (liftTerm 2 b) (liftTerm 2 p)))) hbody2 x (choraPushEnv z (choraPushEnv y env)) cEnv at hz; rw [andF_eval M trPred] at hz; rcases hz with ⟨hmulE, haddE⟩; rw [andF_eval M trPred] at haddE; rcases haddE with ⟨hadd1E, hadd2E⟩; rw [mulF_eval_auto M trPred] at hmulE; rw [addF_eval_auto M trPred] at hadd1E; rw [addF_eval_auto M trPred] at hadd2E; simp only [choraEvalTerm_liftTerm_succ, choraEvalTerm_var_succ_auto, choraEvalTerm_var_zero, choraEvalTerm_liftTerm_zero_auto, choraEvalTerm_proof_irrel M d a _ ha, choraEvalTerm_proof_irrel M d b _ hb, choraEvalTerm_proof_irrel M d p _ hp] at hltE hmulE hadd1E hadd2E; have hmn : ¬m < n := (by simpa [baseObj, higherMem, natEmbed_mem_iff, hm, hn] using hltE); rcases hmulE with ⟨ma, na, pa, ha1, ha2, hy1, hrel⟩; rcases hadd1E with ⟨a1, b1, c1, ha3, hy2, hz1, hrel1⟩; rcases hadd2E with ⟨a2, b2, c2, hz3, hb2, hq2, hrel2⟩; have hma : ma = m := (M.natEmbed_inj (baseObj_injective M (by simpa [hm] using ha1))).symm; have hna : na = m := (M.natEmbed_inj (baseObj_injective M (by simpa [hm] using ha2))).symm; have ha3' : a1 = pa := M.natEmbed_inj (baseObj_injective M (ha3.symm.trans (by simpa [choraEvalTerm_var_zero] using hy1))); have hb1' : b1 = m := (M.natEmbed_inj (baseObj_injective M (by simpa [hm] using hy2))).symm; have hz2 : z = baseObj M (M.natEmbed c1) := (by simpa [choraEvalTerm_var_zero] using hz1); have hz3' : a2 = c1 := M.natEmbed_inj (baseObj_injective M (hz3.symm.trans hz2)); have hb2' : b2 = n := (M.natEmbed_inj (baseObj_injective M (by simpa [hn] using hb2))).symm; have hq2' : c2 = q := (M.natEmbed_inj (baseObj_injective M (by simpa [hq] using hq2))).symm; rw [hma, hna] at hrel; rw [ha3', hb1'] at hrel1; rw [hz3', hb2', hq2'] at hrel2; have hpd : Nat.pair m n = m * m + m + n := (by simp [Nat.pair, hmn]); rw [hpd, hrel, hrel1, hrel2]
  · rintro ⟨m, n, q, hm, hn, hq, hpair⟩; constructor
    · rw [stdNatF_eval_auto M trPred]; refine ⟨m, ?_⟩; simpa [choraEvalTerm_proof_irrel M d a _ ha] using hm
    rw [andF_eval M trPred]; constructor
    · rw [stdNatF_eval_auto M trPred]; refine ⟨n, ?_⟩; simpa [choraEvalTerm_proof_irrel M d b _ hb] using hn
    rw [andF_eval M trPred]; constructor
    · rw [stdNatF_eval_auto M trPred]; refine ⟨q, ?_⟩; simpa [choraEvalTerm_proof_irrel M d p _ hp] using hq
    rw [orF_eval M trPred]; by_cases hmn : m < n
    · left; have hLcan := natPairF_left_wellScoped (d := d) ha hb hp; change ChoraEvalWith M trPred (andF (natLtF a b) (existsF (andF (mulF (liftTerm 1 b) (liftTerm 1 b) (var 0)) (addF (var 0) (liftTerm 1 a) (liftTerm 1 p))))) hLcan x env cEnv; rw [andF_eval M trPred]; constructor
      · rw [natLtF_eval_auto M trPred]; simpa [choraEvalTerm_proof_irrel M d a _ ha, choraEvalTerm_proof_irrel M d b _ hb, baseObj, higherMem, natEmbed_mem_iff, hm, hn] using hmn
      · rw [existsF_eval M trPred]; refine ⟨baseObj M (M.natEmbed (n * n)), ?_⟩; have hbody1 := natPairF_body1_wellScoped (d := d) ha hb hp; change ChoraEvalWith M trPred (andF (mulF (liftTerm 1 b) (liftTerm 1 b) (var 0)) (addF (var 0) (liftTerm 1 a) (liftTerm 1 p))) hbody1 x (choraPushEnv (baseObj M (M.natEmbed (n * n))) env) cEnv; rw [andF_eval M trPred]; constructor
        · rw [mulF_eval_auto M trPred]; refine ⟨n, n, n * n, ?_, ?_, ?_, rfl⟩
          · simp [choraEvalTerm_liftTerm_succ, choraEvalTerm_liftTerm_zero_auto, choraEvalTerm_proof_irrel M d b _ hb, hn]
          · simp [choraEvalTerm_liftTerm_succ, choraEvalTerm_liftTerm_zero_auto, choraEvalTerm_proof_irrel M d b _ hb, hn]
          · simp [choraEvalTerm_var_zero]
        · rw [addF_eval_auto M trPred]; refine ⟨n * n, m, q, ?_, ?_, ?_, ?_⟩
          · simp [choraEvalTerm_var_zero]
          · simp [choraEvalTerm_liftTerm_succ, choraEvalTerm_liftTerm_zero_auto, choraEvalTerm_proof_irrel M d a _ ha, hm]
          · simp [choraEvalTerm_liftTerm_succ, choraEvalTerm_liftTerm_zero_auto, choraEvalTerm_proof_irrel M d p _ hp, hq]
          · simpa [Nat.pair, hmn] using hpair
    · right; have hRcan := natPairF_right_wellScoped (d := d) ha hb hp; change ChoraEvalWith M trPred (andF (notF (natLtF a b)) (existsF (existsF (andF (mulF (liftTerm 2 a) (liftTerm 2 a) (var 1)) (andF (addF (var 1) (liftTerm 2 a) (var 0)) (addF (var 0) (liftTerm 2 b) (liftTerm 2 p))))))) hRcan x env cEnv; rw [andF_eval M trPred]; constructor
      · rw [notF_eval M trPred]; have hnatlt := natLtF_wellScoped ha hb; change ¬ ChoraEvalWith M trPred (natLtF a b) hnatlt x env cEnv; rw [natLtF_eval_auto M trPred]; intro hmem; apply hmn; simpa [choraEvalTerm_proof_irrel M d a _ ha, choraEvalTerm_proof_irrel M d b _ hb, baseObj, higherMem, natEmbed_mem_iff, hm, hn] using hmem
      · rw [existsF_eval M trPred]; refine ⟨baseObj M (M.natEmbed (m * m)), ?_⟩; have hbody2 := natPairF_body2_wellScoped (d := d) ha hb hp; have hE1can : WellScopedChora (d + 1) 0 (existsF (andF (mulF (liftTerm 2 a) (liftTerm 2 a) (var 1)) (andF (addF (var 1) (liftTerm 2 a) (var 0)) (addF (var 0) (liftTerm 2 b) (liftTerm 2 p))))) = true := existsF_wellScoped hbody2; change ChoraEvalWith M trPred (existsF (andF (mulF (liftTerm 2 a) (liftTerm 2 a) (var 1)) (andF (addF (var 1) (liftTerm 2 a) (var 0)) (addF (var 0) (liftTerm 2 b) (liftTerm 2 p))))) hE1can x (choraPushEnv (baseObj M (M.natEmbed (m * m))) env) cEnv; rw [existsF_eval M trPred]; refine ⟨baseObj M (M.natEmbed (m * m + m)), ?_⟩; change ChoraEvalWith M trPred (andF (mulF (liftTerm 2 a) (liftTerm 2 a) (var 1)) (andF (addF (var 1) (liftTerm 2 a) (var 0)) (addF (var 0) (liftTerm 2 b) (liftTerm 2 p)))) hbody2 x (choraPushEnv (baseObj M (M.natEmbed (m * m + m))) (choraPushEnv (baseObj M (M.natEmbed (m * m))) env)) cEnv; rw [andF_eval M trPred]; constructor
        · rw [mulF_eval_auto M trPred]; refine ⟨m, m, m * m, ?_, ?_, ?_, rfl⟩
          · simp [choraEvalTerm_liftTerm_succ, choraEvalTerm_liftTerm_zero_auto, choraEvalTerm_proof_irrel M d a _ ha, hm]
          · simp [choraEvalTerm_liftTerm_succ, choraEvalTerm_liftTerm_zero_auto, choraEvalTerm_proof_irrel M d a _ ha, hm]
          · simp [choraEvalTerm_var_succ_auto, choraEvalTerm_var_zero]
        · rw [andF_eval M trPred]; constructor
          · rw [addF_eval_auto M trPred]; refine ⟨m * m, m, m * m + m, ?_, ?_, ?_, rfl⟩
            · simp [choraEvalTerm_var_succ_auto, choraEvalTerm_var_zero]
            · simp [choraEvalTerm_liftTerm_succ, choraEvalTerm_liftTerm_zero_auto, choraEvalTerm_proof_irrel M d a _ ha, hm]
            · simp [choraEvalTerm_var_zero]
          · rw [addF_eval_auto M trPred]; refine ⟨m * m + m, n, q, ?_, ?_, ?_, ?_⟩
            · simp [choraEvalTerm_var_zero]
            · simp [choraEvalTerm_liftTerm_succ, choraEvalTerm_liftTerm_zero_auto, choraEvalTerm_proof_irrel M d b _ hb, hn]
            · simp [choraEvalTerm_liftTerm_succ, choraEvalTerm_liftTerm_zero_auto, choraEvalTerm_proof_irrel M d p _ hp, hq]
            · simpa [Nat.pair, hmn] using hpair
theorem natPairF_eval_auto (M : UniverseModel.{u}) (trPred : HigherObj M.Carrier → HigherObj M.Carrier → Prop) {d : ℕ} (a b p : ChoraTerm) (h : WellScopedChora d 0 (natPairF a b p) = true) (x : HigherObj M.Carrier) (env : Fin d → HigherObj M.Carrier) (cEnv : Fin 0 → MetaClass M.Carrier) : ChoraEvalWith M trPred (natPairF a b p) h x env cEnv ↔ ∃ m n q : ℕ, ChoraEvalTerm M a (natPairF_terms_scope h).1 x env = baseObj M (M.natEmbed m) ∧ ChoraEvalTerm M b (natPairF_terms_scope h).2.1 x env = baseObj M (M.natEmbed n) ∧ ChoraEvalTerm M p (natPairF_terms_scope h).2.2 x env = baseObj M (M.natEmbed q) ∧ Nat.pair m n = q := natPairF_eval M trPred a b p (natPairF_terms_scope h).1 (natPairF_terms_scope h).2.1 (natPairF_terms_scope h).2.2 h x env cEnv
theorem natPairF_eval_nat (M : UniverseModel.{u}) (trPred : HigherObj M.Carrier → HigherObj M.Carrier → Prop) {d : ℕ} (a b p : ChoraTerm) (ha : WellScopedChoraTerm d a = true) (hb : WellScopedChoraTerm d b = true) (hp : WellScopedChoraTerm d p = true) (h : WellScopedChora d 0 (natPairF a b p) = true) (x : HigherObj M.Carrier) (env : Fin d → HigherObj M.Carrier) (cEnv : Fin 0 → MetaClass M.Carrier) (m n q : ℕ) (hm : ChoraEvalTerm M a ha x env = baseObj M (M.natEmbed m)) (hn : ChoraEvalTerm M b hb x env = baseObj M (M.natEmbed n)) (hq : ChoraEvalTerm M p hp x env = baseObj M (M.natEmbed q)) : ChoraEvalWith M trPred (natPairF a b p) h x env cEnv ↔ Nat.pair m n = q := by
  rw [natPairF_eval M trPred a b p ha hb hp h x env cEnv]; constructor
  · rintro ⟨m', n', q', hm', hn', hq', hpair⟩; have em : m' = m := M.natEmbed_inj (baseObj_injective M (hm'.symm.trans hm)); have en : n' = n := M.natEmbed_inj (baseObj_injective M (hn'.symm.trans hn)); have eq : q' = q := M.natEmbed_inj (baseObj_injective M (hq'.symm.trans hq)); simpa [em, en, eq] using hpair
  · intro hpair; exact ⟨m, n, q, hm, hn, hq, hpair⟩
/-- Code a quadruple of naturals by three nested Mathlib pairs. -/
def code4 (k a b r : ℕ) : ℕ := Nat.pair (Nat.pair k a) (Nat.pair b r)
theorem code4_injective : ∀ {k₁ a₁ b₁ r₁ k₂ a₂ b₂ r₂ : ℕ}, code4 k₁ a₁ b₁ r₁ = code4 k₂ a₂ b₂ r₂ → k₁ = k₂ ∧ a₁ = a₂ ∧ b₁ = b₂ ∧ r₁ = r₂ := by
  intro k₁ a₁ b₁ r₁ k₂ a₂ b₂ r₂ h; simp only [code4] at h; have h₁ := Nat.pair_eq_pair.mp h; have h₂ := Nat.pair_eq_pair.mp h₁.1; have h₃ := Nat.pair_eq_pair.mp h₁.2; exact ⟨h₂.1, h₂.2, h₃.1, h₃.2⟩
/-- The Chora formula asserting that `c` codes the quadruple `(k, a, b, r)`. -/
def code4F (k a b r c : ChoraTerm) : ChoraFormula := existsF (existsF (andF (natPairF (liftTerm 2 k) (liftTerm 2 a) (var 1)) (andF (natPairF (liftTerm 2 b) (liftTerm 2 r) (var 0)) (natPairF (var 1) (var 0) (liftTerm 2 c)))))
theorem code4F_wellScoped {d : ℕ} {k a b r c : ChoraTerm} (hk : WellScopedChoraTerm d k = true) (ha : WellScopedChoraTerm d a = true) (hb : WellScopedChoraTerm d b = true) (hr : WellScopedChoraTerm d r = true) (hc : WellScopedChoraTerm d c = true) : WellScopedChora d 0 (code4F k a b r c) = true := by
  unfold code4F; apply existsF_wellScoped; apply existsF_wellScoped; apply andF_wellScoped
  · exact natPairF_wellScoped (wellScoped_liftTerm 2 hk) (wellScoped_liftTerm 2 ha) (wellScoped_var (d := d + 2) (by omega))
  apply andF_wellScoped
  · exact natPairF_wellScoped (wellScoped_liftTerm 2 hb) (wellScoped_liftTerm 2 hr) (wellScoped_var (d := d + 2) (by omega))
  · exact natPairF_wellScoped (wellScoped_var (d := d + 2) (by omega)) (wellScoped_var (d := d + 2) (by omega)) (wellScoped_liftTerm 2 hc)
theorem code4F_noTr (k a b r c : ChoraTerm) : noTr (code4F k a b r c) = true := by
  simp [code4F, existsF, andF, noTr, natPairF_noTr]
theorem code4F_len_le (k a b r c : ChoraTerm) : (code4F k a b r c).len ≤ 20000 * ((encodeChoraTerm k).length + (encodeChoraTerm a).length + (encodeChoraTerm b).length + (encodeChoraTerm r).length + (encodeChoraTerm c).length) + 2000000 := by
  have p1 := natPairF_len_le (liftTerm 2 k) (liftTerm 2 a) (var 1); have p2 := natPairF_len_le (liftTerm 2 b) (liftTerm 2 r) (var 0); have p3 := natPairF_len_le (var 1) (var 0) (liftTerm 2 c); have hk := liftTerm_len_le 2 k; have ha := liftTerm_len_le 2 a; have hb := liftTerm_len_le 2 b; have hr := liftTerm_len_le 2 r; have hc := liftTerm_len_le 2 c; have hv0 := var_len 0; have hv1 := var_len 1; simp only [code4F, existsF_len, andF_len]; omega
private theorem code4F_body_ws {d : ℕ} {k a b r c : ChoraTerm} (hk : WellScopedChoraTerm d k = true) (ha : WellScopedChoraTerm d a = true) (hb : WellScopedChoraTerm d b = true) (hr : WellScopedChoraTerm d r = true) (hc : WellScopedChoraTerm d c = true) : WellScopedChora (d + 2) 0 (andF (natPairF (liftTerm 2 k) (liftTerm 2 a) (var 1)) (andF (natPairF (liftTerm 2 b) (liftTerm 2 r) (var 0)) (natPairF (var 1) (var 0) (liftTerm 2 c)))) = true := by
  apply andF_wellScoped
  · exact natPairF_wellScoped (wellScoped_liftTerm 2 hk) (wellScoped_liftTerm 2 ha) (wellScoped_var (d := d + 2) (by omega))
  apply andF_wellScoped
  · exact natPairF_wellScoped (wellScoped_liftTerm 2 hb) (wellScoped_liftTerm 2 hr) (wellScoped_var (d := d + 2) (by omega))
  · exact natPairF_wellScoped (wellScoped_var (d := d + 2) (by omega)) (wellScoped_var (d := d + 2) (by omega)) (wellScoped_liftTerm 2 hc)
theorem code4F_eval (M : UniverseModel.{u}) (trPred : HigherObj M.Carrier → HigherObj M.Carrier → Prop) {d : ℕ} (k a b r c : ChoraTerm) (hk : WellScopedChoraTerm d k = true) (ha : WellScopedChoraTerm d a = true) (hb : WellScopedChoraTerm d b = true) (hr : WellScopedChoraTerm d r = true) (hc : WellScopedChoraTerm d c = true) (h : WellScopedChora d 0 (code4F k a b r c) = true) (x : HigherObj M.Carrier) (env : Fin d → HigherObj M.Carrier) (cEnv : Fin 0 → MetaClass M.Carrier) : ChoraEvalWith M trPred (code4F k a b r c) h x env cEnv ↔ ∃ kv av bv rv cv : ℕ, ChoraEvalTerm M k hk x env = baseObj M (M.natEmbed kv) ∧ ChoraEvalTerm M a ha x env = baseObj M (M.natEmbed av) ∧ ChoraEvalTerm M b hb x env = baseObj M (M.natEmbed bv) ∧ ChoraEvalTerm M r hr x env = baseObj M (M.natEmbed rv) ∧ ChoraEvalTerm M c hc x env = baseObj M (M.natEmbed cv) ∧ code4 kv av bv rv = cv := by
  have h' : WellScopedChora d 0 (existsF (existsF (andF (natPairF (liftTerm 2 k) (liftTerm 2 a) (var 1)) (andF (natPairF (liftTerm 2 b) (liftTerm 2 r) (var 0)) (natPairF (var 1) (var 0) (liftTerm 2 c)))))) = true := (by simpa only [code4F] using h); rw [choraEvalWith_proof_irrel M trPred (code4F k a b r c) h h' x env cEnv]; delta code4F; rw [existsF_eval M trPred]; constructor
  · rintro ⟨p1, hrest⟩; have hbody := code4F_body_ws (d := d) hk ha hb hr hc; have hinner : WellScopedChora (d + 1) 0 (existsF (andF (natPairF (liftTerm 2 k) (liftTerm 2 a) (var 1)) (andF (natPairF (liftTerm 2 b) (liftTerm 2 r) (var 0)) (natPairF (var 1) (var 0) (liftTerm 2 c))))) = true := existsF_wellScoped hbody; change ChoraEvalWith M trPred (existsF (andF (natPairF (liftTerm 2 k) (liftTerm 2 a) (var 1)) (andF (natPairF (liftTerm 2 b) (liftTerm 2 r) (var 0)) (natPairF (var 1) (var 0) (liftTerm 2 c))))) hinner x (choraPushEnv p1 env) cEnv at hrest; rw [existsF_eval M trPred] at hrest; rcases hrest with ⟨p2, hrest⟩; change ChoraEvalWith M trPred (andF (natPairF (liftTerm 2 k) (liftTerm 2 a) (var 1)) (andF (natPairF (liftTerm 2 b) (liftTerm 2 r) (var 0)) (natPairF (var 1) (var 0) (liftTerm 2 c)))) hbody x (choraPushEnv p2 (choraPushEnv p1 env)) cEnv at hrest; rw [andF_eval M trPred] at hrest; rcases hrest with ⟨h1, hrest⟩; rw [andF_eval M trPred] at hrest; rcases hrest with ⟨h2, h3⟩; rw [natPairF_eval_auto M trPred] at h1; rw [natPairF_eval_auto M trPred] at h2; rw [natPairF_eval_auto M trPred] at h3; simp only [choraEvalTerm_liftTerm_succ, choraEvalTerm_var_succ_auto, choraEvalTerm_var_zero, choraEvalTerm_liftTerm_zero_auto, choraEvalTerm_proof_irrel M d k _ hk, choraEvalTerm_proof_irrel M d a _ ha, choraEvalTerm_proof_irrel M d b _ hb, choraEvalTerm_proof_irrel M d r _ hr, choraEvalTerm_proof_irrel M d c _ hc] at h1 h2 h3; rcases h1 with ⟨kv, av, pv, hk', ha', hp1, hkvav⟩; rcases h2 with ⟨bv, rv, qv, hb', hr', hp2, hbvr⟩; rcases h3 with ⟨pv', qv', cv, hp1', hp2', hc', hcode⟩; have hvp : pv' = pv := M.natEmbed_inj (baseObj_injective M (hp1'.symm.trans hp1)); have hvq : qv' = qv := M.natEmbed_inj (baseObj_injective M (hp2'.symm.trans hp2)); subst hvp; subst hvq; refine ⟨kv, av, bv, rv, cv, hk', ha', hb', hr', hc', ?_⟩; simpa [code4, hkvav, hbvr] using hcode
  · rintro ⟨kv, av, bv, rv, cv, hk', ha', hb', hr', hc', hcode⟩; refine ⟨baseObj M (M.natEmbed (Nat.pair kv av)), ?_⟩; have hbody := code4F_body_ws (d := d) hk ha hb hr hc; have hinner : WellScopedChora (d + 1) 0 (existsF (andF (natPairF (liftTerm 2 k) (liftTerm 2 a) (var 1)) (andF (natPairF (liftTerm 2 b) (liftTerm 2 r) (var 0)) (natPairF (var 1) (var 0) (liftTerm 2 c))))) = true := existsF_wellScoped hbody; change ChoraEvalWith M trPred (existsF (andF (natPairF (liftTerm 2 k) (liftTerm 2 a) (var 1)) (andF (natPairF (liftTerm 2 b) (liftTerm 2 r) (var 0)) (natPairF (var 1) (var 0) (liftTerm 2 c))))) hinner x (choraPushEnv (baseObj M (M.natEmbed (Nat.pair kv av))) env) cEnv; rw [existsF_eval M trPred]; refine ⟨baseObj M (M.natEmbed (Nat.pair bv rv)), ?_⟩; change ChoraEvalWith M trPred (andF (natPairF (liftTerm 2 k) (liftTerm 2 a) (var 1)) (andF (natPairF (liftTerm 2 b) (liftTerm 2 r) (var 0)) (natPairF (var 1) (var 0) (liftTerm 2 c)))) hbody x (choraPushEnv (baseObj M (M.natEmbed (Nat.pair bv rv))) (choraPushEnv (baseObj M (M.natEmbed (Nat.pair kv av))) env)) cEnv; rw [andF_eval M trPred]; constructor
    · rw [natPairF_eval_auto M trPred]; refine ⟨kv, av, Nat.pair kv av, ?_, ?_, ?_, rfl⟩
      · simp [choraEvalTerm_liftTerm_succ, choraEvalTerm_liftTerm_zero_auto, choraEvalTerm_proof_irrel M d k _ hk, hk']
      · simp [choraEvalTerm_liftTerm_succ, choraEvalTerm_liftTerm_zero_auto, choraEvalTerm_proof_irrel M d a _ ha, ha']
      · rfl
    · rw [andF_eval M trPred]; constructor
      · rw [natPairF_eval_auto M trPred]; refine ⟨bv, rv, Nat.pair bv rv, ?_, ?_, ?_, rfl⟩
        · simp [choraEvalTerm_liftTerm_succ, choraEvalTerm_liftTerm_zero_auto, choraEvalTerm_proof_irrel M d b _ hb, hb']
        · simp [choraEvalTerm_liftTerm_succ, choraEvalTerm_liftTerm_zero_auto, choraEvalTerm_proof_irrel M d r _ hr, hr']
        · rfl
      · rw [natPairF_eval_auto M trPred]; refine ⟨Nat.pair kv av, Nat.pair bv rv, cv, ?_, ?_, ?_, ?_⟩
        · simp [choraEvalTerm_var_succ_auto, choraEvalTerm_var_zero]
        · simp [choraEvalTerm_var_succ_auto, choraEvalTerm_var_zero]
        · simp [choraEvalTerm_liftTerm_succ, choraEvalTerm_liftTerm_zero_auto, choraEvalTerm_proof_irrel M d c _ hc, hc']
        · simpa [code4] using hcode
theorem code4F_terms_scope {d : ℕ} {k a b r c : ChoraTerm} (h : WellScopedChora d 0 (code4F k a b r c) = true) : WellScopedChoraTerm d k = true ∧ WellScopedChoraTerm d a = true ∧ WellScopedChoraTerm d b = true ∧ WellScopedChoraTerm d r = true ∧ WellScopedChoraTerm d c = true := by
  have hb : WellScopedChora (d + 2) 0 (andF (natPairF (liftTerm 2 k) (liftTerm 2 a) (var 1)) (andF (natPairF (liftTerm 2 b) (liftTerm 2 r) (var 0)) (natPairF (var 1) (var 0) (liftTerm 2 c)))) = true := h; have hb' := hb; simp only [andF, WellScopedChora] at hb'; have hb1 := (Bool.and_eq_true _ _).mp hb'; have hb2 := (Bool.and_eq_true _ _).mp hb1.2; have hN1 := natPairF_terms_scope hb1.1; have hN2 := natPairF_terms_scope hb2.1; have hN3 := natPairF_terms_scope hb2.2; have hk2 := hN1.1; have ha2 := hN1.2.1; have hb2' := hN2.1; have hr2 := hN2.2.1; have hc2 := hN3.2.2; have hk1 := wellScoped_of_liftTerm_succ (d := d + 1) 1 hk2; have ha1 := wellScoped_of_liftTerm_succ (d := d + 1) 1 ha2; have hb1' := wellScoped_of_liftTerm_succ (d := d + 1) 1 hb2'; have hr1 := wellScoped_of_liftTerm_succ (d := d + 1) 1 hr2; have hc1 := wellScoped_of_liftTerm_succ (d := d + 1) 1 hc2; refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simpa [liftTerm_zero] using wellScoped_of_liftTerm_succ (d := d) 0 hk1
  · simpa [liftTerm_zero] using wellScoped_of_liftTerm_succ (d := d) 0 ha1
  · simpa [liftTerm_zero] using wellScoped_of_liftTerm_succ (d := d) 0 hb1'
  · simpa [liftTerm_zero] using wellScoped_of_liftTerm_succ (d := d) 0 hr1
  · simpa [liftTerm_zero] using wellScoped_of_liftTerm_succ (d := d) 0 hc1
theorem code4F_eval_auto (M : UniverseModel.{u}) (trPred : HigherObj M.Carrier → HigherObj M.Carrier → Prop) {d : ℕ} (k a b r c : ChoraTerm) (h : WellScopedChora d 0 (code4F k a b r c) = true) (x : HigherObj M.Carrier) (env : Fin d → HigherObj M.Carrier) (cEnv : Fin 0 → MetaClass M.Carrier) : ChoraEvalWith M trPred (code4F k a b r c) h x env cEnv ↔ ∃ kv av bv rv cv : ℕ, ChoraEvalTerm M k (code4F_terms_scope h).1 x env = baseObj M (M.natEmbed kv) ∧ ChoraEvalTerm M a (code4F_terms_scope h).2.1 x env = baseObj M (M.natEmbed av) ∧ ChoraEvalTerm M b (code4F_terms_scope h).2.2.1 x env = baseObj M (M.natEmbed bv) ∧ ChoraEvalTerm M r (code4F_terms_scope h).2.2.2.1 x env = baseObj M (M.natEmbed rv) ∧ ChoraEvalTerm M c (code4F_terms_scope h).2.2.2.2 x env = baseObj M (M.natEmbed cv) ∧ code4 kv av bv rv = cv := code4F_eval M trPred k a b r c (code4F_terms_scope h).1 (code4F_terms_scope h).2.1 (code4F_terms_scope h).2.2.1 (code4F_terms_scope h).2.2.2.1 (code4F_terms_scope h).2.2.2.2 h x env cEnv
theorem code4F_eval_nat (M : UniverseModel.{u}) (trPred : HigherObj M.Carrier → HigherObj M.Carrier → Prop) {d : ℕ} (k a b r c : ChoraTerm) (hk : WellScopedChoraTerm d k = true) (ha : WellScopedChoraTerm d a = true) (hb : WellScopedChoraTerm d b = true) (hr : WellScopedChoraTerm d r = true) (hc : WellScopedChoraTerm d c = true) (h : WellScopedChora d 0 (code4F k a b r c) = true) (x : HigherObj M.Carrier) (env : Fin d → HigherObj M.Carrier) (cEnv : Fin 0 → MetaClass M.Carrier) (kv av bv rv cv : ℕ) (hkv : ChoraEvalTerm M k hk x env = baseObj M (M.natEmbed kv)) (hav : ChoraEvalTerm M a ha x env = baseObj M (M.natEmbed av)) (hbv : ChoraEvalTerm M b hb x env = baseObj M (M.natEmbed bv)) (hrv : ChoraEvalTerm M r hr x env = baseObj M (M.natEmbed rv)) (hcv : ChoraEvalTerm M c hc x env = baseObj M (M.natEmbed cv)) : ChoraEvalWith M trPred (code4F k a b r c) h x env cEnv ↔ code4 kv av bv rv = cv := by
  rw [code4F_eval M trPred k a b r c hk ha hb hr hc h x env cEnv]; constructor
  · rintro ⟨kv', av', bv', rv', cv', hk', ha', hb', hr', hc', hcode⟩; have ek := M.natEmbed_inj (baseObj_injective M (hk'.symm.trans hkv)); have ea := M.natEmbed_inj (baseObj_injective M (ha'.symm.trans hav)); have eb := M.natEmbed_inj (baseObj_injective M (hb'.symm.trans hbv)); have er := M.natEmbed_inj (baseObj_injective M (hr'.symm.trans hrv)); have ec := M.natEmbed_inj (baseObj_injective M (hc'.symm.trans hcv)); simpa [ek, ea, eb, er, ec] using hcode
  · intro hcode; exact ⟨kv, av, bv, rv, cv, hkv, hav, hbv, hrv, hcv, hcode⟩
/-- Deliberately shallow numeral formulas for closed constants. -/
def constNatF : ℕ → ChoraTerm → ChoraFormula
  | 0, t => zeroF t
  | k + 1, t => existsF (andF (constNatF k (var 0)) (succF (var 0) (liftTerm 1 t)))
theorem constNatF_wellScoped (k : ℕ) {d : ℕ} {t : ChoraTerm} (ht : WellScopedChoraTerm d t = true) : WellScopedChora d 0 (constNatF k t) = true := by
  induction k generalizing d t with
  | zero =>
      exact zeroF_wellScoped ht
  | succ k ih =>
      unfold constNatF
      apply existsF_wellScoped
      apply andF_wellScoped
      · exact ih (d := d + 1) (t := var 0) (wellScoped_var (d := d + 1) (by omega))
      · exact succF_wellScoped (wellScoped_var (d := d + 1) (by omega)) (wellScoped_liftTerm 1 ht)
theorem constNatF_noTr (k : ℕ) (t : ChoraTerm) : noTr (constNatF k t) = true := by
  induction k generalizing t with
  | zero => exact zeroF_noTr t
  | succ k ih =>
      unfold constNatF
      simp [existsF, andF, noTr, ih (var 0), succF_noTr]
theorem constNatF_len_le (k : ℕ) (t : ChoraTerm) : (constNatF k t).len ≤ 10 * (encodeChoraTerm t).length + 400 * k + 140 := by
  induction k generalizing t with
  | zero =>
      have h := zeroF_len_le t
      simp only [constNatF]
      omega
  | succ k ih =>
      have h := ih (var 0)
      have hs := succF_len_le (var 0) (liftTerm 1 t)
      have hv := var_len 0
      have hl := liftTerm_len_le 1 t
      simp only [constNatF, existsF_len, andF_len]
      omega
theorem constNatF_eval (M : UniverseModel.{u}) (trPred : HigherObj M.Carrier → HigherObj M.Carrier → Prop) {d : ℕ} (k : ℕ) (t : ChoraTerm) (h : WellScopedChora d 0 (constNatF k t) = true) (ht : WellScopedChoraTerm d t = true) (x : HigherObj M.Carrier) (env : Fin d → HigherObj M.Carrier) (cEnv : Fin 0 → MetaClass M.Carrier) : ChoraEvalWith M trPred (constNatF k t) h x env cEnv ↔ ChoraEvalTerm M t ht x env = baseObj M (M.natEmbed k) := by
  induction k generalizing d t with
  | zero =>
      simp only [constNatF] at h ⊢
      exact zeroF_eval M trPred t h ht x env cEnv
  | succ k ih =>
      simp only [constNatF] at h ⊢
      rw [existsF_eval M trPred _ h x env cEnv]
      constructor
      · rintro ⟨y, hy⟩
        simp only [andF, ChoraEvalWith] at hy
        have hy1 : ChoraEvalWith M trPred (constNatF k (var 0)) _ x (choraPushEnv y env) cEnv := hy.1
        have hy2 : ChoraEvalWith M trPred (succF (var 0) (liftTerm 1 t)) _ x (choraPushEnv y env) cEnv := hy.2
        have hyk : y = baseObj M (M.natEmbed k) := by
          have := (ih (d := d + 1) (t := var 0) _ (wellScoped_var (d := d + 1) (by omega)) (choraPushEnv y env)).1 hy1
          simpa [choraEvalTerm_var_zero] using this
        subst hyk
        have hs := (succF_eval_nat_left M trPred (var 0) (liftTerm 1 t) _ (wellScoped_var (d := d + 1) (by omega)) (wellScoped_liftTerm 1 ht) x (choraPushEnv (baseObj M (M.natEmbed k)) env) cEnv k rfl).1 hy2
        simpa [choraEvalTerm_liftTerm_succ, choraEvalTerm_liftTerm_zero_auto] using hs
      · intro htEq
        refine ⟨baseObj M (M.natEmbed k), ?_⟩
        simp only [andF, ChoraEvalWith]
        constructor
        · exact (ih (d := d + 1) (t := var 0) _ (wellScoped_var (d := d + 1) (by omega)) (choraPushEnv (baseObj M (M.natEmbed k)) env)).2 (by
              simp [choraEvalTerm_var_zero])
        · apply (succF_eval_nat_left M trPred (var 0) (liftTerm 1 t) _ (wellScoped_var (d := d + 1) (by omega)) (wellScoped_liftTerm 1 ht) x (choraPushEnv (baseObj M (M.natEmbed k)) env) cEnv k rfl).2
          simpa [choraEvalTerm_liftTerm_succ, choraEvalTerm_liftTerm_zero_auto] using htEq
theorem constNatF_terms_scope (k : ℕ) {d : ℕ} {t : ChoraTerm} (h : WellScopedChora d 0 (constNatF k t) = true) : WellScopedChoraTerm d t = true := by
  induction k generalizing d with
  | zero => exact zeroF_term_scope h
  | succ k ih =>
      have hb : WellScopedChora (d + 1) 0 (andF (constNatF k (var 0)) (succF (var 0) (liftTerm 1 t))) = true := h
      have hb' := hb
      simp only [andF, WellScopedChora] at hb'
      have hsucc : WellScopedChora (d + 1) 0 (succF (var 0) (liftTerm 1 t)) = true := ((Bool.and_eq_true _ _).mp hb').2
      have ht1 := (succF_terms_scope hsucc).2
      have ht0 := wellScoped_of_liftTerm_succ (d := d) 0 ht1
      simpa [liftTerm_zero] using ht0
theorem constNatF_eval_auto (M : UniverseModel.{u}) (trPred : HigherObj M.Carrier → HigherObj M.Carrier → Prop) {d : ℕ} (k : ℕ) (t : ChoraTerm) (h : WellScopedChora d 0 (constNatF k t) = true) (x : HigherObj M.Carrier) (env : Fin d → HigherObj M.Carrier) (cEnv : Fin 0 → MetaClass M.Carrier) : ChoraEvalWith M trPred (constNatF k t) h x env cEnv ↔ ChoraEvalTerm M t (constNatF_terms_scope k h) x env = baseObj M (M.natEmbed k) := constNatF_eval M trPred k t h (constNatF_terms_scope k h) x env cEnv
/-- The shallow formula naming one hundred. -/
def hundredF (t : ChoraTerm) : ChoraFormula := existsF (andF (constNatF 10 (var 0)) (mulF (var 0) (var 0) (liftTerm 1 t)))
theorem hundredF_wellScoped {d : ℕ} {t : ChoraTerm} (ht : WellScopedChoraTerm d t = true) : WellScopedChora d 0 (hundredF t) = true := by
  unfold hundredF; apply existsF_wellScoped; apply andF_wellScoped
  · exact constNatF_wellScoped 10 (d := d + 1) (wellScoped_var (d := d + 1) (by omega))
  · exact mulF_wellScoped (wellScoped_var (d := d + 1) (by omega)) (wellScoped_var (d := d + 1) (by omega)) (wellScoped_liftTerm 1 ht)
theorem hundredF_noTr (t : ChoraTerm) : noTr (hundredF t) = true := by
  simp [hundredF, existsF, andF, noTr, constNatF_noTr, mulF_noTr]
theorem hundredF_len_le (t : ChoraTerm) : (hundredF t).len ≤ 600 * (encodeChoraTerm t).length + 60000 := by
  have hc := constNatF_len_le 10 (var 0); have hm := mulF_len_le (var 0) (var 0) (liftTerm 1 t); have hv := var_len 0; have hl := liftTerm_len_le 1 t; simp only [hundredF, existsF_len, andF_len]; omega
theorem hundredF_eval (M : UniverseModel.{u}) (trPred : HigherObj M.Carrier → HigherObj M.Carrier → Prop) {d : ℕ} (t : ChoraTerm) (h : WellScopedChora d 0 (hundredF t) = true) (ht : WellScopedChoraTerm d t = true) (x : HigherObj M.Carrier) (env : Fin d → HigherObj M.Carrier) (cEnv : Fin 0 → MetaClass M.Carrier) : ChoraEvalWith M trPred (hundredF t) h x env cEnv ↔ ChoraEvalTerm M t ht x env = baseObj M (M.natEmbed 100) := by
  change ChoraEvalWith M trPred (existsF (andF (constNatF 10 (var 0)) (mulF (var 0) (var 0) (liftTerm 1 t)))) h x env cEnv ↔ ChoraEvalTerm M t ht x env = baseObj M (M.natEmbed 100); rw [existsF_eval M trPred (andF (constNatF 10 (var 0)) (mulF (var 0) (var 0) (liftTerm 1 t))) h x env cEnv]; constructor
  · rintro ⟨y, hy⟩; have hbody : WellScopedChora (d + 1) 0 (andF (constNatF 10 (var 0)) (mulF (var 0) (var 0) (liftTerm 1 t))) = true := h; rw [andF_eval M trPred _ _ hbody] at hy; rcases hy with ⟨hy10, hmul⟩; have hy10' : y = baseObj M (M.natEmbed 10) := (by have hc := (constNatF_eval (d := d + 1) M trPred 10 (var 0) _ (wellScoped_var (d := d + 1) (by omega)) x (choraPushEnv y env) cEnv).1 hy10; simpa [choraEvalTerm_var_zero] using hc); rw [mulF_eval_auto M trPred (var 0) (var 0) (liftTerm 1 t) _ x (choraPushEnv y env) cEnv] at hmul; rcases hmul with ⟨a, b, q, hay, hby, hq, hrel⟩; simp only [choraEvalTerm_var_zero] at hay hby; have ha : a = 10 := M.natEmbed_inj (baseObj_injective M (hay.symm.trans hy10')); have hb : b = 10 := M.natEmbed_inj (baseObj_injective M (hby.symm.trans hy10')); have hq' : ChoraEvalTerm M t ht x env = baseObj M (M.natEmbed q) := (by simpa [choraEvalTerm_liftTerm_succ, choraEvalTerm_liftTerm_zero_auto] using hq); rw [hq']; subst ha; subst hb; have hq100 : q = 100 := (by omega); subst hq100; rfl
  · intro htEq; refine ⟨baseObj M (M.natEmbed 10), ?_⟩; have hbody : WellScopedChora (d + 1) 0 (andF (constNatF 10 (var 0)) (mulF (var 0) (var 0) (liftTerm 1 t))) = true := h; have h10can : WellScopedChora (d + 1) 0 (constNatF 10 (var 0)) = true := constNatF_wellScoped 10 (d := d + 1) (t := var 0) (wellScoped_var (d := d + 1) (by omega)); have hmulcan : WellScopedChora (d + 1) 0 (mulF (var 0) (var 0) (liftTerm 1 t)) = true := mulF_wellScoped (wellScoped_var (d := d + 1) (by omega)) (wellScoped_var (d := d + 1) (by omega)) (wellScoped_liftTerm 1 ht); rw [andF_eval M trPred _ _ hbody]; constructor
    · apply (choraEvalWith_proof_irrel M trPred (constNatF 10 (var 0)) _ h10can x (choraPushEnv (baseObj M (M.natEmbed 10)) env) cEnv).2; rw [constNatF_eval (d := d + 1) M trPred 10 (var 0) h10can (wellScoped_var (d := d + 1) (by omega))]; simp [choraEvalTerm_var_zero]
    · apply (choraEvalWith_proof_irrel M trPred (mulF (var 0) (var 0) (liftTerm 1 t)) _ hmulcan x (choraPushEnv (baseObj M (M.natEmbed 10)) env) cEnv).2; rw [mulF_eval_auto M trPred (var 0) (var 0) (liftTerm 1 t) hmulcan x (choraPushEnv (baseObj M (M.natEmbed 10)) env) cEnv]; refine ⟨10, 10, 100, ?_, ?_, ?_, rfl⟩
      · simp [choraEvalTerm_var_zero]
      · simp [choraEvalTerm_var_zero]
      · simpa [choraEvalTerm_liftTerm_succ, choraEvalTerm_liftTerm_zero_auto, choraEvalTerm_proof_irrel M d t _ ht] using htEq
