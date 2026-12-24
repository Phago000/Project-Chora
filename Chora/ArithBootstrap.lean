/-
Copyright (c) 2026 Project Chora. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Project Chora
-/
module
public import Chora.PairRelDef
/-! # Arithmetic bootstrap from unordered pair graphs -/
set_option linter.style.longLine false
@[expose] public section
universe u
def addF (a b c : ChoraTerm) : ChoraFormula := andF (stdNatF a) (andF (stdNatF b) (andF (stdNatF c) (existsF ( andF (existsF (andF (zeroF (var 0)) (pairInF (var 1) (var 0) (liftTerm 2 a)))) (andF (forallF (forallF ( impF (andF (stdNatF (var 1)) (andF (stdNatF (var 0)) (andF (natLtF (var 1) (liftTerm 3 b)) (andF (natLeF (var 1) (var 0)) (pairInF (var 2) (var 1) (var 0)))))) (existsF (existsF ( andF (succF (var 3) (var 1)) (andF (succF (var 2) (var 0)) (pairInF (var 4) (var 1) (var 0))))))))) (andF (forallF (forallF (forallF ( impF (andF (stdNatF (var 2)) (andF (stdNatF (var 1)) (andF (stdNatF (var 0)) (andF (natLeF (var 2) (liftTerm 4 b)) (andF (natLeF (var 2) (var 1)) (andF (natLeF (var 2) (var 0)) (andF (pairInF (var 3) (var 2) (var 1)) (pairInF (var 3) (var 2) (var 0))))))))) (.e (var 1) (var 0)))))) (andF (natLeF (liftTerm 1 b) (liftTerm 1 c)) (pairInF (var 0) (liftTerm 1 b) (liftTerm 1 c)))))))))
def mulF (a b c : ChoraTerm) : ChoraFormula := andF (stdNatF a) (andF (stdNatF b) (andF (stdNatF c) ( orF (andF (zeroF a) (zeroF c)) (andF (notF (zeroF a)) (existsF ( andF (existsF (andF (zeroF (var 0)) (pairInF (var 1) (var 0) (var 0)))) (andF (forallF (forallF ( impF (andF (stdNatF (var 1)) (andF (stdNatF (var 0)) (andF (natLtF (var 1) (liftTerm 3 b)) (andF (natLeF (var 1) (var 0)) (pairInF (var 2) (var 1) (var 0)))))) (existsF (existsF ( andF (succF (var 3) (var 1)) (andF (addF (var 2) (liftTerm 5 a) (var 0)) (pairInF (var 4) (var 1) (var 0))))))))) (andF (forallF (forallF (forallF ( impF (andF (stdNatF (var 2)) (andF (stdNatF (var 1)) (andF (stdNatF (var 0)) (andF (natLeF (var 2) (liftTerm 4 b)) (andF (natLeF (var 2) (var 1)) (andF (natLeF (var 2) (var 0)) (andF (pairInF (var 3) (var 2) (var 1)) (pairInF (var 3) (var 2) (var 0))))))))) (.e (var 1) (var 0)))))) (andF (natLeF (liftTerm 1 b) (liftTerm 1 c)) (pairInF (var 0) (liftTerm 1 b) (liftTerm 1 c)))))))))))
theorem addF_wellScoped {d : ℕ} {a b c : ChoraTerm} (ha : WellScopedChoraTerm d a = true) (hb : WellScopedChoraTerm d b = true) (hc : WellScopedChoraTerm d c = true) : WellScopedChora d 0 (addF a b c) = true := by
  unfold addF
  apply andF_wellScoped
  · exact stdNatF_wellScoped ha
  apply andF_wellScoped
  · exact stdNatF_wellScoped hb
  apply andF_wellScoped
  · exact stdNatF_wellScoped hc
  apply existsF_wellScoped; apply andF_wellScoped
  · apply existsF_wellScoped
    apply andF_wellScoped
    · exact zeroF_wellScoped (wellScoped_var (d := d + 2) (by omega))
    · exact pairInF_wellScoped (wellScoped_var (d := d + 2) (k := 1) (by omega))
        (wellScoped_var (d := d + 2) (by omega)) (wellScoped_liftTerm 2 ha)
  apply andF_wellScoped
  · apply forallF_wellScoped
    apply forallF_wellScoped; apply impF_wellScoped
    · apply andF_wellScoped
      · exact stdNatF_wellScoped (wellScoped_var (d := d + 3) (k := 1) (by omega))
      apply andF_wellScoped
      · exact stdNatF_wellScoped (wellScoped_var (d := d + 3) (by omega))
      apply andF_wellScoped
      · exact natLtF_wellScoped (wellScoped_var (d := d + 3) (k := 1) (by omega))
          (wellScoped_liftTerm (d := d) 3 hb)
      apply andF_wellScoped
      · exact natLeF_wellScoped (wellScoped_var (d := d + 3) (k := 1) (by omega))
          (wellScoped_var (d := d + 3) (by omega))
      · exact pairInF_wellScoped (wellScoped_var (d := d + 3) (k := 2) (by omega))
          (wellScoped_var (d := d + 3) (k := 1) (by omega))
          (wellScoped_var (d := d + 3) (by omega))
    · apply existsF_wellScoped
      apply existsF_wellScoped; apply andF_wellScoped
      · exact succF_wellScoped (wellScoped_var (d := d + 5) (k := 3) (by omega))
          (wellScoped_var (d := d + 5) (k := 1) (by omega))
      apply andF_wellScoped
      · exact succF_wellScoped (wellScoped_var (d := d + 5) (k := 2) (by omega))
          (wellScoped_var (d := d + 5) (by omega))
      · exact pairInF_wellScoped (wellScoped_var (d := d + 5) (k := 4) (by omega))
          (wellScoped_var (d := d + 5) (k := 1) (by omega))
          (wellScoped_var (d := d + 5) (by omega))
  apply andF_wellScoped
  · apply forallF_wellScoped
    apply forallF_wellScoped; apply forallF_wellScoped; apply impF_wellScoped
    · apply andF_wellScoped
      · exact stdNatF_wellScoped (wellScoped_var (d := d + 4) (k := 2) (by omega))
      apply andF_wellScoped
      · exact stdNatF_wellScoped (wellScoped_var (d := d + 4) (k := 1) (by omega))
      apply andF_wellScoped
      · exact stdNatF_wellScoped (wellScoped_var (d := d + 4) (by omega))
      apply andF_wellScoped
      · exact natLeF_wellScoped (wellScoped_var (d := d + 4) (k := 2) (by omega))
          (wellScoped_liftTerm (d := d) 4 hb)
      apply andF_wellScoped
      · exact natLeF_wellScoped (wellScoped_var (d := d + 4) (k := 2) (by omega))
          (wellScoped_var (d := d + 4) (k := 1) (by omega))
      apply andF_wellScoped
      · exact natLeF_wellScoped (wellScoped_var (d := d + 4) (k := 2) (by omega))
          (wellScoped_var (d := d + 4) (by omega))
      apply andF_wellScoped
      · exact pairInF_wellScoped (wellScoped_var (d := d + 4) (k := 3) (by omega))
          (wellScoped_var (d := d + 4) (k := 2) (by omega))
          (wellScoped_var (d := d + 4) (k := 1) (by omega))
      · exact pairInF_wellScoped (wellScoped_var (d := d + 4) (k := 3) (by omega))
          (wellScoped_var (d := d + 4) (k := 2) (by omega))
          (wellScoped_var (d := d + 4) (by omega))
    · exact eqF_wellScoped (wellScoped_var (d := d + 4) (k := 1) (by omega))
        (wellScoped_var (d := d + 4) (by omega))
  apply andF_wellScoped
  · exact natLeF_wellScoped (wellScoped_liftTerm (d := d) 1 hb)
      (wellScoped_liftTerm (d := d) 1 hc)
  · exact pairInF_wellScoped (wellScoped_var (d := d + 1) (by omega))
      (wellScoped_liftTerm (d := d) 1 hb) (wellScoped_liftTerm (d := d) 1 hc)
theorem mulF_wellScoped {d : ℕ} {a b c : ChoraTerm} (ha : WellScopedChoraTerm d a = true) (hb : WellScopedChoraTerm d b = true) (hc : WellScopedChoraTerm d c = true) : WellScopedChora d 0 (mulF a b c) = true := by
  unfold mulF
  apply andF_wellScoped
  · exact stdNatF_wellScoped ha
  apply andF_wellScoped
  · exact stdNatF_wellScoped hb
  apply andF_wellScoped
  · exact stdNatF_wellScoped hc
  apply orF_wellScoped
  · apply andF_wellScoped
    · exact zeroF_wellScoped ha
    · exact zeroF_wellScoped hc
  apply andF_wellScoped
  · exact notF_wellScoped (zeroF_wellScoped ha)
  apply existsF_wellScoped; apply andF_wellScoped
  · apply existsF_wellScoped
    apply andF_wellScoped
    · exact zeroF_wellScoped (wellScoped_var (d := d + 2) (by omega))
    · exact pairInF_wellScoped (wellScoped_var (d := d + 2) (k := 1) (by omega))
        (wellScoped_var (d := d + 2) (by omega))
        (wellScoped_var (d := d + 2) (by omega))
  apply andF_wellScoped
  · apply forallF_wellScoped
    apply forallF_wellScoped; apply impF_wellScoped
    · apply andF_wellScoped
      · exact stdNatF_wellScoped (wellScoped_var (d := d + 3) (k := 1) (by omega))
      apply andF_wellScoped
      · exact stdNatF_wellScoped (wellScoped_var (d := d + 3) (by omega))
      apply andF_wellScoped
      · exact natLtF_wellScoped (wellScoped_var (d := d + 3) (k := 1) (by omega))
          (wellScoped_liftTerm (d := d) 3 hb)
      apply andF_wellScoped
      · exact natLeF_wellScoped (wellScoped_var (d := d + 3) (k := 1) (by omega))
          (wellScoped_var (d := d + 3) (by omega))
      · exact pairInF_wellScoped (wellScoped_var (d := d + 3) (k := 2) (by omega))
          (wellScoped_var (d := d + 3) (k := 1) (by omega))
          (wellScoped_var (d := d + 3) (by omega))
    · apply existsF_wellScoped
      apply existsF_wellScoped; apply andF_wellScoped
      · exact succF_wellScoped (wellScoped_var (d := d + 5) (k := 3) (by omega))
          (wellScoped_var (d := d + 5) (k := 1) (by omega))
      apply andF_wellScoped
      · exact addF_wellScoped (wellScoped_var (d := d + 5) (k := 2) (by omega))
          (wellScoped_liftTerm (d := d) 5 ha)
          (wellScoped_var (d := d + 5) (by omega))
      · exact pairInF_wellScoped (wellScoped_var (d := d + 5) (k := 4) (by omega))
          (wellScoped_var (d := d + 5) (k := 1) (by omega))
          (wellScoped_var (d := d + 5) (by omega))
  apply andF_wellScoped
  · apply forallF_wellScoped
    apply forallF_wellScoped; apply forallF_wellScoped; apply impF_wellScoped
    · apply andF_wellScoped
      · exact stdNatF_wellScoped (wellScoped_var (d := d + 4) (k := 2) (by omega))
      apply andF_wellScoped
      · exact stdNatF_wellScoped (wellScoped_var (d := d + 4) (k := 1) (by omega))
      apply andF_wellScoped
      · exact stdNatF_wellScoped (wellScoped_var (d := d + 4) (by omega))
      apply andF_wellScoped
      · exact natLeF_wellScoped (wellScoped_var (d := d + 4) (k := 2) (by omega))
          (wellScoped_liftTerm (d := d) 4 hb)
      apply andF_wellScoped
      · exact natLeF_wellScoped (wellScoped_var (d := d + 4) (k := 2) (by omega))
          (wellScoped_var (d := d + 4) (k := 1) (by omega))
      apply andF_wellScoped
      · exact natLeF_wellScoped (wellScoped_var (d := d + 4) (k := 2) (by omega))
          (wellScoped_var (d := d + 4) (by omega))
      apply andF_wellScoped
      · exact pairInF_wellScoped (wellScoped_var (d := d + 4) (k := 3) (by omega))
          (wellScoped_var (d := d + 4) (k := 2) (by omega))
          (wellScoped_var (d := d + 4) (k := 1) (by omega))
      · exact pairInF_wellScoped (wellScoped_var (d := d + 4) (k := 3) (by omega))
          (wellScoped_var (d := d + 4) (k := 2) (by omega))
          (wellScoped_var (d := d + 4) (by omega))
    · exact eqF_wellScoped (wellScoped_var (d := d + 4) (k := 1) (by omega))
        (wellScoped_var (d := d + 4) (by omega))
  apply andF_wellScoped
  · exact natLeF_wellScoped (wellScoped_liftTerm (d := d) 1 hb)
      (wellScoped_liftTerm (d := d) 1 hc)
  · exact pairInF_wellScoped (wellScoped_var (d := d + 1) (by omega))
      (wellScoped_liftTerm (d := d) 1 hb) (wellScoped_liftTerm (d := d) 1 hc)
theorem addF_noTr (a b c : ChoraTerm) : noTr (addF a b c) = true := rfl
theorem mulF_noTr (a b c : ChoraTerm) : noTr (mulF a b c) = true := rfl
theorem addF_len_le (a b c : ChoraTerm) : (addF a b c).len ≤ 300 * ((encodeChoraTerm a).length + (encodeChoraTerm b).length + (encodeChoraTerm c).length) + 30000 := by
  simp only [addF, andF_len, existsF_len, forallF_len, impF_len]; have hsa := stdNatF_len_le a; have hsb := stdNatF_len_le b; have hsc := stdNatF_len_le c; have hz := zeroF_len_le (var 0); have hla2 := liftTerm_len_le 2 a; have hlb1 := liftTerm_len_le 1 b; have hlc1 := liftTerm_len_le 1 c; have hlb3 := liftTerm_len_le 3 b; have hlb4 := liftTerm_len_le 4 b; have hv0 := var_len 0; have hv1 := var_len 1; have hv2 := var_len 2; have hv3 := var_len 3; have hv4 := var_len 4; have hpn1 := natLeF_len_le (var 1) (var 0); have hpn2 := natLeF_len_le (var 2) (var 1); have hpn3 := natLeF_len_le (var 2) (var 0); have hpn4 := natLeF_len_le (liftTerm 1 b) (liftTerm 1 c); have hpn5 := natLeF_len_le (var 2) (liftTerm 4 b); have hlt1 := natLtF_len (var 1) (liftTerm 3 b); have hp0 := pairInF_len_le (var 1) (var 0) (liftTerm 2 a); have hp1 := pairInF_len_le (var 2) (var 1) (var 0); have hp2 := pairInF_len_le (var 4) (var 1) (var 0); have hp3 := pairInF_len_le (var 3) (var 2) (var 1); have hp4 := pairInF_len_le (var 3) (var 2) (var 0); have hp5 := pairInF_len_le (var 0) (liftTerm 1 b) (liftTerm 1 c); have hs1 := succF_len_le (var 3) (var 1); have hs2 := succF_len_le (var 2) (var 0); have hsn0 := stdNatF_len_le (var 0); have hsn1 := stdNatF_len_le (var 1); have hsn2 := stdNatF_len_le (var 2); have heq := eqF_len (var 1) (var 0); omega
theorem mulF_len_le (a b c : ChoraTerm) : (mulF a b c).len ≤ 500 * ((encodeChoraTerm a).length + (encodeChoraTerm b).length + (encodeChoraTerm c).length) + 50000 := by
  simp only [mulF, andF_len, existsF_len, forallF_len, impF_len, orF_len, notF_len]; have hsa := stdNatF_len_le a; have hsb := stdNatF_len_le b; have hsc := stdNatF_len_le c; have hza := zeroF_len_le a; have hzc := zeroF_len_le c; have hz := zeroF_len_le (var 0); have hla5 := liftTerm_len_le 5 a; have hlb1 := liftTerm_len_le 1 b; have hlc1 := liftTerm_len_le 1 c; have hlb3 := liftTerm_len_le 3 b; have hlb4 := liftTerm_len_le 4 b; have hv0 := var_len 0; have hv1 := var_len 1; have hv2 := var_len 2; have hv3 := var_len 3; have hv4 := var_len 4; have hpn1 := natLeF_len_le (var 1) (var 0); have hpn2 := natLeF_len_le (var 2) (var 1); have hpn3 := natLeF_len_le (var 2) (var 0); have hpn4 := natLeF_len_le (liftTerm 1 b) (liftTerm 1 c); have hpn5 := natLeF_len_le (var 2) (liftTerm 4 b); have hlt1 := natLtF_len (var 1) (liftTerm 3 b); have hp0 := pairInF_len_le (var 1) (var 0) (var 0); have hp1 := pairInF_len_le (var 2) (var 1) (var 0); have hp2 := pairInF_len_le (var 4) (var 1) (var 0); have hp3 := pairInF_len_le (var 3) (var 2) (var 1); have hp4 := pairInF_len_le (var 3) (var 2) (var 0); have hp5 := pairInF_len_le (var 0) (liftTerm 1 b) (liftTerm 1 c); have hs1 := succF_len_le (var 3) (var 1); have hsn0 := stdNatF_len_le (var 0); have hsn1 := stdNatF_len_le (var 1); have hsn2 := stdNatF_len_le (var 2); have hAdd := addF_len_le (var 2) (liftTerm 5 a) (var 0); have heq := eqF_len (var 1) (var 0); omega
theorem addF_eval (M : UniverseModel.{u}) (trPred : HigherObj M.Carrier → HigherObj M.Carrier → Prop) {d : ℕ} (a b c : ChoraTerm) (ha : WellScopedChoraTerm d a = true) (hb : WellScopedChoraTerm d b = true) (hc : WellScopedChoraTerm d c = true) (h : WellScopedChora d 0 (addF a b c) = true) (x : HigherObj M.Carrier) (env : Fin d → HigherObj M.Carrier) (cEnv : Fin 0 → MetaClass M.Carrier) : ChoraEvalWith M trPred (addF a b c) h x env cEnv ↔ ∃ m n p : ℕ, ChoraEvalTerm M a ha x env = baseObj M (M.natEmbed m) ∧ ChoraEvalTerm M b hb x env = baseObj M (M.natEmbed n) ∧ ChoraEvalTerm M c hc x env = baseObj M (M.natEmbed p) ∧ m + n = p := by
  simp only [addF, andF, forallF, impF, existsF, ChoraEvalWith,
    choraEvalTerm_liftTerm_succ, choraEvalTerm_var_succ_auto,
    choraEvalTerm_var_zero, choraEvalTerm_liftTerm_zero_auto,
    stdNatF_eval_auto M trPred, pairInF_eval_auto M trPred,
    zeroF_eval_auto M trPred, succF_eval_auto M trPred,
    natLtF_eval_auto M trPred, natLeF_eval_auto M trPred]
  simp only [choraEvalTerm_proof_irrel M d a _ ha,
    choraEvalTerm_proof_irrel M d b _ hb,
    choraEvalTerm_proof_irrel M d c _ hc]
  classical
  simp only [not_exists, not_not]; simp only [not_and, not_not]; simp only [not_forall, not_not]; constructor
  · rintro ⟨⟨m, hm⟩, ⟨n, hn⟩, ⟨p, hp⟩, G, hStart, hStep, hUnique,
      hEndMem, hEndPair⟩
    simp only [hm, hn, hp] at hStart hStep hUnique hEndMem hEndPair; have hStart' : ∃ s : HigherObj M.Carrier, higherMem M s G ∧ ∀ z : HigherObj M.Carrier, z.1 = 0 → (higherMem M z s ↔ z = baseObj M (M.natEmbed 0) ∨ z = baseObj M (M.natEmbed m)) := by
      rcases hStart with ⟨z, rfl, hz⟩; exact hz
    have hMain : ∀ k ≤ n, ∃ s : HigherObj M.Carrier, higherMem M s G ∧ ∀ z : HigherObj M.Carrier, z.1 = 0 → (higherMem M z s ↔ z = baseObj M (M.natEmbed k) ∨ z = baseObj M (M.natEmbed (m + k))) := by
      intro k hk
      induction k with
      | zero => simpa using hStart'
      | succ k ih =>
          have hlt : k < n := by omega
          have hprev := ih (by omega); have hmemB : higherMem M (baseObj M (M.natEmbed k)) (baseObj M (M.natEmbed n)) :=
            (natEmbed_mem_iff M k n).2 hlt
          have hleY : higherMem M (baseObj M (M.natEmbed k)) (baseObj M (M.natEmbed (m + k))) ∨ baseObj M (M.natEmbed k) = baseObj M (M.natEmbed (m + k)) :=
            by simpa [baseObj, higherMem] using
              (natEmbed_le_iff M k (m + k)).2 (by omega)
          have hcond := hStep (baseObj M (M.natEmbed k))
            (baseObj M (M.natEmbed (m + k)))
            ⟨⟨k, rfl⟩, ⟨m + k, rfl⟩, hmemB, hleY, hprev⟩
          rcases hcond with ⟨i', y', hsi, hsy, hpnew⟩; have hi' := succObj_eq_of_base_left M rfl hsi; have hy' := succObj_eq_of_base_left M rfl hsy; rw [hi', hy'] at hpnew; simpa [Nat.add_assoc] using hpnew
    have hfinal := hMain n le_rfl; have hmemEnd : higherMem M (baseObj M (M.natEmbed n)) (baseObj M (M.natEmbed p)) ∨ baseObj M (M.natEmbed n) = baseObj M (M.natEmbed p) := hEndMem
    have hmemEnd' : M.mem (M.natEmbed n) (M.natEmbed p) ∨ M.natEmbed n = M.natEmbed p := by
      simpa [baseObj, higherMem] using hmemEnd
    have hleNP : n ≤ p := (natEmbed_le_iff M n p).1 hmemEnd'; have hmemY : higherMem M (baseObj M (M.natEmbed n)) (baseObj M (M.natEmbed (m + n))) ∨ baseObj M (M.natEmbed n) = baseObj M (M.natEmbed (m + n)) :=
      by simpa [baseObj, higherMem] using
        (natEmbed_le_iff M n (m + n)).2 (by omega)
    have hmemP : higherMem M (baseObj M (M.natEmbed n)) (baseObj M (M.natEmbed p)) ∨ baseObj M (M.natEmbed n) = baseObj M (M.natEmbed p) := hEndMem
    have hsame := hUnique (baseObj M (M.natEmbed n))
      (baseObj M (M.natEmbed (m + n))) (baseObj M (M.natEmbed p))
      ⟨⟨n, rfl⟩, ⟨m + n, rfl⟩, ⟨p, rfl⟩, Or.inr rfl, hmemY, hmemP,
        hfinal, hEndPair⟩
    have hEq : m + n = p := M.natEmbed_inj (baseObj_injective M hsame); exact ⟨m, n, p, hm, hn, hp, hEq⟩
  · rintro ⟨m, n, p, hm, hn, hp, hEq⟩
    rw [hm, hn, hp]; refine ⟨⟨m, rfl⟩, ⟨n, rfl⟩, ⟨p, rfl⟩,
      symRelObj M (nondecSymGraph M (fun i => m + i) n), ?_⟩
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · refine ⟨baseObj M (M.natEmbed 0), rfl, ?_⟩
      exact (nondec_pair_iff M m n 0 m (by omega) (by omega)).2 (by omega)
    · intro u v hcond
      rcases hcond with ⟨⟨i, rfl⟩, ⟨y, rfl⟩, hmemB, hle, hpair⟩
      have hin : i < n :=
        (natEmbed_mem_iff M i n).1 (by simpa [baseObj, higherMem] using hmemB)
      have hiy : i ≤ y :=
        (natEmbed_le_iff M i y).1 (by simpa [baseObj, higherMem] using hle)
      have hy : y = m + i := (nondec_pair_iff M m n i y (by omega) hiy).1 hpair
      refine ⟨baseObj M (M.natEmbed (i + 1)),
        baseObj M (M.natEmbed (y + 1)), succCond_base M i, succCond_base M y, ?_⟩
      exact (nondec_pair_iff M m n (i + 1) (y + 1) (by omega) (by omega)).2 (by omega)
    · intro i y1 y2 hcond
      rcases hcond with ⟨⟨ii, rfl⟩, ⟨j, rfl⟩, ⟨k, rfl⟩, hiB, hiy1, hiy2,
        hp1, hp2⟩
      have hin : ii ≤ n :=
        (natEmbed_le_iff M ii n).1 (by simpa [baseObj, higherMem] using hiB)
      have hij : ii ≤ j :=
        (natEmbed_le_iff M ii j).1 (by simpa [baseObj, higherMem] using hiy1)
      have hik : ii ≤ k :=
        (natEmbed_le_iff M ii k).1 (by simpa [baseObj, higherMem] using hiy2)
      have hj : j = m + ii := (nondec_pair_iff M m n ii j hin hij).1 hp1
      have hk : k = m + ii := (nondec_pair_iff M m n ii k hin hik).1 hp2; rw [hj, hk]
    · have hnp : n ≤ p := by omega
      simpa [baseObj, higherMem] using (natEmbed_le_iff M n p).2 hnp
    · exact (nondec_pair_iff M m n n p (by omega) (by omega)).2 (by omega)
theorem addF_eval_nat (M : UniverseModel.{u}) (trPred : HigherObj M.Carrier → HigherObj M.Carrier → Prop) {d : ℕ} (a b c : ChoraTerm) (ha : WellScopedChoraTerm d a = true) (hb : WellScopedChoraTerm d b = true) (hc : WellScopedChoraTerm d c = true) (h : WellScopedChora d 0 (addF a b c) = true) (x : HigherObj M.Carrier) (env : Fin d → HigherObj M.Carrier) (cEnv : Fin 0 → MetaClass M.Carrier) (m n p : ℕ) (hm : ChoraEvalTerm M a ha x env = baseObj M (M.natEmbed m)) (hn : ChoraEvalTerm M b hb x env = baseObj M (M.natEmbed n)) (hp : ChoraEvalTerm M c hc x env = baseObj M (M.natEmbed p)) : ChoraEvalWith M trPred (addF a b c) h x env cEnv ↔ m + n = p := by
  rw [addF_eval M trPred a b c ha hb hc h x env cEnv]; constructor
  · rintro ⟨m', n', p', hm', hn', hp', he⟩
    have em : m' = m := M.natEmbed_inj (baseObj_injective M (hm'.symm.trans hm))
    have en : n' = n := M.natEmbed_inj (baseObj_injective M (hn'.symm.trans hn)); have ep : p' = p := M.natEmbed_inj (baseObj_injective M (hp'.symm.trans hp)); simpa [em, en, ep] using he
  · intro he
    exact ⟨m, n, p, hm, hn, hp, he⟩
theorem addF_terms_scope {d : ℕ} {a b c : ChoraTerm} (h : WellScopedChora d 0 (addF a b c) = true) : WellScopedChoraTerm d a = true ∧ WellScopedChoraTerm d b = true ∧ WellScopedChoraTerm d c = true := by
  unfold addF at h
  simp only [andF, WellScopedChora] at h
  have h1 := (Bool.and_eq_true _ _).mp h
  have h2 := (Bool.and_eq_true _ _).mp h1.2
  have h3 := (Bool.and_eq_true _ _).mp h2.2
  exact ⟨stdNatF_term_scope h1.1, stdNatF_term_scope h2.1,
    stdNatF_term_scope h3.1⟩
theorem addF_eval_auto (M : UniverseModel.{u}) (trPred : HigherObj M.Carrier → HigherObj M.Carrier → Prop) {d : ℕ} (a b c : ChoraTerm) (h : WellScopedChora d 0 (addF a b c) = true) (x : HigherObj M.Carrier) (env : Fin d → HigherObj M.Carrier) (cEnv : Fin 0 → MetaClass M.Carrier) : ChoraEvalWith M trPred (addF a b c) h x env cEnv ↔ ∃ m n p : ℕ, ChoraEvalTerm M a (addF_terms_scope h).1 x env = baseObj M (M.natEmbed m) ∧ ChoraEvalTerm M b (addF_terms_scope h).2.1 x env = baseObj M (M.natEmbed n) ∧ ChoraEvalTerm M c (addF_terms_scope h).2.2 x env = baseObj M (M.natEmbed p) ∧ m + n = p :=
  addF_eval M trPred a b c (addF_terms_scope h).1 (addF_terms_scope h).2.1
    (addF_terms_scope h).2.2 h x env cEnv
theorem mulF_eval (M : UniverseModel.{u}) (trPred : HigherObj M.Carrier → HigherObj M.Carrier → Prop) {d : ℕ} (a b c : ChoraTerm) (ha : WellScopedChoraTerm d a = true) (hb : WellScopedChoraTerm d b = true) (hc : WellScopedChoraTerm d c = true) (h : WellScopedChora d 0 (mulF a b c) = true) (x : HigherObj M.Carrier) (env : Fin d → HigherObj M.Carrier) (cEnv : Fin 0 → MetaClass M.Carrier) : ChoraEvalWith M trPred (mulF a b c) h x env cEnv ↔ ∃ m n p : ℕ, ChoraEvalTerm M a ha x env = baseObj M (M.natEmbed m) ∧ ChoraEvalTerm M b hb x env = baseObj M (M.natEmbed n) ∧ ChoraEvalTerm M c hc x env = baseObj M (M.natEmbed p) ∧ m * n = p := by
  simp only [mulF, andF, forallF, impF, existsF, orF, notF, ChoraEvalWith]
  simp only [choraEvalTerm_liftTerm_succ, choraEvalTerm_var_succ_auto,
    choraEvalTerm_var_zero, choraEvalTerm_liftTerm_zero_auto,
    stdNatF_eval_auto M trPred, pairInF_eval_auto M trPred,
    zeroF_eval_auto M trPred, succF_eval_auto M trPred,
    natLtF_eval_auto M trPred, natLeF_eval_auto M trPred,
    addF_eval_auto M trPred]
  simp only [choraEvalTerm_proof_irrel M d a _ ha,
    choraEvalTerm_proof_irrel M d b _ hb,
    choraEvalTerm_proof_irrel M d c _ hc]
  classical
  simp only [not_exists, not_not]
  simp only [not_and, not_not]
  simp only [not_forall, not_not]
  have hzcan : WellScopedChora d 0 (zeroF a) = true := zeroF_wellScoped ha
  simp only [zeroF_eval_auto M trPred a hzcan x env cEnv]
  simp only [choraEvalTerm_proof_irrel M d a _ ha, exists_prop, mulBranchForm]; constructor
  · rintro ⟨⟨m, hm⟩, ⟨n, hn⟩, ⟨p, hp⟩, hbranch⟩
    simp only [hm, hn, hp] at hbranch
    rcases hbranch with ⟨ha0, hc0⟩ | ⟨ha0, G, hStart, hStep, hUnique,
      hEndMem, hEndPair⟩
    · have hm0 : m = 0 := M.natEmbed_inj (baseObj_injective M ha0)
      have hp0 : p = 0 := M.natEmbed_inj (baseObj_injective M hc0); exact ⟨m, n, p, hm, hn, hp, by rw [hm0, hp0]; simp⟩
    · have hmne : m ≠ 0 := by
        intro hzero
        apply ha0
        rw [hzero]
      have hmpos : 0 < m := by omega
      have hm1 : 1 ≤ m := by omega
      have hle_mul : ∀ t : ℕ, t ≤ m * t := by
        intro t
        calc
          t = t * 1 := by rw [Nat.mul_one]
          _ ≤ t * m := Nat.mul_le_mul_left t hm1
          _ = m * t := Nat.mul_comm t m
      have hStart' : ∃ s : HigherObj M.Carrier, higherMem M s G ∧ ∀ z : HigherObj M.Carrier, z.1 = 0 → (higherMem M z s ↔ z = baseObj M (M.natEmbed 0) ∨ z = baseObj M (M.natEmbed 0)) := by
        rcases hStart with ⟨z, rfl, hz⟩
        exact hz
      have hMain : ∀ k ≤ n, ∃ s : HigherObj M.Carrier, higherMem M s G ∧ ∀ z : HigherObj M.Carrier, z.1 = 0 → (higherMem M z s ↔ z = baseObj M (M.natEmbed k) ∨ z = baseObj M (M.natEmbed (m * k))) := by
        intro k hk
        induction k with
        | zero => simpa using hStart'
        | succ k ih =>
            have hlt : k < n := by omega
            have hprev := ih (by omega)
            have hmemB : higherMem M (baseObj M (M.natEmbed k)) (baseObj M (M.natEmbed n)) :=
              (natEmbed_mem_iff M k n).2 hlt
            have hleY : higherMem M (baseObj M (M.natEmbed k)) (baseObj M (M.natEmbed (m * k))) ∨ baseObj M (M.natEmbed k) = baseObj M (M.natEmbed (m * k)) :=
              by simpa [baseObj, higherMem] using
                (natEmbed_le_iff M k (m * k)).2 (hle_mul k)
            have hcond := hStep (baseObj M (M.natEmbed k))
              (baseObj M (M.natEmbed (m * k)))
              ⟨⟨k, rfl⟩, ⟨m * k, rfl⟩, hmemB, hleY, hprev⟩
            rcases hcond with ⟨i', y', hsi, hadd, hpnew⟩
            have hi' := succObj_eq_of_base_left M rfl hsi
            rcases hadd with ⟨m1, n1, p1, h1, h2, h3, h4⟩
            have hm1 : m1 = m * k :=
              (M.natEmbed_inj (baseObj_injective M h1)).symm
            have hn1 : n1 = m := (M.natEmbed_inj (baseObj_injective M h2)).symm
            have hp1 : p1 = m * (k + 1) := by
              rw [← h4, hm1, hn1, Nat.mul_add, Nat.mul_one]
            have hy' : y' = baseObj M (M.natEmbed (m * (k + 1))) := by
              rw [h3, hp1]
            rw [hi', hy'] at hpnew
            exact hpnew
      have hfinal := hMain n le_rfl
      have hmemP : higherMem M (baseObj M (M.natEmbed n)) (baseObj M (M.natEmbed p)) ∨ baseObj M (M.natEmbed n) = baseObj M (M.natEmbed p) := hEndMem
      have hmemP' : M.mem (M.natEmbed n) (M.natEmbed p) ∨ M.natEmbed n = M.natEmbed p := by
        simpa [baseObj, higherMem] using hmemP
      have hleNP : n ≤ p := (natEmbed_le_iff M n p).1 hmemP'
      have hmemY : higherMem M (baseObj M (M.natEmbed n)) (baseObj M (M.natEmbed (m * n))) ∨ baseObj M (M.natEmbed n) = baseObj M (M.natEmbed (m * n)) :=
        by simpa [baseObj, higherMem] using
          (natEmbed_le_iff M n (m * n)).2 (hle_mul n)
      have hsame := hUnique (baseObj M (M.natEmbed n))
        (baseObj M (M.natEmbed (m * n))) (baseObj M (M.natEmbed p))
        ⟨⟨n, rfl⟩, ⟨m * n, rfl⟩, ⟨p, rfl⟩, Or.inr rfl, hmemY, hmemP,
          hfinal, hEndPair⟩
      have hEq : m * n = p := M.natEmbed_inj (baseObj_injective M hsame); exact ⟨m, n, p, hm, hn, hp, hEq⟩
  · rintro ⟨m, n, p, hm, hn, hp, hEq⟩
    rw [hm, hn, hp]
    refine ⟨⟨m, rfl⟩, ⟨n, rfl⟩, ⟨p, rfl⟩, ?_⟩; by_cases hm0 : m = 0
    · have hp0 : p = 0 := by rw [← hEq, hm0]; simp
      rw [hm0, hp0]; exact Or.inl ⟨rfl, rfl⟩
    · have hmpos : 0 < m := by omega
      refine Or.inr ⟨?_, ?_⟩
      · intro hab
        exact hm0 (M.natEmbed_inj (baseObj_injective M hab))
      · refine ⟨symRelObj M (nondecSymGraph M (fun i => m * i) n), ?_⟩
        refine ⟨?_, ?_, ?_, ?_, ?_⟩
        · refine ⟨baseObj M (M.natEmbed 0), rfl, ?_⟩
          exact (nondec_mul_pair_iff M m n 0 0 hmpos (by omega) (by omega)).2 (by omega)
        · intro u v hcond
          rcases hcond with ⟨⟨i, rfl⟩, ⟨y, rfl⟩, hmemB, hle, hpair⟩
          have hin : i < n :=
            (natEmbed_mem_iff M i n).1 (by simpa [baseObj, higherMem] using hmemB)
          have hiy : i ≤ y :=
            (natEmbed_le_iff M i y).1 (by simpa [baseObj, higherMem] using hle)
          have hy : y = m * i := (nondec_mul_pair_iff M m n i y hmpos (by omega) hiy).1 hpair
          refine ⟨baseObj M (M.natEmbed (i + 1)),
            baseObj M (M.natEmbed (y + m)), succCond_base M i, ?_, ?_⟩
          · exact ⟨y, m, y + m, rfl, rfl, rfl, rfl⟩
          · have hynew : y + m = m * (i + 1) := by
              rw [hy, Nat.mul_add, Nat.mul_one]
            exact (nondec_mul_pair_iff M m n (i + 1) (y + m) hmpos
              (by omega) (by omega)).2 hynew
        · intro i y1 y2 hcond
          rcases hcond with ⟨⟨ii, rfl⟩, ⟨j, rfl⟩, ⟨k, rfl⟩, hiB, hij, hik,
            hp1, hp2⟩
          have hin : ii ≤ n :=
            (natEmbed_le_iff M ii n).1 (by simpa [baseObj, higherMem] using hiB)
          have hij' : ii ≤ j :=
            (natEmbed_le_iff M ii j).1 (by simpa [baseObj, higherMem] using hij)
          have hik' : ii ≤ k :=
            (natEmbed_le_iff M ii k).1 (by simpa [baseObj, higherMem] using hik)
          have hj : j = m * ii :=
            (nondec_mul_pair_iff M m n ii j hmpos hin hij').1 hp1
          have hk : k = m * ii :=
            (nondec_mul_pair_iff M m n ii k hmpos hin hik').1 hp2
          rw [hj, hk]
        · have hleNP : n ≤ p := by
            rw [← hEq]
            exact Nat.le_mul_of_pos_left n hmpos
          simpa [baseObj, higherMem] using (natEmbed_le_iff M n p).2 hleNP
        · have hleNP : n ≤ p := by
            rw [← hEq]
            exact Nat.le_mul_of_pos_left n hmpos
          exact (nondec_mul_pair_iff M m n n p hmpos (by omega) hleNP).2 hEq.symm
theorem mulF_eval_nat (M : UniverseModel.{u}) (trPred : HigherObj M.Carrier → HigherObj M.Carrier → Prop) {d : ℕ} (a b c : ChoraTerm) (ha : WellScopedChoraTerm d a = true) (hb : WellScopedChoraTerm d b = true) (hc : WellScopedChoraTerm d c = true) (h : WellScopedChora d 0 (mulF a b c) = true) (x : HigherObj M.Carrier) (env : Fin d → HigherObj M.Carrier) (cEnv : Fin 0 → MetaClass M.Carrier) (m n p : ℕ) (hm : ChoraEvalTerm M a ha x env = baseObj M (M.natEmbed m)) (hn : ChoraEvalTerm M b hb x env = baseObj M (M.natEmbed n)) (hp : ChoraEvalTerm M c hc x env = baseObj M (M.natEmbed p)) : ChoraEvalWith M trPred (mulF a b c) h x env cEnv ↔ m * n = p := by
  rw [mulF_eval M trPred a b c ha hb hc h x env cEnv]; constructor
  · rintro ⟨m', n', p', hm', hn', hp', he⟩
    have em : m' = m := M.natEmbed_inj (baseObj_injective M (hm'.symm.trans hm))
    have en : n' = n := M.natEmbed_inj (baseObj_injective M (hn'.symm.trans hn))
    have ep : p' = p := M.natEmbed_inj (baseObj_injective M (hp'.symm.trans hp))
    simpa [em, en, ep] using he
  · intro he
    exact ⟨m, n, p, hm, hn, hp, he⟩
theorem natLT_addF_eval (m n p : ℕ) : ChoraEval NatLTModel 0 (addF (var 0) (var 1) (var 2)) (addF_wellScoped (d := 3) (wellScoped_var (d := 3) (by omega)) (wellScoped_var (d := 3) (k := 1) (by omega)) (wellScoped_var (d := 3) (k := 2) (by omega))) (baseObj NatLTModel (0 : ℕ)) (natLTEnv m n p) Fin.elim0 ↔ m + n = p := by
  rw [choraEval_zero_iff_evalWith]
  exact addF_eval_nat NatLTModel (fun _ _ => False) (var 0) (var 1) (var 2)
    (wellScoped_var (d := 3) (by omega))
    (wellScoped_var (d := 3) (k := 1) (by omega))
    (wellScoped_var (d := 3) (k := 2) (by omega))
    (addF_wellScoped (d := 3) (wellScoped_var (d := 3) (by omega))
      (wellScoped_var (d := 3) (k := 1) (by omega))
      (wellScoped_var (d := 3) (k := 2) (by omega)))
    (baseObj NatLTModel (0 : ℕ)) (natLTEnv m n p) Fin.elim0 m n p rfl rfl rfl
theorem natLT_mulF_eval (m n p : ℕ) : ChoraEval NatLTModel 0 (mulF (var 0) (var 1) (var 2)) (mulF_wellScoped (d := 3) (wellScoped_var (d := 3) (by omega)) (wellScoped_var (d := 3) (k := 1) (by omega)) (wellScoped_var (d := 3) (k := 2) (by omega))) (baseObj NatLTModel (0 : ℕ)) (natLTEnv m n p) Fin.elim0 ↔ m * n = p := by
  rw [choraEval_zero_iff_evalWith]
  exact mulF_eval_nat NatLTModel (fun _ _ => False) (var 0) (var 1) (var 2)
    (wellScoped_var (d := 3) (by omega))
    (wellScoped_var (d := 3) (k := 1) (by omega))
    (wellScoped_var (d := 3) (k := 2) (by omega))
    (mulF_wellScoped (d := 3) (wellScoped_var (d := 3) (by omega))
      (wellScoped_var (d := 3) (k := 1) (by omega))
      (wellScoped_var (d := 3) (k := 2) (by omega)))
    (baseObj NatLTModel (0 : ℕ)) (natLTEnv m n p) Fin.elim0 m n p rfl rfl rfl
