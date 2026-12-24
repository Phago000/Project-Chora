/-
Copyright (c) 2026 Project Chora. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Project Chora
-/
module

public import Chora.OrigNthPrimeF
public import Chora.OrigSymbolCode

/-!
# Factorization lemmas and arithmetic helpers for original sequence codes

This support module proves the prime-factorization characterization of
`origEncode` and assembles the small arithmetic relations reused by
`OrigSeqF`.
-/
set_option linter.style.longLine false
set_option linter.unusedSimpArgs false
set_option linter.style.multiGoal false
set_option linter.style.numericProjections false
set_option linter.longDeclaration false
set_option linter.constructorNameAsVariable false
@[expose] public section

open Nat

open Nat

private theorem factor_gcd_pow_prime {p q : ℕ} (hp : Nat.Prime p) (hq : Nat.Prime q) (x : ℕ) :
    (q ^ x).factorization p = if q = p then x else 0 := by
  by_cases h : q = p
  · subst h
    simpa using (Nat.factorization_pow_self (p := q) (n := x) hp)
  · rw [ite_eq_right h]
    apply Nat.factorization_eq_zero_of_not_dvd
    intro hd
    have hd' : p ∣ q := hp.dvd_of_dvd_pow hd
    exact h ((Nat.prime_dvd_prime_iff_eq hp hq).1 hd').symm

private theorem origEncodeProd_pos (k : ℕ) (xs : List ℕ) : 0 < origEncodeProd k xs := by
  induction xs generalizing k with
  | nil => simp [origEncodeProd]
  | cons x xs ih =>
      simp only [origEncodeProd]
      exact Nat.mul_pos (Nat.pow_pos (nthPrime_prime (k + 1)).pos) (ih (k + 1))

private theorem origEncodeProd_ne_zero (k : ℕ) (xs : List ℕ) : origEncodeProd k xs ≠ 0 :=
  Nat.ne_of_gt (origEncodeProd_pos k xs)

private theorem origEncodeProd_factorization_two (k : ℕ) (xs : List ℕ) :
    (origEncodeProd k xs).factorization 2 = 0 := by
  induction xs generalizing k with
  | nil => simp [origEncodeProd]
  | cons x xs ih =>
      simp only [origEncodeProd]
      rw [Nat.factorization_mul (pow_ne_zero x (nthPrime_prime (k + 1)).ne_zero)
        (origEncodeProd_ne_zero (k + 1) xs), add_apply]
      rw [factor_gcd_pow_prime Nat.prime_two (nthPrime_prime (k + 1)) x,
        ite_eq_right (by intro h; have := nthPrime_strictMono (show 0 < k + 1 by omega); rw [nthPrime_zero, h] at this; omega),
        zero_add, ih (k + 1)]

private theorem origEncodeProd_factorization_eq_zero (k : ℕ) (xs : List ℕ) {p : ℕ}
    (hp : Nat.Prime p) (h : ∀ i < xs.length, nthPrime (k + i + 1) ≠ p) :
    (origEncodeProd k xs).factorization p = 0 := by
  induction xs generalizing k with
  | nil => simp [origEncodeProd]
  | cons x xs ih =>
      simp only [origEncodeProd]
      rw [Nat.factorization_mul (pow_ne_zero x (nthPrime_prime (k + 1)).ne_zero)
        (origEncodeProd_ne_zero (k + 1) xs), add_apply]
      rw [factor_gcd_pow_prime hp (nthPrime_prime (k + 1)) x]
      have h0 : nthPrime (k + 1) ≠ p := h 0 (by simp)
      rw [ite_eq_right h0, zero_add]
      apply ih (k + 1)
      intro i hi
      have hh := h (i + 1) (by simp [hi])
      have hidx : k + (i + 1) + 1 = k + 1 + i + 1 := by omega
      rwa [hidx] at hh

private theorem origEncodeProd_factorization_nth (k : ℕ) (xs : List ℕ) (i : ℕ) :
    (origEncodeProd k xs).factorization (nthPrime (k + i + 1)) =
      if hi : i < xs.length then xs[i] else 0 := by
  induction xs generalizing k i with
  | nil => simp [origEncodeProd]
  | cons x xs ih =>
      cases i with
      | zero =>
          simp only [origEncodeProd, Nat.add_zero]
          rw [Nat.factorization_mul (pow_ne_zero x (nthPrime_prime (k + 1)).ne_zero)
            (origEncodeProd_ne_zero (k + 1) xs), add_apply]
          rw [factor_gcd_pow_prime (nthPrime_prime (k + 1))
            (nthPrime_prime (k + 1)) x, ite_eq_left rfl]
          rw [origEncodeProd_factorization_eq_zero (k + 1) xs
            (nthPrime_prime (k + 1)) (by
              intro j _ heq
              have := nthPrime_injective heq
              omega)]
          simp
      | succ j =>
          simp only [origEncodeProd]
          rw [Nat.factorization_mul (pow_ne_zero x (nthPrime_prime (k + 1)).ne_zero)
            (origEncodeProd_ne_zero (k + 1) xs), add_apply]
          rw [factor_gcd_pow_prime (nthPrime_prime (k + (j + 1) + 1))
            (nthPrime_prime (k + 1)) x]
          have hne : nthPrime (k + 1) ≠ nthPrime (k + (j + 1) + 1) := by
            intro heq
            have := nthPrime_injective heq
            omega
          rw [ite_eq_right hne, zero_add]
          have hidx : k + (j + 1) + 1 = k + 1 + j + 1 := by omega
          rw [hidx, ih (k + 1) j]
          by_cases hj : j < xs.length
          · have h1 : j + 1 < (x :: xs).length := by simp [hj]
            rw [dite_eq_left hj, dite_eq_left h1]
            simp
          · have h1 : ¬ j + 1 < (x :: xs).length := by simp [hj]
            rw [dite_eq_right hj, dite_eq_right h1]

theorem origEncode_factorization_two (a : List ℕ) :
    (origEncode a + 1).factorization 2 = a.length := by
  rw [origEncode_succ]
  rw [Nat.factorization_mul (pow_ne_zero _ (by decide)) (origEncodeProd_ne_zero 0 a),
    add_apply]
  rw [Nat.factorization_pow_self Nat.prime_two, origEncodeProd_factorization_two 0 a]
  simp

theorem origEncode_factorization_nthPrime (a : List ℕ) (k : ℕ) :
    (origEncode a + 1).factorization (nthPrime (k + 1)) =
      if hk : k < a.length then a[k] else 0 := by
  rw [origEncode_succ]
  rw [Nat.factorization_mul (pow_ne_zero _ (by decide)) (origEncodeProd_ne_zero 0 a),
    add_apply]
  have h2 : (2 ^ a.length).factorization (nthPrime (k + 1)) = 0 := by
    apply Nat.factorization_eq_zero_of_not_dvd
    intro hd
    have hd' : nthPrime (k + 1) ∣ 2 := (nthPrime_prime (k + 1)).dvd_of_dvd_pow hd
    have hle : nthPrime (k + 1) ≤ 2 := Nat.le_of_dvd (by decide) hd'
    have hge : 3 ≤ nthPrime (k + 1) := by
      have := nthPrime_strictMono.monotone (show 1 ≤ k + 1 by omega)
      rwa [nthPrime_one] at this
    omega
  rw [h2, zero_add]
  simpa using origEncodeProd_factorization_nth 0 a k

private theorem origEncodeProd_prime_dvd (k : ℕ) (xs : List ℕ) {p : ℕ} (hp : Nat.Prime p)
    (hd : p ∣ origEncodeProd k xs) : ∃ i < xs.length, p = nthPrime (k + i + 1) := by
  induction xs generalizing k with
  | nil =>
      simp only [origEncodeProd] at hd
      have hle : p ≤ 1 := Nat.le_of_dvd (by decide) hd
      have := hp.two_le
      omega
  | cons x xs ih =>
      simp only [origEncodeProd] at hd
      rcases hp.dvd_mul.1 hd with hpow | hrest
      · refine ⟨0, by simp, ?_⟩
        have hd' : p ∣ nthPrime (k + 1) := hp.dvd_of_dvd_pow hpow
        exact (Nat.prime_dvd_prime_iff_eq hp (nthPrime_prime (k + 1))).1 hd'
      · rcases ih (k + 1) hrest with ⟨i, hi, hpi⟩
        refine ⟨i + 1, by simp [hi], ?_⟩
        have hidx : k + (i + 1) + 1 = k + 1 + i + 1 := by omega
        rwa [hidx]

private theorem origEncode_factorization_other (a : List ℕ) {p : ℕ}
    (hp : Nat.Prime p) (hp2 : p ≠ 2) (hno : ∀ i < a.length, nthPrime (i + 1) ≠ p) :
    (origEncode a + 1).factorization p = 0 := by
  rw [origEncode_succ]
  rw [Nat.factorization_mul (pow_ne_zero _ (by decide)) (origEncodeProd_ne_zero 0 a),
    add_apply]
  have h2 : (2 ^ a.length).factorization p = 0 := by
    apply Nat.factorization_eq_zero_of_not_dvd
    intro hd
    have hd' : p ∣ 2 := hp.dvd_of_dvd_pow hd
    exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).1 hd')
  have hprod := origEncodeProd_factorization_eq_zero 0 a hp (by simpa using hno)
  rw [h2, hprod, add_zero]

theorem exists_origEncode_iff (c h : ℕ) :
    (∃ a : List ℕ, a.length = h ∧ c = origEncode a) ↔
      (c + 1).factorization 2 = h ∧
        ∀ p, Nat.Prime p → p ∣ (c + 1) → ∃ k ≤ h, p = nthPrime k := by
  constructor
  · rintro ⟨a, rfl, rfl⟩
    refine ⟨origEncode_factorization_two a, ?_⟩
    intro p hp hd
    rw [origEncode_succ] at hd
    rcases hp.dvd_mul.1 hd with hd2 | hdp
    · have hd2' : p ∣ 2 := hp.dvd_of_dvd_pow hd2
      have hp2 : p = 2 := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).1 hd2'
      refine ⟨0, by omega, ?_⟩
      rw [hp2, nthPrime_zero]
    · rcases origEncodeProd_prime_dvd 0 a hp hdp with ⟨i, hi, hpi⟩
      refine ⟨i + 1, by omega, ?_⟩
      simpa using hpi
  · rintro ⟨h2, hall⟩
    let a : List ℕ := List.ofFn (fun i : Fin h => (c + 1).factorization (nthPrime (i.1 + 1)))
    have hlen : a.length = h := List.length_ofFn
    refine ⟨a, hlen, ?_⟩
    have hfac : ∀ p : ℕ, (c + 1).factorization p = (origEncode a + 1).factorization p := by
      intro p
      by_cases hp : Nat.Prime p
      · by_cases hp2 : p = 2
        · subst hp2
          rw [h2, origEncode_factorization_two, hlen]
        · by_cases hex : ∃ i : Fin h, nthPrime (i.1 + 1) = p
          · rcases hex with ⟨i, hi⟩
            have hlt : i.1 < a.length := by rw [hlen]; exact i.2
            rw [← hi, origEncode_factorization_nthPrime a i.1]
            simp only [hlt, dite_true]
            simp only [a, List.getElem_ofFn]
          · have hdiv : ¬ p ∣ (c + 1) := by
              intro hd
              rcases hall p hp hd with ⟨k, hk, hpk⟩
              have hk0 : k ≠ 0 := by
                intro hk0
                subst hk0
                rw [nthPrime_zero] at hpk
                exact hp2 hpk
              obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
              exact hex ⟨⟨j, by omega⟩, hpk.symm⟩
            rw [Nat.factorization_eq_zero_of_not_dvd hdiv]
            rw [origEncode_factorization_other a hp hp2 ?_]
            intro i hi heq
            exact hex ⟨⟨i, by simpa [hlen] using hi⟩, heq⟩
      · have hzc : (c + 1).factorization p = 0 := by
          rw [Nat.factorization_eq_zero_iff]
          exact Or.inl hp
        have hzo : (origEncode a + 1).factorization p = 0 := by
          rw [Nat.factorization_eq_zero_iff]
          exact Or.inl hp
        rw [hzc, hzo]
    have hceq : c + 1 = origEncode a + 1 :=
      Nat.eq_of_factorization_eq (by omega) (by omega) hfac
    omega

theorem origEncode_singleton (x : ℕ) : origEncode [x] + 1 = 2 * 3 ^ x := by
  rw [origEncode_succ]
  simp [origEncodeProd, nthPrime_one]

noncomputable def padicSuccR.{u} : ChoraRel3.{u}
    (fun c v p : ℕ => ∃ m : ℕ, m = c + 1 ∧ Nat.Prime p ∧ 1 ≤ m ∧ v = m.factorization p) where
  form c v p := relExNatF (andF (relSucc.{u}.form (liftTerm 1 c) (var 0))
    (padicValR.{u}.form (liftTerm 1 p) (var 0) (liftTerm 1 v)))
  ws {d} {c} {v} {p} hc hv hp := relExNatF_wellScoped
    (andF_wellScoped
      (relSucc.{u}.ws (wellScoped_liftTerm 1 hc) (wellScoped_var (d := d + 1) (by omega)))
      (padicValR.{u}.ws (wellScoped_liftTerm 1 hp) (wellScoped_var (d := d + 1) (by omega))
        (wellScoped_liftTerm 1 hv)))
  noTr c v p := relExNatF_noTr _ (andF_noTr (relSucc.{u}.noTr _ _) (padicValR.{u}.noTr _ _ _))
  C := 100000000000000000
  K := 100000000000000000000
  len c v p := by
    have h1 := relSucc.{u}.len (liftTerm 1 c) (var 0)
    have h2 := padicValR.{u}.len (liftTerm 1 p) (var 0) (liftTerm 1 v)
    have hc := liftTerm_len_le 1 c
    have hv := liftTerm_len_le 1 v
    have hp := liftTerm_len_le 1 p
    have hz := var_len 0
    have hc0 := one_le_encodeChoraTerm_len c
    have hv0 := one_le_encodeChoraTerm_len v
    have hp0 := one_le_encodeChoraTerm_len p
    have h3 := relExNatF_len_le (andF (relSucc.{u}.form (liftTerm 1 c) (var 0))
      (padicValR.{u}.form (liftTerm 1 p) (var 0) (liftTerm 1 v)))
    rw [andF_len] at h3
    rw [show relSucc.{u}.C = 10 from rfl, show relSucc.{u}.K = 300 from rfl] at h1
    rw [show padicValR.{u}.C = 100000000000000 from rfl,
      show padicValR.{u}.K = 100000000000300000 from rfl] at h2
    nlinarith [h1, h2, h3, hc, hv, hp, hz, hc0, hv0, hp0]
  eval M tr {d} c v p hc hv hp x env cv vv pv hcv hvv hpv := by
    let body : ChoraFormula := andF (relSucc.{u}.form (liftTerm 1 c) (var 0))
      (padicValR.{u}.form (liftTerm 1 p) (var 0) (liftTerm 1 v))
    have hbodyws : WellScopedChora (d + 1) 0 body = true :=
      andF_wellScoped
        (relSucc.{u}.ws (wellScoped_liftTerm 1 hc) (wellScoped_var (d := d + 1) (by omega)))
        (padicValR.{u}.ws (wellScoped_liftTerm 1 hp) (wellScoped_var (d := d + 1) (by omega))
          (wellScoped_liftTerm 1 hv))
    have hform : WellScopedChora d 0 (relExNatF body) = true := relExNatF_wellScoped hbodyws
    rw [relExNatF_eval_auto M tr body hform x env Fin.elim0]
    constructor
    · rintro ⟨m, hm⟩
      rw [andF_eval] at hm
      have hc1 : ChoraEvalTerm M (liftTerm 1 c) (wellScoped_liftTerm 1 hc) x
          (choraPushEnv (baseObj M (M.natEmbed m)) env) = baseObj M (M.natEmbed cv) := by
        rw [eval_lift1 M c (wellScoped_liftTerm 1 hc) (baseObj M (M.natEmbed m)) x env hc, hcv]
      have hv1 : ChoraEvalTerm M (liftTerm 1 v) (wellScoped_liftTerm 1 hv) x
          (choraPushEnv (baseObj M (M.natEmbed m)) env) = baseObj M (M.natEmbed vv) := by
        rw [eval_lift1 M v (wellScoped_liftTerm 1 hv) (baseObj M (M.natEmbed m)) x env hv, hvv]
      have hp1 : ChoraEvalTerm M (liftTerm 1 p) (wellScoped_liftTerm 1 hp) x
          (choraPushEnv (baseObj M (M.natEmbed m)) env) = baseObj M (M.natEmbed pv) := by
        rw [eval_lift1 M p (wellScoped_liftTerm 1 hp) (baseObj M (M.natEmbed m)) x env hp, hpv]
      have hm0 : ChoraEvalTerm M (var 0) (wellScoped_var (d := d + 1) (by omega)) x
          (choraPushEnv (baseObj M (M.natEmbed m)) env) = baseObj M (M.natEmbed m) :=
        choraEvalTerm_var_zero M (baseObj M (M.natEmbed m)) x env _
      have hs := (relSucc.{u}.eval_cd M tr (liftTerm 1 c) (var 0)
        (wellScoped_liftTerm 1 hc) (wellScoped_var (d := d + 1) (by omega)) x
        (choraPushEnv (baseObj M (M.natEmbed m)) env) Fin.elim0 cv m hc1 hm0).1 hm.1
      have hpad := (padicValR.{u}.eval_cd M tr (liftTerm 1 p) (var 0) (liftTerm 1 v)
        (wellScoped_liftTerm 1 hp) (wellScoped_var (d := d + 1) (by omega))
        (wellScoped_liftTerm 1 hv) x (choraPushEnv (baseObj M (M.natEmbed m)) env)
        Fin.elim0 pv m vv hp1 hm0 hv1).1 hm.2
      exact ⟨m, hs, hpad.1, hpad.2.1, hpad.2.2⟩
    · rintro ⟨m, hEq, hP, hPos, hve⟩
      refine ⟨m, ?_⟩
      rw [andF_eval]
      have hc1 : ChoraEvalTerm M (liftTerm 1 c) (wellScoped_liftTerm 1 hc) x
          (choraPushEnv (baseObj M (M.natEmbed m)) env) = baseObj M (M.natEmbed cv) := by
        rw [eval_lift1 M c (wellScoped_liftTerm 1 hc) (baseObj M (M.natEmbed m)) x env hc, hcv]
      have hv1 : ChoraEvalTerm M (liftTerm 1 v) (wellScoped_liftTerm 1 hv) x
          (choraPushEnv (baseObj M (M.natEmbed m)) env) = baseObj M (M.natEmbed vv) := by
        rw [eval_lift1 M v (wellScoped_liftTerm 1 hv) (baseObj M (M.natEmbed m)) x env hv, hvv]
      have hp1 : ChoraEvalTerm M (liftTerm 1 p) (wellScoped_liftTerm 1 hp) x
          (choraPushEnv (baseObj M (M.natEmbed m)) env) = baseObj M (M.natEmbed pv) := by
        rw [eval_lift1 M p (wellScoped_liftTerm 1 hp) (baseObj M (M.natEmbed m)) x env hp, hpv]
      have hm0 : ChoraEvalTerm M (var 0) (wellScoped_var (d := d + 1) (by omega)) x
          (choraPushEnv (baseObj M (M.natEmbed m)) env) = baseObj M (M.natEmbed m) :=
        choraEvalTerm_var_zero M (baseObj M (M.natEmbed m)) x env _
      constructor
      · exact (relSucc.{u}.eval_cd M tr (liftTerm 1 c) (var 0)
          (wellScoped_liftTerm 1 hc) (wellScoped_var (d := d + 1) (by omega)) x
          (choraPushEnv (baseObj M (M.natEmbed m)) env) Fin.elim0 cv m hc1 hm0).2 hEq
      · exact (padicValR.{u}.eval_cd M tr (liftTerm 1 p) (var 0) (liftTerm 1 v)
          (wellScoped_liftTerm 1 hp) (wellScoped_var (d := d + 1) (by omega))
          (wellScoped_liftTerm 1 hv) x (choraPushEnv (baseObj M (M.natEmbed m)) env)
          Fin.elim0 pv m vv hp1 hm0 hv1).2 ⟨hP, hPos, hve⟩

noncomputable def facTwoSuccR.{u} : ChoraRel2.{u} (fun c v : ℕ => (c + 1).factorization 2 = v) :=
  rel2Iff (relExists3to2.{u} (rel3And padicSuccR.{u} (rel1Of3Right (relConst 2)))) (fun c v => by
    constructor
    · rintro ⟨p, hpad, hp2⟩
      rcases hpad with ⟨m, hm, _, _, hv⟩
      subst hp2
      rw [← hm, hv]
    · intro hv
      refine ⟨2, ⟨⟨c + 1, rfl, Nat.prime_two, by omega, hv.symm⟩, rfl⟩⟩)

noncomputable def dividesSuccAtR.{u} : ChoraRel3.{u} (fun c p m : ℕ => m = c + 1 ∧ p ∣ m) where
  form c p m := andF (relSucc.{u}.form c m) (dividesR.{u}.form p m)
  ws hc hp hm := andF_wellScoped (relSucc.{u}.ws hc hm) (dividesR.{u}.ws hp hm)
  noTr c p m := andF_noTr (relSucc.{u}.noTr c m) (dividesR.{u}.noTr p m)
  C := 1010
  K := 101000
  len c p m := by
    have h1 := relSucc.{u}.len c m
    have h2 := dividesR.{u}.len p m
    rw [show relSucc.{u}.C = 10 from rfl, show relSucc.{u}.K = 300 from rfl] at h1
    rw [show dividesR.{u}.C = 1000 from rfl, show dividesR.{u}.K = 100000 from rfl] at h2
    simp only [andF_len]
    omega
  eval M tr {d} c p m hc hp hm x env cv pv mv hcv hpv hmv := by
    rw [andF_eval]
    exact and_congr
      (relSucc.{u}.eval_cd M tr c m hc hm x env Fin.elim0 cv mv hcv hmv)
      (dividesR.{u}.eval_cd M tr p m hp hm x env Fin.elim0 pv mv hpv hmv)

noncomputable def dividesSucc2R.{u} : ChoraRel2.{u} (fun c p : ℕ => p ∣ c + 1) :=
  rel2Iff (relExists3to2.{u} dividesSuccAtR.{u}) (fun c p => by
    constructor
    · rintro ⟨m, hm, hd⟩
      rwa [hm] at hd
    · intro hd
      exact ⟨c + 1, rfl, hd⟩)

noncomputable def nthLeAtR.{u} : ChoraRel3.{u} (fun h p k : ℕ => k ≤ h ∧ p = nthPrime k) where
  form h p k := andF (relLe.{u}.form k h) (nthPrimeR.{u}.form k p)
  ws hh hp hk := andF_wellScoped (relLe.{u}.ws hk hh) (nthPrimeR.{u}.ws hk hp)
  noTr h p k := andF_noTr (relLe.{u}.noTr k h) (nthPrimeR.{u}.noTr k p)
  C := nthPrimeR.{u}.C + 1000
  K := nthPrimeR.{u}.K + 100000
  len h p k := by
    have h1 := relLe.{u}.len k h
    have h2 := nthPrimeR.{u}.len k p
    rw [show relLe.{u}.C = 100 from rfl, show relLe.{u}.K = 10000 from rfl] at h1
    simp only [andF_len]
    nlinarith
  eval M tr {d} h p k hh hp hk x env hv pv kv hhv hpv hkv := by
    rw [andF_eval]
    exact and_congr
      (relLe.{u}.eval_cd M tr k h hk hh x env Fin.elim0 kv hv hkv hhv)
      (nthPrimeR.{u}.eval_cd M tr k p hk hp x env Fin.elim0 kv pv hkv hpv)

noncomputable def nthPrimeLeR.{u} : ChoraRel2.{u}
    (fun h p : ℕ => ∃ k : ℕ, k ≤ h ∧ p = nthPrime k) :=
  rel2Iff (relExists3to2.{u} nthLeAtR.{u}) (fun _ _ => Iff.rfl)

noncomputable def validForallR.{u} : ChoraRel2.{u}
    (fun c h : ℕ => ∀ p : ℕ, (Nat.Prime p ∧ p ∣ c + 1) → ∃ k : ℕ, k ≤ h ∧ p = nthPrime k) :=
  relForall3to2.{u}
    (rel3And.{u} (rel1Of3Right isPrimeR.{u}) (rel2Of3ConstMid dividesSucc2R.{u}))
    (rel2Of3ConstLeft nthPrimeLeR.{u})

noncomputable def origSeqValidR.{u} : ChoraRel2.{u}
    (fun c h : ℕ => ∃ a : List ℕ, a.length = h ∧ c = origEncode a) :=
  rel2Iff (rel2And facTwoSuccR.{u} (rel2Iff validForallR.{u} (fun c h => by
    constructor
    · intro hh p hp hd; exact hh p ⟨hp, hd⟩
    · intro hh p hphp; exact hh p hphp.1 hphp.2)))
    (fun c h => (exists_origEncode_iff c h).symm)

noncomputable abbrev origSeqValidF.{u} := origSeqValidR.{u}

noncomputable def nthSuccAtR.{u} : ChoraRel3.{u} (fun k p j : ℕ => j = k + 1 ∧ p = nthPrime j) where
  form k p j := andF (relSucc.{u}.form k j) (nthPrimeR.{u}.form j p)
  ws hk hp hj := andF_wellScoped (relSucc.{u}.ws hk hj) (nthPrimeR.{u}.ws hj hp)
  noTr k p j := andF_noTr (relSucc.{u}.noTr k j) (nthPrimeR.{u}.noTr j p)
  C := nthPrimeR.{u}.C + 1000
  K := nthPrimeR.{u}.K + 100000
  len k p j := by
    have h1 := relSucc.{u}.len k j
    have h2 := nthPrimeR.{u}.len j p
    rw [show relSucc.{u}.C = 10 from rfl, show relSucc.{u}.K = 300 from rfl] at h1
    simp only [andF_len]
    nlinarith
  eval M tr {d} k p j hk hp hj x env kv pv jv hkv hpv hjv := by
    rw [andF_eval]
    exact and_congr
      (relSucc.{u}.eval_cd M tr k j hk hj x env Fin.elim0 kv jv hkv hjv)
      (nthPrimeR.{u}.eval_cd M tr j p hj hp x env Fin.elim0 jv pv hjv hpv)

noncomputable def nthSuccR.{u} : ChoraRel2.{u} (fun k p : ℕ => p = nthPrime (k + 1)) :=
  rel2Iff (relExists3to2.{u} nthSuccAtR.{u}) (fun k p => by
    constructor
    · rintro ⟨j, hj, hp⟩; rw [← hj, hp]
    · intro hp; exact ⟨k + 1, rfl, hp⟩)

noncomputable def powThreeAtR.{u} : ChoraRel3.{u} (fun x p b : ℕ => p = b ^ x ∧ b = 3) where
  form x p b := andF (powR.{u}.form b x p) ((relConst.{u} 3).form b)
  ws hx hp hb := andF_wellScoped (powR.{u}.ws hb hx hp) ((relConst.{u} 3).ws hb)
  noTr x p b := andF_noTr (powR.{u}.noTr b x p) ((relConst.{u} 3).noTr b)
  C := 10000000100
  K := 1100000000000
  len x p b := by
    have h1 := powR.{u}.len b x p
    have h2 := (relConst.{u} 3).len b
    rw [show powR.{u}.C = 10000000000 from rfl, show powR.{u}.K = 1000000000000 from rfl] at h1
    rw [show (relConst.{u} 3).C = 10 from rfl, show (relConst.{u} 3).K = 1400 from rfl] at h2
    simp only [andF_len]
    omega
  eval M tr {d} x p b hx hp hb a env xv pv bv hxv hpv hbv := by
    rw [andF_eval]
    exact and_congr
      (powR.{u}.eval_cd M tr b x p hb hx hp a env Fin.elim0 bv xv pv hbv hxv hpv)
      ((relConst.{u} 3).eval_cd M tr b hb a env Fin.elim0 bv hbv)

noncomputable def threePowR.{u} : ChoraRel2.{u} (fun x p : ℕ => p = 3 ^ x) :=
  rel2Iff (relExists3to2.{u} powThreeAtR.{u}) (fun x p => by
    constructor
    · rintro ⟨b, hp, hb⟩; rw [hb] at hp; exact hp
    · intro hp; exact ⟨3, hp, rfl⟩)

noncomputable def doubleAtR.{u} : ChoraRel3.{u} (fun p m b : ℕ => b * p = m ∧ b = 2) where
  form p m b := andF (relMul.{u}.form b p m) ((relConst.{u} 2).form b)
  ws hp hm hb := andF_wellScoped (relMul.{u}.ws hb hp hm) ((relConst.{u} 2).ws hb)
  noTr p m b := andF_noTr (relMul.{u}.noTr b p m) ((relConst.{u} 2).noTr b)
  C := 510
  K := 60000
  len p m b := by
    have h1 := relMul.{u}.len b p m
    have h2 := (relConst.{u} 2).len b
    rw [show relMul.{u}.C = 500 from rfl, show relMul.{u}.K = 50000 from rfl] at h1
    rw [show (relConst.{u} 2).C = 10 from rfl, show (relConst.{u} 2).K = 1000 from rfl] at h2
    simp only [andF_len]
    omega
  eval M tr {d} p m b hp hm hb a env pv mv bv hpv hmv hbv := by
    rw [andF_eval]
    exact and_congr
      (relMul.{u}.eval_cd M tr b p m hb hp hm a env Fin.elim0 bv pv mv hbv hpv hmv)
      ((relConst.{u} 2).eval_cd M tr b hb a env Fin.elim0 bv hbv)

noncomputable def doubleR.{u} : ChoraRel2.{u} (fun p m : ℕ => m = 2 * p) :=
  rel2Iff (relExists3to2.{u} doubleAtR.{u}) (fun p m => by
    constructor
    · rintro ⟨b, hm, hb⟩; rw [hb] at hm; exact hm.symm
    · intro hm; exact ⟨2, hm.symm, rfl⟩)
