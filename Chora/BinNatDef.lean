/-
Copyright (c) 2026 Project Chora. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Project Chora
-/
module

public import Chora.ArithBootstrap
public import Chora.LNGNAstCode
public import Mathlib.Data.Nat.Digits.Lemmas
public import Mathlib.Data.Nat.Log

/-!
# Binary natural-number constants with linear Chora formulas

`binNatF n t` is an `O(log n)` formula naming the embedded natural number `n`.
The recursion works on the little-endian binary digits of `n`; recursive calls
only propagate the fixed short terms `var 0` and `var 1`, while the parameter
`t` occurs at the outer boundary.  Consequently the formula length is linear in
the bit length, not quadratic.
-/

set_option linter.style.longLine false
set_option linter.unusedSimpArgs false
set_option linter.style.multiGoal false
@[expose] public section

universe u

/-- The little-endian binary digits of a natural number, as Boolean bits. -/
def natBits (n : ℕ) : List Bool :=
  (Nat.digits 2 n).map (· == 1)

/-- Value of a little-endian Boolean bit list. -/
def bitsVal : List Bool → ℕ
  | [] => 0
  | b :: bs => (if b then 1 else 0) + 2 * bitsVal bs

/-- Chora formula for the value of a little-endian Boolean bit list. -/
def binNatFromBits : List Bool → ChoraTerm → ChoraFormula
  | [], t => zeroF t
  | false :: bs, t =>
      existsF (andF (binNatFromBits bs (var 0))
        (addF (var 0) (var 0) (liftTerm 1 t)))
  | true :: bs, t =>
      existsF (existsF
        (andF (binNatFromBits bs (var 1))
          (andF (addF (var 1) (var 1) (var 0))
            (succF (var 0) (liftTerm 2 t)))))

/-- Chora formula naming the embedded natural number `n` in the term `t`. -/
def binNatF (n : ℕ) (t : ChoraTerm) : ChoraFormula :=
  binNatFromBits (natBits n) t

private theorem bitsVal_map_eq_ofDigits :
    ∀ (l : List ℕ), (∀ x ∈ l, x = 0 ∨ x = 1) →
      bitsVal (l.map (· == 1)) = Nat.ofDigits 2 l
  | [], _ => rfl
  | x :: xs, h => by
      have hx : x = 0 ∨ x = 1 := h x (by simp)
      have hxs : ∀ y ∈ xs, y = 0 ∨ y = 1 := fun y hy => h y (by simp [hy])
      have ih := bitsVal_map_eq_ofDigits xs hxs
      rcases hx with rfl | rfl <;> simp [bitsVal, ih, Nat.ofDigits]

/-- The Boolean digits of `n` evaluate back to `n`. -/
theorem bitsVal_natBits (n : ℕ) : bitsVal (natBits n) = n := by
  unfold natBits
  rw [bitsVal_map_eq_ofDigits (Nat.digits 2 n)]
  · exact Nat.ofDigits_digits 2 n
  · intro x hx
    have hxlt := Nat.digits_lt_base (b := 2) (m := n) (d := x) (by norm_num) hx
    omega

/-- The number of binary digits is at most `Nat.log 2 n + 1`. -/
theorem natBits_length_le (n : ℕ) : (natBits n).length ≤ Nat.log 2 n + 1 := by
  unfold natBits
  rw [List.length_map]
  by_cases hn : n = 0
  · subst n
    simp [Nat.digits, Nat.log]
  · rw [Nat.length_digits 2 n (by norm_num) hn]

private theorem binNatFromBits_wellScoped :
    ∀ (bs : List Bool) {d cd : ℕ} {t : ChoraTerm},
      WellScopedChoraTerm d t = true →
        WellScopedChora d cd (binNatFromBits bs t) = true
  | [], d, cd, t, ht => zeroF_wellScoped ht
  | false :: bs, d, cd, t, ht => by
      unfold binNatFromBits
      apply existsF_wellScoped
      apply andF_wellScoped
      · exact binNatFromBits_wellScoped bs
          (wellScoped_var (d := d + 1) (by omega))
      · exact addF_wellScoped
          (wellScoped_var (d := d + 1) (by omega))
          (wellScoped_var (d := d + 1) (by omega))
          (wellScoped_liftTerm 1 ht)
  | true :: bs, d, cd, t, ht => by
      unfold binNatFromBits
      apply existsF_wellScoped
      apply existsF_wellScoped
      apply andF_wellScoped
      · exact binNatFromBits_wellScoped bs
          (wellScoped_var (d := d + 2) (k := 1) (by omega))
      apply andF_wellScoped
      · exact addF_wellScoped
          (wellScoped_var (d := d + 2) (k := 1) (by omega))
          (wellScoped_var (d := d + 2) (k := 1) (by omega))
          (wellScoped_var (d := d + 2) (by omega))
      · exact succF_wellScoped
          (wellScoped_var (d := d + 2) (by omega))
          (wellScoped_liftTerm 2 ht)

/-- The binary constant formula is well-scoped at every class depth. -/
theorem binNatF_wellScoped {d cd : ℕ} {n : ℕ} {t : ChoraTerm}
    (ht : WellScopedChoraTerm d t = true) :
    WellScopedChora d cd (binNatF n t) = true :=
  binNatFromBits_wellScoped (natBits n) ht

private theorem binNatFromBits_noTr (bs : List Bool) (t : ChoraTerm) :
    noTr (binNatFromBits bs t) = true := by
  induction bs generalizing t with
  | nil => exact zeroF_noTr t
  | cons b bs ih =>
      cases b
      · simp [binNatFromBits, existsF, andF, noTr, ih (var 0), addF_noTr]
      · simp [binNatFromBits, existsF, andF, noTr, ih (var 1), addF_noTr, succF_noTr]

/-- The binary constant formula contains no truth atoms. -/
theorem binNatF_noTr (n : ℕ) (t : ChoraTerm) : noTr (binNatF n t) = true :=
  binNatFromBits_noTr (natBits n) t

private theorem binNatFromBits_len_le (bs : List Bool) (t : ChoraTerm) :
    (binNatFromBits bs t).len ≤
      40000 * bs.length + 400 * (encodeChoraTerm t).length + 50000 := by
  induction bs generalizing t with
  | nil =>
      have h := zeroF_len_le t
      have ht := one_le_encodeChoraTerm_len t
      simp only [binNatFromBits, List.length_nil]
      omega
  | cons b bs ih =>
      cases b
      · have hchild := ih (var 0)
        have hadd := addF_len_le (var 0) (var 0) (liftTerm 1 t)
        have hv := var_len 0
        have hl := liftTerm_len_le 1 t
        simp only [binNatFromBits, existsF_len, andF_len, List.length_cons]
        rw [hv] at hchild hadd
        omega
      · have hchild := ih (var 1)
        have hadd := addF_len_le (var 1) (var 1) (var 0)
        have hsucc := succF_len_le (var 0) (liftTerm 2 t)
        have hv0 := var_len 0
        have hv1 := var_len 1
        have hl := liftTerm_len_le 2 t
        simp only [binNatFromBits, existsF_len, andF_len, List.length_cons]
        rw [hv1] at hchild
        rw [hv0, hv1] at hadd
        rw [hv0] at hsucc
        omega

/-- Explicit linear length bound for the binary constant formula. -/
theorem binNatF_len_le (n : ℕ) (t : ChoraTerm) :
    (binNatF n t).len ≤
      40000 * (natBits n).length + 400 * (encodeChoraTerm t).length + 50000 :=
  binNatFromBits_len_le (natBits n) t

private theorem binNat_linear_le_pow (k : ℕ) (hk : 26 ≤ k) :
    50000 * (k + 1) ≤ 2 ^ (k - 3) := by
  induction k, hk using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
      have hstep : (k + 1) - 3 = (k - 3) + 1 := by omega
      rw [hstep, pow_succ]
      calc
        50000 * (k + 1 + 1) ≤ 2 * (50000 * (k + 1)) := by omega
        _ ≤ 2 * 2 ^ (k - 3) := Nat.mul_le_mul_left 2 ih
        _ = 2 ^ (k - 3) * 2 := by omega

/-- For `n ≥ 10 ^ 10`, the constant formula fits in one eighth of `n`. -/
theorem binNatF_len_le_div_eight {n : ℕ} (hn : 10 ^ 10 ≤ n) {t : ChoraTerm}
    (ht : (encodeChoraTerm t).length ≤ 10) :
    (binNatF n t).len ≤ n / 8 := by
  have hpow33 : (2 : ℕ) ^ 33 < 10 ^ 10 := by norm_num
  have hpow33le : (2 : ℕ) ^ 33 ≤ n := by omega
  have hlog : 33 ≤ Nat.log 2 n := Nat.le_log_of_pow_le (by norm_num) hpow33le
  have hbits := natBits_length_le n
  have hlen := binNatF_len_le n t
  have hk := binNat_linear_le_pow (Nat.log 2 n) (by omega)
  have hpowlog : (2 : ℕ) ^ Nat.log 2 n ≤ n :=
    Nat.pow_log_le_self 2 (by omega)
  have hmul : (2 : ℕ) ^ (Nat.log 2 n - 3) * 8 = (2 : ℕ) ^ Nat.log 2 n := by
    rw [show (8 : ℕ) = 2 ^ 3 by norm_num, ← pow_add]
    congr 1
    omega
  have hdiv : 2 ^ (Nat.log 2 n - 3) ≤ n / 8 := by
    rw [Nat.le_div_iff_mul_le (by norm_num : 0 < 8)]
    rw [hmul]
    exact hpowlog
  have hmain : 40000 * (natBits n).length + 400 * (encodeChoraTerm t).length + 50000 ≤
      2 ^ (Nat.log 2 n - 3) := by
    have hbits' : 40000 * (natBits n).length ≤ 40000 * (Nat.log 2 n + 1) := by
      exact Nat.mul_le_mul_left 40000 hbits
    have hlt := hk
    omega
  exact le_trans hlen (le_trans hmain hdiv)

private theorem choraEvalWith_cEnv_agree_local (M : UniverseModel.{u})
    (trPred : HigherObj M.Carrier → HigherObj M.Carrier → Prop)
    {d cd₁ cd₂ : ℕ} (hcd : cd₁ ≤ cd₂) (φ : ChoraFormula)
    (h₁ : WellScopedChora d cd₁ φ = true)
    (h₂ : WellScopedChora d cd₂ φ = true)
    (a : HigherObj M.Carrier) (env : Fin d → HigherObj M.Carrier)
    (cEnv₁ : Fin cd₁ → MetaClass M.Carrier)
    (cEnv₂ : Fin cd₂ → MetaClass M.Carrier)
    (hagree : ∀ i : Fin cd₁, cEnv₂ (Fin.castLE hcd i) = cEnv₁ i) :
    ChoraEvalWith M trPred φ h₁ a env cEnv₁ ↔
      ChoraEvalWith M trPred φ h₂ a env cEnv₂ := by
  induction φ generalizing d cd₁ cd₂ with
  | e t₁ t₂ | m t₁ t₂ | u t₁ t₂ | h t₁ t₂ | tr t₁ t₂ =>
      have hh₁ := (Bool.and_eq_true _ _).mp h₁
      have hh₂ := (Bool.and_eq_true _ _).mp h₂
      simp only [ChoraEvalWith]
  | cMem i t =>
      have hh₁ := (Bool.and_eq_true _ _).mp h₁
      have hh₂ := (Bool.and_eq_true _ _).mp h₂
      simp only [ChoraEvalWith]
      let i₁ : Fin cd₁ := ⟨i.toNat, of_decide_eq_true hh₁.1⟩
      let i₂ : Fin cd₂ := ⟨i.toNat, of_decide_eq_true hh₂.1⟩
      have hicast : Fin.castLE hcd i₁ = i₂ := by
        apply Fin.ext
        rfl
      rw [← hagree i₁, hicast]
  | n φ ih =>
      simp only [ChoraEvalWith]
      exact not_congr (ih (hcd := hcd) (h₁ := h₁) (h₂ := h₂)
        (env := env) (cEnv₁ := cEnv₁) (cEnv₂ := cEnv₂) (hagree := hagree))
  | c φ ψ ihφ ihψ =>
      have hh₁ := (Bool.and_eq_true _ _).mp h₁
      have hh₂ := (Bool.and_eq_true _ _).mp h₂
      simp only [ChoraEvalWith]
      exact and_congr
        (ihφ (hcd := hcd) (h₁ := hh₁.1) (h₂ := hh₂.1) (env := env)
          (cEnv₁ := cEnv₁) (cEnv₂ := cEnv₂) (hagree := hagree))
        (ihψ (hcd := hcd) (h₁ := hh₁.2) (h₂ := hh₂.2) (env := env)
          (cEnv₁ := cEnv₁) (cEnv₂ := cEnv₂) (hagree := hagree))
  | q φ ih =>
      simp only [ChoraEvalWith]
      exact exists_congr (fun y =>
        ih (hcd := hcd) (h₁ := h₁) (h₂ := h₂)
          (env := choraPushEnv y env) (cEnv₁ := cEnv₁) (cEnv₂ := cEnv₂)
          (hagree := hagree))
  | qClass φ ih =>
      simp only [ChoraEvalWith]
      refine exists_congr (fun S => ?_)
      have hpush : ∀ i : Fin (cd₁ + 1),
          choraPushEnv S cEnv₂ (Fin.castLE (Nat.succ_le_succ hcd) i) =
            choraPushEnv S cEnv₁ i := by
        intro i
        refine Fin.cases ?_ ?_ i
        · rfl
        · intro j
          simpa [choraPushEnv, Fin.castLE] using hagree j
      exact ih (hcd := Nat.succ_le_succ hcd) (h₁ := h₁) (h₂ := h₂)
        (env := env) (cEnv₁ := choraPushEnv S cEnv₁) (cEnv₂ := choraPushEnv S cEnv₂)
        (hagree := hpush)

private theorem choraEvalWith_cd_drop_local (M : UniverseModel.{u})
    (trPred : HigherObj M.Carrier → HigherObj M.Carrier → Prop)
    {d cd : ℕ} (φ : ChoraFormula)
    (h0 : WellScopedChora d 0 φ = true) (h : WellScopedChora d cd φ = true)
    (a : HigherObj M.Carrier) (env : Fin d → HigherObj M.Carrier)
    (cEnv : Fin cd → MetaClass M.Carrier) :
    ChoraEvalWith M trPred φ h a env cEnv ↔
      ChoraEvalWith M trPred φ h0 a env Fin.elim0 := by
  exact (choraEvalWith_cEnv_agree_local M trPred (Nat.zero_le cd) φ h0 h a env
    Fin.elim0 cEnv (fun i => Fin.elim0 i)).symm

private theorem binNatFromBits_eval (M : UniverseModel.{u})
    (trPred : HigherObj M.Carrier → HigherObj M.Carrier → Prop) :
    ∀ (bs : List Bool) {d : ℕ} (t : ChoraTerm)
      (ht : WellScopedChoraTerm d t = true)
      (h : WellScopedChora d 0 (binNatFromBits bs t) = true)
      (x : HigherObj M.Carrier) (env : Fin d → HigherObj M.Carrier)
      (cEnv : Fin 0 → MetaClass M.Carrier),
      ChoraEvalWith M trPred (binNatFromBits bs t) h x env cEnv ↔
        ChoraEvalTerm M t ht x env = baseObj M (M.natEmbed (bitsVal bs)) := by
  intro bs
  induction bs with
  | nil =>
      intro d t ht h x env cEnv
      exact zeroF_eval M trPred t h ht x env cEnv
  | cons b bs ih =>
      intro d t ht h x env cEnv
      cases b
      · have hExp : WellScopedChora d 0
            (binNatFromBits (false :: bs) t) = true := h
        unfold binNatFromBits at hExp
        change ChoraEvalWith M trPred
          (existsF (andF (binNatFromBits bs (var 0))
            (addF (var 0) (var 0) (liftTerm 1 t)))) hExp x env cEnv ↔
          ChoraEvalTerm M t ht x env = baseObj M (M.natEmbed (bitsVal (false :: bs)))
        have hBody : WellScopedChora (d + 1) 0
            (andF (binNatFromBits bs (var 0))
              (addF (var 0) (var 0) (liftTerm 1 t))) = true := hExp
        have hChild : WellScopedChora (d + 1) 0
            (binNatFromBits bs (var 0)) = true := wf_andF_left hBody
        have hAdd : WellScopedChora (d + 1) 0
            (addF (var 0) (var 0) (liftTerm 1 t)) = true := wf_andF_right hBody
        rw [existsF_eval_canon M trPred _ hExp hBody]
        constructor
        · rintro ⟨y, hy⟩
          rw [andF_eval M trPred] at hy
          rcases hy with ⟨hyChild, hyAdd⟩
          have hchildEval := (ih (d := d + 1) (t := var 0)
            (ht := wellScoped_var (d := d + 1) (by omega))
            (h := hChild) x (choraPushEnv y env) cEnv).1 hyChild
          have hyVal : y = baseObj M (M.natEmbed (bitsVal bs)) := by
            simpa only [choraEvalTerm_var_zero] using hchildEval
          have hadd := (addF_eval_auto M trPred (var 0) (var 0) (liftTerm 1 t)
            hAdd x (choraPushEnv y env) cEnv).1 hyAdd
          rcases hadd with ⟨m, n, p, hm, hn, hp, hsum⟩
          simp only [choraEvalTerm_var_zero] at hm hn
          simp only [choraEvalTerm_liftTerm_succ, choraEvalTerm_liftTerm_zero_auto,
            choraEvalTerm_proof_irrel M d t _ ht] at hp
          have hmEq : m = bitsVal bs := by
            have hm' : y = baseObj M (M.natEmbed m) := by simpa using hm
            rw [hyVal] at hm'
            exact (M.natEmbed_inj (baseObj_injective M hm')).symm
          have hnEq : n = bitsVal bs := by
            have hn' : y = baseObj M (M.natEmbed n) := by simpa using hn
            rw [hyVal] at hn'
            exact (M.natEmbed_inj (baseObj_injective M hn')).symm
          have hpVal : p = bitsVal (false :: bs) := by
            simp [bitsVal]
            omega
          rw [hp, hpVal]
        · intro htEq
          refine ⟨baseObj M (M.natEmbed (bitsVal bs)), ?_⟩
          rw [andF_eval M trPred]
          constructor
          · exact (ih (d := d + 1) (t := var 0)
              (ht := wellScoped_var (d := d + 1) (by omega))
              (h := hChild) x (choraPushEnv (baseObj M (M.natEmbed (bitsVal bs))) env)
              cEnv).2 (by simp [choraEvalTerm_var_zero])
          · apply (addF_eval_auto M trPred (var 0) (var 0) (liftTerm 1 t)
              hAdd x (choraPushEnv (baseObj M (M.natEmbed (bitsVal bs))) env) cEnv).2
            refine ⟨bitsVal bs, bitsVal bs, 2 * bitsVal bs, ?_, ?_, ?_, by omega⟩
            · simp [choraEvalTerm_var_zero]
            · simp [choraEvalTerm_var_zero]
            · simp only [choraEvalTerm_liftTerm_succ, choraEvalTerm_liftTerm_zero_auto,
                choraEvalTerm_proof_irrel M d t _ ht]
              simpa [bitsVal] using htEq
      · have hExp : WellScopedChora d 0
            (binNatFromBits (true :: bs) t) = true := h
        unfold binNatFromBits at hExp
        change ChoraEvalWith M trPred
          (existsF (existsF
            (andF (binNatFromBits bs (var 1))
              (andF (addF (var 1) (var 1) (var 0))
                (succF (var 0) (liftTerm 2 t)))))) hExp x env cEnv ↔
          ChoraEvalTerm M t ht x env = baseObj M (M.natEmbed (bitsVal (true :: bs)))
        have hE1 : WellScopedChora (d + 1) 0
            (existsF (andF (binNatFromBits bs (var 1))
              (andF (addF (var 1) (var 1) (var 0))
                (succF (var 0) (liftTerm 2 t))))) = true := wf_existsF_body hExp
        have hBody : WellScopedChora (d + 2) 0
            (andF (binNatFromBits bs (var 1))
              (andF (addF (var 1) (var 1) (var 0))
                (succF (var 0) (liftTerm 2 t)))) = true := wf_existsF_body hE1
        have hChild : WellScopedChora (d + 2) 0
            (binNatFromBits bs (var 1)) = true := wf_andF_left hBody
        have hRest : WellScopedChora (d + 2) 0
            (andF (addF (var 1) (var 1) (var 0))
              (succF (var 0) (liftTerm 2 t))) = true := wf_andF_right hBody
        have hAdd : WellScopedChora (d + 2) 0
            (addF (var 1) (var 1) (var 0)) = true := wf_andF_left hRest
        have hSucc : WellScopedChora (d + 2) 0
            (succF (var 0) (liftTerm 2 t)) = true := wf_andF_right hRest
        rw [existsF_eval_canon M trPred _ hExp hE1]
        constructor
        · rintro ⟨y, hy⟩
          rw [existsF_eval_canon M trPred _ hE1 hBody] at hy
          rcases hy with ⟨z, hz⟩
          rw [andF_eval M trPred] at hz
          rcases hz with ⟨hzChild, hzRest⟩
          rw [andF_eval M trPred] at hzRest
          rcases hzRest with ⟨hzAdd, hzSucc⟩
          have hchildEval := (ih (d := d + 2) (t := var 1)
            (ht := wellScoped_var (d := d + 2) (k := 1) (by omega))
            (h := hChild) x (choraPushEnv z (choraPushEnv y env)) cEnv).1 hzChild
          have hyVal : y = baseObj M (M.natEmbed (bitsVal bs)) := by
            simpa only [choraEvalTerm_var_succ_auto, choraEvalTerm_var_zero] using hchildEval
          have hadd := (addF_eval_auto M trPred (var 1) (var 1) (var 0)
            hAdd x (choraPushEnv z (choraPushEnv y env)) cEnv).1 hzAdd
          rcases hadd with ⟨m, n, p, hm, hn, hp, hsum⟩
          simp only [choraEvalTerm_var_succ_auto, choraEvalTerm_var_zero] at hm hn
          have hmEq : m = bitsVal bs := by
            have hm' : y = baseObj M (M.natEmbed m) := by simpa using hm
            rw [hyVal] at hm'
            exact (M.natEmbed_inj (baseObj_injective M hm')).symm
          have hnEq : n = bitsVal bs := by
            have hn' : y = baseObj M (M.natEmbed n) := by simpa using hn
            rw [hyVal] at hn'
            exact (M.natEmbed_inj (baseObj_injective M hn')).symm
          have hsuccVal := (succF_eval_nat_left M trPred (var 0) (liftTerm 2 t)
            hSucc (wellScoped_var (d := d + 2) (by omega))
            (wellScoped_liftTerm 2 ht) x (choraPushEnv z (choraPushEnv y env))
            cEnv p hp).1 hzSucc
          simp only [choraEvalTerm_liftTerm_succ, choraEvalTerm_liftTerm_zero_auto,
            choraEvalTerm_proof_irrel M d t _ ht] at hsuccVal
          have hpVal : p + 1 = bitsVal (true :: bs) := by
            simp [bitsVal]
            omega
          rw [hsuccVal, hpVal]
        · intro htEq
          refine ⟨baseObj M (M.natEmbed (bitsVal bs)), ?_⟩
          rw [existsF_eval_canon M trPred _ hE1 hBody]
          refine ⟨baseObj M (M.natEmbed (2 * bitsVal bs)), ?_⟩
          rw [andF_eval M trPred, andF_eval M trPred]
          have hbval : bitsVal (true :: bs) = 2 * bitsVal bs + 1 := by
            simp [bitsVal]
            omega
          have htEq' : ChoraEvalTerm M t ht x env =
              baseObj M (M.natEmbed (2 * bitsVal bs + 1)) := by
            simpa only [hbval] using htEq
          constructor
          · exact (ih (d := d + 2) (t := var 1)
              (ht := wellScoped_var (d := d + 2) (k := 1) (by omega))
              (h := hChild) x
              (choraPushEnv (baseObj M (M.natEmbed (2 * bitsVal bs)))
                (choraPushEnv (baseObj M (M.natEmbed (bitsVal bs))) env)) cEnv).2
              (by simp [choraEvalTerm_var_succ_auto, choraEvalTerm_var_zero])
          constructor
          · apply (addF_eval_auto M trPred (var 1) (var 1) (var 0)
              hAdd x
              (choraPushEnv (baseObj M (M.natEmbed (2 * bitsVal bs)))
                (choraPushEnv (baseObj M (M.natEmbed (bitsVal bs))) env)) cEnv).2
            refine ⟨bitsVal bs, bitsVal bs, 2 * bitsVal bs, ?_, ?_, ?_, by omega⟩
            · simp [choraEvalTerm_var_succ_auto, choraEvalTerm_var_zero]
            · simp [choraEvalTerm_var_succ_auto, choraEvalTerm_var_zero]
            · simp [choraEvalTerm_var_zero]
          · apply (succF_eval_nat_left M trPred (var 0) (liftTerm 2 t)
              hSucc (wellScoped_var (d := d + 2) (by omega))
              (wellScoped_liftTerm 2 ht) x
              (choraPushEnv (baseObj M (M.natEmbed (2 * bitsVal bs)))
                (choraPushEnv (baseObj M (M.natEmbed (bitsVal bs))) env)) cEnv
              (2 * bitsVal bs) (by simp [choraEvalTerm_var_zero])).2
            simp only [choraEvalTerm_liftTerm_succ, choraEvalTerm_liftTerm_zero_auto,
              choraEvalTerm_proof_irrel M d t _ ht]
            exact htEq'

/-- Exact evaluation of the binary constant formula at any class depth. -/
theorem binNatF_eval (M : UniverseModel.{u})
    (trPred : HigherObj M.Carrier → HigherObj M.Carrier → Prop)
    {d cd : ℕ} (n : ℕ) (t : ChoraTerm)
    (ht : WellScopedChoraTerm d t = true)
    (h : WellScopedChora d cd (binNatF n t) = true)
    (a : HigherObj M.Carrier) (env : Fin d → HigherObj M.Carrier)
    (cEnv : Fin cd → MetaClass M.Carrier) :
    ChoraEvalWith M trPred (binNatF n t) h a env cEnv ↔
      ChoraEvalTerm M t ht a env = baseObj M (M.natEmbed n) := by
  have h0 : WellScopedChora d 0 (binNatF n t) = true := binNatF_wellScoped ht
  rw [choraEvalWith_cd_drop_local M trPred (binNatF n t) h0 h a env cEnv]
  have hInt := binNatFromBits_eval M trPred (natBits n) (d := d) t ht
    (h := h0) a env Fin.elim0
  simpa only [binNatF, bitsVal_natBits] using hInt
