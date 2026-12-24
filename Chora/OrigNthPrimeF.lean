/-
Copyright (c) 2026 Project Chora. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Project Chora
-/
module

public import Chora.OrigArithPadicF
public import Chora.OrigSymbolCode

/-!
# The `n`-th prime relation

The successor relation on prime codes is iterated through `MinClos012`, the
uniform minimal-closure combinator.  Its induction principle is proved once
against `Nat.nth` and then exported as a universe-polymorphic relation.
-/
set_option linter.style.longLine false
set_option linter.unusedSimpArgs false
set_option linter.style.multiGoal false
set_option linter.style.numericProjections false
set_option linter.longDeclaration false
@[expose] public section

def NextPrime (q q' : ℕ) : Prop :=
  Nat.Prime q' ∧ q < q' ∧ ∀ r : ℕ, q < r → r < q' → ¬ Nat.Prime r

theorem nextPrime_nthPrime_iff (k q : ℕ) :
    NextPrime (nthPrime k) q ↔ q = nthPrime (k + 1) := by
  have hpinf : (Set.ofPred Nat.Prime).Infinite := Nat.infinite_setOfPred_prime
  constructor
  · rintro ⟨hq, hlt, hno⟩
    have hle : nthPrime (k + 1) ≤ q := by
      change Nat.nth Nat.Prime (k + 1) ≤ q
      rw [Nat.nth_add_one_le_iff hpinf hq]
      exact hlt
    by_contra hne
    have hlt' : nthPrime (k + 1) < q := lt_of_le_of_ne hle (Ne.symm hne)
    exact hno (nthPrime (k + 1)) (nthPrime_strictMono (Nat.lt_succ_self k)) hlt'
      (nthPrime_prime (k + 1))
  · intro hq
    subst hq
    refine ⟨nthPrime_prime (k + 1), nthPrime_strictMono (Nat.lt_succ_self k), ?_⟩
    intro r hr hlt hrp
    have hle := (Nat.nth_add_one_le_iff hpinf hrp).2 hr
    have hle' : nthPrime (k + 1) ≤ r := by simpa [nthPrime] using hle
    omega

def Step1 (u w : ℕ) : Prop :=
  ∃ j q q' j1 : ℕ, Nat.pair j q = u ∧ Nat.pair j1 q' = w ∧ j1 = j + 1 ∧ NextPrime q q'

abbrev step1F (u w : ChoraTerm) : ChoraFormula :=
  relExNatF (relExNatF (relExNatF (relExNatF
    (andF (natPairF (var 3) (var 2) (liftTerm 4 u))
      (andF (natPairF (var 0) (var 1) (liftTerm 4 w))
        (andF (relSucc.{0}.form (var 3) (var 0))
          (nextPrimeR.{0}.form (var 2) (var 1))))))))

theorem step1F_wellScoped {d : ℕ} {u w : ChoraTerm}
    (hu : WellScopedChoraTerm d u = true) (hw : WellScopedChoraTerm d w = true) :
    WellScopedChora d 0 (step1F u w) = true := by
  unfold step1F
  apply relExNatF_wellScoped; apply relExNatF_wellScoped
  apply relExNatF_wellScoped; apply relExNatF_wellScoped
  apply andF_wellScoped
  · exact natPairF_wellScoped (wellScoped_var (d := d + 4) (by omega))
      (wellScoped_var (d := d + 4) (by omega)) (wellScoped_liftTerm 4 hu)
  apply andF_wellScoped
  · exact natPairF_wellScoped (wellScoped_var (d := d + 4) (by omega))
      (wellScoped_var (d := d + 4) (by omega)) (wellScoped_liftTerm 4 hw)
  apply andF_wellScoped
  · exact relSucc.{0}.ws (wellScoped_var (d := d + 4) (by omega))
      (wellScoped_var (d := d + 4) (by omega))
  · exact nextPrimeR.{0}.ws (wellScoped_var (d := d + 4) (by omega))
      (wellScoped_var (d := d + 4) (by omega))

theorem step1F_noTr (u w : ChoraTerm) : noTr (step1F u w) = true := by
  unfold step1F
  simp [relExNatF, existsF, andF, noTr, stdNatF_noTr, natPairF_noTr, relSucc.{0}.noTr,
    nextPrimeR.{0}.noTr]

theorem step1F_len_le (u w : ChoraTerm) :
    (step1F u w).len ≤ 1000000000000 *
      ((encodeChoraTerm u).length + (encodeChoraTerm w).length) +
      1000000000000000 := by
  have hN := nextPrimeR.len (var 2) (var 1)
  have hS := relSucc.len (var 3) (var 0)
  rw [show nextPrimeR.C = 1133100 from rfl, show nextPrimeR.K = 113810000 from rfl] at hN
  rw [show relSucc.C = 10 from rfl, show relSucc.K = 300 from rfl] at hS
  have hn1 := natPairF_len_le (var 3) (var 2) (liftTerm 4 u)
  have hn2 := natPairF_len_le (var 0) (var 1) (liftTerm 4 w)
  have hlu := liftTerm_len_le 4 u
  have hlw := liftTerm_len_le 4 w
  have hz0 := var_len 0
  have hz1 := var_len 1
  have hz2 := var_len 2
  have hz3 := var_len 3
  have h1 := relExNatF_len_le (andF (natPairF (var 3) (var 2) (liftTerm 4 u))
    (andF (natPairF (var 0) (var 1) (liftTerm 4 w))
      (andF (relSucc.form (var 3) (var 0)) (nextPrimeR.form (var 2) (var 1)))))
  have h2 := relExNatF_len_le (relExNatF (andF (natPairF (var 3) (var 2) (liftTerm 4 u))
    (andF (natPairF (var 0) (var 1) (liftTerm 4 w))
      (andF (relSucc.form (var 3) (var 0)) (nextPrimeR.form (var 2) (var 1))))))
  have h3 := relExNatF_len_le (relExNatF (relExNatF
    (andF (natPairF (var 3) (var 2) (liftTerm 4 u))
      (andF (natPairF (var 0) (var 1) (liftTerm 4 w))
        (andF (relSucc.form (var 3) (var 0)) (nextPrimeR.form (var 2) (var 1)))))))
  have h4 := relExNatF_len_le (relExNatF (relExNatF (relExNatF
    (andF (natPairF (var 3) (var 2) (liftTerm 4 u))
      (andF (natPairF (var 0) (var 1) (liftTerm 4 w))
        (andF (relSucc.form (var 3) (var 0)) (nextPrimeR.form (var 2) (var 1))))))))
  have hbody := andF_len (natPairF (var 3) (var 2) (liftTerm 4 u))
    (andF (natPairF (var 0) (var 1) (liftTerm 4 w))
      (andF (relSucc.form (var 3) (var 0)) (nextPrimeR.form (var 2) (var 1))))
  have hb2 := andF_len (natPairF (var 0) (var 1) (liftTerm 4 w))
    (andF (relSucc.form (var 3) (var 0)) (nextPrimeR.form (var 2) (var 1)))
  have hb3 := andF_len (relSucc.form (var 3) (var 0)) (nextPrimeR.form (var 2) (var 1))
  have h1' := h1
  rw [hbody, hb2, hb3] at h1'
  unfold step1F
  nlinarith

def step1R.{u} : ChoraRel2.{u} Step1 where
  form := step1F
  ws hu hw := step1F_wellScoped hu hw
  noTr u w := step1F_noTr u w
  C := 1000000000000
  K := 1000000000000000
  len := step1F_len_le
  eval := by
    intro M tr d u w hu hw x env uv wv huv hwv
    let F : ChoraFormula := relExNatF (relExNatF (relExNatF (relExNatF
      (andF (natPairF (var 3) (var 2) (liftTerm 4 u))
        (andF (natPairF (var 0) (var 1) (liftTerm 4 w))
          (andF (relSucc.{0}.form (var 3) (var 0))
            (nextPrimeR.{0}.form (var 2) (var 1))))))))
    have hF : WellScopedChora d 0 F = true := by
      simpa [step1F, F] using step1F_wellScoped hu hw
    change ChoraEvalWith M tr F _ x env Fin.elim0 ↔ Step1 uv wv
    rw [choraEvalWith_proof_irrel M tr F _ hF x env Fin.elim0]
    dsimp only [F] at hF ⊢
    rw [relExNatF_eval_auto M tr _ hF x env Fin.elim0]
    constructor
    · rintro ⟨j, hj⟩
      rw [relExNatF_eval_auto M tr _ (relExNatFBodyWS hF) x
        (choraPushEnv (baseObj M (M.natEmbed j)) env) Fin.elim0] at hj
      rcases hj with ⟨q, hq⟩
      rw [relExNatF_eval_auto M tr _ (relExNatFBodyWS (relExNatFBodyWS hF)) x
        (choraPushEnv (baseObj M (M.natEmbed q))
          (choraPushEnv (baseObj M (M.natEmbed j)) env)) Fin.elim0] at hq
      rcases hq with ⟨q', hq'⟩
      rw [relExNatF_eval_auto M tr _
        (relExNatFBodyWS (relExNatFBodyWS (relExNatFBodyWS hF))) x
        (choraPushEnv (baseObj M (M.natEmbed q'))
          (choraPushEnv (baseObj M (M.natEmbed q))
            (choraPushEnv (baseObj M (M.natEmbed j)) env))) Fin.elim0] at hq'
      rcases hq' with ⟨j1, hbody⟩
      rw [andF_eval] at hbody
      rcases hbody with ⟨hp1, hrest⟩
      rw [andF_eval] at hrest
      rcases hrest with ⟨hp2, hrest2⟩
      rw [andF_eval] at hrest2
      rcases hrest2 with ⟨hsucc, hnext⟩
      let env4 : Fin (d + 4) → HigherObj M.Carrier :=
        choraPushEnv (baseObj M (M.natEmbed j1))
          (choraPushEnv (baseObj M (M.natEmbed q'))
            (choraPushEnv (baseObj M (M.natEmbed q)) (choraPushEnv (baseObj M (M.natEmbed j)) env)))
      have hz0e : ChoraEvalTerm M (var 0) (wellScoped_var (d := d + 4) (by omega)) x env4 =
          baseObj M (M.natEmbed j1) := by
        change ChoraEvalTerm M (var 0) _ x (choraPushEnv _ _) = _; exact choraEvalTerm_var_zero M _ x _ _
      have hz1e : ChoraEvalTerm M (var 1) (wellScoped_var (d := d + 4) (by omega)) x env4 =
          baseObj M (M.natEmbed q') := by
        rw [choraEvalTerm_var_succ_auto M (baseObj M (M.natEmbed j1)) x _ (wellScoped_var (d := d + 4) (by omega))]
        exact choraEvalTerm_var_zero M _ x _ _
      have hz2e : ChoraEvalTerm M (var 2) (wellScoped_var (d := d + 4) (by omega)) x env4 =
          baseObj M (M.natEmbed q) := by
        rw [choraEvalTerm_var_succ_auto M (baseObj M (M.natEmbed j1)) x _ (wellScoped_var (d := d + 4) (by omega))]
        rw [choraEvalTerm_var_succ_auto M (baseObj M (M.natEmbed q')) x _ (wellScoped_var (d := d + 3) (by omega))]
        exact choraEvalTerm_var_zero M _ x _ _
      have hz3e : ChoraEvalTerm M (var 3) (wellScoped_var (d := d + 4) (by omega)) x env4 =
          baseObj M (M.natEmbed j) := by
        rw [choraEvalTerm_var_succ_auto M (baseObj M (M.natEmbed j1)) x _ (wellScoped_var (d := d + 4) (by omega))]
        rw [choraEvalTerm_var_succ_auto M (baseObj M (M.natEmbed q')) x _ (wellScoped_var (d := d + 3) (by omega))]
        rw [choraEvalTerm_var_succ_auto M (baseObj M (M.natEmbed q)) x _ (wellScoped_var (d := d + 2) (by omega))]
        exact choraEvalTerm_var_zero M _ x _ _
      have hule : ChoraEvalTerm M (liftTerm 4 u) (wellScoped_liftTerm 4 hu) x env4 =
          baseObj M (M.natEmbed uv) := by
        rw [choraEvalTerm_liftTerm_succ M 3 u (baseObj M (M.natEmbed j1)) x _ (wellScoped_liftTerm 4 hu)]
        rw [choraEvalTerm_liftTerm_succ M 2 u (baseObj M (M.natEmbed q')) x _ _]
        rw [eval_lift2 M u _ (baseObj M (M.natEmbed q)) (baseObj M (M.natEmbed j)) x env hu, huv]
      have hwle : ChoraEvalTerm M (liftTerm 4 w) (wellScoped_liftTerm 4 hw) x env4 =
          baseObj M (M.natEmbed wv) := by
        rw [choraEvalTerm_liftTerm_succ M 3 w (baseObj M (M.natEmbed j1)) x _ (wellScoped_liftTerm 4 hw)]
        rw [choraEvalTerm_liftTerm_succ M 2 w (baseObj M (M.natEmbed q')) x _ _]
        rw [eval_lift2 M w _ (baseObj M (M.natEmbed q)) (baseObj M (M.natEmbed j)) x env hw, hwv]
      have hpair1 : Nat.pair j q = uv :=
        (natPairF_eval_nat M tr (var 3) (var 2) (liftTerm 4 u) _ _ _ _ x env4 Fin.elim0 j q uv hz3e hz2e hule).1 hp1
      have hpair2 : Nat.pair j1 q' = wv :=
        (natPairF_eval_nat M tr (var 0) (var 1) (liftTerm 4 w) _ _ _ _ x env4 Fin.elim0 j1 q' wv hz0e hz1e hwle).1 hp2
      have hsuccE : j1 = j + 1 := (relSucc.eval_cd M tr (var 3) (var 0) _ _ x env4 Fin.elim0 j j1 hz3e hz0e).1 hsucc
      have hnextE : NextPrime q q' := (nextPrimeR.eval_cd M tr (var 2) (var 1) _ _ x env4 Fin.elim0 q q' hz2e hz1e).1 hnext
      exact ⟨j, q, q', j1, hpair1, hpair2, hsuccE, hnextE⟩
    · rintro ⟨j, q, q', j1, hpair1, hpair2, hsuccE, hnextE⟩
      refine ⟨j, ?_⟩
      rw [relExNatF_eval_auto M tr _ (relExNatFBodyWS hF) x
        (choraPushEnv (baseObj M (M.natEmbed j)) env) Fin.elim0]
      refine ⟨q, ?_⟩
      rw [relExNatF_eval_auto M tr _ (relExNatFBodyWS (relExNatFBodyWS hF)) x
        (choraPushEnv (baseObj M (M.natEmbed q))
          (choraPushEnv (baseObj M (M.natEmbed j)) env)) Fin.elim0]
      refine ⟨q', ?_⟩
      rw [relExNatF_eval_auto M tr _
        (relExNatFBodyWS (relExNatFBodyWS (relExNatFBodyWS hF))) x
        (choraPushEnv (baseObj M (M.natEmbed q'))
          (choraPushEnv (baseObj M (M.natEmbed q))
            (choraPushEnv (baseObj M (M.natEmbed j)) env))) Fin.elim0]
      refine ⟨j1, ?_⟩
      rw [andF_eval, andF_eval, andF_eval]
      let env4 : Fin (d + 4) → HigherObj M.Carrier :=
        choraPushEnv (baseObj M (M.natEmbed j1))
          (choraPushEnv (baseObj M (M.natEmbed q'))
            (choraPushEnv (baseObj M (M.natEmbed q)) (choraPushEnv (baseObj M (M.natEmbed j)) env)))
      have hz0e : ChoraEvalTerm M (var 0) (wellScoped_var (d := d + 4) (by omega)) x env4 =
          baseObj M (M.natEmbed j1) := by
        change ChoraEvalTerm M (var 0) _ x (choraPushEnv _ _) = _; exact choraEvalTerm_var_zero M _ x _ _
      have hz1e : ChoraEvalTerm M (var 1) (wellScoped_var (d := d + 4) (by omega)) x env4 =
          baseObj M (M.natEmbed q') := by
        rw [choraEvalTerm_var_succ_auto M (baseObj M (M.natEmbed j1)) x _ (wellScoped_var (d := d + 4) (by omega))]
        exact choraEvalTerm_var_zero M _ x _ _
      have hz2e : ChoraEvalTerm M (var 2) (wellScoped_var (d := d + 4) (by omega)) x env4 =
          baseObj M (M.natEmbed q) := by
        rw [choraEvalTerm_var_succ_auto M (baseObj M (M.natEmbed j1)) x _ (wellScoped_var (d := d + 4) (by omega))]
        rw [choraEvalTerm_var_succ_auto M (baseObj M (M.natEmbed q')) x _ (wellScoped_var (d := d + 3) (by omega))]
        exact choraEvalTerm_var_zero M _ x _ _
      have hz3e : ChoraEvalTerm M (var 3) (wellScoped_var (d := d + 4) (by omega)) x env4 =
          baseObj M (M.natEmbed j) := by
        rw [choraEvalTerm_var_succ_auto M (baseObj M (M.natEmbed j1)) x _ (wellScoped_var (d := d + 4) (by omega))]
        rw [choraEvalTerm_var_succ_auto M (baseObj M (M.natEmbed q')) x _ (wellScoped_var (d := d + 3) (by omega))]
        rw [choraEvalTerm_var_succ_auto M (baseObj M (M.natEmbed q)) x _ (wellScoped_var (d := d + 2) (by omega))]
        exact choraEvalTerm_var_zero M _ x _ _
      have hule : ChoraEvalTerm M (liftTerm 4 u) (wellScoped_liftTerm 4 hu) x env4 =
          baseObj M (M.natEmbed uv) := by
        rw [choraEvalTerm_liftTerm_succ M 3 u (baseObj M (M.natEmbed j1)) x _ (wellScoped_liftTerm 4 hu)]
        rw [choraEvalTerm_liftTerm_succ M 2 u (baseObj M (M.natEmbed q')) x _ _]
        rw [eval_lift2 M u _ (baseObj M (M.natEmbed q)) (baseObj M (M.natEmbed j)) x env hu, huv]
      have hwle : ChoraEvalTerm M (liftTerm 4 w) (wellScoped_liftTerm 4 hw) x env4 =
          baseObj M (M.natEmbed wv) := by
        rw [choraEvalTerm_liftTerm_succ M 3 w (baseObj M (M.natEmbed j1)) x _ (wellScoped_liftTerm 4 hw)]
        rw [choraEvalTerm_liftTerm_succ M 2 w (baseObj M (M.natEmbed q')) x _ _]
        rw [eval_lift2 M w _ (baseObj M (M.natEmbed q)) (baseObj M (M.natEmbed j)) x env hw, hwv]
      constructor
      · exact (natPairF_eval_nat M tr (var 3) (var 2) (liftTerm 4 u) _ _ _ _ x env4 Fin.elim0 j q uv hz3e hz2e hule).2 hpair1
      constructor
      · exact (natPairF_eval_nat M tr (var 0) (var 1) (liftTerm 4 w) _ _ _ _ x env4 Fin.elim0 j1 q' wv hz0e hz1e hwle).2 hpair2
      constructor
      · exact (relSucc.eval_cd M tr (var 3) (var 0) _ _ x env4 Fin.elim0 j j1 hz3e hz0e).2 hsuccE
      · exact (nextPrimeR.eval_cd M tr (var 2) (var 1) _ _ x env4 Fin.elim0 q q' hz2e hz1e).2 hnextE

def baseR.{u} : ChoraRel1.{u} (fun a : ℕ => a = Nat.pair 0 2) :=
  relConst.{u} (Nat.pair 0 2)

noncomputable def nthClosR.{u} : ChoraRel1.{u}
    (MinClos012 (fun a : ℕ => a = Nat.pair 0 2) Step1 (fun _ _ _ : ℕ => False)) :=
  relMinClosure012.{u} baseR.{u} step1R.{u} relFalse3.{u}

noncomputable def nthPatR.{u} : ChoraRel2.{u}
    (fun k p : ℕ => MinClos012 (fun a : ℕ => a = Nat.pair 0 2) Step1 (fun _ _ _ : ℕ => False)
      (Nat.pair k p)) :=
  relPairIn1.{u} nthClosR.{u}

theorem minClos_pair_iff (k p : ℕ) :
    MinClos012 (fun a : ℕ => a = Nat.pair 0 2) Step1 (fun _ _ _ : ℕ => False)
      (Nat.pair k p) ↔ p = nthPrime k := by
  constructor
  · have hall : ∀ n : ℕ,
        MinClos012 (fun a : ℕ => a = Nat.pair 0 2) Step1 (fun _ _ _ : ℕ => False) n →
        ∀ k p : ℕ, n = Nat.pair k p → p = nthPrime k := by
      intro n hn
      refine MinClos012.rec (motive := fun n _ =>
        ∀ k p : ℕ, n = Nat.pair k p → p = nthPrime k) ?_ ?_ ?_ hn
      · intro u hu k p hpair
        have hpar := Nat.pair_eq_pair.mp (hu.symm.trans hpair)
        have hk : k = 0 := hpar.1.symm
        have hp : p = 2 := hpar.2.symm
        subst hk
        rw [hp, nthPrime_zero]
      · intro u w hprev hs ih k p hpair
        rcases hs with ⟨j, q, q', j1, hju, hj1w, hsucc, hnext⟩
        have hw := Nat.pair_eq_pair.mp (hj1w.trans hpair)
        have hj1k : j1 = k := hw.1
        have hq'p : q' = p := hw.2
        have huEq : u = Nat.pair j q := hju.symm
        have hq : q = nthPrime j := ih j q huEq
        have hnext' : NextPrime (nthPrime j) q' := by simpa [hq] using hnext
        have hq' : q' = nthPrime (j + 1) := (nextPrime_nthPrime_iff j q').1 hnext'
        have hjk : j + 1 = k := by omega
        rw [← hq'p, hq', hjk]
      · intro u v w hprev1 hprev2 hs ih1 ih2 k p hpair
        exact False.elim hs
    intro hcl
    exact hall (Nat.pair k p) hcl k p rfl
  · intro hp
    induction k generalizing p with
    | zero =>
        have hp2 : p = 2 := by rw [hp, nthPrime_zero]
        subst hp2
        exact MinClos012.base rfl
    | succ k ih =>
        have hprev : MinClos012 (fun a : ℕ => a = Nat.pair 0 2) Step1
            (fun _ _ _ : ℕ => False) (Nat.pair k (nthPrime k)) := ih (nthPrime k) rfl
        have hnext := (nextPrime_nthPrime_iff k (nthPrime (k + 1))).2 rfl
        have hnextP : NextPrime (nthPrime k) p := by rw [hp]; exact hnext
        exact MinClos012.step1 hprev ⟨k, nthPrime k, p, k + 1, rfl, rfl, rfl, hnextP⟩

noncomputable def nthPrimeR.{u} : ChoraRel2.{u} (fun k p : ℕ => p = nthPrime k) :=
  rel2Iff nthPatR.{u} (fun k p => minClos_pair_iff k p)

noncomputable def nthPrimeGuardR.{u} := rel2GuardStdNat nthPrimeR.{u}
