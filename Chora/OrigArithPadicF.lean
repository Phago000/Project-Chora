/-
Copyright (c) 2026 Project Chora. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Project Chora
-/
module

public import Chora.OrigArithPrimeF
public import Mathlib.Data.Nat.Factorization.Basic

/-!
# p-adic valuation and least-prime splitting at the combinator barrier

The p-adic witness and least-prime splitting relations are kept in a separate
module so the core prime/next-prime barrier remains fast to elaborate.  The
relations are built only from the arithmetic relation wrappers.
-/
set_option linter.style.longLine false
set_option linter.unusedSimpArgs false
set_option linter.style.multiGoal false
set_option linter.style.numericProjections false
set_option linter.longDeclaration false
@[expose] public section

def notDividesR.{u} : ChoraRel2.{u} (fun d m : ℕ => ¬ d ∣ m) := rel2Not dividesR.{u}

def padicSplitAtF (p m v pv j : ChoraTerm) : ChoraFormula :=
  andF (isPrimeF p)
    (andF (andF (stdNatF m) (notF (zeroF m)))
      (andF (powF p v pv)
        (andF (mulF pv j m) (notF (dividesF p j)))))

theorem padicSplitAtF_wellScoped {d : ℕ} {p m v pv j : ChoraTerm}
    (hp : WellScopedChoraTerm d p = true)
    (hm : WellScopedChoraTerm d m = true)
    (hv : WellScopedChoraTerm d v = true)
    (hpv : WellScopedChoraTerm d pv = true)
    (hj : WellScopedChoraTerm d j = true) :
    WellScopedChora d 0 (padicSplitAtF p m v pv j) = true := by
  unfold padicSplitAtF
  apply andF_wellScoped
  · exact isPrimeF_wellScoped hp
  apply andF_wellScoped
  · exact andF_wellScoped (stdNatF_wellScoped hm)
      (notF_wellScoped (zeroF_wellScoped hm))
  apply andF_wellScoped
  · exact powF_wellScoped hp hv hpv
  apply andF_wellScoped
  · exact mulF_wellScoped hpv hj hm
  · exact notF_wellScoped (dividesF_wellScoped hp hj)

theorem padicSplitAtF_noTr (p m v pv j : ChoraTerm) :
    noTr (padicSplitAtF p m v pv j) = true := by
  unfold padicSplitAtF
  apply andF_noTr
  · exact isPrimeF_noTr p
  apply andF_noTr
  · exact andF_noTr (stdNatF_noTr m) (notF_noTr (zeroF_noTr m))
  apply andF_noTr
  · exact powF_noTr p v pv
  apply andF_noTr
  · exact mulF_noTr pv j m
  · exact notF_noTr (dividesF_noTr p j)

theorem padicSplitAtF_len_le (p m v pv j : ChoraTerm) :
    (padicSplitAtF p m v pv j).len ≤
      1000000000000 * ((encodeChoraTerm p).length + (encodeChoraTerm m).length +
        (encodeChoraTerm v).length + (encodeChoraTerm pv).length +
        (encodeChoraTerm j).length) + 100000000000000 := by
  have h1 := isPrimeF_len_le p
  have h2 := stdNatF_len_le m
  have h2z := zeroF_len_le m
  have h3 := powF_len_le p v pv
  have h4 := mulF_len_le pv j m
  have h5 := dividesF_len_le p j
  simp only [padicSplitAtF, andF_len, notF_len]
  omega

theorem padicSplitAtF_eval_nat (M : UniverseModel.{u})
    (trPred : HigherObj M.Carrier → HigherObj M.Carrier → Prop)
    {d : ℕ} (p m v pv j : ChoraTerm)
    (hp : WellScopedChoraTerm d p = true)
    (hm : WellScopedChoraTerm d m = true)
    (hv : WellScopedChoraTerm d v = true)
    (hpv : WellScopedChoraTerm d pv = true)
    (hj : WellScopedChoraTerm d j = true)
    (h : WellScopedChora d 0 (padicSplitAtF p m v pv j) = true)
    (x : HigherObj M.Carrier) (env : Fin d → HigherObj M.Carrier)
    (cEnv : Fin 0 → MetaClass M.Carrier)
    (np nm nv npv nj : ℕ)
    (hpe : ChoraEvalTerm M p hp x env = baseObj M (M.natEmbed np))
    (hme : ChoraEvalTerm M m hm x env = baseObj M (M.natEmbed nm))
    (hve : ChoraEvalTerm M v hv x env = baseObj M (M.natEmbed nv))
    (hpve : ChoraEvalTerm M pv hpv x env = baseObj M (M.natEmbed npv))
    (hje : ChoraEvalTerm M j hj x env = baseObj M (M.natEmbed nj)) :
    ChoraEvalWith M trPred (padicSplitAtF p m v pv j) h x env cEnv ↔
      Nat.Prime np ∧ 1 ≤ nm ∧ npv = np ^ nv ∧ npv * nj = nm ∧ ¬ np ∣ nj := by
  let hPws : WellScopedChora d 0 (isPrimeF p) = true := isPrimeF_wellScoped hp
  let hStdWs : WellScopedChora d 0 (stdNatF m) = true := stdNatF_wellScoped hm
  let hZeroWs : WellScopedChora d 0 (zeroF m) = true := zeroF_wellScoped hm
  let hNotZeroWs : WellScopedChora d 0 (notF (zeroF m)) = true := notF_wellScoped hZeroWs
  let hPosWs : WellScopedChora d 0 (andF (stdNatF m) (notF (zeroF m))) = true :=
    andF_wellScoped hStdWs hNotZeroWs
  let hPowWs : WellScopedChora d 0 (powF p v pv) = true := powF_wellScoped hp hv hpv
  let hMulWs : WellScopedChora d 0 (mulF pv j m) = true := mulF_wellScoped hpv hj hm
  let hDivWs : WellScopedChora d 0 (dividesF p j) = true := dividesF_wellScoped hp hj
  let hNotDivWs : WellScopedChora d 0 (notF (dividesF p j)) = true := notF_wellScoped hDivWs
  let hMulNotWs : WellScopedChora d 0 (andF (mulF pv j m) (notF (dividesF p j))) = true :=
    andF_wellScoped hMulWs hNotDivWs
  let hPowMulNotWs :
      WellScopedChora d 0 (andF (powF p v pv) (andF (mulF pv j m) (notF (dividesF p j)))) = true :=
    andF_wellScoped hPowWs hMulNotWs
  let hRestWs :
      WellScopedChora d 0
        (andF (andF (stdNatF m) (notF (zeroF m)))
          (andF (powF p v pv) (andF (mulF pv j m) (notF (dividesF p j))))) = true :=
    andF_wellScoped hPosWs hPowMulNotWs
  have hPosIff :
      ChoraEvalWith M trPred (andF (stdNatF m) (notF (zeroF m))) hPosWs x env cEnv ↔
        1 ≤ nm := by
    rw [andF_eval_canon M trPred (stdNatF m) (notF (zeroF m)) hPosWs hStdWs
      hNotZeroWs x env cEnv,
      stdNatF_eval M trPred m hStdWs hm x env cEnv,
      notF_eval_canon M trPred (zeroF m) hNotZeroWs hZeroWs x env cEnv,
      zeroF_eval M trPred m hZeroWs hm x env cEnv, hme]
    constructor
    · rintro ⟨⟨k, hk⟩, hne⟩
      have hkn : nm = k := M.natEmbed_inj (baseObj_injective M hk)
      have hnz : nm ≠ 0 := by
        intro h0
        apply hne
        rw [h0]
      omega
    · intro hpos
      refine ⟨⟨nm, rfl⟩, ?_⟩
      intro hEq
      have hnm : nm = 0 := M.natEmbed_inj (baseObj_injective M hEq)
      omega
  have hPowIff :
      ChoraEvalWith M trPred (powF p v pv) hPowWs x env cEnv ↔ npv = np ^ nv :=
    powF_eval_nat M trPred p v pv hp hv hpv hPowWs x env cEnv np nv npv hpe hve hpve
  have hMulIff :
      ChoraEvalWith M trPred (mulF pv j m) hMulWs x env cEnv ↔ npv * nj = nm :=
    mulF_eval_nat M trPred pv j m hpv hj hm hMulWs x env cEnv npv nj nm hpve hje hme
  have hNotDivIff :
      ChoraEvalWith M trPred (notF (dividesF p j)) hNotDivWs x env cEnv ↔ ¬ np ∣ nj := by
    rw [notF_eval_canon M trPred (dividesF p j) hNotDivWs hDivWs x env cEnv,
      dividesF_eval_nat M trPred p j hp hj hDivWs x env cEnv np nj hpe hje]
  unfold padicSplitAtF
  rw [andF_eval_canon M trPred (isPrimeF p) _ h hPws hRestWs x env cEnv,
    andF_eval_canon M trPred (andF (stdNatF m) (notF (zeroF m))) _
      hRestWs hPosWs hPowMulNotWs x env cEnv,
    andF_eval_canon M trPred (powF p v pv) _ hPowMulNotWs hPowWs hMulNotWs x env cEnv,
    andF_eval_canon M trPred (mulF pv j m) (notF (dividesF p j)) hMulNotWs
      hMulWs hNotDivWs x env cEnv,
    isPrimeF_eval_nat M trPred p hp hPws x env cEnv np hpe,
    hPosIff, hPowIff, hMulIff, hNotDivIff]

theorem padicSplitAtForm_eval_nat (M : UniverseModel.{u})
    (trPred : HigherObj M.Carrier → HigherObj M.Carrier → Prop)
    {d : ℕ} (p m v j : ChoraTerm)
    (hp : WellScopedChoraTerm d p = true)
    (hm : WellScopedChoraTerm d m = true)
    (hv : WellScopedChoraTerm d v = true)
    (hj : WellScopedChoraTerm d j = true)
    (h : WellScopedChora d 0
      (existsF (andF (stdNatF (var 0))
        (padicSplitAtF (liftTerm 1 p) (liftTerm 1 m) (liftTerm 1 v)
          (var 0) (liftTerm 1 j)))) = true)
    (x : HigherObj M.Carrier) (env : Fin d → HigherObj M.Carrier)
    (cEnv : Fin 0 → MetaClass M.Carrier)
    (np nm nv nj : ℕ)
    (hpe : ChoraEvalTerm M p hp x env = baseObj M (M.natEmbed np))
    (hme : ChoraEvalTerm M m hm x env = baseObj M (M.natEmbed nm))
    (hve : ChoraEvalTerm M v hv x env = baseObj M (M.natEmbed nv))
    (hje : ChoraEvalTerm M j hj x env = baseObj M (M.natEmbed nj)) :
    ChoraEvalWith M trPred
      (existsF (andF (stdNatF (var 0))
        (padicSplitAtF (liftTerm 1 p) (liftTerm 1 m) (liftTerm 1 v)
          (var 0) (liftTerm 1 j)))) h x env cEnv ↔
      Nat.Prime np ∧ 1 ≤ nm ∧ np ^ nv * nj = nm ∧ ¬ np ∣ nj := by
  let p1 := liftTerm 1 p
  let m1 := liftTerm 1 m
  let v1 := liftTerm 1 v
  let j1 := liftTerm 1 j
  let hvar : WellScopedChoraTerm (d + 1) (var 0) = true :=
    wellScoped_var (d := d + 1) (by omega)
  let hp1 : WellScopedChoraTerm (d + 1) p1 = true := wellScoped_liftTerm 1 hp
  let hm1 : WellScopedChoraTerm (d + 1) m1 = true := wellScoped_liftTerm 1 hm
  let hv1 : WellScopedChoraTerm (d + 1) v1 = true := wellScoped_liftTerm 1 hv
  let hj1 : WellScopedChoraTerm (d + 1) j1 = true := wellScoped_liftTerm 1 hj
  let hStdWs : WellScopedChora (d + 1) 0 (stdNatF (var 0)) = true :=
    stdNatF_wellScoped hvar
  let hPadWs : WellScopedChora (d + 1) 0 (padicSplitAtF p1 m1 v1 (var 0) j1) = true :=
    padicSplitAtF_wellScoped hp1 hm1 hv1 hvar hj1
  let hBodyWs : WellScopedChora (d + 1) 0
      (andF (stdNatF (var 0)) (padicSplitAtF p1 m1 v1 (var 0) j1)) = true :=
    andF_wellScoped hStdWs hPadWs
  constructor
  · intro hex
    rw [existsF_eval_canon M trPred _ h hBodyWs x env cEnv] at hex
    rcases hex with ⟨y, hy⟩
    rw [andF_eval_canon M trPred (stdNatF (var 0)) _
      hBodyWs hStdWs hPadWs x (choraPushEnv y env) cEnv] at hy
    rcases hy with ⟨hyStd, hyPad⟩
    rw [stdNatF_eval M trPred (var 0) hStdWs hvar x (choraPushEnv y env) cEnv] at hyStd
    rcases hyStd with ⟨k, hk⟩
    rw [choraEvalTerm_var_zero M y x env hvar] at hk
    subst y
    have hp1e : ChoraEvalTerm M p1 hp1 x
        (choraPushEnv (baseObj M (M.natEmbed k)) env) = baseObj M (M.natEmbed np) := by
      rw [eval_lift1 M p hp1 (baseObj M (M.natEmbed k)) x env hp, hpe]
    have hm1e : ChoraEvalTerm M m1 hm1 x
        (choraPushEnv (baseObj M (M.natEmbed k)) env) = baseObj M (M.natEmbed nm) := by
      rw [eval_lift1 M m hm1 (baseObj M (M.natEmbed k)) x env hm, hme]
    have hv1e : ChoraEvalTerm M v1 hv1 x
        (choraPushEnv (baseObj M (M.natEmbed k)) env) = baseObj M (M.natEmbed nv) := by
      rw [eval_lift1 M v hv1 (baseObj M (M.natEmbed k)) x env hv, hve]
    have hj1e : ChoraEvalTerm M j1 hj1 x
        (choraPushEnv (baseObj M (M.natEmbed k)) env) = baseObj M (M.natEmbed nj) := by
      rw [eval_lift1 M j hj1 (baseObj M (M.natEmbed k)) x env hj, hje]
    have hkE : ChoraEvalTerm M (var 0) hvar x
        (choraPushEnv (baseObj M (M.natEmbed k)) env) = baseObj M (M.natEmbed k) :=
      choraEvalTerm_var_zero M (baseObj M (M.natEmbed k)) x env hvar
    have hres := (padicSplitAtF_eval_nat M trPred p1 m1 v1 (var 0) j1
      hp1 hm1 hv1 hvar hj1 hPadWs x
      (choraPushEnv (baseObj M (M.natEmbed k)) env) cEnv
      np nm nv k nj hp1e hm1e hv1e hkE hj1e).1 hyPad
    rcases hres with ⟨hP, hM, hPow, hMul, hNot⟩
    rw [hPow] at hMul
    exact ⟨hP, hM, hMul, hNot⟩
  · rintro ⟨hP, hM, hProd, hNot⟩
    rw [existsF_eval_canon M trPred _ h hBodyWs x env cEnv]
    refine ⟨baseObj M (M.natEmbed (np ^ nv)), ?_⟩
    rw [andF_eval_canon M trPred (stdNatF (var 0)) _
      hBodyWs hStdWs hPadWs x (choraPushEnv (baseObj M (M.natEmbed (np ^ nv))) env) cEnv]
    constructor
    · rw [stdNatF_eval M trPred (var 0) hStdWs hvar x _ cEnv]
      exact ⟨np ^ nv, choraEvalTerm_var_zero M _ x env hvar⟩
    · have hp1e : ChoraEvalTerm M p1 hp1 x
          (choraPushEnv (baseObj M (M.natEmbed (np ^ nv))) env) =
          baseObj M (M.natEmbed np) := by
        rw [eval_lift1 M p hp1 (baseObj M (M.natEmbed (np ^ nv))) x env hp, hpe]
      have hm1e : ChoraEvalTerm M m1 hm1 x
          (choraPushEnv (baseObj M (M.natEmbed (np ^ nv))) env) =
          baseObj M (M.natEmbed nm) := by
        rw [eval_lift1 M m hm1 (baseObj M (M.natEmbed (np ^ nv))) x env hm, hme]
      have hv1e : ChoraEvalTerm M v1 hv1 x
          (choraPushEnv (baseObj M (M.natEmbed (np ^ nv))) env) =
          baseObj M (M.natEmbed nv) := by
        rw [eval_lift1 M v hv1 (baseObj M (M.natEmbed (np ^ nv))) x env hv, hve]
      have hj1e : ChoraEvalTerm M j1 hj1 x
          (choraPushEnv (baseObj M (M.natEmbed (np ^ nv))) env) =
          baseObj M (M.natEmbed nj) := by
        rw [eval_lift1 M j hj1 (baseObj M (M.natEmbed (np ^ nv))) x env hj, hje]
      have hpowE : ChoraEvalTerm M (var 0) hvar x
          (choraPushEnv (baseObj M (M.natEmbed (np ^ nv))) env) =
          baseObj M (M.natEmbed (np ^ nv)) :=
        choraEvalTerm_var_zero M _ x env hvar
      exact (padicSplitAtF_eval_nat M trPred p1 m1 v1 (var 0) j1
        hp1 hm1 hv1 hvar hj1 hPadWs x _ cEnv
        np nm nv (np ^ nv) nj hp1e hm1e hv1e hpowE hj1e).2
        ⟨hP, hM, rfl, hProd, hNot⟩

noncomputable def padicSplitAtR.{u} : ChoraRel4.{u}
    (fun p m v j : ℕ => Nat.Prime p ∧ 1 ≤ m ∧ p ^ v * j = m ∧ ¬ p ∣ j) where
  form p m v j := existsF (andF (stdNatF (var 0))
    (padicSplitAtF (liftTerm 1 p) (liftTerm 1 m) (liftTerm 1 v)
      (var 0) (liftTerm 1 j)))
  ws {d} {p} {m} {v} {j} hp hm hv hj :=
    existsF_wellScoped
      (andF_wellScoped
        (stdNatF_wellScoped (wellScoped_var (d := d + 1) (by omega)))
        (padicSplitAtF_wellScoped
          (wellScoped_liftTerm 1 hp) (wellScoped_liftTerm 1 hm)
          (wellScoped_liftTerm 1 hv)
          (wellScoped_var (d := d + 1) (by omega))
          (wellScoped_liftTerm 1 hj)))
  noTr p m v j := existsF_noTr
    (andF_noTr (stdNatF_noTr (var 0))
      (padicSplitAtF_noTr (liftTerm 1 p) (liftTerm 1 m) (liftTerm 1 v)
        (var 0) (liftTerm 1 j)))
  C := 1000000000000
  K := 1000000000000000
  len p m v j := by
    have hmain := padicSplitAtF_len_le (liftTerm 1 p) (liftTerm 1 m)
      (liftTerm 1 v) (var 0) (liftTerm 1 j)
    have hp := liftTerm_len_le 1 p
    have hm := liftTerm_len_le 1 m
    have hv := liftTerm_len_le 1 v
    have hj := liftTerm_len_le 1 j
    have hs := stdNatF_len_le (var 0)
    rw [var_len 0] at hmain hs
    simp only [existsF_len, andF_len]
    omega
  eval M tr {d} p m v j hp hm hv hj x env np nm nv nj hpe hme hve hje := by
    exact padicSplitAtForm_eval_nat M tr p m v j hp hm hv hj
      (existsF_wellScoped
        (andF_wellScoped
          (stdNatF_wellScoped (wellScoped_var (d := d + 1) (by omega)))
          (padicSplitAtF_wellScoped
            (wellScoped_liftTerm 1 hp) (wellScoped_liftTerm 1 hm)
            (wellScoped_liftTerm 1 hv)
            (wellScoped_var (d := d + 1) (by omega))
            (wellScoped_liftTerm 1 hj))))
      x env Fin.elim0 np nm nv nj hpe hme hve hje

theorem padicSplitAtR_eval_nat (M : UniverseModel.{u})
    (trPred : HigherObj M.Carrier → HigherObj M.Carrier → Prop)
    {d cd : ℕ} (p m v j : ChoraTerm)
    (hp : WellScopedChoraTerm d p = true)
    (hm : WellScopedChoraTerm d m = true)
    (hv : WellScopedChoraTerm d v = true)
    (hj : WellScopedChoraTerm d j = true)
    (h : WellScopedChora d cd (padicSplitAtR.{u}.form p m v j) = true)
    (x : HigherObj M.Carrier) (env : Fin d → HigherObj M.Carrier)
    (cEnv : Fin cd → MetaClass M.Carrier)
    (np nm nv nj : ℕ)
    (hpe : ChoraEvalTerm M p hp x env = baseObj M (M.natEmbed np))
    (hme : ChoraEvalTerm M m hm x env = baseObj M (M.natEmbed nm))
    (hve : ChoraEvalTerm M v hv x env = baseObj M (M.natEmbed nv))
    (hje : ChoraEvalTerm M j hj x env = baseObj M (M.natEmbed nj)) :
    ChoraEvalWith M trPred (padicSplitAtR.{u}.form p m v j) h x env cEnv ↔
      Nat.Prime np ∧ 1 ≤ nm ∧ np ^ nv * nj = nm ∧ ¬ np ∣ nj := by
  rw [choraEvalWith_cd_drop M trPred (padicSplitAtR.{u}.form p m v j)
    (padicSplitAtR.{u}.ws hp hm hv hj) h x env cEnv]
  exact padicSplitAtForm_eval_nat M trPred p m v j hp hm hv hj
    (padicSplitAtR.{u}.ws hp hm hv hj) x env Fin.elim0 np nm nv nj hpe hme hve hje

theorem factorization_eq_of_pow_mul_not_dvd {p m v j : ℕ}
    (hp : Nat.Prime p) (hm : m ≠ 0) (hmul : p ^ v * j = m) (hnd : ¬ p ∣ j) :
    v = m.factorization p := by
  have hj0 : j ≠ 0 := by
    intro hj
    apply hm
    rw [← hmul, hj, Nat.mul_zero]
  rw [← hmul, Nat.factorization_mul (pow_ne_zero v hp.ne_zero) hj0,
    add_apply, Nat.factorization_pow_self hp,
    Nat.factorization_eq_zero_of_not_dvd hnd]
  simp

noncomputable def padicValR.{u} : ChoraRel3.{u}
    (fun p m v : ℕ => Nat.Prime p ∧ 1 ≤ m ∧ v = m.factorization p) :=
  rel3Iff (relExists4to3 padicSplitAtR.{u}) (fun p m v => by
    constructor
    · rintro ⟨j, hp, hm1, hmul, hnd⟩
      exact ⟨hp, hm1, factorization_eq_of_pow_mul_not_dvd hp (by omega) hmul hnd⟩
    · rintro ⟨hp, hm1, hv⟩
      refine ⟨m / p ^ v, hp, hm1, ?_, ?_⟩
      · rw [hv]
        exact Nat.ordProj_mul_ordCompl_eq_self m p
      · rw [hv]
        exact Nat.not_dvd_ordCompl hp (by omega))

noncomputable def padicValGuardR.{u} := rel3GuardStdNat padicValR.{u}

noncomputable def minFacAtR.{u} : ChoraRel4.{u}
    (fun m v j p : ℕ => (2 ≤ m ∧ p = Nat.minFac m) ∧
      (Nat.Prime p ∧ 1 ≤ m ∧ p ^ v * j = m ∧ ¬ p ∣ j)) where
  form m v j p := andF (minFacR.{u}.form m p) (padicSplitAtR.{u}.form p m v j)
  ws {d} {m} {v} {j} {p} hm hv hj hp :=
    andF_wellScoped (minFacR.{u}.ws hm hp) (padicSplitAtR.{u}.ws hp hm hv hj)
  noTr m v j p := by simp [andF, noTr, minFacR.{u}.noTr, padicSplitAtR.{u}.noTr]
  C := 2000000000000
  K := 3000000000000000
  len m v j p := by
    have h1 := minFacR.{u}.len m p
    have h2 := padicSplitAtR.{u}.len p m v j
    rw [show minFacR.{u}.C = 200000 from rfl, show minFacR.{u}.K = 10100000 from rfl] at h1
    rw [show padicSplitAtR.{u}.C = 1000000000000 from rfl,
      show padicSplitAtR.{u}.K = 1000000000000000 from rfl] at h2
    simp only [andF_len]
    omega
  eval M tr {d} m v j p hm hv hj hp x env mv vv jv pv hmv hvv hjv hpv := by
    rw [andF_eval]
    constructor
    · rintro ⟨hMin, hPad⟩
      exact ⟨(minFacR.{u}.eval_cd M tr m p hm hp x env Fin.elim0 mv pv hmv hpv).1 hMin,
        (padicSplitAtR_eval_nat M tr p m v j hp hm hv hj
          (padicSplitAtR.{u}.ws hp hm hv hj) x env Fin.elim0 pv mv vv jv
          hpv hmv hvv hjv).1 hPad⟩
    · rintro ⟨hMin, hPad⟩
      exact ⟨(minFacR.{u}.eval_cd M tr m p hm hp x env Fin.elim0 mv pv hmv hpv).2 hMin,
        (padicSplitAtR_eval_nat M tr p m v j hp hm hv hj
          (padicSplitAtR.{u}.ws hp hm hv hj) x env Fin.elim0 pv mv vv jv
          hpv hmv hvv hjv).2 hPad⟩

noncomputable def minFacSplitR.{u} : ChoraRel3.{u}
    (fun m v j : ℕ => ∃ p : ℕ, (2 ≤ m ∧ p = Nat.minFac m) ∧
      (Nat.Prime p ∧ 1 ≤ m ∧ p ^ v * j = m ∧ ¬ p ∣ j)) :=
  relExists4to3 minFacAtR.{u}

theorem minFacSplitR_iff {m v j : ℕ} (hm : 2 ≤ m) :
    (∃ p : ℕ, (2 ≤ m ∧ p = Nat.minFac m) ∧
      (Nat.Prime p ∧ 1 ≤ m ∧ p ^ v * j = m ∧ ¬ p ∣ j)) ↔
      minFacSplit m = (v, j) := by
  have hp : Nat.Prime (Nat.minFac m) := Nat.minFac_prime (by omega)
  have hs := minFacSplit_spec hm
  constructor
  · rintro ⟨p, ⟨_, hpEq⟩, hpP, hm1, hmul, hnd⟩
    subst hpEq
    have hv := factorization_eq_of_pow_mul_not_dvd hpP (by omega) hmul hnd
    have hv0 := factorization_eq_of_pow_mul_not_dvd hp (by omega) hs.1.symm hs.2.1
    have hvv : v = (minFacSplit m).1 := by rw [hv, hv0]
    have hpowpos : 0 < Nat.minFac m ^ v := pow_pos hp.pos v
    have hjmul : Nat.minFac m ^ v * j = Nat.minFac m ^ v * (minFacSplit m).2 := by
      rw [hmul, hvv]
      exact hs.1
    have hjj : j = (minFacSplit m).2 := Nat.eq_of_mul_eq_mul_left hpowpos hjmul
    rcases hsp : minFacSplit m with ⟨a, b⟩
    simp only [hsp] at hvv hjj
    rw [hvv, hjj]
  · intro hEq
    have hv0 : (minFacSplit m).1 = v := by rw [hEq]
    have hj0 : (minFacSplit m).2 = j := by rw [hEq]
    refine ⟨Nat.minFac m, ⟨hm, rfl⟩, hp, by omega, ?_, ?_⟩
    · rw [← hv0, ← hj0]; exact hs.1.symm
    · rw [← hj0]; exact hs.2.1

noncomputable def minFacSplitGuardR.{u} := rel3GuardStdNat minFacSplitR.{u}
