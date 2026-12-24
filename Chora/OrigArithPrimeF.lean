/-
Copyright (c) 2026 Project Chora. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Project Chora
-/
module

public import Chora.ChoraRelComb
public import Chora.OrigArithBaseF
public import Chora.OrigCNFSyntax

/-!
# Arithmetic relations at the combinator barrier

This file wraps the arithmetic formulas of `OrigArithBaseF` as universe
This file wraps the arithmetic formulas of `OrigArithBaseF` as universe
polymorphic `ChoraRel` instances and defines the next prime relation
through `relForall3to2`.  The p-adic layer lives in `OrigArithPadicF`.
-/
set_option linter.style.longLine false
set_option linter.unusedSimpArgs false
set_option linter.style.multiGoal false
set_option linter.style.numericProjections false
set_option linter.longDeclaration false
@[expose] public section

def dividesR.{u} : ChoraRel2.{u} (fun d m : ℕ => d ∣ m) where
  form := dividesF
  ws ha hb := dividesF_wellScoped ha hb
  noTr a b := dividesF_noTr a b
  C := 1000
  K := 100000
  len a b := dividesF_len_le a b
  eval M tr {_d} a b ha hb x env v w hv hw :=
    dividesF_eval_nat M tr a b ha hb (dividesF_wellScoped ha hb) x env Fin.elim0 v w hv hw

def isPrimeR.{u} : ChoraRel1.{u} (fun p : ℕ => Nat.Prime p) where
  form := isPrimeF
  ws ha := isPrimeF_wellScoped ha
  noTr a := isPrimeF_noTr a
  C := 10000
  K := 1000000
  len a := isPrimeF_len_le a
  eval M tr {_d} a ha x env v hv :=
    isPrimeF_eval_nat M tr a ha (isPrimeF_wellScoped ha) x env Fin.elim0 v hv

def minFacR.{u} : ChoraRel2.{u} (fun m p : ℕ => 2 ≤ m ∧ p = Nat.minFac m) where
  form m p := andF (oneLtF m) (minFacF m p)
  ws hm hp := andF_wellScoped (oneLtF_wellScoped hm) (minFacF_wellScoped hm hp)
  noTr m p := by simp [andF, noTr, oneLtF_noTr, minFacF_noTr]
  C := 200000
  K := 10100000
  len m p := by
    have h1 := oneLtF_len_le m
    have h2 := minFacF_len_le m p
    simp only [andF_len]
    nlinarith
  eval M tr {d} m p hm hp x env mv pv hmv hpv := by
    rw [andF_eval]
    have hLtWs : WellScopedChora d 0 (oneLtF m) = true := oneLtF_wellScoped hm
    have hMinWs : WellScopedChora d 0 (minFacF m p) = true := minFacF_wellScoped hm hp
    constructor
    · rintro ⟨hlt, hmin⟩
      have hlt' : ChoraEvalWith M tr (oneLtF m) hLtWs x env Fin.elim0 :=
        (choraEvalWith_proof_irrel M tr (oneLtF m) _ hLtWs x env Fin.elim0).1 hlt
      have hmin' : ChoraEvalWith M tr (minFacF m p) hMinWs x env Fin.elim0 :=
        (choraEvalWith_proof_irrel M tr (minFacF m p) _ hMinWs x env Fin.elim0).1 hmin
      have h2 : 2 ≤ mv := by
        have := (oneLtF_eval_nat M tr m hm hLtWs x env Fin.elim0 mv hmv).1 hlt'
        omega
      exact ⟨h2, (minFacF_eval_nat M tr m p hm hp hMinWs x env Fin.elim0 mv pv hmv hpv h2).1 hmin'⟩
    · rintro ⟨h2, hmin⟩
      constructor
      · exact (choraEvalWith_proof_irrel M tr (oneLtF m) hLtWs _ x env Fin.elim0).1
          ((oneLtF_eval_nat M tr m hm hLtWs x env Fin.elim0 mv hmv).2 (by omega))
      · exact (choraEvalWith_proof_irrel M tr (minFacF m p) hMinWs _ x env Fin.elim0).1
          ((minFacF_eval_nat M tr m p hm hp hMinWs x env Fin.elim0 mv pv hmv hpv h2).2 hmin)

def powR.{u} : ChoraRel3.{u} (fun b e r : ℕ => r = b ^ e) where
  form := powF
  ws hb he hr := powF_wellScoped hb he hr
  noTr b e r := powF_noTr b e r
  C := 10000000000
  K := 1000000000000
  len b e r := powF_len_le b e r
  eval M tr {_d} b e r hb he hr x env bv ev rv hbv hev hrv :=
    powF_eval_nat M tr b e r hb he hr (powF_wellScoped hb he hr) x env Fin.elim0 bv ev rv hbv hev hrv

def posR.{u} : ChoraRel1.{u} (fun m : ℕ => 1 ≤ m) where
  form m := andF (stdNatF m) (notF (zeroF m))
  ws hm := andF_wellScoped (stdNatF_wellScoped hm) (notF_wellScoped (zeroF_wellScoped hm))
  noTr m := by simp [andF, notF, noTr, stdNatF_noTr, zeroF_noTr]
  C := 50
  K := 5000
  len m := by
    have h1 := stdNatF_len_le m
    have h2 := zeroF_len_le m
    simp only [andF_len, notF_len]
    nlinarith
  eval M tr {d} m hm x env v hv := by
    rw [andF_eval]
    have hZw : WellScopedChora d 0 (notF (zeroF m)) = true := notF_wellScoped (zeroF_wellScoped hm)
    constructor
    · rintro ⟨_, hnot⟩
      have hnot' : ChoraEvalWith M tr (notF (zeroF m)) hZw x env Fin.elim0 := by
        rw [choraEvalWith_proof_irrel M tr (notF (zeroF m)) _ hZw x env Fin.elim0]; exact hnot
      rw [notF_eval] at hnot'
      have hnot0 : ¬ ChoraEvalWith M tr (zeroF m) (zeroF_wellScoped hm) x env Fin.elim0 := by
        intro hz
        exact hnot' ((choraEvalWith_proof_irrel M tr (zeroF m) _ (zeroF_wellScoped hm) x env Fin.elim0).1 hz)
      have hne : ChoraEvalTerm M m hm x env ≠ baseObj M (M.natEmbed 0) := by
        intro hEq
        exact hnot0 ((zeroF_eval M tr m (zeroF_wellScoped hm) hm x env Fin.elim0).2 hEq)
      rw [hv] at hne
      have hz0 : v ≠ 0 := fun h0 => hne (by rw [h0])
      omega
    · intro hpos
      constructor
      · exact stdNatF_eval_of_nat M tr hm x env Fin.elim0 hv
      · have hzw : WellScopedChora d 0 (notF (zeroF m)) = true := notF_wellScoped (zeroF_wellScoped hm)
        have hz : ChoraEvalWith M tr (notF (zeroF m)) hZw x env Fin.elim0 := by
          rw [notF_eval]
          intro hzE
          have hzE' : ChoraEvalWith M tr (zeroF m) (zeroF_wellScoped hm) x env Fin.elim0 :=
            (choraEvalWith_proof_irrel M tr (zeroF m) _ (zeroF_wellScoped hm) x env Fin.elim0).1 hzE
          have hEq := (zeroF_eval M tr m (zeroF_wellScoped hm) hm x env Fin.elim0).1 hzE'
          rw [hv] at hEq
          have hz0 : v = 0 := M.natEmbed_inj (baseObj_injective M hEq)
          omega
        exact (choraEvalWith_proof_irrel M tr (notF (zeroF m)) hZw _ x env Fin.elim0).1 hz

def betweenR.{u} : ChoraRel3.{u} (fun a b c : ℕ => a < c ∧ c < b) :=
  rel3And (rel2Of3ConstMid relLt.{u})
    (rel2Of3ConstLeft (rel2Swap relLt.{u}))

def notPrimeR3.{u} : ChoraRel3.{u} (fun _ _ c : ℕ => ¬ Nat.Prime c) :=
  rel3Not (rel1Of3Right isPrimeR.{u})

def nextPrimeForallR.{u} : ChoraRel2.{u}
    (fun a b : ℕ => ∀ c : ℕ, a < c ∧ c < b → ¬ Nat.Prime c) :=
  relForall3to2 betweenR.{u} notPrimeR3.{u}

def nextPrimeForallCurriedR.{u} : ChoraRel2.{u}
    (fun a b : ℕ => ∀ r : ℕ, a < r → r < b → ¬ Nat.Prime r) :=
  rel2Iff nextPrimeForallR.{u} (fun a b => by
    constructor
    · intro h r hr hrb
      exact h r ⟨hr, hrb⟩
    · intro h c hc
      exact h c hc.1 hc.2)

def nextPrimeR.{u} : ChoraRel2.{u}
    (fun q q' : ℕ => Nat.Prime q' ∧ q < q' ∧ ∀ r : ℕ, q < r → r < q' → ¬ Nat.Prime r) :=
  rel2And (rel1Of2Right isPrimeR.{u})
    (rel2And relLt.{u} nextPrimeForallCurriedR.{u})

def nextPrimeGuardR.{u} := rel2GuardStdNat nextPrimeR.{u}
