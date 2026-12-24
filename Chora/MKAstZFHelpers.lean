/-
Copyright (c) 2026 Project Chora. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Project Chora
-/
module

public import Chora.MKAstZFBase

/-!
# Evaluation of the constructor helpers of the mirrored MK syntax graph

These lemmas turn the object-language helper formulas into their intended
arithmetic and set-theoretic meanings.  They are separated from the graph
rules so that both halves stay quick to elaborate.
-/

set_option linter.style.longLine false
set_option linter.unusedSimpArgs false
set_option linter.style.multiGoal false
set_option linter.longDeclaration false
@[expose] public section

universe u

private theorem exists_eq_vnNat_of_mem {n : ℕ} {x : ZFSet.{0}}
    (h : x ∈ vnNat.{0} n) : ∃ k : ℕ, k < n ∧ x = vnNat.{0} k := by
  induction n with
  | zero =>
      rw [vnNat_zero] at h
      exact (ZFSet.notMem_empty x h).elim
  | succ n ih =>
      rw [vnNat_succ_iff] at h
      rcases h with h | rfl
      · rcases ih h with ⟨k, hk, rfl⟩
        exact ⟨k, by omega, rfl⟩
      · exact ⟨n, by omega, rfl⟩

/-- Evaluation of the variable-code helper. -/
theorem mkAstVarF_eval
    (trPred : HigherObj zfModel.Carrier → HigherObj zfModel.Carrier → Prop)
    {d : ℕ} (n v : ChoraTerm)
    (hn : WellScopedChoraTerm d n = true)
    (hv : WellScopedChoraTerm d v = true)
    (h : WellScopedChora d 0 (mkAstVarF n v) = true)
    (x : HigherObj zfModel.Carrier) (env : Fin d → HigherObj zfModel.Carrier)
    (cEnv : Fin 0 → MetaClass zfModel.Carrier)
    (kv : ℕ) (zv : ZFSet.{0})
    (hnv : ChoraEvalTerm zfModel n hn x env = baseObj zfModel (zfModel.natEmbed kv))
    (hvv : ChoraEvalTerm zfModel v hv x env = baseObj zfModel zv) :
    ChoraEvalWith zfModel trPred (mkAstVarF n v) h x env cEnv ↔
      ∃ u : SDVar, sdVarNat u = kv ∧ zv = sdVarZF u := by
  let bodyA : ChoraFormula :=
    andF (constNatF 0 (var 0))
      (zfPairF (liftTerm 1 v) (var 0) (var 0))
  have hbodyA : WellScopedChora (d + 1) 0 bodyA = true := by
    dsimp [bodyA]
    apply andF_wellScoped
    · exact constNatF_wellScoped 0 (wellScoped_var (d := d + 1) (by omega))
    · exact zfPairF_wellScoped (wellScoped_liftTerm 1 hv)
        (wellScoped_var (d := d + 1) (by omega))
        (wellScoped_var (d := d + 1) (by omega))
  have hZero (hzero : WellScopedChora d 0 (zeroF n) = true) :
      ChoraEvalWith zfModel trPred (zeroF n) hzero x env cEnv ↔ kv = 0 := by
    rw [zeroF_eval zfModel trPred n hzero hn x env cEnv,
      choraEvalTerm_proof_irrel zfModel d n _ hn, hnv]
    constructor
    · intro hh
      apply vnNat_injective
      simpa [zfModel] using baseObj_injective zfModel hh
    · intro hh
      subst hh
      rfl
  have hExA (hexs : WellScopedChora d 0 (existsF bodyA) = true) :
      ChoraEvalWith zfModel trPred (existsF bodyA) hexs x env cEnv ↔
        zv = sdPair (vnNat.{0} 0) (vnNat.{0} 0) := by
    constructor
    · rintro ⟨y, hy⟩
      have hy' : ChoraEvalWith zfModel trPred bodyA hbodyA
          x (choraPushEnv y env) cEnv :=
        (choraEvalWith_proof_irrel zfModel trPred bodyA hexs hbodyA
          x (choraPushEnv y env) cEnv).1 hy
      dsimp only [bodyA] at hy'
      rw [andF_eval zfModel trPred] at hy'
      rcases hy' with ⟨hyConst, hyPair⟩
      have hconst := (constNatF_eval zfModel trPred 0 (var 0) _
        (wellScoped_var (d := d + 1) (by omega)) x (choraPushEnv y env) cEnv).1 hyConst
      simp only [choraEvalTerm_var_zero (M := zfModel) y x env _] at hconst
      have hp : ChoraEvalTerm zfModel (liftTerm 1 v) (wellScoped_liftTerm 1 hv)
          x (choraPushEnv y env) = baseObj zfModel zv := by
        rw [choraEvalTerm_liftTerm_succ (M := zfModel) 0 v y x env _]
        rw [choraEvalTerm_liftTerm_zero_auto (M := zfModel) v _ x env]
        rw [choraEvalTerm_proof_irrel zfModel d v _ hv, hvv]
      have hqa : ChoraEvalTerm zfModel (var 0) (wellScoped_var (d := d + 1) (by omega))
          x (choraPushEnv y env) = baseObj zfModel (vnNat.{0} 0) := by
        rw [choraEvalTerm_var_zero (M := zfModel)]
        exact hconst
      have hpair := (zfPairF_eval_zf (trPred := trPred) (dep := d + 1)
        (liftTerm 1 v) (var 0) (var 0) (wellScoped_liftTerm 1 hv)
        (wellScoped_var (d := d + 1) (by omega))
        (wellScoped_var (d := d + 1) (by omega))
        (zfPairF_wellScoped (wellScoped_liftTerm 1 hv)
          (wellScoped_var (d := d + 1) (by omega))
          (wellScoped_var (d := d + 1) (by omega)))
        x (choraPushEnv y env) cEnv (vnNat.{0} 0) (vnNat.{0} 0) hqa hqa).1 hyPair
      rw [hp] at hpair
      exact baseObj_injective zfModel hpair
    · intro hz
      let y : HigherObj zfModel.Carrier := baseObj zfModel (zfModel.natEmbed 0)
      refine ⟨y, ?_⟩
      have hy' : ChoraEvalWith zfModel trPred bodyA hbodyA
          x (choraPushEnv y env) cEnv :=
        (choraEvalWith_proof_irrel zfModel trPred bodyA _ hbodyA
          x (choraPushEnv y env) cEnv).2 (by
            dsimp only [bodyA]
            rw [andF_eval zfModel trPred]
            constructor
            · apply (constNatF_eval zfModel trPred 0 (var 0) _
                (wellScoped_var (d := d + 1) (by omega)) x (choraPushEnv y env) cEnv).2
              rw [choraEvalTerm_var_zero (M := zfModel)]
            · have hp : ChoraEvalTerm zfModel (liftTerm 1 v) (wellScoped_liftTerm 1 hv)
                  x (choraPushEnv y env) = baseObj zfModel zv := by
                rw [choraEvalTerm_liftTerm_succ (M := zfModel) 0 v y x env _]
                rw [choraEvalTerm_liftTerm_zero_auto (M := zfModel) v _ x env]
                rw [choraEvalTerm_proof_irrel zfModel d v _ hv, hvv]
              have hgoal : ChoraEvalTerm zfModel (liftTerm 1 v) (wellScoped_liftTerm 1 hv)
                  x (choraPushEnv y env) =
                    baseObj zfModel (sdPair (vnNat.{0} 0) (vnNat.{0} 0)) := by
                rw [hp, hz]
              have hpack := zfPairF_eval_zf (trPred := trPred) (dep := d + 1)
                (liftTerm 1 v) (var 0) (var 0) (wellScoped_liftTerm 1 hv)
                (wellScoped_var (d := d + 1) (by omega))
                (wellScoped_var (d := d + 1) (by omega))
                (zfPairF_wellScoped (wellScoped_liftTerm 1 hv)
                  (wellScoped_var (d := d + 1) (by omega))
                  (wellScoped_var (d := d + 1) (by omega)))
                x (choraPushEnv y env) cEnv (vnNat.{0} 0) (vnNat.{0} 0)
                (by rw [choraEvalTerm_var_zero (M := zfModel)])
                (by rw [choraEvalTerm_var_zero (M := zfModel)])
              exact hpack.2 hgoal
          )
      exact (choraEvalWith_proof_irrel zfModel trPred bodyA hexs hbodyA
        x (choraPushEnv y env) cEnv).2 hy'
  have hAndA (hAws : WellScopedChora d 0
      (andF (zeroF n) (existsF bodyA)) = true) :
      ChoraEvalWith zfModel trPred (andF (zeroF n) (existsF bodyA)) hAws
          x env cEnv ↔
        kv = 0 ∧ zv = sdPair (vnNat.{0} 0) (vnNat.{0} 0) := by
    rw [andF_eval zfModel trPred]
    exact and_congr (hZero _) (hExA _)
  let innerB : ChoraFormula :=
    andF (constNatF 1 (var 0))
      (zfPairF (liftTerm 2 v) (var 0) (var 1))
  have hinnerB : WellScopedChora (d + 2) 0 innerB = true := by
    dsimp [innerB]
    apply andF_wellScoped
    · exact constNatF_wellScoped 1 (wellScoped_var (d := d + 2) (by omega))
    · exact zfPairF_wellScoped (wellScoped_liftTerm 2 hv)
        (wellScoped_var (d := d + 2) (by omega))
        (wellScoped_var (d := d + 2) (k := 1) (by omega))
  let bodyB : ChoraFormula :=
    andF (succF (var 0) (liftTerm 1 n)) (existsF innerB)
  have hbodyB : WellScopedChora (d + 1) 0 bodyB = true := by
    dsimp [bodyB]
    apply andF_wellScoped
    · exact succF_wellScoped (wellScoped_var (d := d + 1) (by omega))
        (wellScoped_liftTerm 1 hn)
    · exact existsF_wellScoped hinnerB
  have hInnerB (z y : HigherObj zfModel.Carrier) (k : ℕ)
      (hyk : y = baseObj zfModel (vnNat.{0} k))
      (hin : WellScopedChora (d + 2) 0 innerB = true) :
      ChoraEvalWith zfModel trPred innerB hin x
          (choraPushEnv z (choraPushEnv y env)) cEnv ↔
        z = baseObj zfModel (vnNat.{0} 1) ∧
          zv = sdPair (vnNat.{0} 1) (vnNat.{0} k) := by
    constructor
    · intro H
      have H' : ChoraEvalWith zfModel trPred innerB hinnerB x
          (choraPushEnv z (choraPushEnv y env)) cEnv :=
        (choraEvalWith_proof_irrel zfModel trPred innerB hin hinnerB
          x (choraPushEnv z (choraPushEnv y env)) cEnv).1 H
      dsimp only [innerB] at H'
      rw [andF_eval zfModel trPred] at H'
      rcases H' with ⟨hconstEval, hpairEval⟩
      have hz : z = baseObj zfModel (vnNat.{0} 1) := by
        have hc := (constNatF_eval zfModel trPred 1 (var 0) _
          (wellScoped_var (d := d + 2) (by omega)) x
          (choraPushEnv z (choraPushEnv y env)) cEnv).1 hconstEval
        rw [choraEvalTerm_var_zero (M := zfModel)] at hc
        simpa [zfModel] using hc
      have hvar0 : ChoraEvalTerm zfModel (var 0)
          (wellScoped_var (d := d + 2) (by omega)) x
          (choraPushEnv z (choraPushEnv y env)) = baseObj zfModel (vnNat.{0} 1) := by
        rw [choraEvalTerm_var_zero (M := zfModel)]
        exact hz
      have hvar1 : ChoraEvalTerm zfModel (var 1)
          (wellScoped_var (d := d + 2) (k := 1) (by omega)) x
          (choraPushEnv z (choraPushEnv y env)) = baseObj zfModel (vnNat.{0} k) := by
        rw [choraEvalTerm_var_succ_auto (M := zfModel)]
        rw [choraEvalTerm_var_zero (M := zfModel)]
        exact hyk
      have hp2 : ChoraEvalTerm zfModel (liftTerm 2 v) (wellScoped_liftTerm 2 hv) x
          (choraPushEnv z (choraPushEnv y env)) = baseObj zfModel zv := by
        rw [choraEvalTerm_liftTerm_succ (M := zfModel) 1 v z x (choraPushEnv y env) _]
        rw [choraEvalTerm_liftTerm_succ (M := zfModel) 0 v y x env _]
        rw [choraEvalTerm_liftTerm_zero_auto (M := zfModel) v _ x env]
        rw [choraEvalTerm_proof_irrel zfModel d v _ hv, hvv]
      have hp := (zfPairF_eval_zf (trPred := trPred) (dep := d + 2)
        (liftTerm 2 v) (var 0) (var 1) (wellScoped_liftTerm 2 hv)
        (wellScoped_var (d := d + 2) (by omega))
        (wellScoped_var (d := d + 2) (k := 1) (by omega))
        (zfPairF_wellScoped (wellScoped_liftTerm 2 hv)
          (wellScoped_var (d := d + 2) (by omega))
          (wellScoped_var (d := d + 2) (k := 1) (by omega)))
        x (choraPushEnv z (choraPushEnv y env)) cEnv
        (vnNat.{0} 1) (vnNat.{0} k) hvar0 hvar1).1 hpairEval
      rw [hp2] at hp
      exact ⟨hz, baseObj_injective zfModel hp⟩
    · rintro ⟨hz, hzv⟩
      have H' : ChoraEvalWith zfModel trPred innerB hinnerB x
          (choraPushEnv z (choraPushEnv y env)) cEnv := by
        dsimp only [innerB]
        rw [andF_eval zfModel trPred]
        constructor
        · apply (constNatF_eval zfModel trPred 1 (var 0) _
            (wellScoped_var (d := d + 2) (by omega)) x
            (choraPushEnv z (choraPushEnv y env)) cEnv).2
          rw [choraEvalTerm_var_zero (M := zfModel)]
          exact hz
        · have hp2 : ChoraEvalTerm zfModel (liftTerm 2 v) (wellScoped_liftTerm 2 hv) x
              (choraPushEnv z (choraPushEnv y env)) = baseObj zfModel zv := by
            rw [choraEvalTerm_liftTerm_succ (M := zfModel) 1 v z x (choraPushEnv y env) _]
            rw [choraEvalTerm_liftTerm_succ (M := zfModel) 0 v y x env _]
            rw [choraEvalTerm_liftTerm_zero_auto (M := zfModel) v _ x env]
            rw [choraEvalTerm_proof_irrel zfModel d v _ hv, hvv]
          have hgoal : ChoraEvalTerm zfModel (liftTerm 2 v) (wellScoped_liftTerm 2 hv) x
              (choraPushEnv z (choraPushEnv y env)) =
                baseObj zfModel (sdPair (vnNat.{0} 1) (vnNat.{0} k)) := by
            rw [hp2, hzv]
          have hvar0 : ChoraEvalTerm zfModel (var 0)
              (wellScoped_var (d := d + 2) (by omega)) x
              (choraPushEnv z (choraPushEnv y env)) = baseObj zfModel (vnNat.{0} 1) := by
            rw [choraEvalTerm_var_zero (M := zfModel)]
            exact hz
          have hvar1 : ChoraEvalTerm zfModel (var 1)
              (wellScoped_var (d := d + 2) (k := 1) (by omega)) x
              (choraPushEnv z (choraPushEnv y env)) = baseObj zfModel (vnNat.{0} k) := by
            rw [choraEvalTerm_var_succ_auto (M := zfModel)]
            rw [choraEvalTerm_var_zero (M := zfModel)]
            exact hyk
          exact (zfPairF_eval_zf (trPred := trPred) (dep := d + 2)
            (liftTerm 2 v) (var 0) (var 1) (wellScoped_liftTerm 2 hv)
            (wellScoped_var (d := d + 2) (by omega))
            (wellScoped_var (d := d + 2) (k := 1) (by omega))
            (zfPairF_wellScoped (wellScoped_liftTerm 2 hv)
              (wellScoped_var (d := d + 2) (by omega))
              (wellScoped_var (d := d + 2) (k := 1) (by omega)))
            x (choraPushEnv z (choraPushEnv y env)) cEnv
            (vnNat.{0} 1) (vnNat.{0} k) hvar0 hvar1).2 hgoal
      exact (choraEvalWith_proof_irrel zfModel trPred innerB hin hinnerB
        x (choraPushEnv z (choraPushEnv y env)) cEnv).2 H'
  have hExistsInner (y : HigherObj zfModel.Carrier) (k : ℕ)
      (hyk : y = baseObj zfModel (vnNat.{0} k))
      (he : WellScopedChora (d + 1) 0 (existsF innerB) = true) :
      ChoraEvalWith zfModel trPred (existsF innerB) he x (choraPushEnv y env) cEnv ↔
        zv = sdPair (vnNat.{0} 1) (vnNat.{0} k) := by
    constructor
    · rintro ⟨z, hz⟩
      exact ((hInnerB z y k hyk _).1 hz).2
    · intro hzv
      refine ⟨baseObj zfModel (vnNat.{0} 1), ?_⟩
      exact (hInnerB _ y k hyk he).2 ⟨rfl, hzv⟩
  have hB (hbws : WellScopedChora d 0 (existsF bodyB) = true) :
      ChoraEvalWith zfModel trPred (existsF bodyB) hbws x env cEnv ↔
        ∃ k : ℕ, kv = k + 1 ∧ zv = sdPair (vnNat.{0} 1) (vnNat.{0} k) := by
    have hsSucc : WellScopedChora (d + 1) 0 (succF (var 0) (liftTerm 1 n)) = true :=
      succF_wellScoped (wellScoped_var (d := d + 1) (by omega)) (wellScoped_liftTerm 1 hn)
    have hsuccAt (y : HigherObj zfModel.Carrier) (k : ℕ)
        (hyk : y = baseObj zfModel (vnNat.{0} k))
        (hs : WellScopedChora (d + 1) 0 (succF (var 0) (liftTerm 1 n)) = true)
        (hkv : kv = k + 1) :
        ChoraEvalWith zfModel trPred (succF (var 0) (liftTerm 1 n)) hs
          x (choraPushEnv y env) cEnv := by
      have hku : ChoraEvalTerm zfModel (var 0)
          (wellScoped_var (d := d + 1) (by omega)) x (choraPushEnv y env) =
            baseObj zfModel (zfModel.natEmbed k) := by
        rw [choraEvalTerm_var_zero (M := zfModel)]
        simpa [zfModel] using hyk
      have hlift : ChoraEvalTerm zfModel (liftTerm 1 n) (wellScoped_liftTerm 1 hn)
          x (choraPushEnv y env) = baseObj zfModel (zfModel.natEmbed (k + 1)) := by
        rw [choraEvalTerm_liftTerm_succ (M := zfModel) 0 n y x env _]
        rw [choraEvalTerm_liftTerm_zero_auto (M := zfModel) n _ x env]
        rw [choraEvalTerm_proof_irrel zfModel d n _ hn, hnv, hkv]
      rw [succF_eval_nat_left zfModel trPred (var 0) (liftTerm 1 n) hs
        (wellScoped_var (d := d + 1) (by omega)) (wellScoped_liftTerm 1 hn)
        x (choraPushEnv y env) cEnv k hku]
      exact hlift
    constructor
    · rintro ⟨y, hy⟩
      have hyBody : ChoraEvalWith zfModel trPred bodyB hbodyB
          x (choraPushEnv y env) cEnv :=
        (choraEvalWith_proof_irrel zfModel trPred bodyB hbws hbodyB
          x (choraPushEnv y env) cEnv).1 hy
      dsimp only [bodyB] at hyBody
      rw [andF_eval zfModel trPred] at hyBody
      rcases hyBody with ⟨hsuccEval, hinnerEval⟩
      have hsuccCan : ChoraEvalWith zfModel trPred
          (succF (var 0) (liftTerm 1 n)) hsSucc
          x (choraPushEnv y env) cEnv :=
        (choraEvalWith_proof_irrel zfModel trPred
          (succF (var 0) (liftTerm 1 n)) _ hsSucc
          x (choraPushEnv y env) cEnv).1 hsuccEval
      have hliftN : ChoraEvalTerm zfModel (liftTerm 1 n) (wellScoped_liftTerm 1 hn)
          x (choraPushEnv y env) = baseObj zfModel (zfModel.natEmbed kv) := by
        rw [choraEvalTerm_liftTerm_succ (M := zfModel) 0 n y x env _]
        rw [choraEvalTerm_liftTerm_zero_auto (M := zfModel) n _ x env]
        rw [choraEvalTerm_proof_irrel zfModel d n _ hn, hnv]
      have hsf := (succF_eval zfModel trPred (var 0) (liftTerm 1 n) hsSucc
        (wellScoped_var (d := d + 1) (by omega)) (wellScoped_liftTerm 1 hn)
        x (choraPushEnv y env) cEnv).1 hsuccCan
      rw [choraEvalTerm_var_zero (M := zfModel), hliftN] at hsf
      rcases exists_baseObj_of_zero hsf.1 with ⟨yval, hyval⟩
      have hmemObj : higherMem zfModel (baseObj zfModel yval)
          (baseObj zfModel (vnNat.{0} kv)) := by
        have hmem := (hsf.2.2 y).2 (Or.inr rfl)
        rw [hyval] at hmem
        simpa [zfModel] using hmem
      have hmem : yval ∈ vnNat.{0} kv := by
        rcases (higherMem_baseObj_iff (M := zfModel) (x := vnNat.{0} kv)
          (baseObj zfModel yval)).1 hmemObj with
          ⟨w, hw, hwin⟩
        have hw' : yval = w := baseObj_injective zfModel hw
        simpa [hw'] using hwin
      rcases exists_eq_vnNat_of_mem hmem with ⟨k, -, hyvalNat⟩
      have hyk : y = baseObj zfModel (vnNat.{0} k) := by
        rw [hyval, hyvalNat]
      have hku : ChoraEvalTerm zfModel (var 0)
          (wellScoped_var (d := d + 1) (by omega)) x (choraPushEnv y env) =
            baseObj zfModel (zfModel.natEmbed k) := by
        rw [choraEvalTerm_var_zero (M := zfModel)]
        simpa [zfModel] using hyk
      have hreach := (succF_eval_nat_left zfModel trPred (var 0) (liftTerm 1 n) hsSucc
        (wellScoped_var (d := d + 1) (by omega)) (wellScoped_liftTerm 1 hn)
        x (choraPushEnv y env) cEnv k hku).1 hsuccCan
      rw [choraEvalTerm_proof_irrel zfModel (d + 1) (liftTerm 1 n)
        _ (wellScoped_liftTerm 1 hn), hliftN] at hreach
      have hkv : kv = k + 1 := by
        apply vnNat_injective
        simpa [zfModel] using baseObj_injective zfModel hreach
      refine ⟨k, hkv, ?_⟩
      exact (hExistsInner y k hyk _).1 hinnerEval
    · rintro ⟨k, hkv, hzv⟩
      let y : HigherObj zfModel.Carrier := baseObj zfModel (vnNat.{0} k)
      have hyk : y = baseObj zfModel (vnNat.{0} k) := rfl
      refine ⟨y, ?_⟩
      have hyBody : ChoraEvalWith zfModel trPred bodyB hbodyB
          x (choraPushEnv y env) cEnv := by
        dsimp only [bodyB]
        rw [andF_eval zfModel trPred]
        constructor
        · exact hsuccAt y k hyk _ hkv
        · exact (hExistsInner y k hyk _).2 hzv
      exact (choraEvalWith_proof_irrel zfModel trPred bodyB hbws hbodyB
        x (choraPushEnv y env) cEnv).2 hyBody
  have hcan : WellScopedChora d 0
      (andF (stdNatF n)
        (andF (baseF v)
          (orF
            (andF (zeroF n)
              (existsF (andF (constNatF 0 (var 0))
                (zfPairF (liftTerm 1 v) (var 0) (var 0)))))
            (existsF (andF (succF (var 0) (liftTerm 1 n))
              (existsF (andF (constNatF 1 (var 0))
                (zfPairF (liftTerm 2 v) (var 0) (var 1))))))))) = true := by
    simpa only [mkAstVarF] using h
  rw [choraEvalWith_proof_irrel zfModel trPred (mkAstVarF n v) h hcan x env cEnv]
  delta mkAstVarF
  simp only [andF_eval zfModel trPred, orF_eval zfModel trPred,
    stdNatF_eval zfModel trPred n _ hn x env cEnv,
    baseF_eval zfModel trPred v _ hv x env cEnv,
    choraEvalTerm_proof_irrel zfModel d n _ hn,
    choraEvalTerm_proof_irrel zfModel d v _ hv, hnv, hvv]
  constructor
  · rintro ⟨⟨j, _⟩, -, hAB⟩
    rcases hAB with hAEval | hBEval
    · rcases (hAndA _).1 hAEval with ⟨hkv0, hzv⟩
      refine ⟨.x, ?_, ?_⟩
      · rw [hkv0]
        rfl
      · rw [hzv]
        rfl
    · rcases (hB _).1 hBEval with ⟨k, hkvk, hzv⟩
      refine ⟨.b (SDIdx.ofNat k), ?_, ?_⟩
      · rw [hkvk]
        simp [sdVarNat, SDIdx.toNat_ofNat]
      · rw [hzv]
        simp [sdVarZF, sdPair, SDIdx.toNat_ofNat]
  · rintro ⟨u, hu, hzu⟩
    refine ⟨⟨kv, rfl⟩, rfl, ?_⟩
    cases u with
    | x =>
        apply Or.inl
        apply (hAndA _).2
        constructor
        · simpa [sdVarNat] using hu.symm
        · simpa [sdVarZF, sdPair] using hzu
    | b i =>
        apply Or.inr
        apply (hB _).2
        refine ⟨i.toNat, ?_, ?_⟩
        · simpa [sdVarNat] using hu.symm
        · simpa [sdVarZF, sdPair] using hzu
