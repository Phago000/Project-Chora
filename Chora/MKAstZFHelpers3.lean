/-
Copyright (c) 2026 Project Chora. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Project Chora
-/
module

public import Chora.MKAstZFHelpers2

/-!
# Unary-code and tagged-tree helper evaluations
-/

set_option linter.style.longLine false
set_option linter.unusedSimpArgs false
set_option linter.style.multiGoal false
set_option linter.longDeclaration false
@[expose] public section

universe u

/-- Evaluation of a tagged unary natural-number code. -/
theorem mkAstNatUnaryF_eval
    (trPred : HigherObj zfModel.Carrier → HigherObj zfModel.Carrier → Prop)
    {d : ℕ} (tag : ℕ) (a out : ChoraTerm)
    (ha : WellScopedChoraTerm d a = true)
    (ho : WellScopedChoraTerm d out = true)
    (h : WellScopedChora d 0 (mkAstNatUnaryF tag a out) = true)
    (x : HigherObj zfModel.Carrier) (env : Fin d → HigherObj zfModel.Carrier)
    (cEnv : Fin 0 → MetaClass zfModel.Carrier)
    (m q : ℕ)
    (ham : ChoraEvalTerm zfModel a ha x env = baseObj zfModel (zfModel.natEmbed m))
    (hqo : ChoraEvalTerm zfModel out ho x env = baseObj zfModel (zfModel.natEmbed q)) :
    ChoraEvalWith zfModel trPred (mkAstNatUnaryF tag a out) h x env cEnv ↔
      q = 1 + Nat.pair tag m := by
  let body : ChoraFormula :=
    andF (constNatF tag (var 1))
      (andF (natPairF (var 1) (liftTerm 2 a) (var 0))
        (succF (var 0) (liftTerm 2 out)))
  let e2 : ChoraFormula := existsF body
  let e1 : ChoraFormula := existsF e2
  have hconstWs : WellScopedChora (d + 2) 0 (constNatF tag (var 1)) = true :=
    constNatF_wellScoped tag (wellScoped_var (d := d + 2) (k := 1) (by omega))
  have hpairWs : WellScopedChora (d + 2) 0
      (natPairF (var 1) (liftTerm 2 a) (var 0)) = true :=
    natPairF_wellScoped (wellScoped_var (d := d + 2) (k := 1) (by omega))
      (wellScoped_liftTerm 2 ha) (wellScoped_var (d := d + 2) (by omega))
  have hsuccWs : WellScopedChora (d + 2) 0
      (succF (var 0) (liftTerm 2 out)) = true :=
    succF_wellScoped (wellScoped_var (d := d + 2) (by omega))
      (wellScoped_liftTerm 2 ho)
  have hrest : WellScopedChora (d + 2) 0
      (andF (natPairF (var 1) (liftTerm 2 a) (var 0))
        (succF (var 0) (liftTerm 2 out))) = true :=
    andF_wellScoped hpairWs hsuccWs
  have hbody : WellScopedChora (d + 2) 0 body = true := by
    dsimp [body]
    exact andF_wellScoped hconstWs hrest
  have he2 : WellScopedChora (d + 1) 0 e2 = true := existsF_wellScoped hbody
  have he1 : WellScopedChora d 0 e1 = true := existsF_wellScoped he2
  have hcan : WellScopedChora d 0 e1 = true := by
    simpa only [e1, e2, body, mkAstNatUnaryF] using h
  change ChoraEvalWith zfModel trPred e1 hcan x env cEnv ↔
    q = 1 + Nat.pair tag m
  rw [choraEvalWith_proof_irrel zfModel trPred e1 hcan he1 x env cEnv]
  constructor
  · intro H
    rcases (existsF_eval zfModel trPred e2 he1 x env cEnv).1 H with ⟨y0, H0⟩
    let env1 : Fin (d + 1) → HigherObj zfModel.Carrier := choraPushEnv y0 env
    have H0' : ChoraEvalWith zfModel trPred e2 he2 x env1 cEnv :=
      (choraEvalWith_proof_irrel zfModel trPred e2 he1 he2 x env1 cEnv).1 H0
    rcases (existsF_eval zfModel trPred body he2 x env1 cEnv).1 H0' with ⟨y1, H1⟩
    let env2 : Fin (d + 2) → HigherObj zfModel.Carrier := choraPushEnv y1 env1
    have H1' : ChoraEvalWith zfModel trPred body hbody x env2 cEnv :=
      (choraEvalWith_proof_irrel zfModel trPred body he2 hbody x env2 cEnv).1 H1
    dsimp only [body] at H1'
    have H2 := (andF_eval zfModel trPred (constNatF tag (var 1))
      (andF (natPairF (var 1) (liftTerm 2 a) (var 0))
        (succF (var 0) (liftTerm 2 out))) hbody x env2 cEnv).1 H1'
    have H2r : ChoraEvalWith zfModel trPred
        (andF (natPairF (var 1) (liftTerm 2 a) (var 0))
          (succF (var 0) (liftTerm 2 out))) hrest x env2 cEnv :=
      (choraEvalWith_proof_irrel zfModel trPred
        (andF (natPairF (var 1) (liftTerm 2 a) (var 0))
          (succF (var 0) (liftTerm 2 out))) _ hrest x env2 cEnv).1 H2.2
    have H3 := (andF_eval zfModel trPred
      (natPairF (var 1) (liftTerm 2 a) (var 0))
      (succF (var 0) (liftTerm 2 out)) hrest x env2 cEnv).1 H2r
    have hconstCan : ChoraEvalWith zfModel trPred (constNatF tag (var 1))
        hconstWs x env2 cEnv :=
      (choraEvalWith_proof_irrel zfModel trPred (constNatF tag (var 1))
        _ hconstWs x env2 cEnv).1 H2.1
    have hconstEval := (constNatF_eval zfModel trPred tag (var 1) hconstWs
      (wellScoped_var (d := d + 2) (k := 1) (by omega)) x env2 cEnv).1 hconstCan
    have hvar1 : ChoraEvalTerm zfModel (var 1)
        (wellScoped_var (d := d + 2) (k := 1) (by omega)) x env2 = y0 := by
      rw [choraEvalTerm_var_succ_auto (M := zfModel),
        choraEvalTerm_var_zero (M := zfModel)]
    have hvar0 : ChoraEvalTerm zfModel (var 0)
        (wellScoped_var (d := d + 2) (by omega)) x env2 = y1 := by
      rw [choraEvalTerm_var_zero (M := zfModel)]
    rw [hvar1] at hconstEval
    have hpairEval := (natPairF_eval zfModel trPred (var 1) (liftTerm 2 a) (var 0)
      (wellScoped_var (d := d + 2) (k := 1) (by omega))
      (wellScoped_liftTerm 2 ha) (wellScoped_var (d := d + 2) (by omega))
      _ x env2 cEnv).1 H3.1
    rcases hpairEval with ⟨m1, n1, q1, hm1, hn1, hq1, hpareq⟩
    rw [hvar1] at hm1
    rw [hconstEval] at hm1
    have hma : ChoraEvalTerm zfModel (liftTerm 2 a) (wellScoped_liftTerm 2 ha)
        x env2 = baseObj zfModel (zfModel.natEmbed m) := by
      rw [choraEvalTerm_liftTerm_succ (M := zfModel) 1 a y1 x env1 _]
      rw [choraEvalTerm_liftTerm_succ (M := zfModel) 0 a y0 x env _]
      rw [choraEvalTerm_liftTerm_zero_auto (M := zfModel) a _ x env]
      rw [choraEvalTerm_proof_irrel zfModel d a _ ha, ham]
    rw [hma] at hn1
    have hm1eq : m1 = tag := (vnNat_injective (baseObj_injective zfModel hm1)).symm
    have hn1eq : n1 = m := (vnNat_injective (baseObj_injective zfModel hn1)).symm
    rw [hm1eq, hn1eq] at hpareq
    have hq1eq : y1 = baseObj zfModel (zfModel.natEmbed (Nat.pair tag m)) := by
      rw [← hvar0, hq1, ← hpareq]
    have hsuccCan : ChoraEvalWith zfModel trPred
        (succF (var 0) (liftTerm 2 out)) hsuccWs x env2 cEnv :=
      (choraEvalWith_proof_irrel zfModel trPred
        (succF (var 0) (liftTerm 2 out)) _ hsuccWs x env2 cEnv).1 H3.2
    have hku : ChoraEvalTerm zfModel (var 0)
        (wellScoped_var (d := d + 2) (by omega)) x env2 =
          baseObj zfModel (zfModel.natEmbed (Nat.pair tag m)) := by
      rw [hvar0, hq1eq]
    have hsuccEval := (succF_eval_nat_left zfModel trPred (var 0) (liftTerm 2 out)
      hsuccWs (wellScoped_var (d := d + 2) (by omega))
      (wellScoped_liftTerm 2 ho) x env2 cEnv (Nat.pair tag m) hku).1 hsuccCan
    have hlo : ChoraEvalTerm zfModel (liftTerm 2 out) (wellScoped_liftTerm 2 ho)
        x env2 = baseObj zfModel (zfModel.natEmbed q) := by
      rw [choraEvalTerm_liftTerm_succ (M := zfModel) 1 out y1 x env1 _]
      rw [choraEvalTerm_liftTerm_succ (M := zfModel) 0 out y0 x env _]
      rw [choraEvalTerm_liftTerm_zero_auto (M := zfModel) out _ x env]
      rw [choraEvalTerm_proof_irrel zfModel d out _ ho, hqo]
    rw [hlo] at hsuccEval
    have hqEq : q = Nat.pair tag m + 1 := vnNat_injective (baseObj_injective zfModel hsuccEval)
    omega
  · intro hq
    let y0 : HigherObj zfModel.Carrier := baseObj zfModel (zfModel.natEmbed tag)
    let y1 : HigherObj zfModel.Carrier := baseObj zfModel (zfModel.natEmbed (Nat.pair tag m))
    let env1 : Fin (d + 1) → HigherObj zfModel.Carrier := choraPushEnv y0 env
    let env2 : Fin (d + 2) → HigherObj zfModel.Carrier := choraPushEnv y1 env1
    have hvar1 : ChoraEvalTerm zfModel (var 1)
        (wellScoped_var (d := d + 2) (k := 1) (by omega)) x env2 = y0 := by
      rw [choraEvalTerm_var_succ_auto (M := zfModel),
        choraEvalTerm_var_zero (M := zfModel)]
    have hvar0 : ChoraEvalTerm zfModel (var 0)
        (wellScoped_var (d := d + 2) (by omega)) x env2 = y1 := by
      rw [choraEvalTerm_var_zero (M := zfModel)]
    have hma : ChoraEvalTerm zfModel (liftTerm 2 a) (wellScoped_liftTerm 2 ha)
        x env2 = baseObj zfModel (zfModel.natEmbed m) := by
      rw [choraEvalTerm_liftTerm_succ (M := zfModel) 1 a y1 x env1 _]
      rw [choraEvalTerm_liftTerm_succ (M := zfModel) 0 a y0 x env _]
      rw [choraEvalTerm_liftTerm_zero_auto (M := zfModel) a _ x env]
      rw [choraEvalTerm_proof_irrel zfModel d a _ ha, ham]
    have hlo : ChoraEvalTerm zfModel (liftTerm 2 out) (wellScoped_liftTerm 2 ho)
        x env2 = baseObj zfModel (zfModel.natEmbed q) := by
      rw [choraEvalTerm_liftTerm_succ (M := zfModel) 1 out y1 x env1 _]
      rw [choraEvalTerm_liftTerm_succ (M := zfModel) 0 out y0 x env _]
      rw [choraEvalTerm_liftTerm_zero_auto (M := zfModel) out _ x env]
      rw [choraEvalTerm_proof_irrel zfModel d out _ ho, hqo]
    have hconstEval : ChoraEvalWith zfModel trPred (constNatF tag (var 1))
        hconstWs x env2 cEnv :=
      (constNatF_eval zfModel trPred tag (var 1) hconstWs
        (wellScoped_var (d := d + 2) (k := 1) (by omega)) x env2 cEnv).2 (by
          rw [hvar1])
    have hpairEval : ChoraEvalWith zfModel trPred
        (natPairF (var 1) (liftTerm 2 a) (var 0)) hpairWs x env2 cEnv :=
      (natPairF_eval zfModel trPred (var 1) (liftTerm 2 a) (var 0)
        (wellScoped_var (d := d + 2) (k := 1) (by omega))
        (wellScoped_liftTerm 2 ha) (wellScoped_var (d := d + 2) (by omega))
        hpairWs x env2 cEnv).2 (by
          refine ⟨tag, m, Nat.pair tag m, ?_, ?_, ?_, rfl⟩
          · rw [hvar1]
          · rw [hma]
          · rw [hvar0])
    have hsuccEval : ChoraEvalWith zfModel trPred
        (succF (var 0) (liftTerm 2 out)) hsuccWs x env2 cEnv := by
      have hku : ChoraEvalTerm zfModel (var 0)
          (wellScoped_var (d := d + 2) (by omega)) x env2 =
            baseObj zfModel (zfModel.natEmbed (Nat.pair tag m)) := by
        rw [hvar0]
      refine (succF_eval_nat_left zfModel trPred (var 0) (liftTerm 2 out)
        hsuccWs (wellScoped_var (d := d + 2) (by omega))
        (wellScoped_liftTerm 2 ho) x env2 cEnv (Nat.pair tag m) hku).2 ?_
      rw [hlo]
      have hq' : q = Nat.pair tag m + 1 := by omega
      rw [hq']
    have hrestEval : ChoraEvalWith zfModel trPred
        (andF (natPairF (var 1) (liftTerm 2 a) (var 0))
          (succF (var 0) (liftTerm 2 out))) hrest x env2 cEnv :=
      (andF_eval zfModel trPred (natPairF (var 1) (liftTerm 2 a) (var 0))
        (succF (var 0) (liftTerm 2 out)) hrest x env2 cEnv).2 ⟨hpairEval, hsuccEval⟩
    have hbodyEval : ChoraEvalWith zfModel trPred body hbody x env2 cEnv := by
      dsimp only [body]
      exact (andF_eval zfModel trPred (constNatF tag (var 1))
        (andF (natPairF (var 1) (liftTerm 2 a) (var 0))
          (succF (var 0) (liftTerm 2 out))) hbody x env2 cEnv).2
        ⟨hconstEval, hrestEval⟩
    have hbodyEval2 : ChoraEvalWith zfModel trPred body he2 x env2 cEnv :=
      (choraEvalWith_proof_irrel zfModel trPred body hbody he2 x env2 cEnv).2 hbodyEval
    have he2Eval : ChoraEvalWith zfModel trPred e2 he2 x env1 cEnv :=
      (existsF_eval zfModel trPred body he2 x env1 cEnv).2 ⟨y1, hbodyEval2⟩
    have he2Eval1 : ChoraEvalWith zfModel trPred e2 he1 x env1 cEnv :=
      (choraEvalWith_proof_irrel zfModel trPred e2 he1 he2 x env1 cEnv).2 he2Eval
    exact (existsF_eval zfModel trPred e2 he1 x env cEnv).2 ⟨y0, he2Eval1⟩
