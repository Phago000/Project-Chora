/-
Copyright (c) 2026 Project Chora. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Project Chora
-/
module

public import Chora.MKAstZFHelpers

/-!
# Arithmetic and tree helper evaluations for the mirrored MK syntax graph
-/

set_option linter.style.longLine false
set_option linter.unusedSimpArgs false
set_option linter.style.multiGoal false
set_option linter.longDeclaration false
@[expose] public section

universe u

/-- Evaluation of a tagged binary natural-number code. -/
theorem mkAstNatBinF_eval
    (trPred : HigherObj zfModel.Carrier → HigherObj zfModel.Carrier → Prop)
    {d : ℕ} (tag : ℕ) (a b out : ChoraTerm)
    (ha : WellScopedChoraTerm d a = true)
    (hb : WellScopedChoraTerm d b = true)
    (ho : WellScopedChoraTerm d out = true)
    (h : WellScopedChora d 0 (mkAstNatBinF tag a b out) = true)
    (x : HigherObj zfModel.Carrier) (env : Fin d → HigherObj zfModel.Carrier)
    (cEnv : Fin 0 → MetaClass zfModel.Carrier)
    (m n q : ℕ)
    (ham : ChoraEvalTerm zfModel a ha x env = baseObj zfModel (zfModel.natEmbed m))
    (hbn : ChoraEvalTerm zfModel b hb x env = baseObj zfModel (zfModel.natEmbed n))
    (hqo : ChoraEvalTerm zfModel out ho x env = baseObj zfModel (zfModel.natEmbed q)) :
    ChoraEvalWith zfModel trPred (mkAstNatBinF tag a b out) h x env cEnv ↔
      q = 1 + Nat.pair tag (Nat.pair m n) := by
  let body : ChoraFormula :=
    andF (natPairF (liftTerm 3 a) (liftTerm 3 b) (var 2))
      (andF (constNatF tag (var 1))
        (andF (natPairF (var 1) (var 2) (var 0))
          (succF (var 0) (liftTerm 3 out))))
  let e3 : ChoraFormula := existsF body
  let e2 : ChoraFormula := existsF e3
  let e1 : ChoraFormula := existsF e2
  have hpair1Ws : WellScopedChora (d + 3) 0
      (natPairF (liftTerm 3 a) (liftTerm 3 b) (var 2)) = true :=
    natPairF_wellScoped (wellScoped_liftTerm 3 ha) (wellScoped_liftTerm 3 hb)
      (wellScoped_var (d := d + 3) (k := 2) (by omega))
  have hconstWs : WellScopedChora (d + 3) 0 (constNatF tag (var 1)) = true :=
    constNatF_wellScoped tag (wellScoped_var (d := d + 3) (k := 1) (by omega))
  have hpair2Ws : WellScopedChora (d + 3) 0
      (natPairF (var 1) (var 2) (var 0)) = true :=
    natPairF_wellScoped (wellScoped_var (d := d + 3) (k := 1) (by omega))
      (wellScoped_var (d := d + 3) (k := 2) (by omega))
      (wellScoped_var (d := d + 3) (by omega))
  have hsuccWs : WellScopedChora (d + 3) 0
      (succF (var 0) (liftTerm 3 out)) = true :=
    succF_wellScoped (wellScoped_var (d := d + 3) (by omega))
      (wellScoped_liftTerm 3 ho)
  have hrest2 : WellScopedChora (d + 3) 0
      (andF (natPairF (var 1) (var 2) (var 0))
        (succF (var 0) (liftTerm 3 out))) = true :=
    andF_wellScoped hpair2Ws hsuccWs
  have hrest : WellScopedChora (d + 3) 0
      (andF (constNatF tag (var 1))
        (andF (natPairF (var 1) (var 2) (var 0))
          (succF (var 0) (liftTerm 3 out)))) = true :=
    andF_wellScoped hconstWs hrest2
  have hbody : WellScopedChora (d + 3) 0 body = true := by
    dsimp [body]
    exact andF_wellScoped hpair1Ws hrest
  have he3 : WellScopedChora (d + 2) 0 e3 = true := existsF_wellScoped hbody
  have he2 : WellScopedChora (d + 1) 0 e2 = true := existsF_wellScoped he3
  have he1 : WellScopedChora d 0 e1 = true := existsF_wellScoped he2
  have hcan : WellScopedChora d 0 e1 = true := by
    simpa only [e1, e2, e3, body, mkAstNatBinF] using h
  change ChoraEvalWith zfModel trPred e1 hcan x env cEnv ↔
    q = 1 + Nat.pair tag (Nat.pair m n)
  rw [choraEvalWith_proof_irrel zfModel trPred e1 hcan he1 x env cEnv]
  constructor
  · intro H
    rcases (existsF_eval zfModel trPred e2 he1 x env cEnv).1 H with ⟨y0, H0⟩
    let env1 : Fin (d + 1) → HigherObj zfModel.Carrier := choraPushEnv y0 env
    have H0' : ChoraEvalWith zfModel trPred e2 he2 x env1 cEnv :=
      (choraEvalWith_proof_irrel zfModel trPred e2 he1 he2 x env1 cEnv).1 H0
    rcases (existsF_eval zfModel trPred e3 he2 x env1 cEnv).1 H0' with ⟨y1, H1⟩
    let env2 : Fin (d + 2) → HigherObj zfModel.Carrier := choraPushEnv y1 env1
    have H1' : ChoraEvalWith zfModel trPred e3 he3 x env2 cEnv :=
      (choraEvalWith_proof_irrel zfModel trPred e3 he2 he3 x env2 cEnv).1 H1
    rcases (existsF_eval zfModel trPred body he3 x env2 cEnv).1 H1' with ⟨y2, H2⟩
    let env3 : Fin (d + 3) → HigherObj zfModel.Carrier := choraPushEnv y2 env2
    have H2' : ChoraEvalWith zfModel trPred body hbody x env3 cEnv :=
      (choraEvalWith_proof_irrel zfModel trPred body he3 hbody x env3 cEnv).1 H2
    dsimp only [body] at H2'
    have H3 := (andF_eval zfModel trPred
      (natPairF (liftTerm 3 a) (liftTerm 3 b) (var 2))
      (andF (constNatF tag (var 1))
        (andF (natPairF (var 1) (var 2) (var 0))
          (succF (var 0) (liftTerm 3 out)))) hbody x env3 cEnv).1 H2'
    have H3r : ChoraEvalWith zfModel trPred
        (andF (constNatF tag (var 1))
          (andF (natPairF (var 1) (var 2) (var 0))
            (succF (var 0) (liftTerm 3 out)))) hrest x env3 cEnv :=
      (choraEvalWith_proof_irrel zfModel trPred
        (andF (constNatF tag (var 1))
          (andF (natPairF (var 1) (var 2) (var 0))
            (succF (var 0) (liftTerm 3 out)))) _ hrest x env3 cEnv).1 H3.2
    have hc3 := (andF_eval zfModel trPred (constNatF tag (var 1))
      (andF (natPairF (var 1) (var 2) (var 0))
        (succF (var 0) (liftTerm 3 out))) hrest x env3 cEnv).1 H3r
    have hc3r : ChoraEvalWith zfModel trPred
        (andF (natPairF (var 1) (var 2) (var 0))
          (succF (var 0) (liftTerm 3 out))) hrest2 x env3 cEnv :=
      (choraEvalWith_proof_irrel zfModel trPred
        (andF (natPairF (var 1) (var 2) (var 0))
          (succF (var 0) (liftTerm 3 out))) _ hrest2 x env3 cEnv).1 hc3.2
    have hp2 := (andF_eval zfModel trPred (natPairF (var 1) (var 2) (var 0))
      (succF (var 0) (liftTerm 3 out)) hrest2 x env3 cEnv).1 hc3r
    have hp1 := H3.1
    have hconst := hc3.1
    have hsucc := hp2.2
    have hla : ChoraEvalTerm zfModel (liftTerm 3 a) (wellScoped_liftTerm 3 ha) x env3 =
        baseObj zfModel (zfModel.natEmbed m) := by
      rw [choraEvalTerm_liftTerm_succ (M := zfModel) 2 a y2 x env2 _]
      rw [choraEvalTerm_liftTerm_succ (M := zfModel) 1 a y1 x env1 _]
      rw [choraEvalTerm_liftTerm_succ (M := zfModel) 0 a y0 x env _]
      rw [choraEvalTerm_liftTerm_zero_auto (M := zfModel) a _ x env]
      rw [choraEvalTerm_proof_irrel zfModel d a _ ha, ham]
    have hlb : ChoraEvalTerm zfModel (liftTerm 3 b) (wellScoped_liftTerm 3 hb) x env3 =
        baseObj zfModel (zfModel.natEmbed n) := by
      rw [choraEvalTerm_liftTerm_succ (M := zfModel) 2 b y2 x env2 _]
      rw [choraEvalTerm_liftTerm_succ (M := zfModel) 1 b y1 x env1 _]
      rw [choraEvalTerm_liftTerm_succ (M := zfModel) 0 b y0 x env _]
      rw [choraEvalTerm_liftTerm_zero_auto (M := zfModel) b _ x env]
      rw [choraEvalTerm_proof_irrel zfModel d b _ hb, hbn]
    have hlo : ChoraEvalTerm zfModel (liftTerm 3 out) (wellScoped_liftTerm 3 ho) x env3 =
        baseObj zfModel (zfModel.natEmbed q) := by
      rw [choraEvalTerm_liftTerm_succ (M := zfModel) 2 out y2 x env2 _]
      rw [choraEvalTerm_liftTerm_succ (M := zfModel) 1 out y1 x env1 _]
      rw [choraEvalTerm_liftTerm_succ (M := zfModel) 0 out y0 x env _]
      rw [choraEvalTerm_liftTerm_zero_auto (M := zfModel) out _ x env]
      rw [choraEvalTerm_proof_irrel zfModel d out _ ho, hqo]
    have hvar2 : ChoraEvalTerm zfModel (var 2) (wellScoped_var (d := d + 3) (by omega)) x env3 = y0 := by
      rw [choraEvalTerm_var_succ_auto (M := zfModel), choraEvalTerm_var_succ_auto (M := zfModel),
        choraEvalTerm_var_zero (M := zfModel)]
    have hvar1 : ChoraEvalTerm zfModel (var 1) (wellScoped_var (d := d + 3) (by omega)) x env3 = y1 := by
      rw [choraEvalTerm_var_succ_auto (M := zfModel), choraEvalTerm_var_zero (M := zfModel)]
    have hvar0 : ChoraEvalTerm zfModel (var 0) (wellScoped_var (d := d + 3) (by omega)) x env3 = y2 := by
      rw [choraEvalTerm_var_zero (M := zfModel)]
    have e1 := (natPairF_eval zfModel trPred (liftTerm 3 a) (liftTerm 3 b) (var 2)
      (wellScoped_liftTerm 3 ha) (wellScoped_liftTerm 3 hb)
      (wellScoped_var (d := d + 3) (by omega)) _ x env3 cEnv).1 hp1
    rcases e1 with ⟨m1, n1, q0, hm1, hn1, hq0, hpair0⟩
    rw [hla] at hm1
    rw [hlb] at hn1
    rw [hvar2] at hq0
    have hm1eq : m = m1 := by
      exact vnNat_injective (baseObj_injective zfModel hm1)
    have hn1eq : n = n1 := by
      exact vnNat_injective (baseObj_injective zfModel hn1)
    have hq0eq : y0 = baseObj zfModel (zfModel.natEmbed q0) := hq0
    rw [← hm1eq, ← hn1eq] at hpair0
    have hconstCan : ChoraEvalWith zfModel trPred (constNatF tag (var 1))
        hconstWs x env3 cEnv :=
      (choraEvalWith_proof_irrel zfModel trPred (constNatF tag (var 1))
        _ hconstWs x env3 cEnv).1 hconst
    have hconstEval := (constNatF_eval zfModel trPred tag (var 1) hconstWs
      (wellScoped_var (d := d + 3) (by omega)) x env3 cEnv).1 hconstCan
    rw [hvar1] at hconstEval
    have hpair2 := (natPairF_eval zfModel trPred (var 1) (var 2) (var 0)
      (wellScoped_var (d := d + 3) (by omega))
      (wellScoped_var (d := d + 3) (by omega))
      (wellScoped_var (d := d + 3) (by omega)) _ x env3 cEnv).1 hp2.1
    rcases hpair2 with ⟨m2, n2, q2, hm2, hn2, hq2, hpair2eq⟩
    rw [hvar1] at hm2
    rw [hvar2] at hn2
    rw [hvar0] at hq2
    rw [hconstEval] at hm2
    rw [hq0eq] at hn2
    have hm2eq : m2 = tag :=
      (vnNat_injective (baseObj_injective zfModel hm2)).symm
    have hn2eq : n2 = q0 :=
      (vnNat_injective (baseObj_injective zfModel hn2)).symm
    rw [hm2eq, hn2eq] at hpair2eq
    have hy2 : y2 = baseObj zfModel (zfModel.natEmbed (Nat.pair tag q0)) := by
      rw [hq2, hpair2eq]
    have hku : ChoraEvalTerm zfModel (var 0) (wellScoped_var (d := d + 3) (by omega)) x env3 =
        baseObj zfModel (zfModel.natEmbed (Nat.pair tag q0)) := by
      rw [hvar0, hy2]
    have hsuccCan : ChoraEvalWith zfModel trPred
        (succF (var 0) (liftTerm 3 out)) hsuccWs x env3 cEnv :=
      (choraEvalWith_proof_irrel zfModel trPred
        (succF (var 0) (liftTerm 3 out)) _ hsuccWs x env3 cEnv).1 hsucc
    have hsuccEval := (succF_eval_nat_left zfModel trPred (var 0) (liftTerm 3 out)
      hsuccWs (wellScoped_var (d := d + 3) (by omega))
      (wellScoped_liftTerm 3 ho) x env3 cEnv (Nat.pair tag q0) hku).1 hsuccCan
    have hqEq : q = Nat.pair tag q0 + 1 := by
      have h' := hsuccEval
      rw [hlo] at h'
      have hq' : q = Nat.pair tag q0 + 1 :=
        vnNat_injective (baseObj_injective zfModel h')
      omega
    rw [hqEq, hpair0]
    omega
  · intro hq
    let y0 : HigherObj zfModel.Carrier :=
      baseObj zfModel (zfModel.natEmbed (Nat.pair m n))
    let y1 : HigherObj zfModel.Carrier :=
      baseObj zfModel (zfModel.natEmbed tag)
    let y2 : HigherObj zfModel.Carrier :=
      baseObj zfModel (zfModel.natEmbed (Nat.pair tag (Nat.pair m n)))
    let env1 : Fin (d + 1) → HigherObj zfModel.Carrier := choraPushEnv y0 env
    let env2 : Fin (d + 2) → HigherObj zfModel.Carrier := choraPushEnv y1 env1
    let env3 : Fin (d + 3) → HigherObj zfModel.Carrier := choraPushEnv y2 env2
    have hvar0' : ChoraEvalTerm zfModel (var 0)
        (wellScoped_var (d := d + 3) (by omega)) x env3 = y2 := by
      rw [choraEvalTerm_var_zero (M := zfModel)]
    have hvar1' : ChoraEvalTerm zfModel (var 1)
        (wellScoped_var (d := d + 3) (by omega)) x env3 = y1 := by
      rw [choraEvalTerm_var_succ_auto (M := zfModel),
        choraEvalTerm_var_zero (M := zfModel)]
    have hvar2' : ChoraEvalTerm zfModel (var 2)
        (wellScoped_var (d := d + 3) (by omega)) x env3 = y0 := by
      rw [choraEvalTerm_var_succ_auto (M := zfModel),
        choraEvalTerm_var_succ_auto (M := zfModel),
        choraEvalTerm_var_zero (M := zfModel)]
    have hla' : ChoraEvalTerm zfModel (liftTerm 3 a) (wellScoped_liftTerm 3 ha) x env3 =
        baseObj zfModel (zfModel.natEmbed m) := by
      rw [choraEvalTerm_liftTerm_succ (M := zfModel) 2 a y2 x env2 _]
      rw [choraEvalTerm_liftTerm_succ (M := zfModel) 1 a y1 x env1 _]
      rw [choraEvalTerm_liftTerm_succ (M := zfModel) 0 a y0 x env _]
      rw [choraEvalTerm_liftTerm_zero_auto (M := zfModel) a _ x env]
      rw [choraEvalTerm_proof_irrel zfModel d a _ ha, ham]
    have hlb' : ChoraEvalTerm zfModel (liftTerm 3 b) (wellScoped_liftTerm 3 hb) x env3 =
        baseObj zfModel (zfModel.natEmbed n) := by
      rw [choraEvalTerm_liftTerm_succ (M := zfModel) 2 b y2 x env2 _]
      rw [choraEvalTerm_liftTerm_succ (M := zfModel) 1 b y1 x env1 _]
      rw [choraEvalTerm_liftTerm_succ (M := zfModel) 0 b y0 x env _]
      rw [choraEvalTerm_liftTerm_zero_auto (M := zfModel) b _ x env]
      rw [choraEvalTerm_proof_irrel zfModel d b _ hb, hbn]
    have hlo' : ChoraEvalTerm zfModel (liftTerm 3 out) (wellScoped_liftTerm 3 ho) x env3 =
        baseObj zfModel (zfModel.natEmbed q) := by
      rw [choraEvalTerm_liftTerm_succ (M := zfModel) 2 out y2 x env2 _]
      rw [choraEvalTerm_liftTerm_succ (M := zfModel) 1 out y1 x env1 _]
      rw [choraEvalTerm_liftTerm_succ (M := zfModel) 0 out y0 x env _]
      rw [choraEvalTerm_liftTerm_zero_auto (M := zfModel) out _ x env]
      rw [choraEvalTerm_proof_irrel zfModel d out _ ho, hqo]
    have hpair1Eval : ChoraEvalWith zfModel trPred
        (natPairF (liftTerm 3 a) (liftTerm 3 b) (var 2)) hpair1Ws x env3 cEnv := by
      refine (natPairF_eval zfModel trPred (liftTerm 3 a) (liftTerm 3 b) (var 2)
        (wellScoped_liftTerm 3 ha) (wellScoped_liftTerm 3 hb)
        (wellScoped_var (d := d + 3) (k := 2) (by omega)) hpair1Ws
        x env3 cEnv).2 ?_
      refine ⟨m, n, Nat.pair m n, hla', hlb', ?_, rfl⟩
      rw [hvar2']
    have hconstEval2 : ChoraEvalWith zfModel trPred (constNatF tag (var 1))
        hconstWs x env3 cEnv := by
      refine (constNatF_eval zfModel trPred tag (var 1) hconstWs
        (wellScoped_var (d := d + 3) (k := 1) (by omega)) x env3 cEnv).2 ?_
      rw [hvar1']
    have hpair2Eval : ChoraEvalWith zfModel trPred
        (natPairF (var 1) (var 2) (var 0)) hpair2Ws x env3 cEnv := by
      refine (natPairF_eval zfModel trPred (var 1) (var 2) (var 0)
        (wellScoped_var (d := d + 3) (k := 1) (by omega))
        (wellScoped_var (d := d + 3) (k := 2) (by omega))
        (wellScoped_var (d := d + 3) (by omega)) hpair2Ws
        x env3 cEnv).2 ?_
      refine ⟨tag, Nat.pair m n, Nat.pair tag (Nat.pair m n), ?_, ?_, ?_, rfl⟩
      · rw [hvar1']
      · rw [hvar2']
      · rw [hvar0']
    have hsuccEval2 : ChoraEvalWith zfModel trPred
        (succF (var 0) (liftTerm 3 out)) hsuccWs x env3 cEnv := by
      have hku : ChoraEvalTerm zfModel (var 0)
          (wellScoped_var (d := d + 3) (by omega)) x env3 =
            baseObj zfModel (zfModel.natEmbed (Nat.pair tag (Nat.pair m n))) := by
        rw [hvar0']
      refine (succF_eval_nat_left zfModel trPred (var 0) (liftTerm 3 out)
        hsuccWs (wellScoped_var (d := d + 3) (by omega))
        (wellScoped_liftTerm 3 ho) x env3 cEnv
        (Nat.pair tag (Nat.pair m n)) hku).2 ?_
      rw [hlo']
      have hq' : q = Nat.pair tag (Nat.pair m n) + 1 := by omega
      rw [hq']
    have hrest2Eval : ChoraEvalWith zfModel trPred
        (andF (natPairF (var 1) (var 2) (var 0))
          (succF (var 0) (liftTerm 3 out))) hrest2 x env3 cEnv :=
      (andF_eval zfModel trPred (natPairF (var 1) (var 2) (var 0))
        (succF (var 0) (liftTerm 3 out)) hrest2 x env3 cEnv).2
        ⟨hpair2Eval, hsuccEval2⟩
    have hrestEval : ChoraEvalWith zfModel trPred
        (andF (constNatF tag (var 1))
          (andF (natPairF (var 1) (var 2) (var 0))
            (succF (var 0) (liftTerm 3 out)))) hrest x env3 cEnv :=
      (andF_eval zfModel trPred (constNatF tag (var 1))
        (andF (natPairF (var 1) (var 2) (var 0))
          (succF (var 0) (liftTerm 3 out))) hrest x env3 cEnv).2
        ⟨hconstEval2, hrest2Eval⟩
    have hbodyEval : ChoraEvalWith zfModel trPred body hbody x env3 cEnv := by
      dsimp only [body]
      exact (andF_eval zfModel trPred
        (natPairF (liftTerm 3 a) (liftTerm 3 b) (var 2))
        (andF (constNatF tag (var 1))
          (andF (natPairF (var 1) (var 2) (var 0))
            (succF (var 0) (liftTerm 3 out)))) hbody x env3 cEnv).2
        ⟨hpair1Eval, hrestEval⟩
    have hbodyEval3 : ChoraEvalWith zfModel trPred body he3 x env3 cEnv :=
      (choraEvalWith_proof_irrel zfModel trPred body hbody he3 x env3 cEnv).2 hbodyEval
    have he3Eval : ChoraEvalWith zfModel trPred e3 he3 x env2 cEnv :=
      (existsF_eval zfModel trPred body he3 x env2 cEnv).2 ⟨y2, hbodyEval3⟩
    have he3Eval2 : ChoraEvalWith zfModel trPred e3 he2 x env2 cEnv :=
      (choraEvalWith_proof_irrel zfModel trPred e3 he2 he3 x env2 cEnv).2 he3Eval
    have he2Eval : ChoraEvalWith zfModel trPred e2 he2 x env1 cEnv :=
      (existsF_eval zfModel trPred e3 he2 x env1 cEnv).2 ⟨y1, he3Eval2⟩
    have he2Eval1 : ChoraEvalWith zfModel trPred e2 he1 x env1 cEnv :=
      (choraEvalWith_proof_irrel zfModel trPred e2 he1 he2 x env1 cEnv).2 he2Eval
    exact (existsF_eval zfModel trPred e2 he1 x env cEnv).2 ⟨y0, he2Eval1⟩
