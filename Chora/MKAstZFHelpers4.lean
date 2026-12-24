/-
Copyright (c) 2026 Project Chora. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Project Chora
-/
module

public import Chora.MKAstZFHelpers3

/-!
# Evaluation of the tagged Kuratowski-tree helpers
-/

set_option linter.style.longLine false
set_option linter.unusedSimpArgs false
set_option linter.style.multiGoal false
set_option linter.longDeclaration false
@[expose] public section

universe u

/-- Evaluation of a tagged binary Kuratowski-tree constructor. -/
theorem mkAstZFConstPair2F_eval
    (trPred : HigherObj zfModel.Carrier → HigherObj zfModel.Carrier → Prop)
    {d : ℕ} (tag : ℕ) (a b out : ChoraTerm)
    (ha : WellScopedChoraTerm d a = true)
    (hb : WellScopedChoraTerm d b = true)
    (ho : WellScopedChoraTerm d out = true)
    (h : WellScopedChora d 0 (mkAstZFConstPair2F tag a b out) = true)
    (x : HigherObj zfModel.Carrier) (env : Fin d → HigherObj zfModel.Carrier)
    (cEnv : Fin 0 → MetaClass zfModel.Carrier)
    (av bv ov : ZFSet.{0})
    (hav : ChoraEvalTerm zfModel a ha x env = baseObj zfModel av)
    (hbv : ChoraEvalTerm zfModel b hb x env = baseObj zfModel bv)
    (hov : ChoraEvalTerm zfModel out ho x env = baseObj zfModel ov) :
    ChoraEvalWith zfModel trPred (mkAstZFConstPair2F tag a b out) h x env cEnv ↔
      ov = sdPair (vnNat.{0} tag) (sdPair av bv) := by
  let p1 : ChoraFormula := zfPairF (var 0) (liftTerm 2 a) (liftTerm 2 b)
  let p2 : ChoraFormula := zfPairF (liftTerm 2 out) (var 1) (var 0)
  let body : ChoraFormula :=
    andF (constNatF tag (var 1)) (andF p1 p2)
  let e2 : ChoraFormula := existsF body
  let e1 : ChoraFormula := existsF e2
  have hconstWs : WellScopedChora (d + 2) 0 (constNatF tag (var 1)) = true :=
    constNatF_wellScoped tag (wellScoped_var (d := d + 2) (k := 1) (by omega))
  have hp1Ws : WellScopedChora (d + 2) 0 p1 = true := by
    dsimp [p1]
    exact zfPairF_wellScoped (wellScoped_var (d := d + 2) (by omega))
      (wellScoped_liftTerm 2 ha) (wellScoped_liftTerm 2 hb)
  have hp2Ws : WellScopedChora (d + 2) 0 p2 = true := by
    dsimp [p2]
    exact zfPairF_wellScoped (wellScoped_liftTerm 2 ho)
      (wellScoped_var (d := d + 2) (k := 1) (by omega))
      (wellScoped_var (d := d + 2) (by omega))
  have hrest : WellScopedChora (d + 2) 0 (andF p1 p2) = true :=
    andF_wellScoped hp1Ws hp2Ws
  have hbody : WellScopedChora (d + 2) 0 body = true := by
    dsimp [body]
    exact andF_wellScoped hconstWs hrest
  have he2 : WellScopedChora (d + 1) 0 e2 = true := existsF_wellScoped hbody
  have he1 : WellScopedChora d 0 e1 = true := existsF_wellScoped he2
  have hcan : WellScopedChora d 0 e1 = true := by
    simpa only [e1, e2, body, p1, p2, mkAstZFConstPair2F] using h
  change ChoraEvalWith zfModel trPred e1 hcan x env cEnv ↔
    ov = sdPair (vnNat.{0} tag) (sdPair av bv)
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
      (andF p1 p2) hbody x env2 cEnv).1 H1'
    have H2r : ChoraEvalWith zfModel trPred (andF p1 p2) hrest x env2 cEnv :=
      (choraEvalWith_proof_irrel zfModel trPred (andF p1 p2) _ hrest x env2 cEnv).1 H2.2
    have H3 := (andF_eval zfModel trPred p1 p2 hrest x env2 cEnv).1 H2r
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
    have hy0 : y0 = baseObj zfModel (zfModel.natEmbed tag) := hconstEval
    have hla : ChoraEvalTerm zfModel (liftTerm 2 a) (wellScoped_liftTerm 2 ha)
        x env2 = baseObj zfModel av := by
      rw [choraEvalTerm_liftTerm_succ (M := zfModel) 1 a y1 x env1 _]
      rw [choraEvalTerm_liftTerm_succ (M := zfModel) 0 a y0 x env _]
      rw [choraEvalTerm_liftTerm_zero_auto (M := zfModel) a _ x env]
      rw [choraEvalTerm_proof_irrel zfModel d a _ ha, hav]
    have hlb : ChoraEvalTerm zfModel (liftTerm 2 b) (wellScoped_liftTerm 2 hb)
        x env2 = baseObj zfModel bv := by
      rw [choraEvalTerm_liftTerm_succ (M := zfModel) 1 b y1 x env1 _]
      rw [choraEvalTerm_liftTerm_succ (M := zfModel) 0 b y0 x env _]
      rw [choraEvalTerm_liftTerm_zero_auto (M := zfModel) b _ x env]
      rw [choraEvalTerm_proof_irrel zfModel d b _ hb, hbv]
    have hlo : ChoraEvalTerm zfModel (liftTerm 2 out) (wellScoped_liftTerm 2 ho)
        x env2 = baseObj zfModel ov := by
      rw [choraEvalTerm_liftTerm_succ (M := zfModel) 1 out y1 x env1 _]
      rw [choraEvalTerm_liftTerm_succ (M := zfModel) 0 out y0 x env _]
      rw [choraEvalTerm_liftTerm_zero_auto (M := zfModel) out _ x env]
      rw [choraEvalTerm_proof_irrel zfModel d out _ ho, hov]
    have hpart1Can : ChoraEvalWith zfModel trPred p1 hp1Ws x env2 cEnv :=
      (choraEvalWith_proof_irrel zfModel trPred p1 _ hp1Ws x env2 cEnv).1 H3.1
    have hpart1 := (zfPairF_eval_zf (trPred := trPred) (dep := d + 2)
      (var 0) (liftTerm 2 a) (liftTerm 2 b)
      (wellScoped_var (d := d + 2) (by omega))
      (wellScoped_liftTerm 2 ha) (wellScoped_liftTerm 2 hb) hp1Ws
      x env2 cEnv av bv hla hlb).1 hpart1Can
    rw [hvar0] at hpart1
    have hy1 : y1 = baseObj zfModel (sdPair av bv) := hpart1
    have hb2 : ChoraEvalTerm zfModel (var 0)
        (wellScoped_var (d := d + 2) (by omega)) x env2 = baseObj zfModel (sdPair av bv) := by
      rw [hvar0, hy1]
    have hpart2Can : ChoraEvalWith zfModel trPred p2 hp2Ws x env2 cEnv :=
      (choraEvalWith_proof_irrel zfModel trPred p2 _ hp2Ws x env2 cEnv).1 H3.2
    have hpart2 := (zfPairF_eval_zf (trPred := trPred) (dep := d + 2)
      (liftTerm 2 out) (var 1) (var 0)
      (wellScoped_liftTerm 2 ho)
      (wellScoped_var (d := d + 2) (k := 1) (by omega))
      (wellScoped_var (d := d + 2) (by omega)) hp2Ws
      x env2 cEnv (vnNat.{0} tag) (sdPair av bv)
      (by rw [hvar1]; simpa [zfModel] using hy0) hb2).1 hpart2Can
    rw [hlo] at hpart2
    exact baseObj_injective zfModel hpart2
  · intro hovEq
    let y0 : HigherObj zfModel.Carrier := baseObj zfModel (zfModel.natEmbed tag)
    let y1 : HigherObj zfModel.Carrier := baseObj zfModel (sdPair av bv)
    let env1 : Fin (d + 1) → HigherObj zfModel.Carrier := choraPushEnv y0 env
    let env2 : Fin (d + 2) → HigherObj zfModel.Carrier := choraPushEnv y1 env1
    have hvar1 : ChoraEvalTerm zfModel (var 1)
        (wellScoped_var (d := d + 2) (k := 1) (by omega)) x env2 = y0 := by
      rw [choraEvalTerm_var_succ_auto (M := zfModel),
        choraEvalTerm_var_zero (M := zfModel)]
    have hvar0 : ChoraEvalTerm zfModel (var 0)
        (wellScoped_var (d := d + 2) (by omega)) x env2 = y1 := by
      rw [choraEvalTerm_var_zero (M := zfModel)]
    have hla : ChoraEvalTerm zfModel (liftTerm 2 a) (wellScoped_liftTerm 2 ha)
        x env2 = baseObj zfModel av := by
      rw [choraEvalTerm_liftTerm_succ (M := zfModel) 1 a y1 x env1 _]
      rw [choraEvalTerm_liftTerm_succ (M := zfModel) 0 a y0 x env _]
      rw [choraEvalTerm_liftTerm_zero_auto (M := zfModel) a _ x env]
      rw [choraEvalTerm_proof_irrel zfModel d a _ ha, hav]
    have hlb : ChoraEvalTerm zfModel (liftTerm 2 b) (wellScoped_liftTerm 2 hb)
        x env2 = baseObj zfModel bv := by
      rw [choraEvalTerm_liftTerm_succ (M := zfModel) 1 b y1 x env1 _]
      rw [choraEvalTerm_liftTerm_succ (M := zfModel) 0 b y0 x env _]
      rw [choraEvalTerm_liftTerm_zero_auto (M := zfModel) b _ x env]
      rw [choraEvalTerm_proof_irrel zfModel d b _ hb, hbv]
    have hlo : ChoraEvalTerm zfModel (liftTerm 2 out) (wellScoped_liftTerm 2 ho)
        x env2 = baseObj zfModel ov := by
      rw [choraEvalTerm_liftTerm_succ (M := zfModel) 1 out y1 x env1 _]
      rw [choraEvalTerm_liftTerm_succ (M := zfModel) 0 out y0 x env _]
      rw [choraEvalTerm_liftTerm_zero_auto (M := zfModel) out _ x env]
      rw [choraEvalTerm_proof_irrel zfModel d out _ ho, hov]
    have hvar0b : ChoraEvalTerm zfModel (var 0)
        (wellScoped_var (d := d + 2) (by omega)) x env2 = baseObj zfModel (sdPair av bv) := by
      rw [hvar0]
    have hconstEval : ChoraEvalWith zfModel trPred (constNatF tag (var 1))
        hconstWs x env2 cEnv :=
      (constNatF_eval zfModel trPred tag (var 1) hconstWs
        (wellScoped_var (d := d + 2) (k := 1) (by omega)) x env2 cEnv).2 (by rw [hvar1])
    have hp1Eval : ChoraEvalWith zfModel trPred p1 hp1Ws x env2 cEnv := by
      dsimp only [p1]
      exact (zfPairF_eval_zf (trPred := trPred) (dep := d + 2)
        (var 0) (liftTerm 2 a) (liftTerm 2 b)
        (wellScoped_var (d := d + 2) (by omega))
        (wellScoped_liftTerm 2 ha) (wellScoped_liftTerm 2 hb) hp1Ws
        x env2 cEnv av bv hla hlb).2 (by rw [hvar0b])
    have hp2Eval : ChoraEvalWith zfModel trPred p2 hp2Ws x env2 cEnv := by
      dsimp only [p2]
      exact (zfPairF_eval_zf (trPred := trPred) (dep := d + 2)
        (liftTerm 2 out) (var 1) (var 0)
        (wellScoped_liftTerm 2 ho)
        (wellScoped_var (d := d + 2) (k := 1) (by omega))
        (wellScoped_var (d := d + 2) (by omega)) hp2Ws
        x env2 cEnv (vnNat.{0} tag) (sdPair av bv)
        (by rw [hvar1]) hvar0b).2 (by rw [hlo, hovEq])
    have hrestEval : ChoraEvalWith zfModel trPred (andF p1 p2) hrest x env2 cEnv :=
      (andF_eval zfModel trPred p1 p2 hrest x env2 cEnv).2 ⟨hp1Eval, hp2Eval⟩
    have hbodyEval : ChoraEvalWith zfModel trPred body hbody x env2 cEnv := by
      dsimp only [body]
      exact (andF_eval zfModel trPred (constNatF tag (var 1))
        (andF p1 p2) hbody x env2 cEnv).2 ⟨hconstEval, hrestEval⟩
    have hbodyEval2 : ChoraEvalWith zfModel trPred body he2 x env2 cEnv :=
      (choraEvalWith_proof_irrel zfModel trPred body hbody he2 x env2 cEnv).2 hbodyEval
    have he2Eval : ChoraEvalWith zfModel trPred e2 he2 x env1 cEnv :=
      (existsF_eval zfModel trPred body he2 x env1 cEnv).2 ⟨y1, hbodyEval2⟩
    have he2Eval1 : ChoraEvalWith zfModel trPred e2 he1 x env1 cEnv :=
      (choraEvalWith_proof_irrel zfModel trPred e2 he1 he2 x env1 cEnv).2 he2Eval
    exact (existsF_eval zfModel trPred e2 he1 x env cEnv).2 ⟨y0, he2Eval1⟩

/-- Evaluation of a tagged unary Kuratowski-tree constructor. -/
theorem mkAstZFConstUnaryF_eval
    (trPred : HigherObj zfModel.Carrier → HigherObj zfModel.Carrier → Prop)
    {d : ℕ} (tag : ℕ) (a out : ChoraTerm)
    (ha : WellScopedChoraTerm d a = true)
    (ho : WellScopedChoraTerm d out = true)
    (h : WellScopedChora d 0 (mkAstZFConstUnaryF tag a out) = true)
    (x : HigherObj zfModel.Carrier) (env : Fin d → HigherObj zfModel.Carrier)
    (cEnv : Fin 0 → MetaClass zfModel.Carrier)
    (av ov : ZFSet.{0})
    (hav : ChoraEvalTerm zfModel a ha x env = baseObj zfModel av)
    (hov : ChoraEvalTerm zfModel out ho x env = baseObj zfModel ov) :
    ChoraEvalWith zfModel trPred (mkAstZFConstUnaryF tag a out) h x env cEnv ↔
      ov = sdPair (vnNat.{0} tag) av := by
  let p : ChoraFormula :=
    zfPairF (liftTerm 1 out) (var 0) (liftTerm 1 a)
  let body : ChoraFormula := andF (constNatF tag (var 0)) p
  let e1 : ChoraFormula := existsF body
  have hconstWs : WellScopedChora (d + 1) 0 (constNatF tag (var 0)) = true :=
    constNatF_wellScoped tag (wellScoped_var (d := d + 1) (by omega))
  have hpWs : WellScopedChora (d + 1) 0 p = true := by
    dsimp [p]
    exact zfPairF_wellScoped (wellScoped_liftTerm 1 ho)
      (wellScoped_var (d := d + 1) (by omega)) (wellScoped_liftTerm 1 ha)
  have hbody : WellScopedChora (d + 1) 0 body = true := by
    dsimp [body]
    exact andF_wellScoped hconstWs hpWs
  have he1 : WellScopedChora d 0 e1 = true := existsF_wellScoped hbody
  have hcan : WellScopedChora d 0 e1 = true := by
    simpa only [e1, body, p, mkAstZFConstUnaryF] using h
  change ChoraEvalWith zfModel trPred e1 hcan x env cEnv ↔
    ov = sdPair (vnNat.{0} tag) av
  rw [choraEvalWith_proof_irrel zfModel trPred e1 hcan he1 x env cEnv]
  constructor
  · intro H
    rcases (existsF_eval zfModel trPred body he1 x env cEnv).1 H with ⟨y0, H0⟩
    let env1 : Fin (d + 1) → HigherObj zfModel.Carrier := choraPushEnv y0 env
    have H0' : ChoraEvalWith zfModel trPred body hbody x env1 cEnv :=
      (choraEvalWith_proof_irrel zfModel trPred body he1 hbody x env1 cEnv).1 H0
    dsimp only [body] at H0'
    have H1 := (andF_eval zfModel trPred (constNatF tag (var 0)) p
      hbody x env1 cEnv).1 H0'
    have hconstCan : ChoraEvalWith zfModel trPred (constNatF tag (var 0))
        hconstWs x env1 cEnv :=
      (choraEvalWith_proof_irrel zfModel trPred (constNatF tag (var 0))
        _ hconstWs x env1 cEnv).1 H1.1
    have hconstEval := (constNatF_eval zfModel trPred tag (var 0) hconstWs
      (wellScoped_var (d := d + 1) (by omega)) x env1 cEnv).1 hconstCan
    have hvar0 : ChoraEvalTerm zfModel (var 0)
        (wellScoped_var (d := d + 1) (by omega)) x env1 = y0 := by
      rw [choraEvalTerm_var_zero (M := zfModel)]
    rw [hvar0] at hconstEval
    have hla : ChoraEvalTerm zfModel (liftTerm 1 a) (wellScoped_liftTerm 1 ha)
        x env1 = baseObj zfModel av := by
      rw [choraEvalTerm_liftTerm_succ (M := zfModel) 0 a y0 x env _]
      rw [choraEvalTerm_liftTerm_zero_auto (M := zfModel) a _ x env]
      rw [choraEvalTerm_proof_irrel zfModel d a _ ha, hav]
    have hlo : ChoraEvalTerm zfModel (liftTerm 1 out) (wellScoped_liftTerm 1 ho)
        x env1 = baseObj zfModel ov := by
      rw [choraEvalTerm_liftTerm_succ (M := zfModel) 0 out y0 x env _]
      rw [choraEvalTerm_liftTerm_zero_auto (M := zfModel) out _ x env]
      rw [choraEvalTerm_proof_irrel zfModel d out _ ho, hov]
    have hpairCan : ChoraEvalWith zfModel trPred p hpWs x env1 cEnv :=
      (choraEvalWith_proof_irrel zfModel trPred p _ hpWs x env1 cEnv).1 H1.2
    have hpair := (zfPairF_eval_zf (trPred := trPred) (dep := d + 1)
      (liftTerm 1 out) (var 0) (liftTerm 1 a)
      (wellScoped_liftTerm 1 ho) (wellScoped_var (d := d + 1) (by omega))
      (wellScoped_liftTerm 1 ha) hpWs x env1 cEnv (vnNat.{0} tag) av
      (by rw [hvar0]; simpa [zfModel] using hconstEval) hla).1 hpairCan
    rw [hlo] at hpair
    exact baseObj_injective zfModel hpair
  · intro hovEq
    let y0 : HigherObj zfModel.Carrier := baseObj zfModel (zfModel.natEmbed tag)
    let env1 : Fin (d + 1) → HigherObj zfModel.Carrier := choraPushEnv y0 env
    have hvar0 : ChoraEvalTerm zfModel (var 0)
        (wellScoped_var (d := d + 1) (by omega)) x env1 = y0 := by
      rw [choraEvalTerm_var_zero (M := zfModel)]
    have hla : ChoraEvalTerm zfModel (liftTerm 1 a) (wellScoped_liftTerm 1 ha)
        x env1 = baseObj zfModel av := by
      rw [choraEvalTerm_liftTerm_succ (M := zfModel) 0 a y0 x env _]
      rw [choraEvalTerm_liftTerm_zero_auto (M := zfModel) a _ x env]
      rw [choraEvalTerm_proof_irrel zfModel d a _ ha, hav]
    have hlo : ChoraEvalTerm zfModel (liftTerm 1 out) (wellScoped_liftTerm 1 ho)
        x env1 = baseObj zfModel ov := by
      rw [choraEvalTerm_liftTerm_succ (M := zfModel) 0 out y0 x env _]
      rw [choraEvalTerm_liftTerm_zero_auto (M := zfModel) out _ x env]
      rw [choraEvalTerm_proof_irrel zfModel d out _ ho, hov]
    have hvar0b : ChoraEvalTerm zfModel (var 0)
        (wellScoped_var (d := d + 1) (by omega)) x env1 =
          baseObj zfModel (vnNat.{0} tag) := by
      rw [hvar0]
    have hconstEval : ChoraEvalWith zfModel trPred (constNatF tag (var 0))
        hconstWs x env1 cEnv :=
      (constNatF_eval zfModel trPred tag (var 0) hconstWs
        (wellScoped_var (d := d + 1) (by omega)) x env1 cEnv).2 hvar0b
    have hpairEval : ChoraEvalWith zfModel trPred p hpWs x env1 cEnv := by
      dsimp only [p]
      exact (zfPairF_eval_zf (trPred := trPred) (dep := d + 1)
        (liftTerm 1 out) (var 0) (liftTerm 1 a)
        (wellScoped_liftTerm 1 ho) (wellScoped_var (d := d + 1) (by omega))
        (wellScoped_liftTerm 1 ha) hpWs x env1 cEnv (vnNat.{0} tag) av
        hvar0b hla).2 (by rw [hlo, hovEq])
    have hbodyEval : ChoraEvalWith zfModel trPred body hbody x env1 cEnv := by
      dsimp only [body]
      exact (andF_eval zfModel trPred (constNatF tag (var 0)) p
        hbody x env1 cEnv).2 ⟨hconstEval, hpairEval⟩
    have hbodyEval1 : ChoraEvalWith zfModel trPred body he1 x env1 cEnv :=
      (choraEvalWith_proof_irrel zfModel trPred body hbody he1 x env1 cEnv).2 hbodyEval
    exact (existsF_eval zfModel trPred body he1 x env cEnv).2 ⟨y0, hbodyEval1⟩
