/-
Copyright (c) 2026 Project Chora. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Project Chora
-/
module

public import Chora.MKAstZFHelpers4

/-!
# Input-independent semantic readings of the graph helper formulas
-/

set_option linter.style.longLine false
set_option linter.unusedSimpArgs false
set_option linter.style.multiGoal false
set_option linter.longDeclaration false
@[expose] public section

universe u

/-- Semantic graph pair of a variable code and its Kuratowski variable tree. -/
def MkVarSem (n v : HigherObj zfModel.Carrier) : Prop :=
  ∃ k : ℕ, ∃ z : ZFSet.{0}, ∃ u : SDVar,
    n = baseObj zfModel (zfModel.natEmbed k) ∧
    v = baseObj zfModel z ∧ sdVarNat u = k ∧ z = sdVarZF u

/-- Semantic graph pair of a tagged binary natural code and its value. -/
def MkNatBinSem (tag : ℕ) (a b out : HigherObj zfModel.Carrier) : Prop :=
  ∃ m n q : ℕ,
    a = baseObj zfModel (zfModel.natEmbed m) ∧
    b = baseObj zfModel (zfModel.natEmbed n) ∧
    out = baseObj zfModel (zfModel.natEmbed q) ∧
    q = 1 + Nat.pair tag (Nat.pair m n)

/-- Semantic graph pair of a tagged unary natural code and its value. -/
def MkNatUnarySem (tag : ℕ) (a out : HigherObj zfModel.Carrier) : Prop :=
  ∃ m q : ℕ,
    a = baseObj zfModel (zfModel.natEmbed m) ∧
    out = baseObj zfModel (zfModel.natEmbed q) ∧
    q = 1 + Nat.pair tag m

/-- Semantic tagged binary Kuratowski-tree constructor. -/
def MkZFPair2Sem (tag : ℕ) (a b out : HigherObj zfModel.Carrier) : Prop :=
  ∃ av bv ov : ZFSet.{0},
    a = baseObj zfModel av ∧ b = baseObj zfModel bv ∧
      out = baseObj zfModel ov ∧
        ov = sdPair (vnNat.{0} tag) (sdPair av bv)

/-- Semantic tagged unary Kuratowski-tree constructor. -/
def MkZFUnarySem (tag : ℕ) (a out : HigherObj zfModel.Carrier) : Prop :=
  ∃ av ov : ZFSet.{0},
    a = baseObj zfModel av ∧ out = baseObj zfModel ov ∧
      ov = sdPair (vnNat.{0} tag) av

private theorem mkAstVarF_canonical_scope {d : ℕ} (n v : ChoraTerm)
    (hn : WellScopedChoraTerm d n = true)
    (hv : WellScopedChoraTerm d v = true) :
    WellScopedChora d 0
      (andF (stdNatF n)
        (andF (baseF v)
          (orF
            (andF (zeroF n)
              (existsF (andF (constNatF 0 (var 0))
                (zfPairF (liftTerm 1 v) (var 0) (var 0)))))
            (existsF (andF (succF (var 0) (liftTerm 1 n))
              (existsF (andF (constNatF 1 (var 0))
                (zfPairF (liftTerm 2 v) (var 0) (var 1))))))))) = true := by
  apply andF_wellScoped
  · exact stdNatF_wellScoped hn
  apply andF_wellScoped
  · exact baseF_wellScoped hv
  apply orF_wellScoped
  · apply andF_wellScoped
    · exact zeroF_wellScoped hn
    apply existsF_wellScoped
    apply andF_wellScoped
    · exact constNatF_wellScoped 0 (wellScoped_var (d := d + 1) (by omega))
    · exact zfPairF_wellScoped (wellScoped_liftTerm 1 hv)
        (wellScoped_var (d := d + 1) (by omega))
        (wellScoped_var (d := d + 1) (by omega))
  · apply existsF_wellScoped
    apply andF_wellScoped
    · exact succF_wellScoped (wellScoped_var (d := d + 1) (by omega))
        (wellScoped_liftTerm 1 hn)
    apply existsF_wellScoped
    apply andF_wellScoped
    · exact constNatF_wellScoped 1 (wellScoped_var (d := d + 2) (by omega))
    · exact zfPairF_wellScoped (wellScoped_liftTerm 2 hv)
        (wellScoped_var (d := d + 2) (by omega))
        (wellScoped_var (d := d + 2) (k := 1) (by omega))

/-- Input-independent evaluation of the variable-code helper. -/
theorem mkAstVarF_sem
    (trPred : HigherObj zfModel.Carrier → HigherObj zfModel.Carrier → Prop)
    {d : ℕ} (n v : ChoraTerm)
    (hn : WellScopedChoraTerm d n = true)
    (hv : WellScopedChoraTerm d v = true)
    (h : WellScopedChora d 0 (mkAstVarF n v) = true)
    (x : HigherObj zfModel.Carrier) (env : Fin d → HigherObj zfModel.Carrier)
    (cEnv : Fin 0 → MetaClass zfModel.Carrier) :
    ChoraEvalWith zfModel trPred (mkAstVarF n v) h x env cEnv ↔
      MkVarSem (ChoraEvalTerm zfModel n hn x env)
        (ChoraEvalTerm zfModel v hv x env) := by
  constructor
  · intro H
    have hcan := mkAstVarF_canonical_scope n v hn hv
    have Hc : ChoraEvalWith zfModel trPred
        (andF (stdNatF n)
          (andF (baseF v)
            (orF
              (andF (zeroF n)
                (existsF (andF (constNatF 0 (var 0))
                  (zfPairF (liftTerm 1 v) (var 0) (var 0)))))
              (existsF (andF (succF (var 0) (liftTerm 1 n))
                (existsF (andF (constNatF 1 (var 0))
                  (zfPairF (liftTerm 2 v) (var 0) (var 1))))))))) hcan x env cEnv :=
      (choraEvalWith_proof_irrel zfModel trPred (mkAstVarF n v) h hcan x env cEnv).1 H
    have H1 := Hc
    rw [andF_eval zfModel trPred] at H1
    have hstdCan : ChoraEvalWith zfModel trPred (stdNatF n)
        (stdNatF_wellScoped hn) x env cEnv :=
      (choraEvalWith_proof_irrel zfModel trPred (stdNatF n) _ _ x env cEnv).1 H1.1
    rcases (stdNatF_eval zfModel trPred n (stdNatF_wellScoped hn) hn x env cEnv).1 hstdCan with
      ⟨kv, hkv⟩
    have Hbase := H1.2
    rw [andF_eval zfModel trPred] at Hbase
    have hvZero : (ChoraEvalTerm zfModel v hv x env).1 = 0 := by
      have hb := (baseF_eval zfModel trPred v (baseF_wellScoped hv) hv x env cEnv).1
        ((choraEvalWith_proof_irrel zfModel trPred (baseF v) _ (baseF_wellScoped hv)
          x env cEnv).1 Hbase.1)
      exact hb
    rcases exists_baseObj_of_zero hvZero with ⟨zv, hzv⟩
    have hvEq : ChoraEvalTerm zfModel v hv x env = baseObj zfModel zv := hzv
    have hres := (mkAstVarF_eval trPred n v hn hv h x env cEnv kv zv hkv hvEq).1 H
    rcases hres with ⟨u, huk, hzu⟩
    exact ⟨kv, zv, u, hkv, hvEq, huk, hzu⟩
  · rintro ⟨kv, zv, u, hkv, hvEq, huk, hzu⟩
    exact (mkAstVarF_eval trPred n v hn hv h x env cEnv kv zv hkv hvEq).2 ⟨u, huk, hzu⟩

/-- Evaluation of the binary-code helper without prescribed input values. -/
theorem mkAstNatBinF_sem
    (trPred : HigherObj zfModel.Carrier → HigherObj zfModel.Carrier → Prop)
    {d : ℕ} (tag : ℕ) (a b out : ChoraTerm)
    (ha : WellScopedChoraTerm d a = true)
    (hb : WellScopedChoraTerm d b = true)
    (ho : WellScopedChoraTerm d out = true)
    (h : WellScopedChora d 0 (mkAstNatBinF tag a b out) = true)
    (x : HigherObj zfModel.Carrier) (env : Fin d → HigherObj zfModel.Carrier)
    (cEnv : Fin 0 → MetaClass zfModel.Carrier) :
    ChoraEvalWith zfModel trPred (mkAstNatBinF tag a b out) h x env cEnv ↔
      MkNatBinSem tag (ChoraEvalTerm zfModel a ha x env)
        (ChoraEvalTerm zfModel b hb x env) (ChoraEvalTerm zfModel out ho x env) := by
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
  have hEq : ChoraEvalWith zfModel trPred (mkAstNatBinF tag a b out) h x env cEnv ↔
      ChoraEvalWith zfModel trPred e1 he1 x env cEnv :=
    (choraEvalWith_proof_irrel zfModel trPred e1 h he1 x env cEnv)
  constructor
  · intro H
    have Hc := (hEq.1 (by simpa only [e1, e2, e3, body, mkAstNatBinF] using H))
    rcases (existsF_eval zfModel trPred e2 he1 x env cEnv).1 Hc with ⟨y0, H0⟩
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
    have hvar0 : ChoraEvalTerm zfModel (var 0)
        (wellScoped_var (d := d + 3) (by omega)) x env3 = y2 := by
      rw [choraEvalTerm_var_zero (M := zfModel)]
    have hvar1 : ChoraEvalTerm zfModel (var 1)
        (wellScoped_var (d := d + 3) (k := 1) (by omega)) x env3 = y1 := by
      rw [choraEvalTerm_var_succ_auto (M := zfModel),
        choraEvalTerm_var_zero (M := zfModel)]
    have hvar2 : ChoraEvalTerm zfModel (var 2)
        (wellScoped_var (d := d + 3) (k := 2) (by omega)) x env3 = y0 := by
      rw [choraEvalTerm_var_succ_auto (M := zfModel),
        choraEvalTerm_var_succ_auto (M := zfModel),
        choraEvalTerm_var_zero (M := zfModel)]
    have hliftA : ChoraEvalTerm zfModel (liftTerm 3 a) (wellScoped_liftTerm 3 ha)
        x env3 = ChoraEvalTerm zfModel a ha x env := by
      rw [choraEvalTerm_liftTerm_succ (M := zfModel) 2 a y2 x env2 _]
      rw [choraEvalTerm_liftTerm_succ (M := zfModel) 1 a y1 x env1 _]
      rw [choraEvalTerm_liftTerm_succ (M := zfModel) 0 a y0 x env _]
      rw [choraEvalTerm_liftTerm_zero_auto (M := zfModel) a _ x env,
        choraEvalTerm_proof_irrel zfModel d a _ ha]
    have hliftB : ChoraEvalTerm zfModel (liftTerm 3 b) (wellScoped_liftTerm 3 hb)
        x env3 = ChoraEvalTerm zfModel b hb x env := by
      rw [choraEvalTerm_liftTerm_succ (M := zfModel) 2 b y2 x env2 _]
      rw [choraEvalTerm_liftTerm_succ (M := zfModel) 1 b y1 x env1 _]
      rw [choraEvalTerm_liftTerm_succ (M := zfModel) 0 b y0 x env _]
      rw [choraEvalTerm_liftTerm_zero_auto (M := zfModel) b _ x env,
        choraEvalTerm_proof_irrel zfModel d b _ hb]
    have hliftO : ChoraEvalTerm zfModel (liftTerm 3 out) (wellScoped_liftTerm 3 ho)
        x env3 = ChoraEvalTerm zfModel out ho x env := by
      rw [choraEvalTerm_liftTerm_succ (M := zfModel) 2 out y2 x env2 _]
      rw [choraEvalTerm_liftTerm_succ (M := zfModel) 1 out y1 x env1 _]
      rw [choraEvalTerm_liftTerm_succ (M := zfModel) 0 out y0 x env _]
      rw [choraEvalTerm_liftTerm_zero_auto (M := zfModel) out _ x env,
        choraEvalTerm_proof_irrel zfModel d out _ ho]
    rcases (natPairF_eval zfModel trPred (liftTerm 3 a) (liftTerm 3 b) (var 2)
      (wellScoped_liftTerm 3 ha) (wellScoped_liftTerm 3 hb)
      (wellScoped_var (d := d + 3) (k := 2) (by omega)) hpair1Ws
      x env3 cEnv).1 H3.1 with ⟨m, n, q0, hm, hn, hq0, hpair0⟩
    have haEq : ChoraEvalTerm zfModel a ha x env = baseObj zfModel (zfModel.natEmbed m) :=
      hliftA.symm.trans hm
    have hbEq : ChoraEvalTerm zfModel b hb x env = baseObj zfModel (zfModel.natEmbed n) :=
      hliftB.symm.trans hn
    have hconstCan : ChoraEvalWith zfModel trPred (constNatF tag (var 1))
        hconstWs x env3 cEnv :=
      (choraEvalWith_proof_irrel zfModel trPred (constNatF tag (var 1))
        _ hconstWs x env3 cEnv).1 hc3.1
    have hconstEval := (constNatF_eval zfModel trPred tag (var 1) hconstWs
      (wellScoped_var (d := d + 3) (k := 1) (by omega)) x env3 cEnv).1 hconstCan
    rw [hvar1] at hconstEval
    have hy1 : y1 = baseObj zfModel (zfModel.natEmbed tag) := hconstEval
    rcases (natPairF_eval zfModel trPred (var 1) (var 2) (var 0)
      (wellScoped_var (d := d + 3) (k := 1) (by omega))
      (wellScoped_var (d := d + 3) (k := 2) (by omega))
      (wellScoped_var (d := d + 3) (by omega)) hpair2Ws
      x env3 cEnv).1 hp2.1 with ⟨m2, n2, q2, hm2, hn2, hq2, hpair2eq⟩
    rw [hvar1] at hm2
    rw [hvar2] at hn2
    rw [hvar0] at hq2
    rw [hvar2] at hq0
    rw [hy1] at hm2
    rw [hq0] at hn2
    have hm2eq : tag = m2 := vnNat_injective (baseObj_injective zfModel hm2)
    have hn2eq : q0 = n2 := vnNat_injective (baseObj_injective zfModel hn2)
    rw [← hm2eq] at hpair2eq
    rw [← hn2eq] at hpair2eq
    have hy2 : y2 = baseObj zfModel (zfModel.natEmbed q2) := hq2
    have hku : ChoraEvalTerm zfModel (var 0)
        (wellScoped_var (d := d + 3) (by omega)) x env3 =
          baseObj zfModel (zfModel.natEmbed q2) := by
      rw [hvar0, hy2]
    have hsuccCan : ChoraEvalWith zfModel trPred
        (succF (var 0) (liftTerm 3 out)) hsuccWs x env3 cEnv :=
      (choraEvalWith_proof_irrel zfModel trPred
        (succF (var 0) (liftTerm 3 out)) _ hsuccWs x env3 cEnv).1 hp2.2
    have hsuccEval := (succF_eval_nat_left zfModel trPred (var 0) (liftTerm 3 out)
      hsuccWs (wellScoped_var (d := d + 3) (by omega))
      (wellScoped_liftTerm 3 ho) x env3 cEnv q2 hku).1 hsuccCan
    have houtEq : ChoraEvalTerm zfModel out ho x env =
        baseObj zfModel (zfModel.natEmbed (q2 + 1)) :=
      hliftO.symm.trans hsuccEval
    refine ⟨m, n, q2 + 1, haEq, hbEq, houtEq, ?_⟩
    rw [← hpair2eq, hpair0]
    omega
  · rintro ⟨m, n, q, ham, hbn, hqo, hqeq⟩
    exact (mkAstNatBinF_eval trPred tag a b out ha hb ho h x env cEnv m n q
      ham hbn hqo).2 hqeq

/-- Evaluation of the unary-code helper without prescribed input values. -/
theorem mkAstNatUnaryF_sem
    (trPred : HigherObj zfModel.Carrier → HigherObj zfModel.Carrier → Prop)
    {d : ℕ} (tag : ℕ) (a out : ChoraTerm)
    (ha : WellScopedChoraTerm d a = true)
    (ho : WellScopedChoraTerm d out = true)
    (h : WellScopedChora d 0 (mkAstNatUnaryF tag a out) = true)
    (x : HigherObj zfModel.Carrier) (env : Fin d → HigherObj zfModel.Carrier)
    (cEnv : Fin 0 → MetaClass zfModel.Carrier) :
    ChoraEvalWith zfModel trPred (mkAstNatUnaryF tag a out) h x env cEnv ↔
      MkNatUnarySem tag (ChoraEvalTerm zfModel a ha x env)
        (ChoraEvalTerm zfModel out ho x env) := by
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
        (succF (var 0) (liftTerm 2 out))) = true := andF_wellScoped hpairWs hsuccWs
  have hbody : WellScopedChora (d + 2) 0 body = true := by
    dsimp [body]
    exact andF_wellScoped hconstWs hrest
  have he2 : WellScopedChora (d + 1) 0 e2 = true := existsF_wellScoped hbody
  have he1 : WellScopedChora d 0 e1 = true := existsF_wellScoped he2
  have hcan : WellScopedChora d 0 e1 = true := by
    simpa only [e1, e2, body, mkAstNatUnaryF] using h
  have hEq : ChoraEvalWith zfModel trPred (mkAstNatUnaryF tag a out) h x env cEnv ↔
      ChoraEvalWith zfModel trPred e1 he1 x env cEnv :=
    (choraEvalWith_proof_irrel zfModel trPred e1 h he1 x env cEnv)
  constructor
  · intro H
    have Hc := hEq.1 (by simpa only [e1, e2, body, mkAstNatUnaryF] using H)
    rcases (existsF_eval zfModel trPred e2 he1 x env cEnv).1 Hc with ⟨y0, H0⟩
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
    have hvar1 : ChoraEvalTerm zfModel (var 1)
        (wellScoped_var (d := d + 2) (k := 1) (by omega)) x env2 = y0 := by
      rw [choraEvalTerm_var_succ_auto (M := zfModel),
        choraEvalTerm_var_zero (M := zfModel)]
    have hvar0 : ChoraEvalTerm zfModel (var 0)
        (wellScoped_var (d := d + 2) (by omega)) x env2 = y1 := by
      rw [choraEvalTerm_var_zero (M := zfModel)]
    have hliftA : ChoraEvalTerm zfModel (liftTerm 2 a) (wellScoped_liftTerm 2 ha)
        x env2 = ChoraEvalTerm zfModel a ha x env := by
      rw [choraEvalTerm_liftTerm_succ (M := zfModel) 1 a y1 x env1 _]
      rw [choraEvalTerm_liftTerm_succ (M := zfModel) 0 a y0 x env _]
      rw [choraEvalTerm_liftTerm_zero_auto (M := zfModel) a _ x env,
        choraEvalTerm_proof_irrel zfModel d a _ ha]
    have hliftO : ChoraEvalTerm zfModel (liftTerm 2 out) (wellScoped_liftTerm 2 ho)
        x env2 = ChoraEvalTerm zfModel out ho x env := by
      rw [choraEvalTerm_liftTerm_succ (M := zfModel) 1 out y1 x env1 _]
      rw [choraEvalTerm_liftTerm_succ (M := zfModel) 0 out y0 x env _]
      rw [choraEvalTerm_liftTerm_zero_auto (M := zfModel) out _ x env,
        choraEvalTerm_proof_irrel zfModel d out _ ho]
    have hconstCan : ChoraEvalWith zfModel trPred (constNatF tag (var 1))
        hconstWs x env2 cEnv :=
      (choraEvalWith_proof_irrel zfModel trPred (constNatF tag (var 1))
        _ hconstWs x env2 cEnv).1 H2.1
    have hconstEval := (constNatF_eval zfModel trPred tag (var 1) hconstWs
      (wellScoped_var (d := d + 2) (k := 1) (by omega)) x env2 cEnv).1 hconstCan
    rw [hvar1] at hconstEval
    have hy0 : y0 = baseObj zfModel (zfModel.natEmbed tag) := hconstEval
    rcases (natPairF_eval zfModel trPred (var 1) (liftTerm 2 a) (var 0)
      (wellScoped_var (d := d + 2) (k := 1) (by omega))
      (wellScoped_liftTerm 2 ha) (wellScoped_var (d := d + 2) (by omega)) hpairWs
      x env2 cEnv).1 H3.1 with ⟨m1, n1, q1, hm1, hn1, hq1, hpareq⟩
    rw [hvar1] at hm1
    rw [hy0] at hm1
    rw [hliftA] at hn1
    rw [hvar0] at hq1
    have hm1eq : tag = m1 := vnNat_injective (baseObj_injective zfModel hm1)
    have hn1eq : ChoraEvalTerm zfModel a ha x env =
        baseObj zfModel (zfModel.natEmbed n1) := hn1
    have hare : Nat.pair tag n1 = q1 := by
      rw [← hm1eq] at hpareq
      exact hpareq
    have hq1eq : y1 = baseObj zfModel (zfModel.natEmbed q1) := hq1
    have hku : ChoraEvalTerm zfModel (var 0)
        (wellScoped_var (d := d + 2) (by omega)) x env2 =
          baseObj zfModel (zfModel.natEmbed q1) := by
      rw [hvar0, hq1eq]
    have hsuccCan : ChoraEvalWith zfModel trPred
        (succF (var 0) (liftTerm 2 out)) hsuccWs x env2 cEnv :=
      (choraEvalWith_proof_irrel zfModel trPred
        (succF (var 0) (liftTerm 2 out)) _ hsuccWs x env2 cEnv).1 H3.2
    have hsuccEval := (succF_eval_nat_left zfModel trPred (var 0) (liftTerm 2 out)
      hsuccWs (wellScoped_var (d := d + 2) (by omega))
      (wellScoped_liftTerm 2 ho) x env2 cEnv q1 hku).1 hsuccCan
    have houtEq : ChoraEvalTerm zfModel out ho x env =
        baseObj zfModel (zfModel.natEmbed (q1 + 1)) :=
      hliftO.symm.trans hsuccEval
    refine ⟨n1, q1 + 1, hn1eq, houtEq, ?_⟩
    rw [hare]
    omega
  · rintro ⟨m, q, ham, hqo, hqeq⟩
    exact (mkAstNatUnaryF_eval trPred tag a out ha ho h x env cEnv m q ham hqo).2 hqeq

/-- Input-independent evaluation of the pure Block-0 pairing formula. -/
theorem zfPairF_sem
    (trPred : HigherObj zfModel.Carrier → HigherObj zfModel.Carrier → Prop)
    {d : ℕ} (p a b : ChoraTerm)
    (hp : WellScopedChoraTerm d p = true)
    (ha : WellScopedChoraTerm d a = true)
    (hb : WellScopedChoraTerm d b = true)
    (h : WellScopedChora d 0 (zfPairF p a b) = true)
    (x : HigherObj zfModel.Carrier) (env : Fin d → HigherObj zfModel.Carrier)
    (cEnv : Fin 0 → MetaClass zfModel.Carrier) :
    ChoraEvalWith zfModel trPred (zfPairF p a b) h x env cEnv ↔
      ∃ av bv : ZFSet.{0},
        ChoraEvalTerm zfModel a ha x env = baseObj zfModel av ∧
        ChoraEvalTerm zfModel b hb x env = baseObj zfModel bv ∧
        ChoraEvalTerm zfModel p hp x env = baseObj zfModel (sdPair av bv) := by
  have hzws := zfPairF_wellScoped hp ha hb
  have Hc : ChoraEvalWith zfModel trPred (zfPairF p a b) hzws x env cEnv ↔
      ChoraEvalWith zfModel trPred (zfPairF p a b) h x env cEnv :=
    choraEvalWith_proof_irrel zfModel trPred (zfPairF p a b) hzws h x env cEnv
  constructor
  · intro H
    have H0 : ChoraEvalWith zfModel trPred (zfPairF p a b) hzws x env cEnv := Hc.2 H
    have hzbody : WellScopedChora d 0
        (andF (baseF p)
          (andF (baseF a)
            (andF (baseF b)
              (forallF
                (impF (baseF (var 0))
                  (iffF (.m (var 0) (liftTerm 1 p))
                    (orF
                      (forallF (impF (baseF (var 0))
                        (iffF (.m (var 0) (var 1)) (.e (var 0) (liftTerm 2 a)))))
                      (forallF (impF (baseF (var 0))
                        (iffF (.m (var 0) (var 1))
                          (orF (.e (var 0) (liftTerm 2 a))
                            (.e (var 0) (liftTerm 2 b))))))))))))) = true := hzws
    have H0b : ChoraEvalWith zfModel trPred
        (andF (baseF p)
          (andF (baseF a)
            (andF (baseF b)
              (forallF
                (impF (baseF (var 0))
                  (iffF (.m (var 0) (liftTerm 1 p))
                    (orF
                      (forallF (impF (baseF (var 0))
                        (iffF (.m (var 0) (var 1)) (.e (var 0) (liftTerm 2 a)))))
                      (forallF (impF (baseF (var 0))
                        (iffF (.m (var 0) (var 1))
                          (orF (.e (var 0) (liftTerm 2 a))
                            (.e (var 0) (liftTerm 2 b))))))))))))) hzbody x env cEnv :=
      (choraEvalWith_proof_irrel zfModel trPred
        (andF (baseF p)
          (andF (baseF a)
            (andF (baseF b)
              (forallF
                (impF (baseF (var 0))
                  (iffF (.m (var 0) (liftTerm 1 p))
                    (orF
                      (forallF (impF (baseF (var 0))
                        (iffF (.m (var 0) (var 1)) (.e (var 0) (liftTerm 2 a)))))
                      (forallF (impF (baseF (var 0))
                        (iffF (.m (var 0) (var 1))
                          (orF (.e (var 0) (liftTerm 2 a))
                            (.e (var 0) (liftTerm 2 b))))))))))))) hzws hzbody
        x env cEnv).1 H0
    have H0' := H0b
    rw [andF_eval zfModel trPred] at H0'
    have hbaseP : ChoraEvalWith zfModel trPred (baseF p) _ x env cEnv := H0'.1
    have hbaseP' : ChoraEvalWith zfModel trPred (baseF p) (baseF_wellScoped hp) x env cEnv :=
      (choraEvalWith_proof_irrel zfModel trPred (baseF p) _ _ x env cEnv).1 hbaseP
    have hp0 : (ChoraEvalTerm zfModel p hp x env).1 = 0 :=
      (baseF_eval zfModel trPred p (baseF_wellScoped hp) hp x env cEnv).1 hbaseP'
    rcases exists_baseObj_of_zero hp0 with ⟨pv, hpv⟩
    have Hrest := H0'.2
    rw [andF_eval zfModel trPred] at Hrest
    have hbaseA := (choraEvalWith_proof_irrel zfModel trPred (baseF a) _ (baseF_wellScoped ha)
      x env cEnv).1 Hrest.1
    have ha0 : (ChoraEvalTerm zfModel a ha x env).1 = 0 :=
      (baseF_eval zfModel trPred a (baseF_wellScoped ha) ha x env cEnv).1 hbaseA
    rcases exists_baseObj_of_zero ha0 with ⟨av, hav⟩
    have Hrest2 := Hrest.2
    rw [andF_eval zfModel trPred] at Hrest2
    have hbaseB := (choraEvalWith_proof_irrel zfModel trPred (baseF b) _ (baseF_wellScoped hb)
      x env cEnv).1 Hrest2.1
    have hb0 : (ChoraEvalTerm zfModel b hb x env).1 = 0 :=
      (baseF_eval zfModel trPred b (baseF_wellScoped hb) hb x env cEnv).1 hbaseB
    rcases exists_baseObj_of_zero hb0 with ⟨bv, hbv⟩
    have hpair := (zfPairF_eval_zf (trPred := trPred) p a b hp ha hb hzws
      x env cEnv av bv hav hbv).1 H0
    exact ⟨av, bv, hav, hbv, hpair⟩
  · rintro ⟨av, bv, hav, hbv, hpv⟩
    exact (zfPairF_eval_zf (trPred := trPred) p a b hp ha hb h x env cEnv av bv hav hbv).2 hpv

/-- Evaluation of the binary tree constructor without prescribed values. -/
theorem mkAstZFConstPair2F_sem
    (trPred : HigherObj zfModel.Carrier → HigherObj zfModel.Carrier → Prop)
    {d : ℕ} (tag : ℕ) (a b out : ChoraTerm)
    (ha : WellScopedChoraTerm d a = true)
    (hb : WellScopedChoraTerm d b = true)
    (ho : WellScopedChoraTerm d out = true)
    (h : WellScopedChora d 0 (mkAstZFConstPair2F tag a b out) = true)
    (x : HigherObj zfModel.Carrier) (env : Fin d → HigherObj zfModel.Carrier)
    (cEnv : Fin 0 → MetaClass zfModel.Carrier) :
    ChoraEvalWith zfModel trPred (mkAstZFConstPair2F tag a b out) h x env cEnv ↔
      MkZFPair2Sem tag (ChoraEvalTerm zfModel a ha x env)
        (ChoraEvalTerm zfModel b hb x env) (ChoraEvalTerm zfModel out ho x env) := by
  let p1 : ChoraFormula := zfPairF (var 0) (liftTerm 2 a) (liftTerm 2 b)
  let p2 : ChoraFormula := zfPairF (liftTerm 2 out) (var 1) (var 0)
  let body : ChoraFormula := andF (constNatF tag (var 1)) (andF p1 p2)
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
  have hEq : ChoraEvalWith zfModel trPred (mkAstZFConstPair2F tag a b out) h x env cEnv ↔
      ChoraEvalWith zfModel trPred e1 he1 x env cEnv :=
    (choraEvalWith_proof_irrel zfModel trPred e1 h he1 x env cEnv)
  constructor
  · intro H
    have Hc := hEq.1 (by simpa only [e1, e2, body, p1, p2, mkAstZFConstPair2F] using H)
    rcases (existsF_eval zfModel trPred e2 he1 x env cEnv).1 Hc with ⟨y0, H0⟩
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
    have hvar1 : ChoraEvalTerm zfModel (var 1)
        (wellScoped_var (d := d + 2) (k := 1) (by omega)) x env2 = y0 := by
      rw [choraEvalTerm_var_succ_auto (M := zfModel),
        choraEvalTerm_var_zero (M := zfModel)]
    have hvar0 : ChoraEvalTerm zfModel (var 0)
        (wellScoped_var (d := d + 2) (by omega)) x env2 = y1 := by
      rw [choraEvalTerm_var_zero (M := zfModel)]
    have hconstCan : ChoraEvalWith zfModel trPred (constNatF tag (var 1))
        hconstWs x env2 cEnv :=
      (choraEvalWith_proof_irrel zfModel trPred (constNatF tag (var 1))
        _ hconstWs x env2 cEnv).1 H2.1
    have hconstEval := (constNatF_eval zfModel trPred tag (var 1) hconstWs
      (wellScoped_var (d := d + 2) (k := 1) (by omega)) x env2 cEnv).1 hconstCan
    rw [hvar1] at hconstEval
    have hy0 : y0 = baseObj zfModel (zfModel.natEmbed tag) := hconstEval
    have hliftA : ChoraEvalTerm zfModel (liftTerm 2 a) (wellScoped_liftTerm 2 ha)
        x env2 = ChoraEvalTerm zfModel a ha x env := by
      rw [choraEvalTerm_liftTerm_succ (M := zfModel) 1 a y1 x env1 _]
      rw [choraEvalTerm_liftTerm_succ (M := zfModel) 0 a y0 x env _]
      rw [choraEvalTerm_liftTerm_zero_auto (M := zfModel) a _ x env,
        choraEvalTerm_proof_irrel zfModel d a _ ha]
    have hliftB : ChoraEvalTerm zfModel (liftTerm 2 b) (wellScoped_liftTerm 2 hb)
        x env2 = ChoraEvalTerm zfModel b hb x env := by
      rw [choraEvalTerm_liftTerm_succ (M := zfModel) 1 b y1 x env1 _]
      rw [choraEvalTerm_liftTerm_succ (M := zfModel) 0 b y0 x env _]
      rw [choraEvalTerm_liftTerm_zero_auto (M := zfModel) b _ x env,
        choraEvalTerm_proof_irrel zfModel d b _ hb]
    have hliftO : ChoraEvalTerm zfModel (liftTerm 2 out) (wellScoped_liftTerm 2 ho)
        x env2 = ChoraEvalTerm zfModel out ho x env := by
      rw [choraEvalTerm_liftTerm_succ (M := zfModel) 1 out y1 x env1 _]
      rw [choraEvalTerm_liftTerm_succ (M := zfModel) 0 out y0 x env _]
      rw [choraEvalTerm_liftTerm_zero_auto (M := zfModel) out _ x env,
        choraEvalTerm_proof_irrel zfModel d out _ ho]
    have hp1Can : ChoraEvalWith zfModel trPred p1 hp1Ws x env2 cEnv :=
      (choraEvalWith_proof_irrel zfModel trPred p1 _ hp1Ws x env2 cEnv).1 H3.1
    rcases (zfPairF_sem trPred (var 0) (liftTerm 2 a) (liftTerm 2 b)
      (wellScoped_var (d := d + 2) (by omega)) (wellScoped_liftTerm 2 ha)
      (wellScoped_liftTerm 2 hb) hp1Ws x env2 cEnv).1 hp1Can with
      ⟨av, bv, hav1, hbv1, hp1val⟩
    rw [hvar0] at hp1val
    have hy1 : y1 = baseObj zfModel (sdPair av bv) := hp1val
    have hav : ChoraEvalTerm zfModel a ha x env = baseObj zfModel av :=
      hliftA.symm.trans hav1
    have hbv : ChoraEvalTerm zfModel b hb x env = baseObj zfModel bv :=
      hliftB.symm.trans hbv1
    have hp2Can : ChoraEvalWith zfModel trPred p2 hp2Ws x env2 cEnv :=
      (choraEvalWith_proof_irrel zfModel trPred p2 _ hp2Ws x env2 cEnv).1 H3.2
    have hvar1v : ChoraEvalTerm zfModel (var 1)
        (wellScoped_var (d := d + 2) (k := 1) (by omega)) x env2 =
          baseObj zfModel (vnNat.{0} tag) := by
      rw [hvar1]
      simpa [zfModel] using hy0
    have hvar0v : ChoraEvalTerm zfModel (var 0)
        (wellScoped_var (d := d + 2) (by omega)) x env2 =
          baseObj zfModel (sdPair av bv) := by
      rw [hvar0]
      exact hy1
    rcases (zfPairF_sem trPred (liftTerm 2 out) (var 1) (var 0)
      (wellScoped_liftTerm 2 ho) (wellScoped_var (d := d + 2) (k := 1) (by omega))
      (wellScoped_var (d := d + 2) (by omega)) hp2Ws x env2 cEnv).1 hp2Can with
      ⟨av2, bv2, hav2, hbv2, hp2val⟩
    rw [hvar1v] at hav2
    rw [hvar0v] at hbv2
    have hav2eq : av2 = vnNat.{0} tag :=
      (baseObj_injective zfModel hav2).symm
    have hbv2eq : bv2 = sdPair av bv :=
      (baseObj_injective zfModel hbv2).symm
    rw [hav2eq, hbv2eq] at hp2val
    have hout : ChoraEvalTerm zfModel out ho x env =
        baseObj zfModel (sdPair (vnNat.{0} tag) (sdPair av bv)) :=
      hliftO.symm.trans hp2val
    exact ⟨av, bv, sdPair (vnNat.{0} tag) (sdPair av bv), hav, hbv, hout, rfl⟩
  · rintro ⟨av, bv, ov, hav, hbv, hov, hoveq⟩
    exact (mkAstZFConstPair2F_eval trPred tag a b out ha hb ho h x env cEnv
      av bv ov hav hbv hov).2 hoveq

/-- Evaluation of the unary tree constructor without prescribed values. -/
theorem mkAstZFConstUnaryF_sem
    (trPred : HigherObj zfModel.Carrier → HigherObj zfModel.Carrier → Prop)
    {d : ℕ} (tag : ℕ) (a out : ChoraTerm)
    (ha : WellScopedChoraTerm d a = true)
    (ho : WellScopedChoraTerm d out = true)
    (h : WellScopedChora d 0 (mkAstZFConstUnaryF tag a out) = true)
    (x : HigherObj zfModel.Carrier) (env : Fin d → HigherObj zfModel.Carrier)
    (cEnv : Fin 0 → MetaClass zfModel.Carrier) :
    ChoraEvalWith zfModel trPred (mkAstZFConstUnaryF tag a out) h x env cEnv ↔
      MkZFUnarySem tag (ChoraEvalTerm zfModel a ha x env)
        (ChoraEvalTerm zfModel out ho x env) := by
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
  have hEq : ChoraEvalWith zfModel trPred (mkAstZFConstUnaryF tag a out) h x env cEnv ↔
      ChoraEvalWith zfModel trPred e1 he1 x env cEnv :=
    (choraEvalWith_proof_irrel zfModel trPred e1 h he1 x env cEnv)
  constructor
  · intro H
    have Hc := hEq.1 (by simpa only [e1, body, p, mkAstZFConstUnaryF] using H)
    rcases (existsF_eval zfModel trPred body he1 x env cEnv).1 Hc with ⟨y0, H0⟩
    let env1 : Fin (d + 1) → HigherObj zfModel.Carrier := choraPushEnv y0 env
    have H0' : ChoraEvalWith zfModel trPred body hbody x env1 cEnv :=
      (choraEvalWith_proof_irrel zfModel trPred body he1 hbody x env1 cEnv).1 H0
    dsimp only [body] at H0'
    have H1 := (andF_eval zfModel trPred (constNatF tag (var 0)) p
      hbody x env1 cEnv).1 H0'
    have hvar0 : ChoraEvalTerm zfModel (var 0)
        (wellScoped_var (d := d + 1) (by omega)) x env1 = y0 := by
      rw [choraEvalTerm_var_zero (M := zfModel)]
    have hconstCan : ChoraEvalWith zfModel trPred (constNatF tag (var 0))
        hconstWs x env1 cEnv :=
      (choraEvalWith_proof_irrel zfModel trPred (constNatF tag (var 0))
        _ hconstWs x env1 cEnv).1 H1.1
    have hconstEval := (constNatF_eval zfModel trPred tag (var 0) hconstWs
      (wellScoped_var (d := d + 1) (by omega)) x env1 cEnv).1 hconstCan
    rw [hvar0] at hconstEval
    have hy0 : y0 = baseObj zfModel (zfModel.natEmbed tag) := hconstEval
    have hliftA : ChoraEvalTerm zfModel (liftTerm 1 a) (wellScoped_liftTerm 1 ha)
        x env1 = ChoraEvalTerm zfModel a ha x env := by
      rw [choraEvalTerm_liftTerm_succ (M := zfModel) 0 a y0 x env _]
      rw [choraEvalTerm_liftTerm_zero_auto (M := zfModel) a _ x env,
        choraEvalTerm_proof_irrel zfModel d a _ ha]
    have hliftO : ChoraEvalTerm zfModel (liftTerm 1 out) (wellScoped_liftTerm 1 ho)
        x env1 = ChoraEvalTerm zfModel out ho x env := by
      rw [choraEvalTerm_liftTerm_succ (M := zfModel) 0 out y0 x env _]
      rw [choraEvalTerm_liftTerm_zero_auto (M := zfModel) out _ x env,
        choraEvalTerm_proof_irrel zfModel d out _ ho]
    have hpairCan : ChoraEvalWith zfModel trPred p hpWs x env1 cEnv :=
      (choraEvalWith_proof_irrel zfModel trPred p _ hpWs x env1 cEnv).1 H1.2
    rcases (zfPairF_sem trPred (liftTerm 1 out) (var 0) (liftTerm 1 a)
      (wellScoped_liftTerm 1 ho) (wellScoped_var (d := d + 1) (by omega))
      (wellScoped_liftTerm 1 ha) hpWs x env1 cEnv).1 hpairCan with
      ⟨av2, bv2, hav2, hbv2, hpval⟩
    rw [hvar0] at hav2
    rw [hy0] at hav2
    have hav2eq : vnNat.{0} tag = av2 := baseObj_injective zfModel hav2
    have haEq : ChoraEvalTerm zfModel a ha x env = baseObj zfModel bv2 :=
      hliftA.symm.trans hbv2
    have houtEq : ChoraEvalTerm zfModel out ho x env =
        baseObj zfModel (sdPair (vnNat.{0} tag) bv2) := by
      have h := hliftO.symm.trans hpval
      rw [← hav2eq] at h
      exact h
    exact ⟨bv2, sdPair (vnNat.{0} tag) bv2, haEq, houtEq, rfl⟩
  · rintro ⟨av, ov, hav, hov, hoveq⟩
    exact (mkAstZFConstUnaryF_eval trPred tag a out ha ho h x env cEnv av ov hav hov).2 hoveq
