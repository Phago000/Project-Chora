/-
Copyright (c) 2026 Project Chora. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Project Chora
-/
module
public import Chora.MKSatSem
/-! Object-language Tarski clauses for the MK set-variable atoms. -/
set_option linter.style.longLine false
set_option linter.unusedSimpArgs false
set_option linter.style.multiGoal false
set_option linter.longDeclaration false
@[expose] public section
universe u
theorem wMkFormAtF_eval_nat (M : UniverseModel.{u})
    (trPred : HigherObj M.Carrier → HigherObj M.Carrier → Prop) {dep : ℕ}
    (allowTr : Bool) (c d cd : ChoraTerm)
    (hc : WellScopedChoraTerm dep c = true)
    (hd : WellScopedChoraTerm dep d = true)
    (hcd : WellScopedChoraTerm dep cd = true)
    (h : WellScopedChora dep 0 (wMkFormAtF allowTr c d cd) = true)
    (x : HigherObj M.Carrier) (env : Fin dep → HigherObj M.Carrier)
    (cEnv : Fin 0 → MetaClass M.Carrier) (cv dv cdv : ℕ)
    (hcv : ChoraEvalTerm M c hc x env = baseObj M (M.natEmbed cv))
    (hdv : ChoraEvalTerm M d hd x env = baseObj M (M.natEmbed dv))
    (hcdv : ChoraEvalTerm M cd hcd x env = baseObj M (M.natEmbed cdv)) :
    ChoraEvalWith M trPred (wMkFormAtF allowTr c d cd) h x env cEnv ↔
      ∃ φ : SDMKFormula, SDMKFormula.WellScoped dv cdv φ = true ∧
        (allowTr = true ∨ φ.noTr = true) ∧ cv = sdMkAstNat φ := by
  unfold wMkFormAtF at h ⊢
  have hbody := wf_existsF_body h
  rw [existsF_eval_canon M trPred _ h hbody x env cEnv]
  constructor
  · rintro ⟨lObj, hlE⟩
    rcases (wMkFormF_eval M trPred allowTr (liftTerm 1 c) (liftTerm 1 d)
      (liftTerm 1 cd) (var 0) (wellScoped_liftTerm 1 hc)
      (wellScoped_liftTerm 1 hd) (wellScoped_liftTerm 1 hcd)
      (wellScoped_var (d := dep + 1) (by omega)) hbody x
      (choraPushEnv lObj env) cEnv).1 hlE with
      ⟨cv', dv', cdv', lv', hcv', hdv', hcdv', hlv', φ, hws, hno, hcast, _hlen⟩
    rw [choraEvalTerm_liftTerm_succ M 0 c lObj x env _] at hcv'
    rw [choraEvalTerm_liftTerm_zero_auto M c _ x env] at hcv'
    rw [choraEvalTerm_liftTerm_succ M 0 d lObj x env _] at hdv'
    rw [choraEvalTerm_liftTerm_zero_auto M d _ x env] at hdv'
    rw [choraEvalTerm_liftTerm_succ M 0 cd lObj x env _] at hcdv'
    rw [choraEvalTerm_liftTerm_zero_auto M cd _ x env] at hcdv'
    have hcvE : cv' = cv :=
      M.natEmbed_inj (baseObj_injective M (hcv'.symm.trans hcv))
    have hdvE : dv' = dv :=
      M.natEmbed_inj (baseObj_injective M (hdv'.symm.trans hdv))
    have hcdvE : cdv' = cdv :=
      M.natEmbed_inj (baseObj_injective M (hcdv'.symm.trans hcdv))
    refine ⟨φ, ?_, ?_, ?_⟩
    · simpa only [hdvE, hcdvE] using hws
    · exact hno
    · rw [← hcvE]
      exact hcast
  · rintro ⟨φ, hws, hno, hcast⟩
    let lObj : HigherObj M.Carrier := baseObj M (M.natEmbed φ.len)
    have hcvLift : ChoraEvalTerm M (liftTerm 1 c)
        (wellScoped_liftTerm 1 hc) x (choraPushEnv lObj env) =
          baseObj M (M.natEmbed cv) := by
      rw [choraEvalTerm_liftTerm_succ M 0 c lObj x env _]
      rw [choraEvalTerm_liftTerm_zero_auto M c _ x env]
      exact hcv
    have hdvLift : ChoraEvalTerm M (liftTerm 1 d)
        (wellScoped_liftTerm 1 hd) x (choraPushEnv lObj env) =
          baseObj M (M.natEmbed dv) := by
      rw [choraEvalTerm_liftTerm_succ M 0 d lObj x env _]
      rw [choraEvalTerm_liftTerm_zero_auto M d _ x env]
      exact hdv
    have hcdvLift : ChoraEvalTerm M (liftTerm 1 cd)
        (wellScoped_liftTerm 1 hcd) x (choraPushEnv lObj env) =
          baseObj M (M.natEmbed cdv) := by
      rw [choraEvalTerm_liftTerm_succ M 0 cd lObj x env _]
      rw [choraEvalTerm_liftTerm_zero_auto M cd _ x env]
      exact hcdv
    have hlv : ChoraEvalTerm M (var 0)
        (wellScoped_var (d := dep + 1) (by omega)) x
          (choraPushEnv lObj env) = baseObj M (M.natEmbed φ.len) :=
      choraEvalTerm_var_zero M lObj x env _
    refine ⟨lObj, ?_⟩
    apply (wMkFormF_eval M trPred allowTr (liftTerm 1 c) (liftTerm 1 d)
      (liftTerm 1 cd) (var 0) (wellScoped_liftTerm 1 hc)
      (wellScoped_liftTerm 1 hd) (wellScoped_liftTerm 1 hcd)
      (wellScoped_var (d := dep + 1) (by omega)) hbody x
      (choraPushEnv lObj env) cEnv).2
    exact ⟨cv, dv, cdv, φ.len, hcvLift, hdvLift, hcdvLift, hlv,
      φ, hws, hno, hcast, rfl⟩
/-- The right-hand side of the binary variable-atom clauses. -/
def mkVarBinRhsF (isMem : Bool) (u v a E : ChoraTerm) : ChoraFormula :=
  existsF (existsF
    (andF (mkVarEvalF (liftTerm 2 u) (liftTerm 2 a) (liftTerm 2 E) (var 1))
      (andF (mkVarEvalF (liftTerm 2 v) (liftTerm 2 a) (liftTerm 2 E) (var 0))
        (if isMem then .m (var 1) (var 0) else .e (var 1) (var 0)))))
theorem mkVarBinRhsF_wellScoped (isMem : Bool) {d : ℕ}
    {u v a E : ChoraTerm}
    (hu : WellScopedChoraTerm d u = true)
    (hv : WellScopedChoraTerm d v = true)
    (ha : WellScopedChoraTerm d a = true)
    (hE : WellScopedChoraTerm d E = true) :
    WellScopedChora d 0 (mkVarBinRhsF isMem u v a E) = true := by
  unfold mkVarBinRhsF
  apply existsF_wellScoped
  apply existsF_wellScoped
  apply andF_wellScoped
  · exact mkVarEvalF_wellScoped (wellScoped_liftTerm 2 hu)
      (wellScoped_liftTerm 2 ha) (wellScoped_liftTerm 2 hE)
      (wellScoped_var (d := d + 2) (k := 1) (by omega))
  apply andF_wellScoped
  · exact mkVarEvalF_wellScoped (wellScoped_liftTerm 2 hv)
      (wellScoped_liftTerm 2 ha) (wellScoped_liftTerm 2 hE)
      (wellScoped_var (d := d + 2) (by omega))
  · cases isMem <;>
      simp only [Bool.false_eq_true, ite_false, ite_true, WellScopedChora] <;>
      exact (Bool.and_eq_true _ _).mpr
        ⟨wellScoped_var (d := d + 2) (k := 1) (by omega),
          wellScoped_var (d := d + 2) (by omega)⟩
theorem mkVarBinRhsF_noTr (isMem : Bool) (u v a E : ChoraTerm) :
    noTr (mkVarBinRhsF isMem u v a E) = true := by
  cases isMem <;>
    simp [mkVarBinRhsF, existsF, andF, noTr, mkVarEvalF_noTr]
theorem mkVarBinRhsF_len_le (isMem : Bool) (u v a E : ChoraTerm) :
    (mkVarBinRhsF isMem u v a E).len ≤
      10000000 * ((encodeChoraTerm u).length + (encodeChoraTerm v).length +
        (encodeChoraTerm a).length + (encodeChoraTerm E).length) +
        3000000000 := by
  have hu := mkVarEvalF_len_le (liftTerm 2 u) (liftTerm 2 a) (liftTerm 2 E) (var 1)
  have hv := mkVarEvalF_len_le (liftTerm 2 v) (liftTerm 2 a) (liftTerm 2 E) (var 0)
  have hlu := liftTerm_len_le 2 u
  have hlv := liftTerm_len_le 2 v
  have hla := liftTerm_len_le 2 a
  have hlE := liftTerm_len_le 2 E
  have h1 := var_len 1
  have h0 := var_len 0
  have hrel' : (if isMem then ChoraFormula.m (var 1) (var 0)
      else ChoraFormula.e (var 1) (var 0)).len ≤ 100 := by
    cases isMem <;> decide
  unfold mkVarBinRhsF
  simp only [existsF_len, andF_len]
  omega
/-- Evaluation of a variable decoder, existentially exposing that its value
must be a base object. -/
theorem mkVarEvalF_eval_exists (M : UniverseModel.{u})
    (trPred : HigherObj M.Carrier → HigherObj M.Carrier → Prop)
    {dep : ℕ} (vCode a E val : ChoraTerm)
    (hv : WellScopedChoraTerm dep vCode = true)
    (ha : WellScopedChoraTerm dep a = true)
    (hE : WellScopedChoraTerm dep E = true)
    (hval : WellScopedChoraTerm dep val = true)
    (h : WellScopedChora dep 0 (mkVarEvalF vCode a E val) = true)
    (x : HigherObj M.Carrier) (env : Fin dep → HigherObj M.Carrier)
    (cEnv : Fin 0 → MetaClass M.Carrier)
    (vv : ℕ) (av : M.Carrier) (Ev : HigherObj M.Carrier)
    (hvv : ChoraEvalTerm M vCode hv x env = baseObj M (M.natEmbed vv))
    (hav : ChoraEvalTerm M a ha x env = baseObj M av)
    (hEv : ChoraEvalTerm M E hE x env = Ev) :
    ChoraEvalWith M trPred (mkVarEvalF vCode a E val) h x env cEnv ↔
      ∃ valv : M.Carrier, ChoraEvalTerm M val hval x env = baseObj M valv ∧
        MkVarEvalSem M vv av Ev valv := by
  unfold mkVarEvalF at h
  let inner : ChoraFormula :=
    andF (stdNatF (var 0))
      (andF (succF (var 0) (liftTerm 1 vCode))
        (objLookupF (liftTerm 1 E) (var 0) (liftTerm 1 val)))
  let left : ChoraFormula := andF (zeroF vCode) (.e val a)
  let right : ChoraFormula := existsF inner
  have hleft : WellScopedChora dep 0 left = true := by
    dsimp only [left]
    exact andF_wellScoped (zeroF_wellScoped hv)
      (by simpa [WellScopedChora] using And.intro hval ha)
  have hbody : WellScopedChora (dep + 1) 0 inner = true := by
    dsimp only [inner]
    exact andF_wellScoped
      (stdNatF_wellScoped (wellScoped_var (d := dep + 1) (by omega)))
      (andF_wellScoped
        (succF_wellScoped (wellScoped_var (d := dep + 1) (by omega))
          (wellScoped_liftTerm 1 hv))
        (objLookupF_wellScoped (wellScoped_liftTerm 1 hE)
          (wellScoped_var (d := dep + 1) (by omega))
          (wellScoped_liftTerm 1 hval)))
  have hright : WellScopedChora dep 0 right = true :=
    existsF_wellScoped hbody
  have h' : WellScopedChora dep 0 (orF left right) = true := by
    dsimp only [orF]
    exact orF_wellScoped hleft hright
  change ChoraEvalWith M trPred (orF left right) h' x env cEnv ↔ _
  rw [orF_eval_canon M trPred left right h' hleft hright x env cEnv]
  constructor
  · rintro (hl | hr)
    · dsimp only [left] at hl
      rw [andF_eval_canon M trPred (zeroF vCode) (.e val a) hleft
        (zeroF_wellScoped hv)
        (by simpa [WellScopedChora] using And.intro hval ha) x env cEnv] at hl
      have hz := (zeroF_eval M trPred vCode (zeroF_wellScoped hv) hv
        x env cEnv).1 hl.1
      have hzv : vv = 0 :=
        M.natEmbed_inj (baseObj_injective M (hvv.symm.trans hz))
      have hw : WellScopedChora dep 0 (.e val a) = true := by
        simpa [WellScopedChora] using And.intro hval ha
      have he : ChoraEvalWith M trPred (.e val a) hw x env cEnv := hl.2
      change ChoraEvalTerm M val hval x env =
        ChoraEvalTerm M a ha x env at he
      exact ⟨av, he.trans hav, Or.inl ⟨hzv, rfl⟩⟩
    · dsimp only [right] at hr
      rw [existsF_eval_canon M trPred inner hright hbody x env cEnv] at hr
      rcases hr with ⟨yObj, hy⟩
      let env1 : Fin (dep + 1) → HigherObj M.Carrier := choraPushEnv yObj env
      have hv0 : WellScopedChoraTerm (dep + 1) (var 0) = true :=
        wellScoped_var (d := dep + 1) (by omega)
      have hrest : WellScopedChora (dep + 1) 0
          (andF (succF (var 0) (liftTerm 1 vCode))
            (objLookupF (liftTerm 1 E) (var 0) (liftTerm 1 val))) = true :=
        andF_wellScoped
          (succF_wellScoped hv0 (wellScoped_liftTerm 1 hv))
          (objLookupF_wellScoped (wellScoped_liftTerm 1 hE) hv0
            (wellScoped_liftTerm 1 hval))
      dsimp only [inner] at hy
      rw [andF_eval_canon M trPred (stdNatF (var 0))
        (andF (succF (var 0) (liftTerm 1 vCode))
          (objLookupF (liftTerm 1 E) (var 0) (liftTerm 1 val)))
        hbody (stdNatF_wellScoped hv0) hrest x env1 cEnv] at hy
      have hrestEval := hy.2
      rw [andF_eval_canon M trPred
        (succF (var 0) (liftTerm 1 vCode))
        (objLookupF (liftTerm 1 E) (var 0) (liftTerm 1 val))
        hrest (succF_wellScoped hv0 (wellScoped_liftTerm 1 hv))
        (objLookupF_wellScoped (wellScoped_liftTerm 1 hE) hv0
          (wellScoped_liftTerm 1 hval)) x env1 cEnv] at hrestEval
      have hstd := (stdNatF_eval M trPred (var 0)
        (stdNatF_wellScoped hv0) hv0 x env1 cEnv).1 hy.1
      rcases hstd with ⟨k, hk⟩
      have hsuccL := (succF_eval_nat_left M trPred (var 0) (liftTerm 1 vCode)
        (succF_wellScoped hv0 (wellScoped_liftTerm 1 hv)) hv0
        (wellScoped_liftTerm 1 hv) x env1 cEnv k hk).1 hrestEval.1
      rw [choraEvalTerm_liftTerm_succ M 0 vCode yObj x env _] at hsuccL
      rw [choraEvalTerm_liftTerm_zero_auto M vCode _ x env] at hsuccL
      have hve : vv = k + 1 :=
        M.natEmbed_inj (baseObj_injective M (hvv.symm.trans hsuccL))
      rcases (objLookupF_eval M trPred (liftTerm 1 E) (var 0)
        (liftTerm 1 val) (wellScoped_liftTerm 1 hE) hv0
        (wellScoped_liftTerm 1 hval)
        (objLookupF_wellScoped (wellScoped_liftTerm 1 hE) hv0
          (wellScoped_liftTerm 1 hval)) x env1 cEnv).1 hrestEval.2 with
        ⟨kv, yv, hkv, hyv, hsem⟩
      have hkvk : kv = k :=
        M.natEmbed_inj (baseObj_injective M (hkv.symm.trans hk))
      rw [choraEvalTerm_liftTerm_succ M 0 val yObj x env _] at hyv
      rw [choraEvalTerm_liftTerm_zero_auto M val _ x env] at hyv
      refine ⟨yv, hyv, Or.inr ⟨k, hve, ?_⟩⟩
      have hsem' := hsem
      rw [choraEvalTerm_liftTerm_succ M 0 E yObj x env _,
        choraEvalTerm_liftTerm_zero_auto M E _ x env, hEv, hkvk] at hsem'
      exact hsem'
  · rintro ⟨valv, hvalv, hsem⟩
    have he : ChoraEvalWith M trPred (orF left right) h' x env cEnv :=
      (mkVarEvalF_eval M trPred vCode a E val hv ha hE hval h
        x env cEnv vv av valv Ev hvv hav hEv hvalv).2 hsem
    exact (orF_eval_canon M trPred left right h' hleft hright
      x env cEnv).1 he
/-- Exact evaluation of the right-hand side of a binary variable-atom clause. -/
theorem mkVarBinRhsF_eval (M : UniverseModel.{u})
    (trPred : HigherObj M.Carrier → HigherObj M.Carrier → Prop)
    {d : ℕ} (isMem : Bool) (u v a E : ChoraTerm)
    (hu : WellScopedChoraTerm d u = true)
    (hv : WellScopedChoraTerm d v = true)
    (ha : WellScopedChoraTerm d a = true)
    (hE : WellScopedChoraTerm d E = true)
    (h : WellScopedChora d 0 (mkVarBinRhsF isMem u v a E) = true)
    (x : HigherObj M.Carrier) (env : Fin d → HigherObj M.Carrier)
    (cEnv : Fin 0 → MetaClass M.Carrier) (uv vv : ℕ) (av : M.Carrier)
    (Ev : HigherObj M.Carrier)
    (huv : ChoraEvalTerm M u hu x env = baseObj M (M.natEmbed uv))
    (hvv : ChoraEvalTerm M v hv x env = baseObj M (M.natEmbed vv))
    (hav : ChoraEvalTerm M a ha x env = baseObj M av)
    (hEv : ChoraEvalTerm M E hE x env = Ev) :
    ChoraEvalWith M trPred (mkVarBinRhsF isMem u v a E) h x env cEnv ↔
      ∃ v₁ v₂ : M.Carrier, MkVarEvalSem M uv av Ev v₁ ∧
        MkVarEvalSem M vv av Ev v₂ ∧
        (if isMem then M.mem v₁ v₂ else v₁ = v₂) := by
  unfold mkVarBinRhsF at h ⊢
  have hEx := wf_existsF_body h
  have hbody := wf_existsF_body hEx
  have hleftW := wf_andF_left hbody
  have hrightW := wf_andF_right hbody
  have hsecondW := wf_andF_left hrightW
  have hrelW := wf_andF_right hrightW
  rw [existsF_eval_canon M trPred _ h hEx x env cEnv]
  constructor
  · rintro ⟨y₁, hy₁⟩
    rw [existsF_eval_canon M trPred _ hEx hbody x (choraPushEnv y₁ env) cEnv] at hy₁
    rcases hy₁ with ⟨y₂, hy₂⟩
    let env2 : Fin (d + 2) → HigherObj M.Carrier :=
      choraPushEnv y₂ (choraPushEnv y₁ env)
    have hrelEval := hy₂
    rw [andF_eval_canon M trPred _ _ hbody hleftW hrightW x env2 cEnv] at hrelEval
    have hrestEval := hrelEval.2
    rw [andF_eval_canon M trPred _ _ hrightW hsecondW hrelW x env2 cEnv] at hrestEval
    have h1E := hrelEval.1
    have h2E := hrestEval.1
    have hrelE := hrestEval.2
    have huEval : ChoraEvalTerm M (liftTerm 2 u)
        (wellScoped_liftTerm 2 hu) x env2 = baseObj M (M.natEmbed uv) := by
      rw [choraEvalTerm_liftTerm_two M u hu y₁ y₂ x env _]
      exact huv
    have hvEval : ChoraEvalTerm M (liftTerm 2 v)
        (wellScoped_liftTerm 2 hv) x env2 = baseObj M (M.natEmbed vv) := by
      rw [choraEvalTerm_liftTerm_two M v hv y₁ y₂ x env _]
      exact hvv
    have haEval : ChoraEvalTerm M (liftTerm 2 a)
        (wellScoped_liftTerm 2 ha) x env2 = baseObj M av := by
      rw [choraEvalTerm_liftTerm_two M a ha y₁ y₂ x env _]
      exact hav
    have hEEval : ChoraEvalTerm M (liftTerm 2 E)
        (wellScoped_liftTerm 2 hE) x env2 = Ev := by
      rw [choraEvalTerm_liftTerm_two M E hE y₁ y₂ x env _]
      exact hEv
    have hy₁Eval : ChoraEvalTerm M (var 1)
        (wellScoped_var (d := d + 2) (k := 1) (by omega)) x env2 = y₁ := by
      simp only [env2, choraEvalTerm_var_succ_auto, choraEvalTerm_var_zero]
    have hy₂Eval : ChoraEvalTerm M (var 0)
        (wellScoped_var (d := d + 2) (by omega)) x env2 = y₂ := by
      simp only [env2, choraEvalTerm_var_zero]
    rcases (mkVarEvalF_eval_exists M trPred (liftTerm 2 u) (liftTerm 2 a)
      (liftTerm 2 E) (var 1) (wellScoped_liftTerm 2 hu)
      (wellScoped_liftTerm 2 ha) (wellScoped_liftTerm 2 hE)
      (wellScoped_var (d := d + 2) (k := 1) (by omega))
      hleftW x env2 cEnv uv av Ev
      (by simpa only [choraEvalTerm_proof_irrel M d u _ hu] using huEval)
      (by simpa only [choraEvalTerm_proof_irrel M d a _ ha] using haEval)
      (by simpa only [choraEvalTerm_proof_irrel M d E _ hE] using hEEval)).1 h1E with
      ⟨v₁, hv₁, hs₁⟩
    rcases (mkVarEvalF_eval_exists M trPred (liftTerm 2 v) (liftTerm 2 a)
      (liftTerm 2 E) (var 0) (wellScoped_liftTerm 2 hv)
      (wellScoped_liftTerm 2 ha) (wellScoped_liftTerm 2 hE)
      (wellScoped_var (d := d + 2) (by omega))
      hsecondW x env2 cEnv vv av Ev
      (by simpa only [choraEvalTerm_proof_irrel M d v _ hv] using hvEval)
      (by simpa only [choraEvalTerm_proof_irrel M d a _ ha] using haEval)
      (by simpa only [choraEvalTerm_proof_irrel M d E _ hE] using hEEval)).1 h2E with
      ⟨v₂, hv₂, hs₂⟩
    refine ⟨v₁, v₂, hs₁, hs₂, ?_⟩
    have hy₁base : y₁ = baseObj M v₁ := hy₁Eval.symm.trans hv₁
    have hy₂base : y₂ = baseObj M v₂ := hy₂Eval.symm.trans hv₂
    cases isMem with
    | false =>
        simp only [Bool.false_eq_true, ite_false] at hrelE ⊢
        change ChoraEvalTerm M (var 1)
            (wellScoped_var (d := d + 2) (k := 1) (by omega)) x env2 =
          ChoraEvalTerm M (var 0)
            (wellScoped_var (d := d + 2) (by omega)) x env2 at hrelE
        rw [hy₁Eval, hy₂Eval] at hrelE
        exact baseObj_injective M (hv₁.symm.trans (hrelE.trans hv₂))
    | true =>
        simp only [ite_true] at hrelE ⊢
        change higherMem M
            (ChoraEvalTerm M (var 1)
              (wellScoped_var (d := d + 2) (k := 1) (by omega)) x env2)
            (ChoraEvalTerm M (var 0)
              (wellScoped_var (d := d + 2) (by omega)) x env2) at hrelE
        rw [hy₁Eval, hy₂Eval, hy₁base, hy₂base] at hrelE
        exact (higherMem_base M v₁ v₂).1 hrelE
  · rintro ⟨v₁, v₂, hs₁, hs₂, hrel⟩
    let env2 : Fin (d + 2) → HigherObj M.Carrier :=
      choraPushEnv (baseObj M v₂) (choraPushEnv (baseObj M v₁) env)
    have huEval : ChoraEvalTerm M (liftTerm 2 u)
        (wellScoped_liftTerm 2 hu) x env2 = baseObj M (M.natEmbed uv) := by
      rw [choraEvalTerm_liftTerm_two M u hu (baseObj M v₁) (baseObj M v₂) x env _]
      exact huv
    have hvEval : ChoraEvalTerm M (liftTerm 2 v)
        (wellScoped_liftTerm 2 hv) x env2 = baseObj M (M.natEmbed vv) := by
      rw [choraEvalTerm_liftTerm_two M v hv (baseObj M v₁) (baseObj M v₂) x env _]
      exact hvv
    have haEval : ChoraEvalTerm M (liftTerm 2 a)
        (wellScoped_liftTerm 2 ha) x env2 = baseObj M av := by
      rw [choraEvalTerm_liftTerm_two M a ha (baseObj M v₁) (baseObj M v₂) x env _]
      exact hav
    have hEEval : ChoraEvalTerm M (liftTerm 2 E)
        (wellScoped_liftTerm 2 hE) x env2 = Ev := by
      rw [choraEvalTerm_liftTerm_two M E hE (baseObj M v₁) (baseObj M v₂) x env _]
      exact hEv
    have hv1Eval : ChoraEvalTerm M (var 1)
        (wellScoped_var (d := d + 2) (k := 1) (by omega)) x env2 =
          baseObj M v₁ := by
      simp only [env2, choraEvalTerm_var_succ_auto, choraEvalTerm_var_zero]
    have hv2Eval : ChoraEvalTerm M (var 0)
        (wellScoped_var (d := d + 2) (by omega)) x env2 =
          baseObj M v₂ := by
      simp only [env2, choraEvalTerm_var_zero]
    have h1E : ChoraEvalWith M trPred
        (mkVarEvalF (liftTerm 2 u) (liftTerm 2 a) (liftTerm 2 E) (var 1))
        hleftW x env2 cEnv :=
      (mkVarEvalF_eval_exists M trPred (liftTerm 2 u) (liftTerm 2 a)
        (liftTerm 2 E) (var 1) (wellScoped_liftTerm 2 hu)
        (wellScoped_liftTerm 2 ha) (wellScoped_liftTerm 2 hE)
        (wellScoped_var (d := d + 2) (k := 1) (by omega))
        hleftW x env2 cEnv uv av Ev
        (by simpa only [choraEvalTerm_proof_irrel M d u _ hu] using huEval)
        (by simpa only [choraEvalTerm_proof_irrel M d a _ ha] using haEval)
        (by simpa only [choraEvalTerm_proof_irrel M d E _ hE] using hEEval)).2
        ⟨v₁, hv1Eval, hs₁⟩
    have h2E : ChoraEvalWith M trPred
        (mkVarEvalF (liftTerm 2 v) (liftTerm 2 a) (liftTerm 2 E) (var 0))
        hsecondW x env2 cEnv :=
      (mkVarEvalF_eval_exists M trPred (liftTerm 2 v) (liftTerm 2 a)
        (liftTerm 2 E) (var 0) (wellScoped_liftTerm 2 hv)
        (wellScoped_liftTerm 2 ha) (wellScoped_liftTerm 2 hE)
        (wellScoped_var (d := d + 2) (by omega))
        hsecondW x env2 cEnv vv av Ev
        (by simpa only [choraEvalTerm_proof_irrel M d v _ hv] using hvEval)
        (by simpa only [choraEvalTerm_proof_irrel M d a _ ha] using haEval)
        (by simpa only [choraEvalTerm_proof_irrel M d E _ hE] using hEEval)).2
        ⟨v₂, hv2Eval, hs₂⟩
    have hrelE : ChoraEvalWith M trPred
        (if isMem then .m (var 1) (var 0) else .e (var 1) (var 0))
        hrelW x env2 cEnv := by
      cases isMem with
      | false =>
          simp only [Bool.false_eq_true, ite_false]
          change ChoraEvalTerm M (var 1)
              (wellScoped_var (d := d + 2) (k := 1) (by omega)) x env2 =
            ChoraEvalTerm M (var 0)
              (wellScoped_var (d := d + 2) (by omega)) x env2
          rw [hv1Eval, hv2Eval]
          rw [hrel]
      | true =>
          simp only [ite_true]
          change higherMem M
              (ChoraEvalTerm M (var 1)
                (wellScoped_var (d := d + 2) (k := 1) (by omega)) x env2)
              (ChoraEvalTerm M (var 0)
                (wellScoped_var (d := d + 2) (by omega)) x env2)
          rw [hv1Eval, hv2Eval]
          exact (higherMem_base M v₁ v₂).2 hrel
    have hrest : ChoraEvalWith M trPred _ hrightW x env2 cEnv :=
      (andF_eval_canon M trPred _ _ hrightW hsecondW hrelW x env2 cEnv).2
        ⟨h2E, hrelE⟩
    have hbodyE : ChoraEvalWith M trPred _
        hbody x env2 cEnv :=
      (andF_eval_canon M trPred _ _ hbody hleftW hrightW x env2 cEnv).2
        ⟨h1E, hrest⟩
    have hExE : ChoraEvalWith M trPred _
        hEx x (choraPushEnv (baseObj M v₁) env) cEnv :=
      (existsF_eval_canon M trPred _ hEx hbody x
        (choraPushEnv (baseObj M v₁) env) cEnv).2
        ⟨baseObj M v₂, hbodyE⟩
    exact (existsF_eval_canon M trPred _ h hEx x env cEnv).2
      ⟨baseObj M v₁, hExE⟩
