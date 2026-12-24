/-
Copyright (c) 2026 Project Chora. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Project Chora
-/
module

public import Chora.FOUSatDef
public import Chora.Hyper10Formula

/-!
# The universal-domain benchmark step and its ten-fold iteration

All definitions below live inside one outer class existential.  They mention
satisfaction through `formSatF` only and never embed the full truth-closure
formula a second time.  The ten-step chain is expressed by an `Order1 M 1`
inductive closure with a single occurrence of `fouStepAtSF`.
-/

set_option linter.style.longLine false
set_option linter.unusedSimpArgs false
set_option linter.style.multiGoal false
set_option linter.longDeclaration false
@[expose] public section

universe u

private theorem wf_iffF_left {d cd : ℕ} {φ ψ : ChoraFormula}
    (h : WellScopedChora d cd (iffF φ ψ) = true) :
    WellScopedChora d cd φ = true := by
  have hh := h
  simp only [iffF, andF, impF, WellScopedChora, Bool.and_eq_true] at hh
  exact hh.1.1

private theorem wf_iffF_right {d cd : ℕ} {φ ψ : ChoraFormula}
    (h : WellScopedChora d cd (iffF φ ψ) = true) :
    WellScopedChora d cd ψ = true := by
  have hh := h
  simp only [iffF, andF, impF, WellScopedChora, Bool.and_eq_true] at hh
  exact hh.1.2

private theorem wf_orF_left {d cd : ℕ} {φ ψ : ChoraFormula}
    (h : WellScopedChora d cd (orF φ ψ) = true) :
    WellScopedChora d cd φ = true := by
  have hh := h
  simp only [orF, notF, andF, WellScopedChora, Bool.and_eq_true] at hh
  exact hh.1

private theorem wf_orF_right {d cd : ℕ} {φ ψ : ChoraFormula}
    (h : WellScopedChora d cd (orF φ ψ) = true) :
    WellScopedChora d cd ψ = true := by
  have hh := h
  simp only [orF, notF, andF, WellScopedChora, Bool.and_eq_true] at hh
  exact hh.2

private theorem iffF_eval_canon (M : UniverseModel.{u})
    (trPred : HigherObj M.Carrier → HigherObj M.Carrier → Prop) {d cd : ℕ}
    (φ ψ : ChoraFormula) (h : WellScopedChora d cd (iffF φ ψ) = true)
    (hφ : WellScopedChora d cd φ = true) (hψ : WellScopedChora d cd ψ = true)
    (a : HigherObj M.Carrier) (env : Fin d → HigherObj M.Carrier)
    (cEnv : Fin cd → MetaClass M.Carrier) :
    ChoraEvalWith M trPred (iffF φ ψ) h a env cEnv ↔
      (ChoraEvalWith M trPred φ hφ a env cEnv ↔
        ChoraEvalWith M trPred ψ hψ a env cEnv) := by
  rw [iffF_eval M trPred]

private theorem eqF_eval_canon (M : UniverseModel.{u})
    (trPred : HigherObj M.Carrier → HigherObj M.Carrier → Prop) {d cd : ℕ}
    (u v : ChoraTerm) (hu : WellScopedChoraTerm d u = true)
    (hv : WellScopedChoraTerm d v = true)
    (h : WellScopedChora d cd (.e u v) = true)
    (a : HigherObj M.Carrier) (env : Fin d → HigherObj M.Carrier)
    (cEnv : Fin cd → MetaClass M.Carrier) :
    ChoraEvalWith M trPred (.e u v) h a env cEnv ↔
      ChoraEvalTerm M u hu a env = ChoraEvalTerm M v hv a env := by
  change ChoraEvalTerm M u ((Bool.and_eq_true _ _).mp h).1 a env =
    ChoraEvalTerm M v ((Bool.and_eq_true _ _).mp h).2 a env ↔ _
  rw [choraEvalTerm_proof_irrel M d u _ hu,
    choraEvalTerm_proof_irrel M d v _ hv]

private theorem memF_eval_canon (M : UniverseModel.{u})
    (trPred : HigherObj M.Carrier → HigherObj M.Carrier → Prop) {d cd : ℕ}
    (u v : ChoraTerm) (hu : WellScopedChoraTerm d u = true)
    (hv : WellScopedChoraTerm d v = true)
    (h : WellScopedChora d cd (.m u v) = true)
    (a : HigherObj M.Carrier) (env : Fin d → HigherObj M.Carrier)
    (cEnv : Fin cd → MetaClass M.Carrier) :
    ChoraEvalWith M trPred (.m u v) h a env cEnv ↔
      higherMem M (ChoraEvalTerm M u hu a env) (ChoraEvalTerm M v hv a env) := by
  change higherMem M (ChoraEvalTerm M u ((Bool.and_eq_true _ _).mp h).1 a env)
    (ChoraEvalTerm M v ((Bool.and_eq_true _ _).mp h).2 a env) ↔ _
  rw [choraEvalTerm_proof_irrel M d u _ hu,
    choraEvalTerm_proof_irrel M d v _ hv]

private theorem expandedTermSat_iff (M : UniverseModel.{u}) (S : MetaClass M.Carrier)
    (code : ℕ) (a val : M.Carrier) (E : HigherObj M.Carrier) :
    (∃ tcv av vv : M.Carrier,
      baseObj M (M.natEmbed code) = baseObj M tcv ∧
      baseObj M a = baseObj M av ∧
      baseObj M val = baseObj M vv ∧
      ∃ r : HigherObj M.Carrier,
        Rec5Sem M r (M.natEmbed 0) (M.natEmbed 0) tcv av vv E ∧ S r) ↔
      TermSatSem M S code a val E := by
  constructor
  · rintro ⟨tcv, av, vv, h1, h2, h3, r, hr, hS⟩
    have h1' : tcv = M.natEmbed code := (baseObj_injective M h1).symm
    have h2' : av = a := (baseObj_injective M h2).symm
    have h3' : vv = val := (baseObj_injective M h3).symm
    refine ⟨r, ?_, hS⟩
    simpa [h1', h2', h3'] using hr
  · rintro ⟨r, hr, hS⟩
    exact ⟨M.natEmbed code, a, val, rfl, rfl, rfl, r, hr, hS⟩

private theorem expandedFormSat_iff (M : UniverseModel.{u}) (S : MetaClass M.Carrier)
    (code : ℕ) (a : M.Carrier) (E : HigherObj M.Carrier) :
    (∃ fcv av : M.Carrier,
      baseObj M (M.natEmbed code) = baseObj M fcv ∧
      baseObj M a = baseObj M av ∧
      ∃ r : HigherObj M.Carrier,
        Rec5Sem M r (M.natEmbed 1) (M.natEmbed 0) fcv av (M.natEmbed 0) E ∧ S r) ↔
      FormSatSem M S code a E := by
  constructor
  · rintro ⟨fcv, av, h1, h2, r, hr, hS⟩
    have h1' : fcv = M.natEmbed code := (baseObj_injective M h1).symm
    have h2' : av = a := (baseObj_injective M h2).symm
    refine ⟨r, ?_, hS⟩
    simpa [h1', h2'] using hr
  · rintro ⟨r, hr, hS⟩
    exact ⟨M.natEmbed code, a, rfl, rfl, r, hr, hS⟩

/-- A code `fc` names the natural number `k` in the empty environment. -/
def fouNameAtSF (fc k : ChoraTerm) : ChoraFormula :=
  andF (stdNatF fc) (andF (stdNatF k)
    (existsF (andF (isBlock1F (var 0))
      (andF (isLayer12LikeF (var 0))
        (andF (envEmptyF (var 0))
          (forallF (impF (baseF (var 0))
            (iffF (formSatF (liftTerm 2 fc) (var 0) (var 1))
              (.e (var 0) (liftTerm 2 k))))))))))

/-- The natural numbers named by closed formulas of length at most `n`. -/
def fouCandAtSF (n k : ChoraTerm) : ChoraFormula :=
  andF (stdNatF n) (andF (stdNatF k)
    (existsF (andF (lngnClosedLenLeF (var 0) (liftTerm 1 n))
      (fouNameAtSF (var 0) (liftTerm 1 k)))))

/-- The compact Stage-1 description of `FOUStep`. -/
def fouStepAtSF (n m : ChoraTerm) : ChoraFormula :=
  andF (stdNatF n) (andF (stdNatF m)
    (existsF (andF (stdNatF (var 0))
      (andF (succF (var 0) (liftTerm 1 m))
        (andF (forallF (impF
            (andF (stdNatF (var 0)) (fouCandAtSF (liftTerm 2 n) (var 0)))
            (natLtF (var 0) (liftTerm 2 m))))
          (orF (zeroF (var 0))
            (fouCandAtSF (liftTerm 1 n) (var 0))))))))

/-- Base closure rule for the ten-step chain of pairs `(j, FOU j)`. -/
def fouIterBaseRuleF (T : ChoraTerm) : ChoraFormula :=
  forallF (forallF (impF
    (andF
      (existsF (existsF (existsF
        (andF (constNatF 10 (var 2))
          (andF (constNatF 10 (var 1))
            (andF (constNatF 10 (var 0))
              (hyperGraphF (var 2) (var 1) (var 0) (var 4))))))))
      (existsF (andF (zeroF (var 0))
        (natPairF (var 0) (var 2) (var 1)))))
    (.m (var 0) (liftTerm 2 T))))

/-- Step closure rule for the ten-step chain.  The extra first variable is a
term fixed to the natural number ten. -/
def fouIterStepRuleF (T : ChoraTerm) : ChoraFormula :=
  forallF (forallF (forallF (forallF (forallF (forallF (forallF
    (impF
      (andF (constNatF 10 (var 6))
        (andF (stdNatF (var 5))
          (andF (natLtF (var 5) (var 6))
            (andF (succF (var 5) (var 4))
              (andF (natPairF (var 5) (var 3) (var 1))
                (andF (.m (var 1) (liftTerm 7 T))
                  (andF (fouStepAtSF (var 3) (var 2))
                    (natPairF (var 4) (var 2) (var 0)))))))))
      (.m (var 0) (liftTerm 7 T)))))))))

/-- `res` is the tenth iterate of the benchmark step above `hyper10`. -/
def fouIter10AtSF (res : ChoraTerm) : ChoraFormula :=
  andF (stdNatF res)
    (forallF (impF
      (andF (fouIterBaseRuleF (var 0)) (fouIterStepRuleF (var 0)))
      (existsF (existsF (andF (constNatF 10 (var 1))
        (andF (natPairF (var 1) (liftTerm 3 res) (var 0))
          (.m (var 0) (var 2))))))))

/-- The top-level closed formula naming `FOU10`. -/
def fou10Formula : ChoraFormula :=
  existsClassF (andF fouSatClosedF (fouIter10AtSF .x))

private theorem fouNameAtSF_eval_code (M : UniverseModel.{u})
    (trPred : HigherObj M.Carrier → HigherObj M.Carrier → Prop) {d : ℕ}
    (fc k : ChoraTerm)
    (hfc : WellScopedChoraTerm d fc = true) (hk : WellScopedChoraTerm d k = true)
    (h : WellScopedChora d 1 (fouNameAtSF fc k) = true)
    (x : HigherObj M.Carrier) (env : Fin d → HigherObj M.Carrier)
    (cEnv : Fin 1 → MetaClass M.Carrier)
    (hclosed : FOUSatClosed M (cEnv 0))
    (φ : LNGNFormula) (hws0 : WellScoped 0 φ = true)
    (fcV kV : ℕ)
    (hfcv : ChoraEvalTerm M fc hfc x env = baseObj M (M.natEmbed fcV))
    (hfcφ : fcV = lngnAst φ)
    (hkv : ChoraEvalTerm M k hk x env = baseObj M (M.natEmbed kV)) :
    ChoraEvalWith M trPred (fouNameAtSF fc k) h x env cEnv ↔
      FOUName M φ kV := by
  unfold fouNameAtSF at h ⊢
  have hFC := wf_andF_left h
  have hRest1 := wf_andF_right h
  have hK := wf_andF_left hRest1
  have hEx := wf_andF_right hRest1
  have hExBody := wf_existsF_body hEx
  have hBlk := wf_andF_left hExBody
  have hR1 := wf_andF_right hExBody
  have hLay := wf_andF_left hR1
  have hR2 := wf_andF_right hR1
  have hEmpty := wf_andF_left hR2
  have hFor := wf_andF_right hR2
  have hImp := wf_forallF_body hFor
  have hAnt := wf_impF_left hImp
  have hCons := wf_impF_right hImp
  have hFS := wf_iffF_left hCons
  have hEq := wf_iffF_right hCons
  have hv0' : WellScopedChoraTerm (d + 1) (var 0) = true :=
    wellScoped_var (d := d + 1) (by omega)
  have hv0'' : WellScopedChoraTerm (d + 2) (var 0) = true :=
    wellScoped_var (d := d + 2) (by omega)
  have hv1' : WellScopedChoraTerm (d + 2) (var 1) = true :=
    wellScoped_var (d := d + 2) (k := 1) (by omega)
  have hFC0 : WellScopedChora d 0 (stdNatF fc) = true := stdNatF_wellScoped hfc
  have hK0 : WellScopedChora d 0 (stdNatF k) = true := stdNatF_wellScoped hk
  have hBlk0 : WellScopedChora (d + 1) 0 (isBlock1F (var 0)) = true :=
    isBlock1F_wellScoped hv0'
  have hLay0 : WellScopedChora (d + 1) 0 (isLayer12LikeF (var 0)) = true :=
    isLayer12LikeF_wellScoped hv0'
  have hEmpty0 : WellScopedChora (d + 1) 0 (envEmptyF (var 0)) = true :=
    envEmptyF_wellScoped hv0'
  have hAnt0 : WellScopedChora (d + 2) 0 (baseF (var 0)) = true :=
    baseF_wellScoped hv0''
  rw [andF_eval_canon M trPred _ _ h hFC hRest1]
  simp only [andF_eval_canon M trPred _ _ hRest1 hK hEx,
    andF_eval_canon M trPred _ _ hExBody hBlk hR1,
    andF_eval_canon M trPred _ _ hR1 hLay hR2,
    andF_eval_canon M trPred _ _ hR2 hEmpty hFor,
    existsF_eval_canon M trPred _ hEx hExBody,
    forallF_eval_canon M trPred _ hFor hImp,
    impF_eval_canon M trPred _ _ hImp hAnt hCons,
    iffF_eval_canon M trPred _ _ hCons hFS hEq,
    choraEvalWith_cd_drop M trPred (stdNatF fc) hFC0 hFC _ _ cEnv,
    choraEvalWith_cd_drop M trPred (stdNatF k) hK0 hK _ _ cEnv,
    choraEvalWith_cd_drop M trPred (isBlock1F (var 0)) hBlk0 hBlk _ _ cEnv,
    choraEvalWith_cd_drop M trPred (isLayer12LikeF (var 0)) hLay0 hLay _ _ cEnv,
    choraEvalWith_cd_drop M trPred (envEmptyF (var 0)) hEmpty0 hEmpty _ _ cEnv,
    choraEvalWith_cd_drop M trPred (baseF (var 0)) hAnt0 hAnt _ _ cEnv,
    stdNatF_eval M trPred fc hFC0 hfc _ _ _,
    stdNatF_eval M trPred k hK0 hk _ _ _,
    isBlock1F_eval M trPred (var 0) hv0' hBlk0 _ _ _,
    isLayer12LikeF_eval M trPred (var 0) hv0' hLay0 _ _ _,
    envEmptyF_eval M trPred (var 0) hv0' hEmpty0 _ _ _,
    baseF_eval M trPred (var 0) hAnt0 hv0'' _ _ _,
    formSatF_eval M trPred (liftTerm 2 fc) (var 0) (var 1)
      (wellScoped_liftTerm 2 hfc) hv0'' hv1' hFS _ _ _,
    eqF_eval_canon M trPred (var 0) (liftTerm 2 k) hv0'' (wellScoped_liftTerm 2 hk) hEq _ _ _,
    choraEvalTerm_var_zero, choraEvalTerm_var_succ_auto,
    choraEvalTerm_liftTerm_succ, choraEvalTerm_liftTerm_zero_auto,
    choraEvalTerm_proof_irrel M d fc _ hfc,
    choraEvalTerm_proof_irrel M d k _ hk]
  constructor
  · rintro ⟨_, _, y, hy1, hLay, hEmpty, hProp⟩
    have henvExact : EnvMatchesExact M y Fin.elim0 :=
      (envMatchesExact_empty_iff M y).2 hEmpty
    refine ⟨hws0, fun a => ?_⟩
    have hprop := hProp (baseObj M a) rfl
    rw [hfcv, hkv] at hprop
    rw [expandedFormSat_iff M (cEnv 0) fcV a y] at hprop
    rw [hfcφ] at hprop
    have hbase : (baseObj M a = baseObj M (M.natEmbed kV)) ↔ a = M.natEmbed kV :=
      ⟨fun h => baseObj_injective M h, fun h => by rw [h]⟩
    rw [hbase] at hprop
    exact (fouSat_form_iff M hclosed φ hws0 a hy1 hLay henvExact).symm.trans hprop
  · rintro ⟨hws, hname⟩
    refine ⟨⟨fcV, hfcv⟩, ⟨kV, hkv⟩, envObj M Fin.elim0, rfl,
      isLayer12Like_envObj M Fin.elim0, ?_, ?_⟩
    · exact (envMatchesExact_empty_iff M (envObj M Fin.elim0)).1
        (envMatchesExact_envObj M Fin.elim0)
    · intro y1 hy1
      rcases exists_baseObj_of_zero hy1 with ⟨a, rfl⟩
      rw [hfcv, hkv]
      rw [expandedFormSat_iff M (cEnv 0) fcV a (envObj M Fin.elim0)]
      rw [hfcφ]
      have hbase : (baseObj M a = baseObj M (M.natEmbed kV)) ↔ a = M.natEmbed kV :=
        ⟨fun h => baseObj_injective M h, fun h => by rw [h]⟩
      rw [hbase]
      exact (fouSat_form_iff M hclosed φ hws0 a rfl
        (isLayer12Like_envObj M Fin.elim0)
       (envMatchesExact_envObj M Fin.elim0)).trans (hname a)

private theorem fouCandAtSF_eval_nat (M : UniverseModel.{u})
    (trPred : HigherObj M.Carrier → HigherObj M.Carrier → Prop) {d : ℕ}
    (n k : ChoraTerm) (hn : WellScopedChoraTerm d n = true)
    (hk : WellScopedChoraTerm d k = true)
    (h : WellScopedChora d 1 (fouCandAtSF n k) = true)
    (x : HigherObj M.Carrier) (env : Fin d → HigherObj M.Carrier)
    (cEnv : Fin 1 → MetaClass M.Carrier)
    (hclosed : FOUSatClosed M (cEnv 0))
    (nV kV : ℕ)
    (hnv : ChoraEvalTerm M n hn x env = baseObj M (M.natEmbed nV))
    (hkv : ChoraEvalTerm M k hk x env = baseObj M (M.natEmbed kV)) :
    ChoraEvalWith M trPred (fouCandAtSF n k) h x env cEnv ↔
      ∃ φ : LNGNFormula, φ.len ≤ nV ∧ FOUName M φ kV := by
  unfold fouCandAtSF at h ⊢
  have hN := wf_andF_left h
  have hR1 := wf_andF_right h
  have hK := wf_andF_left hR1
  have hEx := wf_andF_right hR1
  have hBody := wf_existsF_body hEx
  have hCL := wf_andF_left hBody
  have hName := wf_andF_right hBody
  have hN0 : WellScopedChora d 0 (stdNatF n) = true := stdNatF_wellScoped hn
  have hK0 : WellScopedChora d 0 (stdNatF k) = true := stdNatF_wellScoped hk
  have hv0 : WellScopedChoraTerm (d + 1) (var 0) = true :=
    wellScoped_var (d := d + 1) (by omega)
  have hn1 : WellScopedChoraTerm (d + 1) (liftTerm 1 n) = true :=
    wellScoped_liftTerm 1 hn
  have hk1 : WellScopedChoraTerm (d + 1) (liftTerm 1 k) = true :=
    wellScoped_liftTerm 1 hk
  have hCL0 : WellScopedChora (d + 1) 0
      (lngnClosedLenLeF (var 0) (liftTerm 1 n)) = true :=
    lngnClosedLenLeF_wellScoped hv0 hn1
  rw [andF_eval_canon M trPred _ _ h hN hR1]
  simp only [andF_eval_canon M trPred _ _ hR1 hK hEx,
    existsF_eval_canon M trPred _ hEx hBody,
    andF_eval_canon M trPred _ _ hBody hCL hName,
    choraEvalWith_cd_drop M trPred (stdNatF n) hN0 hN _ _ cEnv,
    choraEvalWith_cd_drop M trPred (stdNatF k) hK0 hK _ _ cEnv,
    choraEvalWith_cd_drop M trPred
      (lngnClosedLenLeF (var 0) (liftTerm 1 n)) hCL0 hCL _ _ cEnv,
    stdNatF_eval M trPred n hN0 hn _ _ _,
    stdNatF_eval M trPred k hK0 hk _ _ _,
    lngnClosedLenLeF_eval M trPred (var 0) (liftTerm 1 n) hv0 hn1 hCL0 _ _ _,
    choraEvalTerm_liftTerm_succ, choraEvalTerm_liftTerm_zero_auto,
    choraEvalTerm_var_zero]
  have hstdN : ∃ k : ℕ, ChoraEvalTerm M n hn x env = baseObj M (M.natEmbed k) :=
    ⟨nV, hnv⟩
  have hstdK : ∃ kk : ℕ, ChoraEvalTerm M k hk x env = baseObj M (M.natEmbed kk) :=
    ⟨kV, hkv⟩
  simp only [hstdN, hstdK, true_and]
  constructor
  · rintro ⟨y, ⟨cv, nv, hy, hnv', φ, hwsφ, hcvφ, hlen⟩, hnm⟩
    have hnvV : nv = nV :=
      M.natEmbed_inj (baseObj_injective M (hnv'.symm.trans hnv))
    have hfcvY : ChoraEvalTerm M (var 0) hv0 x (choraPushEnv y env) =
        baseObj M (M.natEmbed cv) := by
      simpa [choraEvalTerm_var_zero] using hy
    have hkv' : ChoraEvalTerm M (liftTerm 1 k) hk1 x (choraPushEnv y env) =
        baseObj M (M.natEmbed kV) := by
      simpa [choraEvalTerm_liftTerm_succ, choraEvalTerm_liftTerm_zero_auto,
        choraEvalTerm_var_zero] using hkv
    have hname := (fouNameAtSF_eval_code M trPred (var 0) (liftTerm 1 k)
      hv0 hk1 hName x (choraPushEnv y env) cEnv hclosed φ hwsφ cv kV
      hfcvY hcvφ hkv').1 hnm
    exact ⟨φ, by simpa [hnvV] using hlen, hname⟩
  · rintro ⟨φ, hlen, hws0, hnameProp⟩
    let y := baseObj M (M.natEmbed (lngnAst φ))
    refine ⟨y, ?_, ?_⟩
    · refine ⟨lngnAst φ, nV, rfl, ?_, φ, hws0, rfl, hlen⟩
      simpa using hnv
    · have hfcvY : ChoraEvalTerm M (var 0) hv0 x (choraPushEnv y env) =
          baseObj M (M.natEmbed (lngnAst φ)) := by
        simp [y, choraEvalTerm_var_zero]
      have hkv' : ChoraEvalTerm M (liftTerm 1 k) hk1 x (choraPushEnv y env) =
          baseObj M (M.natEmbed kV) := by
        simpa [choraEvalTerm_liftTerm_succ, choraEvalTerm_liftTerm_zero_auto,
          choraEvalTerm_var_zero] using hkv
      exact (fouNameAtSF_eval_code M trPred (var 0) (liftTerm 1 k)
        hv0 hk1 hName x (choraPushEnv y env) cEnv hclosed φ hws0
        (lngnAst φ) kV hfcvY rfl hkv').2 ⟨hws0, hnameProp⟩

private theorem fouStepAtSF_eval_iff (M : UniverseModel.{u})
    (trPred : HigherObj M.Carrier → HigherObj M.Carrier → Prop) {d : ℕ}
    (n m : ChoraTerm) (hn : WellScopedChoraTerm d n = true)
    (hm : WellScopedChoraTerm d m = true)
    (h : WellScopedChora d 1 (fouStepAtSF n m) = true)
    (x : HigherObj M.Carrier) (env : Fin d → HigherObj M.Carrier)
    (cEnv : Fin 1 → MetaClass M.Carrier)
    (hclosed : FOUSatClosed M (cEnv 0))
    (nV mV : ℕ)
    (hnv : ChoraEvalTerm M n hn x env = baseObj M (M.natEmbed nV))
    (hmv : ChoraEvalTerm M m hm x env = baseObj M (M.natEmbed mV)) :
    ChoraEvalWith M trPred (fouStepAtSF n m) h x env cEnv ↔
      ∃ pV : ℕ, mV = pV + 1 ∧
        (∀ kV : ℕ, (∃ φ : LNGNFormula, φ.len ≤ nV ∧ FOUName M φ kV) → kV < mV) ∧
        (pV = 0 ∨ ∃ φ : LNGNFormula, φ.len ≤ nV ∧ FOUName M φ pV) := by
  unfold fouStepAtSF at h ⊢
  have hN := wf_andF_left h
  have hR1 := wf_andF_right h
  have hM := wf_andF_left hR1
  have hEx := wf_andF_right hR1
  have hBody := wf_existsF_body hEx
  have hPS := wf_andF_left hBody
  have hR1b := wf_andF_right hBody
  have hSucc := wf_andF_left hR1b
  have hR2b := wf_andF_right hR1b
  have hFor := wf_andF_left hR2b
  have hR3b := wf_andF_right hR2b
  have hZero := wf_orF_left hR3b
  have hCandP := wf_orF_right hR3b
  have hImp := wf_forallF_body hFor
  have hAnt := wf_impF_left hImp
  have hLt := wf_impF_right hImp
  have hStdk := wf_andF_left hAnt
  have hCandk := wf_andF_right hAnt
  have hN0 : WellScopedChora d 0 (stdNatF n) = true := stdNatF_wellScoped hn
  have hM0 : WellScopedChora d 0 (stdNatF m) = true := stdNatF_wellScoped hm
  have hv0 : WellScopedChoraTerm (d + 1) (var 0) = true :=
    wellScoped_var (d := d + 1) (by omega)
  have hm1 : WellScopedChoraTerm (d + 1) (liftTerm 1 m) = true :=
    wellScoped_liftTerm 1 hm
  have hPS0 : WellScopedChora (d + 1) 0 (stdNatF (var 0)) = true :=
    stdNatF_wellScoped hv0
  have hZero0 : WellScopedChora (d + 1) 0 (zeroF (var 0)) = true :=
    zeroF_wellScoped hv0
  have hSucc0 : WellScopedChora (d + 1) 0
      (succF (var 0) (liftTerm 1 m)) = true :=
    succF_wellScoped hv0 hm1
  have hv02 : WellScopedChoraTerm (d + 2) (var 0) = true :=
    wellScoped_var (d := d + 2) (by omega)
  have hn2 : WellScopedChoraTerm (d + 2) (liftTerm 2 n) = true :=
    wellScoped_liftTerm 2 hn
  have hm2 : WellScopedChoraTerm (d + 2) (liftTerm 2 m) = true :=
    wellScoped_liftTerm 2 hm
  have hLt0 : WellScopedChora (d + 2) 0
      (natLtF (var 0) (liftTerm 2 m)) = true :=
    natLtF_wellScoped hv02 hm2
  have hStdk0 : WellScopedChora (d + 2) 0 (stdNatF (var 0)) = true :=
    stdNatF_wellScoped hv02
  rw [andF_eval_canon M trPred _ _ h hN hR1]
  simp only [andF_eval_canon M trPred _ _ hR1 hM hEx,
    existsF_eval_canon M trPred _ hEx hBody,
    andF_eval_canon M trPred _ _ hBody hPS hR1b,
    andF_eval_canon M trPred _ _ hR1b hSucc hR2b,
    andF_eval_canon M trPred _ _ hR2b hFor hR3b,
    orF_eval_canon M trPred _ _ hR3b hZero hCandP,
    forallF_eval_canon M trPred _ hFor hImp,
    impF_eval_canon M trPred _ _ hImp hAnt hLt,
    andF_eval_canon M trPred _ _ hAnt hStdk hCandk,
    choraEvalWith_cd_drop M trPred (stdNatF n) hN0 hN _ _ cEnv,
    choraEvalWith_cd_drop M trPred (stdNatF m) hM0 hM _ _ cEnv,
    choraEvalWith_cd_drop M trPred (stdNatF (var 0)) hPS0 hPS _ _ cEnv,
    choraEvalWith_cd_drop M trPred (zeroF (var 0)) hZero0 hZero _ _ cEnv,
    choraEvalWith_cd_drop M trPred (stdNatF (var 0)) hStdk0 hStdk _ _ cEnv,
    choraEvalWith_cd_drop M trPred (natLtF (var 0) (liftTerm 2 m)) hLt0 hLt _ _ cEnv,
    stdNatF_eval M trPred n hN0 hn _ _ _,
    stdNatF_eval M trPred m hM0 hm _ _ _,
    stdNatF_eval M trPred (var 0) hPS0 hv0 _ _ _,
    stdNatF_eval M trPred (var 0) hStdk0 hv02 _ _ _,
    zeroF_eval M trPred (var 0) hZero0 hv0 _ _ _,
    natLtF_eval_auto M trPred (var 0) (liftTerm 2 m) hLt0 _ _ _,
    choraEvalTerm_var_zero, choraEvalTerm_var_succ_auto,
    choraEvalTerm_liftTerm_succ, choraEvalTerm_liftTerm_zero_auto,
    hnv, hmv]
  have hstdN : ∃ k : ℕ, baseObj M (M.natEmbed nV) = baseObj M (M.natEmbed k) :=
    ⟨nV, rfl⟩
  have hstdM : ∃ k : ℕ, baseObj M (M.natEmbed mV) = baseObj M (M.natEmbed k) :=
    ⟨mV, rfl⟩
  simp only [hstdN, hstdM, true_and]
  constructor
  · rintro ⟨y, hyNat, hySucc, hyBound, hyLast⟩
    rcases hyNat with ⟨pV, rfl⟩
    have hpEval : ChoraEvalTerm M (var 0) hv0 x
        (choraPushEnv (baseObj M (M.natEmbed pV)) env) =
        baseObj M (M.natEmbed pV) := by
      simp [choraEvalTerm_var_zero]
    have hySucc0 : ChoraEvalWith M trPred (succF (var 0) (liftTerm 1 m))
        hSucc0 x (choraPushEnv (baseObj M (M.natEmbed pV)) env) Fin.elim0 :=
      (choraEvalWith_cd_drop M trPred (succF (var 0) (liftTerm 1 m))
        hSucc0 hSucc x (choraPushEnv (baseObj M (M.natEmbed pV)) env) cEnv).1 hySucc
    have hSuccNat :=
      (succF_eval_nat_left M trPred (var 0) (liftTerm 1 m) hSucc0 hv0 hm1
        x (choraPushEnv (baseObj M (M.natEmbed pV)) env) Fin.elim0 pV hpEval).1 hySucc0
    have hmEval : ChoraEvalTerm M (liftTerm 1 m) hm1 x
        (choraPushEnv (baseObj M (M.natEmbed pV)) env) =
        baseObj M (M.natEmbed mV) := by
      simpa [choraEvalTerm_liftTerm_succ, choraEvalTerm_liftTerm_zero_auto] using hmv
    have hmVeq : mV = pV + 1 :=
      M.natEmbed_inj (baseObj_injective M (hmEval.symm.trans hSuccNat))
    have hBound : ∀ kV : ℕ,
        (∃ φ : LNGNFormula, φ.len ≤ nV ∧ FOUName M φ kV) → kV < mV := by
      intro kV hcand
      let y1 := baseObj M (M.natEmbed kV)
      have hnv2 : ChoraEvalTerm M (liftTerm 2 n) hn2 x
          (choraPushEnv y1 (choraPushEnv (baseObj M (M.natEmbed pV)) env)) =
          baseObj M (M.natEmbed nV) := by
        simpa [y1, choraEvalTerm_liftTerm_succ, choraEvalTerm_liftTerm_zero_auto]
          using hnv
      have hkv2 : ChoraEvalTerm M (var 0) hv02 x
          (choraPushEnv y1 (choraPushEnv (baseObj M (M.natEmbed pV)) env)) =
          baseObj M (M.natEmbed kV) := by
        simp [y1, choraEvalTerm_var_zero]
      have hCandEval : ChoraEvalWith M trPred
          (fouCandAtSF (liftTerm 2 n) (var 0)) hCandk x
          (choraPushEnv y1 (choraPushEnv (baseObj M (M.natEmbed pV)) env)) cEnv :=
        (fouCandAtSF_eval_nat M trPred (liftTerm 2 n) (var 0) hn2 hv02
          hCandk x _ cEnv hclosed nV kV hnv2 hkv2).2 hcand
      have hmem := hyBound y1 ⟨⟨kV, rfl⟩, hCandEval⟩
      simpa [y1, baseObj, higherMem_base, natEmbed_mem_iff M kV mV] using hmem
    have hpred : pV = 0 ∨
        ∃ φ : LNGNFormula, φ.len ≤ nV ∧ FOUName M φ pV := by
      rcases hyLast with hyZero | hyCand
      · left
        exact M.natEmbed_inj (baseObj_injective M hyZero)
      · right
        have hnv1 : ChoraEvalTerm M (liftTerm 1 n) (wellScoped_liftTerm 1 hn) x
            (choraPushEnv (baseObj M (M.natEmbed pV)) env) =
            baseObj M (M.natEmbed nV) := by
          simpa [choraEvalTerm_liftTerm_succ, choraEvalTerm_liftTerm_zero_auto]
            using hnv
        have hkv1 : ChoraEvalTerm M (var 0) hv0 x
            (choraPushEnv (baseObj M (M.natEmbed pV)) env) =
            baseObj M (M.natEmbed pV) := by
          simp [choraEvalTerm_var_zero]
        exact (fouCandAtSF_eval_nat M trPred (liftTerm 1 n) (var 0)
          (wellScoped_liftTerm 1 hn) hv0 hCandP x _ cEnv hclosed nV pV
          hnv1 hkv1).1 hyCand
    exact ⟨pV, hmVeq, hBound, hpred⟩
  · rintro ⟨pV, hmVeq, hBound, hPred⟩
    have hpEval : ChoraEvalTerm M (var 0) hv0 x
        (choraPushEnv (baseObj M (M.natEmbed pV)) env) =
        baseObj M (M.natEmbed pV) := by
      simp [choraEvalTerm_var_zero]
    have hmEval : ChoraEvalTerm M (liftTerm 1 m) hm1 x
        (choraPushEnv (baseObj M (M.natEmbed pV)) env) =
        baseObj M (M.natEmbed mV) := by
      simpa [choraEvalTerm_liftTerm_succ, choraEvalTerm_liftTerm_zero_auto] using hmv
    have hmEval' : ChoraEvalTerm M (liftTerm 1 m) hm1 x
        (choraPushEnv (baseObj M (M.natEmbed pV)) env) =
        baseObj M (M.natEmbed (pV + 1)) := by
      simpa [hmVeq] using hmEval
    have hSucc0val : ChoraEvalWith M trPred (succF (var 0) (liftTerm 1 m))
        hSucc0 x (choraPushEnv (baseObj M (M.natEmbed pV)) env) Fin.elim0 :=
      (succF_eval_nat_left M trPred (var 0) (liftTerm 1 m) hSucc0 hv0 hm1
        x (choraPushEnv (baseObj M (M.natEmbed pV)) env) Fin.elim0 pV hpEval).2 hmEval'
    have hySucc : ChoraEvalWith M trPred (succF (var 0) (liftTerm 1 m))
        hSucc x (choraPushEnv (baseObj M (M.natEmbed pV)) env) cEnv :=
      (choraEvalWith_cd_drop M trPred (succF (var 0) (liftTerm 1 m))
        hSucc0 hSucc x (choraPushEnv (baseObj M (M.natEmbed pV)) env) cEnv).2 hSucc0val
    have hBoundL : ∀ y1 : HigherObj M.Carrier,
        (∃ k : ℕ, y1 = baseObj M (M.natEmbed k)) ∧
          ChoraEvalWith M trPred (fouCandAtSF (liftTerm 2 n) (var 0))
            hCandk x (choraPushEnv y1 (choraPushEnv (baseObj M (M.natEmbed pV)) env)) cEnv →
        higherMem M y1 (baseObj M (M.natEmbed mV)) := by
      intro y1 hA
      rcases hA with ⟨⟨kV, hy1eq⟩, hCandEval⟩
      have hnv2 : ChoraEvalTerm M (liftTerm 2 n) hn2 x
          (choraPushEnv y1 (choraPushEnv (baseObj M (M.natEmbed pV)) env)) =
          baseObj M (M.natEmbed nV) := by
        simpa [choraEvalTerm_liftTerm_succ, choraEvalTerm_liftTerm_zero_auto]
          using hnv
      have hkv2 : ChoraEvalTerm M (var 0) hv02 x
          (choraPushEnv y1 (choraPushEnv (baseObj M (M.natEmbed pV)) env)) =
          baseObj M (M.natEmbed kV) := by
        simp [choraEvalTerm_var_zero, hy1eq]
      have hcandMem := (fouCandAtSF_eval_nat M trPred (liftTerm 2 n) (var 0)
        hn2 hv02 hCandk x _ cEnv hclosed nV kV hnv2 hkv2).1 hCandEval
      have hlt := hBound kV hcandMem
      have hmem : higherMem M (baseObj M (M.natEmbed kV))
          (baseObj M (M.natEmbed mV)) := by
        simpa [baseObj, higherMem_base, natEmbed_mem_iff M kV mV] using hlt
      simpa [hy1eq] using hmem
    have hLast : (baseObj M (M.natEmbed pV) = baseObj M (M.natEmbed 0)) ∨
        ChoraEvalWith M trPred (fouCandAtSF (liftTerm 1 n) (var 0))
          hCandP x (choraPushEnv (baseObj M (M.natEmbed pV)) env) cEnv := by
      rcases hPred with hzero | hcand
      · left
        rw [hzero]
      · right
        have hnv1 : ChoraEvalTerm M (liftTerm 1 n) (wellScoped_liftTerm 1 hn) x
            (choraPushEnv (baseObj M (M.natEmbed pV)) env) =
            baseObj M (M.natEmbed nV) := by
          simpa [choraEvalTerm_liftTerm_succ, choraEvalTerm_liftTerm_zero_auto]
            using hnv
        have hkv1 : ChoraEvalTerm M (var 0) hv0 x
            (choraPushEnv (baseObj M (M.natEmbed pV)) env) =
            baseObj M (M.natEmbed pV) := by
          simp [choraEvalTerm_var_zero]
        exact (fouCandAtSF_eval_nat M trPred (liftTerm 1 n) (var 0)
          (wellScoped_liftTerm 1 hn) hv0 hCandP x _ cEnv hclosed nV pV
          hnv1 hkv1).2 hcand
    exact ⟨baseObj M (M.natEmbed pV), ⟨pV, rfl⟩, hySucc, hBoundL, hLast⟩

private theorem one_le_fouStep (M : UniverseModel.{u}) (n : ℕ) : 1 ≤ FOUStep M n := by
  unfold FOUStep
  omega

/-- The object-language compact step formula computes `FOUStep`. -/
theorem fouStepAtSF_eval_nat (M : UniverseModel.{u})
    (trPred : HigherObj M.Carrier → HigherObj M.Carrier → Prop) {d : ℕ}
    (n m : ChoraTerm) (hn : WellScopedChoraTerm d n = true)
    (hm : WellScopedChoraTerm d m = true)
    (h : WellScopedChora d 1 (fouStepAtSF n m) = true)
    (x : HigherObj M.Carrier) (env : Fin d → HigherObj M.Carrier)
    (cEnv : Fin 1 → MetaClass M.Carrier)
    (hclosed : FOUSatClosed M (cEnv 0))
    (nV mV : ℕ)
    (hnv : ChoraEvalTerm M n hn x env = baseObj M (M.natEmbed nV))
    (hmv : ChoraEvalTerm M m hm x env = baseObj M (M.natEmbed mV)) :
    ChoraEvalWith M trPred (fouStepAtSF n m) h x env cEnv ↔
      mV = FOUStep M nV := by
  rw [fouStepAtSF_eval_iff M trPred n m hn hm h x env cEnv hclosed nV mV hnv hmv]
  constructor
  · rintro ⟨pV, hmV, hbound, hpred⟩
    have hle : FOUStep M nV ≤ mV := by
      apply (fouStep_le_iff M nV mV).2
      intro k hk
      rcases hk with hk0 | hk
      · omega
      · exact hbound k hk
    have hnotlt : ¬ FOUStep M nV < mV := by
      intro hlt
      have hlep : FOUStep M nV ≤ pV := by omega
      rcases hpred with hp0 | hcand
      · subst pV
        have hpos := one_le_fouStep M nV
        omega
      · rcases hcand with ⟨φ, hlen, hname⟩
        have hltf := lt_fouStep_of_name M φ hlen hname
        omega
    omega
  · intro hmV
    subst mV
    refine ⟨FOUStep M nV - 1, ?_, ?_, pred_fouStep_eq_zero_or_mem M nV⟩
    · have hpos := one_le_fouStep M nV
      omega
    · intro kV hcand
      rcases hcand with ⟨φ, hlen, hname⟩
      exact lt_fouStep_of_name M φ hlen hname

private theorem fouIterBaseRuleF_eval_iff (M : UniverseModel.{u})
    (trPred : HigherObj M.Carrier → HigherObj M.Carrier → Prop) {d : ℕ}
    (T : ChoraTerm) (hT : WellScopedChoraTerm d T = true)
    (h : WellScopedChora d 0 (fouIterBaseRuleF T) = true)
    (x : HigherObj M.Carrier) (env : Fin d → HigherObj M.Carrier) :
    ChoraEvalWith M trPred (fouIterBaseRuleF T) h x env Fin.elim0 ↔
      higherMem M (baseObj M (M.natEmbed (Nat.pair 0 hyper10)))
        (ChoraEvalTerm M T hT x env) := by
  unfold fouIterBaseRuleF at h ⊢
  have h1 := wf_forallF_body h
  have h2 := wf_forallF_body h1
  have hAnt := wf_impF_left h2
  have hCons := wf_impF_right h2
  have hA := wf_andF_left hAnt
  have hB := wf_andF_right hAnt
  have hAx1 := wf_existsF_body hA
  have hAx2 := wf_existsF_body hAx1
  have hAx3 := wf_existsF_body hAx2
  have hK10 := wf_andF_left hAx3
  have hR1 := wf_andF_right hAx3
  have hK10' := wf_andF_left hR1
  have hR2 := wf_andF_right hR1
  have hK10'' := wf_andF_left hR2
  have hHG := wf_andF_right hR2
  have hBx := wf_existsF_body hB
  have hZ := wf_andF_left hBx
  have hNP := wf_andF_right hBx
  have v0_2 : WellScopedChoraTerm (d + 2) (var 0) = true :=
    wellScoped_var (d := d + 2) (by omega)
  have v0_3 : WellScopedChoraTerm (d + 3) (var 0) = true :=
    wellScoped_var (d := d + 3) (by omega)
  have v1_3 : WellScopedChoraTerm (d + 3) (var 1) = true :=
    wellScoped_var (d := d + 3) (k := 1) (by omega)
  have v2_3 : WellScopedChoraTerm (d + 3) (var 2) = true :=
    wellScoped_var (d := d + 3) (k := 2) (by omega)
  have v0_5 : WellScopedChoraTerm (d + 5) (var 0) = true :=
    wellScoped_var (d := d + 5) (by omega)
  have v1_5 : WellScopedChoraTerm (d + 5) (var 1) = true :=
    wellScoped_var (d := d + 5) (k := 1) (by omega)
  have v2_5 : WellScopedChoraTerm (d + 5) (var 2) = true :=
    wellScoped_var (d := d + 5) (k := 2) (by omega)
  have v4_5 : WellScopedChoraTerm (d + 5) (var 4) = true :=
    wellScoped_var (d := d + 5) (k := 4) (by omega)
  rw [forallF_eval_canon M trPred _ h h1]
  simp only [forallF_eval_canon M trPred _ h1 h2,
    impF_eval_canon M trPred _ _ h2 hAnt hCons,
    andF_eval_canon M trPred _ _ hAnt hA hB,
    existsF_eval_canon M trPred _ hA hAx1,
    existsF_eval_canon M trPred _ hAx1 hAx2,
    existsF_eval_canon M trPred _ hAx2 hAx3,
    andF_eval_canon M trPred _ _ hAx3 hK10 hR1,
    andF_eval_canon M trPred _ _ hR1 hK10' hR2,
    andF_eval_canon M trPred _ _ hR2 hK10'' hHG,
    existsF_eval_canon M trPred _ hB hBx,
    andF_eval_canon M trPred _ _ hBx hZ hNP,
    constNatF_eval M trPred 10 (var 2) hK10 v2_5 _ _ _,
    constNatF_eval M trPred 10 (var 1) hK10' v1_5 _ _ _,
    constNatF_eval M trPred 10 (var 0) hK10'' v0_5 _ _ _,
    hyperGraphF_eval M trPred (var 2) (var 1) (var 0) (var 4) v2_5 v1_5 v0_5 v4_5 hHG _ _ _,
    zeroF_eval M trPred (var 0) hZ v0_3 _ _ _,
    natPairF_eval M trPred (var 0) (var 2) (var 1) v0_3 v2_3 v1_3 hNP _ _ _,
    memF_eval_canon M trPred (var 0) (liftTerm 2 T) v0_2 (wellScoped_liftTerm 2 hT) hCons _ _ _,
    choraEvalTerm_var_zero, choraEvalTerm_var_succ_auto,
    choraEvalTerm_liftTerm_succ, choraEvalTerm_liftTerm_zero_auto,
    choraEvalTerm_proof_irrel M d T _ hT]
  constructor
  · intro H
    let y0 := baseObj M (M.natEmbed hyper10)
    let p0 := baseObj M (M.natEmbed (Nat.pair 0 hyper10))
    let o := baseObj M (M.natEmbed 10)
    have hA0 : ∃ y2 y3 y4 : HigherObj M.Carrier,
        y2 = baseObj M (M.natEmbed 10) ∧
        y3 = baseObj M (M.natEmbed 10) ∧
        y4 = baseObj M (M.natEmbed 10) ∧
        ∃ kv av bv rv : ℕ,
          y2 = baseObj M (M.natEmbed kv) ∧
          y3 = baseObj M (M.natEmbed av) ∧
          y4 = baseObj M (M.natEmbed bv) ∧
          y0 = baseObj M (M.natEmbed rv) ∧ knuthUp kv av bv = rv := by
      refine ⟨o, o, o, rfl, rfl, rfl, ?_⟩
      exact ⟨10, 10, 10, hyper10, rfl, rfl, rfl, rfl, rfl⟩
    have hB0 : ∃ z : HigherObj M.Carrier, z = baseObj M (M.natEmbed 0) ∧
        ∃ m n q : ℕ, z = baseObj M (M.natEmbed m) ∧
          y0 = baseObj M (M.natEmbed n) ∧ p0 = baseObj M (M.natEmbed q) ∧
          Nat.pair m n = q := by
      refine ⟨baseObj M (M.natEmbed 0), rfl, ?_⟩
      exact ⟨0, hyper10, Nat.pair 0 hyper10, rfl, rfl, rfl, rfl⟩
    exact H y0 p0 ⟨hA0, hB0⟩
  · intro hmem y p hant
    rcases hant with ⟨hA, hB⟩
    rcases hA with ⟨a1, a2, a3, ha1, ha2, ha3, kv, av, bv, rv,
      hk, ha, hb, hy, hhyp⟩
    have hkv : kv = 10 :=
      (M.natEmbed_inj (baseObj_injective M (ha1.symm.trans hk))).symm
    have hav : av = 10 :=
      (M.natEmbed_inj (baseObj_injective M (ha2.symm.trans ha))).symm
    have hbv : bv = 10 :=
      (M.natEmbed_inj (baseObj_injective M (ha3.symm.trans hb))).symm
    have hrv : rv = hyper10 := by
      rw [← hhyp, hkv, hav, hbv]
      rfl
    have hy0 : y = baseObj M (M.natEmbed hyper10) := by
      rw [hy, hrv]
    rcases hB with ⟨z0, hz0, m, n, q, hzm, hyn, hpq, hpair⟩
    have hm0 : m = 0 :=
      (M.natEmbed_inj (baseObj_injective M (hz0.symm.trans hzm))).symm
    have hnH : n = hyper10 :=
      M.natEmbed_inj (baseObj_injective M (hyn.symm.trans hy0))
    have hp0 : p = baseObj M (M.natEmbed (Nat.pair 0 hyper10)) := by
      rw [hpq, ← hpair, hm0, hnH]
    simpa [hp0] using hmem

private theorem fouIterStepRuleF_eval_iff (M : UniverseModel.{u})
    (trPred : HigherObj M.Carrier → HigherObj M.Carrier → Prop) {d : ℕ}
    (T : ChoraTerm) (hT : WellScopedChoraTerm d T = true)
    (h : WellScopedChora d 1 (fouIterStepRuleF T) = true)
    (x : HigherObj M.Carrier) (env : Fin d → HigherObj M.Carrier)
    (cEnv : Fin 1 → MetaClass M.Carrier)
    (hclosed : FOUSatClosed M (cEnv 0)) :
    ChoraEvalWith M trPred (fouIterStepRuleF T) h x env cEnv ↔
      ∀ (j v : ℕ), j < 10 →
        higherMem M (baseObj M (M.natEmbed (Nat.pair j v)))
          (ChoraEvalTerm M T hT x env) →
        higherMem M (baseObj M (M.natEmbed (Nat.pair (j + 1) (FOUStep M v))))
          (ChoraEvalTerm M T hT x env) := by
  unfold fouIterStepRuleF at h ⊢
  have h1 := wf_forallF_body h
  have h2 := wf_forallF_body h1
  have h3 := wf_forallF_body h2
  have h4 := wf_forallF_body h3
  have h5 := wf_forallF_body h4
  have h6 := wf_forallF_body h5
  have h7 := wf_forallF_body h6
  have hAnt := wf_impF_left h7
  have hCons := wf_impF_right h7
  have hTen := wf_andF_left hAnt
  have r1 := wf_andF_right hAnt
  have hJ := wf_andF_left r1
  have r2 := wf_andF_right r1
  have hLt := wf_andF_left r2
  have r3 := wf_andF_right r2
  have hSucc := wf_andF_left r3
  have r4 := wf_andF_right r3
  have hPair1 := wf_andF_left r4
  have r5 := wf_andF_right r4
  have hMemP := wf_andF_left r5
  have r6 := wf_andF_right r5
  have hStep := wf_andF_left r6
  have hPair2 := wf_andF_right r6
  have v0 : WellScopedChoraTerm (d + 7) (var 0) = true := wellScoped_var (d := d + 7) (by omega)
  have v1 : WellScopedChoraTerm (d + 7) (var 1) = true := wellScoped_var (d := d + 7) (k := 1) (by omega)
  have v2 : WellScopedChoraTerm (d + 7) (var 2) = true := wellScoped_var (d := d + 7) (k := 2) (by omega)
  have v3 : WellScopedChoraTerm (d + 7) (var 3) = true := wellScoped_var (d := d + 7) (k := 3) (by omega)
  have v4 : WellScopedChoraTerm (d + 7) (var 4) = true := wellScoped_var (d := d + 7) (k := 4) (by omega)
  have v5 : WellScopedChoraTerm (d + 7) (var 5) = true := wellScoped_var (d := d + 7) (k := 5) (by omega)
  have v6 : WellScopedChoraTerm (d + 7) (var 6) = true := wellScoped_var (d := d + 7) (k := 6) (by omega)
  have hTen0 : WellScopedChora (d + 7) 0 (constNatF 10 (var 6)) = true :=
    constNatF_wellScoped 10 v6
  have hJ0 : WellScopedChora (d + 7) 0 (stdNatF (var 5)) = true := stdNatF_wellScoped v5
  have hLt0 : WellScopedChora (d + 7) 0 (natLtF (var 5) (var 6)) = true :=
    natLtF_wellScoped v5 v6
  have hSucc0 : WellScopedChora (d + 7) 0 (succF (var 5) (var 4)) = true :=
    succF_wellScoped v5 v4
  have hPair10 : WellScopedChora (d + 7) 0 (natPairF (var 5) (var 3) (var 1)) = true :=
    natPairF_wellScoped v5 v3 v1
  have hPair20 : WellScopedChora (d + 7) 0 (natPairF (var 4) (var 2) (var 0)) = true :=
    natPairF_wellScoped v4 v2 v0
  have hMemP0 : WellScopedChora (d + 7) 0 (.m (var 1) (liftTerm 7 T)) = true :=
    memF_wellScoped v1 (wellScoped_liftTerm 7 hT)
  have hCons0 : WellScopedChora (d + 7) 0 (.m (var 0) (liftTerm 7 T)) = true :=
    memF_wellScoped v0 (wellScoped_liftTerm 7 hT)
  rw [forallF_eval_canon M trPred _ h h1]
  simp only [forallF_eval_canon M trPred _ h1 h2]
  simp only [forallF_eval_canon M trPred _ h2 h3]
  simp only [forallF_eval_canon M trPred _ h3 h4]
  simp only [forallF_eval_canon M trPred _ h4 h5]
  simp only [forallF_eval_canon M trPred _ h5 h6]
  simp only [forallF_eval_canon M trPred _ h6 h7]
  simp only [impF_eval_canon M trPred _ _ h7 hAnt hCons,
    andF_eval_canon M trPred _ _ hAnt hTen r1,
    andF_eval_canon M trPred _ _ r1 hJ r2,
    andF_eval_canon M trPred _ _ r2 hLt r3,
    andF_eval_canon M trPred _ _ r3 hSucc r4,
    andF_eval_canon M trPred _ _ r4 hPair1 r5,
    andF_eval_canon M trPred _ _ r5 hMemP r6,
    andF_eval_canon M trPred _ _ r6 hStep hPair2,
    choraEvalWith_cd_drop M trPred (constNatF 10 (var 6)) hTen0 hTen _ _ cEnv,
    choraEvalWith_cd_drop M trPred (stdNatF (var 5)) hJ0 hJ _ _ cEnv,
    choraEvalWith_cd_drop M trPred (natLtF (var 5) (var 6)) hLt0 hLt _ _ cEnv,
    choraEvalWith_cd_drop M trPred (succF (var 5) (var 4)) hSucc0 hSucc _ _ cEnv,
    choraEvalWith_cd_drop M trPred (natPairF (var 5) (var 3) (var 1)) hPair10 hPair1 _ _ cEnv,
    choraEvalWith_cd_drop M trPred (natPairF (var 4) (var 2) (var 0)) hPair20 hPair2 _ _ cEnv,
    choraEvalWith_cd_drop M trPred (.m (var 1) (liftTerm 7 T)) hMemP0 hMemP _ _ cEnv,
    choraEvalWith_cd_drop M trPred (.m (var 0) (liftTerm 7 T)) hCons0 hCons _ _ cEnv,
    constNatF_eval M trPred 10 (var 6) hTen0 v6 _ _ _,
    stdNatF_eval M trPred (var 5) hJ0 v5 _ _ _,
    natLtF_eval_auto M trPred (var 5) (var 6) hLt0 _ _ _,
    succF_eval_auto M trPred (var 5) (var 4) hSucc0 _ _ _,
    natPairF_eval M trPred (var 5) (var 3) (var 1) v5 v3 v1 hPair10 _ _ _,
    natPairF_eval M trPred (var 4) (var 2) (var 0) v4 v2 v0 hPair20 _ _ _,
    memF_eval_canon M trPred (var 1) (liftTerm 7 T) v1 (wellScoped_liftTerm 7 hT) hMemP0 _ _ _,
    memF_eval_canon M trPred (var 0) (liftTerm 7 T) v0 (wellScoped_liftTerm 7 hT) hCons0 _ _ _,
    choraEvalTerm_var_zero, choraEvalTerm_var_succ_auto,
    choraEvalTerm_liftTerm_succ, choraEvalTerm_liftTerm_zero_auto,
    choraEvalTerm_proof_irrel M d T _ hT]
  constructor
  · intro H j v hj hmem
    let ten := baseObj M (M.natEmbed 10)
    let j1 := baseObj M (M.natEmbed j)
    let j2 := baseObj M (M.natEmbed (j + 1))
    let w1 := baseObj M (M.natEmbed v)
    let w2 := baseObj M (M.natEmbed (FOUStep M v))
    let p1 := baseObj M (M.natEmbed (Nat.pair j v))
    let p2 := baseObj M (M.natEmbed (Nat.pair (j + 1) (FOUStep M v)))
    let env7 : Fin (d + 7) → HigherObj M.Carrier :=
      choraPushEnv p2 (choraPushEnv p1 (choraPushEnv w2
        (choraPushEnv w1 (choraPushEnv j2 (choraPushEnv j1
          (choraPushEnv ten env))))))
    have hltEval : higherMem M j1 ten := by
      simpa [j1, ten, baseObj, higherMem_base, natEmbed_mem_iff M j 10] using hj
    have hsuccCond : j1.1 = 0 ∧ j2.1 = 0 ∧
        ∀ z : HigherObj M.Carrier, higherMem M z j2 ↔
          higherMem M z j1 ∨ z = j1 := by
      refine ⟨rfl, rfl, ?_⟩
      intro z
      exact succObj_iff_base M j z
    have hp1Eval : ∃ m n q : ℕ,
        j1 = baseObj M (M.natEmbed m) ∧
        w1 = baseObj M (M.natEmbed n) ∧
        p1 = baseObj M (M.natEmbed q) ∧ Nat.pair m n = q :=
      ⟨j, v, Nat.pair j v, rfl, rfl, rfl, rfl⟩
    have hp2Eval : ∃ m n q : ℕ,
        j2 = baseObj M (M.natEmbed m) ∧
        w2 = baseObj M (M.natEmbed n) ∧
        p2 = baseObj M (M.natEmbed q) ∧ Nat.pair m n = q :=
      ⟨j + 1, FOUStep M v, Nat.pair (j + 1) (FOUStep M v),
        rfl, rfl, rfl, rfl⟩
    have hvEval : ChoraEvalTerm M (var 3) v3 x env7 =
        baseObj M (M.natEmbed v) := by
      simp [env7, w1, choraEvalTerm_var_succ_auto, choraEvalTerm_var_zero]
    have hv'Eval : ChoraEvalTerm M (var 2) v2 x env7 =
        baseObj M (M.natEmbed (FOUStep M v)) := by
      simp [env7, w2, choraEvalTerm_var_succ_auto, choraEvalTerm_var_zero]
    have hStepEval : ChoraEvalWith M trPred (fouStepAtSF (var 3) (var 2))
        hStep x env7 cEnv :=
      (fouStepAtSF_eval_nat M trPred (var 3) (var 2) v3 v2 hStep
        x env7 cEnv hclosed v (FOUStep M v) hvEval hv'Eval).2 rfl
    exact H ten j1 j2 w1 w2 p1 p2
      ⟨rfl, ⟨j, rfl⟩, hltEval, hsuccCond, hp1Eval, hmem, hStepEval, hp2Eval⟩
  · intro H y y1 y2 y3 y4 y5 y6 hAnte
    rcases hAnte with ⟨hyTen, hJnat, hJlt, hSuccCond,
      hPair1, hMemP, hStepVal, hPair2⟩
    rcases hJnat with ⟨jV, hy1⟩
    rcases hPair1 with ⟨m1, n1, q1, hy1m, hy3n, hy5q, hpair1⟩
    rcases hPair2 with ⟨m2, n2, q2, hy2m, hy4n, hy6q, hpair2⟩
    subst y1
    subst y
    have hm1j : m1 = jV :=
      (M.natEmbed_inj (baseObj_injective M hy1m)).symm
    subst m1
    have hy2 : y2 = baseObj M (M.natEmbed (jV + 1)) :=
      succObj_eq_of_base_left M rfl hSuccCond
    have hm2j : m2 = jV + 1 :=
      M.natEmbed_inj (baseObj_injective M (hy2m.symm.trans hy2))
    subst m2
    let env7h : Fin (d + 7) → HigherObj M.Carrier :=
      choraPushEnv y6 (choraPushEnv y5 (choraPushEnv y4
        (choraPushEnv y3 (choraPushEnv y2
          (choraPushEnv (baseObj M (M.natEmbed jV))
            (choraPushEnv (baseObj M (M.natEmbed 10)) env))))))
    have hStepVal' : ChoraEvalWith M trPred (fouStepAtSF (var 3) (var 2))
        hStep x env7h cEnv := by
      simpa [env7h] using hStepVal
    have hy3eval : ChoraEvalTerm M (var 3) v3 x env7h =
        baseObj M (M.natEmbed n1) := by
      simp [env7h, choraEvalTerm_var_succ_auto, choraEvalTerm_var_zero, hy3n]
    have hy4eval : ChoraEvalTerm M (var 2) v2 x env7h =
        baseObj M (M.natEmbed n2) := by
      simp [env7h, choraEvalTerm_var_succ_auto, choraEvalTerm_var_zero, hy4n]
    have hstepEq : n2 = FOUStep M n1 :=
      (fouStepAtSF_eval_nat M trPred (var 3) (var 2) v3 v2 hStep
        x env7h cEnv hclosed n1 n2 hy3eval hy4eval).1 hStepVal'
    have hjlt : jV < 10 := by
      simpa [baseObj, higherMem_base, natEmbed_mem_iff M jV 10] using hJlt
    have hmem : higherMem M (baseObj M (M.natEmbed (Nat.pair jV n1)))
        (ChoraEvalTerm M T hT x env) := by
      simpa [hy5q, ← hpair1] using hMemP
    have hnext := H jV n1 hjlt hmem
    have hy6eq : y6 = baseObj M
        (M.natEmbed (Nat.pair (jV + 1) (FOUStep M n1))) := by
      rw [hy6q, ← hpair2, hstepEq]
    simpa [hy6eq] using hnext

private theorem fouNameAtSF_wellScoped {d : ℕ} {fc k : ChoraTerm}
    (hfc : WellScopedChoraTerm d fc = true) (hk : WellScopedChoraTerm d k = true) :
    WellScopedChora d 1 (fouNameAtSF fc k) = true := by
  unfold fouNameAtSF
  apply andF_wellScoped
  · exact stdNatF_wellScoped hfc
  apply andF_wellScoped
  · exact stdNatF_wellScoped hk
  apply existsF_wellScoped
  apply andF_wellScoped
  · exact isBlock1F_wellScoped (wellScoped_var (d := d + 1) (by omega))
  apply andF_wellScoped
  · exact isLayer12LikeF_wellScoped (wellScoped_var (d := d + 1) (by omega))
  apply andF_wellScoped
  · exact envEmptyF_wellScoped (wellScoped_var (d := d + 1) (by omega))
  apply forallF_wellScoped
  apply impF_wellScoped
  · exact baseF_wellScoped (wellScoped_var (d := d + 2) (by omega))
  apply iffF_wellScoped
  · exact formSatF_wellScoped (wellScoped_liftTerm 2 hfc)
      (wellScoped_var (d := d + 2) (by omega))
      (wellScoped_var (d := d + 2) (k := 1) (by omega))
  · exact eqF_wellScoped (wellScoped_var (d := d + 2) (by omega))
      (wellScoped_liftTerm 2 hk)

private theorem fouCandAtSF_wellScoped {d : ℕ} {n k : ChoraTerm}
    (hn : WellScopedChoraTerm d n = true) (hk : WellScopedChoraTerm d k = true) :
    WellScopedChora d 1 (fouCandAtSF n k) = true := by
  unfold fouCandAtSF
  apply andF_wellScoped
  · exact stdNatF_wellScoped hn
  apply andF_wellScoped
  · exact stdNatF_wellScoped hk
  apply existsF_wellScoped
  apply andF_wellScoped
  · exact wellScopedChora_mono_cd (Nat.zero_le 1)
      (lngnClosedLenLeF_wellScoped (d := d + 1) (c := var 0)
        (n := liftTerm 1 n) (wellScoped_var (d := d + 1) (by omega))
        (wellScoped_liftTerm 1 hn))
  · exact fouNameAtSF_wellScoped (wellScoped_var (d := d + 1) (by omega))
      (wellScoped_liftTerm 1 hk)

private theorem fouStepAtSF_wellScoped {d : ℕ} {n m : ChoraTerm}
    (hn : WellScopedChoraTerm d n = true) (hm : WellScopedChoraTerm d m = true) :
    WellScopedChora d 1 (fouStepAtSF n m) = true := by
  unfold fouStepAtSF
  apply andF_wellScoped
  · exact stdNatF_wellScoped hn
  apply andF_wellScoped
  · exact stdNatF_wellScoped hm
  apply existsF_wellScoped
  apply andF_wellScoped
  · exact stdNatF_wellScoped (wellScoped_var (d := d + 1) (by omega))
  apply andF_wellScoped
  · exact succF_wellScoped (wellScoped_var (d := d + 1) (by omega))
      (wellScoped_liftTerm 1 hm)
  apply andF_wellScoped
  · apply forallF_wellScoped
    apply impF_wellScoped
    · apply andF_wellScoped
      · exact stdNatF_wellScoped (wellScoped_var (d := d + 2) (by omega))
      · exact fouCandAtSF_wellScoped (wellScoped_liftTerm 2 hn)
          (wellScoped_var (d := d + 2) (by omega))
    · exact natLtF_wellScoped (wellScoped_var (d := d + 2) (by omega))
        (wellScoped_liftTerm 2 hm)
  · apply orF_wellScoped
    · exact zeroF_wellScoped (wellScoped_var (d := d + 1) (by omega))
    · exact fouCandAtSF_wellScoped (wellScoped_liftTerm 1 hn)
        (wellScoped_var (d := d + 1) (by omega))

private theorem fouIterBaseRuleF_wellScoped {d : ℕ} {T : ChoraTerm}
    (hT : WellScopedChoraTerm d T = true) :
    WellScopedChora d 0 (fouIterBaseRuleF T) = true := by
  unfold fouIterBaseRuleF
  apply forallF_wellScoped
  apply forallF_wellScoped
  apply impF_wellScoped
  · apply andF_wellScoped
    · apply existsF_wellScoped
      apply existsF_wellScoped
      apply existsF_wellScoped
      apply andF_wellScoped
      · exact constNatF_wellScoped 10 (wellScoped_var (d := d + 5) (k := 2) (by omega))
      apply andF_wellScoped
      · exact constNatF_wellScoped 10 (wellScoped_var (d := d + 5) (k := 1) (by omega))
      apply andF_wellScoped
      · exact constNatF_wellScoped 10 (wellScoped_var (d := d + 5) (by omega))
      · exact hyperGraphF_wellScoped (wellScoped_var (d := d + 5) (k := 2) (by omega))
          (wellScoped_var (d := d + 5) (k := 1) (by omega))
          (wellScoped_var (d := d + 5) (by omega))
          (wellScoped_var (d := d + 5) (k := 4) (by omega))
    · apply existsF_wellScoped
      apply andF_wellScoped
      · exact zeroF_wellScoped (wellScoped_var (d := d + 3) (by omega))
      · exact natPairF_wellScoped (wellScoped_var (d := d + 3) (by omega))
          (wellScoped_var (d := d + 3) (k := 2) (by omega))
          (wellScoped_var (d := d + 3) (k := 1) (by omega))
  · exact memF_wellScoped (wellScoped_var (d := d + 2) (by omega))
      (wellScoped_liftTerm 2 hT)

private theorem fouIterStepRuleF_wellScoped {d : ℕ} {T : ChoraTerm}
    (hT : WellScopedChoraTerm d T = true) :
    WellScopedChora d 1 (fouIterStepRuleF T) = true := by
  unfold fouIterStepRuleF
  apply forallF_wellScoped
  apply forallF_wellScoped
  apply forallF_wellScoped
  apply forallF_wellScoped
  apply forallF_wellScoped
  apply forallF_wellScoped
  apply forallF_wellScoped
  apply impF_wellScoped
  · apply andF_wellScoped
    · exact wellScopedChora_mono_cd (Nat.zero_le 1)
        (constNatF_wellScoped 10 (wellScoped_var (d := d + 7) (k := 6) (by omega)))
    apply andF_wellScoped
    · exact wellScopedChora_mono_cd (Nat.zero_le 1)
        (stdNatF_wellScoped (wellScoped_var (d := d + 7) (k := 5) (by omega)))
    apply andF_wellScoped
    · exact wellScopedChora_mono_cd (Nat.zero_le 1)
        (natLtF_wellScoped (wellScoped_var (d := d + 7) (k := 5) (by omega))
          (wellScoped_var (d := d + 7) (k := 6) (by omega)))
    apply andF_wellScoped
    · exact wellScopedChora_mono_cd (Nat.zero_le 1)
        (succF_wellScoped (wellScoped_var (d := d + 7) (k := 5) (by omega))
          (wellScoped_var (d := d + 7) (k := 4) (by omega)))
    apply andF_wellScoped
    · exact wellScopedChora_mono_cd (Nat.zero_le 1)
        (natPairF_wellScoped (wellScoped_var (d := d + 7) (k := 5) (by omega))
          (wellScoped_var (d := d + 7) (k := 3) (by omega))
          (wellScoped_var (d := d + 7) (k := 1) (by omega)))
    apply andF_wellScoped
    · exact wellScopedChora_mono_cd (Nat.zero_le 1)
        (memF_wellScoped (wellScoped_var (d := d + 7) (k := 1) (by omega))
          (wellScoped_liftTerm 7 hT))
    apply andF_wellScoped
    · exact fouStepAtSF_wellScoped (wellScoped_var (d := d + 7) (k := 3) (by omega))
        (wellScoped_var (d := d + 7) (k := 2) (by omega))
    · exact wellScopedChora_mono_cd (Nat.zero_le 1)
        (natPairF_wellScoped (wellScoped_var (d := d + 7) (k := 4) (by omega))
          (wellScoped_var (d := d + 7) (k := 2) (by omega))
          (wellScoped_var (d := d + 7) (by omega)))
  · exact wellScopedChora_mono_cd (Nat.zero_le 1)
      (memF_wellScoped (wellScoped_var (d := d + 7) (by omega))
        (wellScoped_liftTerm 7 hT))

private theorem fouIter10AtSF_wellScoped {d : ℕ} {res : ChoraTerm}
    (hres : WellScopedChoraTerm d res = true) :
    WellScopedChora d 1 (fouIter10AtSF res) = true := by
  unfold fouIter10AtSF
  apply andF_wellScoped
  · exact wellScopedChora_mono_cd (Nat.zero_le 1) (stdNatF_wellScoped hres)
  apply forallF_wellScoped
  apply impF_wellScoped
  · apply andF_wellScoped
    · exact wellScopedChora_mono_cd (Nat.zero_le 1)
        (fouIterBaseRuleF_wellScoped (wellScoped_var (d := d + 1) (by omega)))
    · exact fouIterStepRuleF_wellScoped (wellScoped_var (d := d + 1) (by omega))
  · apply existsF_wellScoped
    apply existsF_wellScoped
    apply andF_wellScoped
    · exact wellScopedChora_mono_cd (Nat.zero_le 1)
        (constNatF_wellScoped 10 (wellScoped_var (d := d + 3) (k := 1) (by omega)))
    apply andF_wellScoped
    · exact wellScopedChora_mono_cd (Nat.zero_le 1)
        (natPairF_wellScoped (wellScoped_var (d := d + 3) (k := 1) (by omega))
          (wellScoped_liftTerm 3 hres)
          (wellScoped_var (d := d + 3) (by omega)))
    · exact wellScopedChora_mono_cd (Nat.zero_le 1)
        (memF_wellScoped (wellScoped_var (d := d + 3) (by omega))
          (wellScoped_var (d := d + 3) (k := 2) (by omega)))

/-- The top-level ten-step formula is unary closed. -/
theorem fou10Formula_unaryClosed : UnaryClosed fou10Formula = true := by
  unfold fou10Formula UnaryClosed existsClassF
  apply andF_wellScoped
  · exact fouSatClosedF_wellScoped
  · exact fouIter10AtSF_wellScoped rfl

private theorem fouNameAtSF_noTr (fc k : ChoraTerm) :
    noTr (fouNameAtSF fc k) = true := by
  simp [fouNameAtSF, andF, existsF, forallF, impF, iffF, notF, noTr,
    stdNatF_noTr, isBlock1F_noTr, isLayer12LikeF_noTr, envEmptyF_noTr,
    baseF_noTr, formSatF_noTr]

private theorem fouCandAtSF_noTr (n k : ChoraTerm) :
    noTr (fouCandAtSF n k) = true := by
  simp [fouCandAtSF, andF, existsF, noTr, stdNatF_noTr,
    lngnClosedLenLeF_noTr, fouNameAtSF_noTr]

private theorem fouStepAtSF_noTr (n m : ChoraTerm) :
    noTr (fouStepAtSF n m) = true := by
  simp [fouStepAtSF, andF, existsF, forallF, impF, notF, orF, noTr,
    stdNatF_noTr, succF_noTr, fouCandAtSF_noTr, natLtF_noTr,
    zeroF_noTr]

private theorem fouIterBaseRuleF_noTr (T : ChoraTerm) :
    noTr (fouIterBaseRuleF T) = true := by
  simp [fouIterBaseRuleF, andF, existsF, forallF, impF, notF, noTr,
    constNatF_noTr, hyperGraphF_noTr, zeroF_noTr, natPairF_noTr]

private theorem fouIterStepRuleF_noTr (T : ChoraTerm) :
    noTr (fouIterStepRuleF T) = true := by
  simp [fouIterStepRuleF, andF, forallF, impF, notF, noTr,
    constNatF_noTr, stdNatF_noTr, natLtF_noTr, succF_noTr,
    natPairF_noTr, fouStepAtSF_noTr]

private theorem fouIter10AtSF_noTr (res : ChoraTerm) :
    noTr (fouIter10AtSF res) = true := by
  simp [fouIter10AtSF, andF, forallF, impF, notF, existsF, noTr,
    stdNatF_noTr, constNatF_noTr, natPairF_noTr,
    fouIterBaseRuleF_noTr, fouIterStepRuleF_noTr]

/-- The top-level ten-step formula has no external truth atom. -/
theorem fou10Formula_noTr : noTr fou10Formula = true := by
  simp [fou10Formula, existsClassF, andF, noTr, fouSatClosedF_noTr,
    fouIter10AtSF_noTr]

private theorem fouNameAtSF_len_le (fc k : ChoraTerm) :
    (fouNameAtSF fc k).len ≤ 100000000000000 *
      ((encodeChoraTerm fc).length + (encodeChoraTerm k).length) + 10 ^ 30 := by
  have hfs := formSatF_len_le (liftTerm 2 fc) (var 0) (var 1)
  have hfc := liftTerm_len_le 2 fc
  have hk := liftTerm_len_le 2 k
  have h0 := var_len 0
  have h1 := var_len 1
  have h2 := var_len 2
  have hb0 := isBlock1F_len_le (var 0)
  have hb1 := isLayer12LikeF_len_le (var 0)
  have hb2 := envEmptyF_len_le (var 0)
  have hb3 := baseF_len_le (var 0)
  have hs1 := stdNatF_len_le fc
  have hs2 := stdNatF_len_le k
  have hs3 := stdNatF_len_le (var 0)
  have hs4 := stdNatF_len_le (var 1)
  simp only [fouNameAtSF, existsF_len, andF_len, forallF_len, impF_len,
    iffF_len, eqF_len]
  omega

private theorem fouCandAtSF_len_le (n k : ChoraTerm) :
    (fouCandAtSF n k).len ≤ 1000000000000000 *
      ((encodeChoraTerm n).length + (encodeChoraTerm k).length) + 10 ^ 40 := by
  have hname := fouNameAtSF_len_le (var 0) (liftTerm 1 k)
  have hcl := lngnClosedLenLeF_len_le (var 0) (liftTerm 1 n)
  have hn := liftTerm_len_le 1 n
  have hk := liftTerm_len_le 1 k
  have h0 := var_len 0
  have hs1 := stdNatF_len_le n
  have hs2 := stdNatF_len_le k
  simp only [fouCandAtSF, existsF_len, andF_len]
  omega

private theorem fouStepAtSF_len_le (n m : ChoraTerm) :
    (fouStepAtSF n m).len ≤ 10000000000000000 *
      ((encodeChoraTerm n).length + (encodeChoraTerm m).length) + 10 ^ 50 := by
  have hcand1 := fouCandAtSF_len_le (liftTerm 2 n) (var 0)
  have hcand2 := fouCandAtSF_len_le (liftTerm 1 n) (var 0)
  have hn1 := liftTerm_len_le 1 n
  have hn2 := liftTerm_len_le 2 n
  have hm1 := liftTerm_len_le 1 m
  have hm2 := liftTerm_len_le 2 m
  have h0 := var_len 0
  have hs1 := stdNatF_len_le n
  have hs2 := stdNatF_len_le m
  have hs3 := stdNatF_len_le (var 0)
  have hsucc := succF_len_le (var 0) (liftTerm 1 m)
  have hlt := natLtF_len (var 0) (liftTerm 2 m)
  have hz := zeroF_len_le (var 0)
  simp only [fouStepAtSF, existsF_len, andF_len, forallF_len, impF_len,
    orF_len, notF_len]
  omega

private theorem fouIterBaseRuleF_len_le (T : ChoraTerm) :
    (fouIterBaseRuleF T).len ≤ 100000000000000 * (encodeChoraTerm T).length
      + 10 ^ 40 := by
  have hh := hyperGraphF_len_le (var 2) (var 1) (var 0) (var 4)
  have hT := liftTerm_len_le 2 T
  have h0 := var_len 0
  have h1 := var_len 1
  have h2 := var_len 2
  have h3 := var_len 3
  have h4 := var_len 4
  have hc1 := constNatF_len_le 10 (var 2)
  have hc2 := constNatF_len_le 10 (var 1)
  have hc3 := constNatF_len_le 10 (var 0)
  have hz := zeroF_len_le (var 0)
  have hnp := natPairF_len_le (var 0) (var 2) (var 1)
  simp only [fouIterBaseRuleF, forallF_len, impF_len, andF_len,
    existsF_len, memF_len]
  omega

private theorem fouIterStepRuleF_len_le (T : ChoraTerm) :
    (fouIterStepRuleF T).len ≤ 100000000000000 * (encodeChoraTerm T).length
      + 10 ^ 60 := by
  have hstep := fouStepAtSF_len_le (var 3) (var 2)
  have hT := liftTerm_len_le 7 T
  have h0 := var_len 0
  have h1 := var_len 1
  have h2 := var_len 2
  have h3 := var_len 3
  have h4 := var_len 4
  have h5 := var_len 5
  have h6 := var_len 6
  have hc := constNatF_len_le 10 (var 6)
  have hs := stdNatF_len_le (var 5)
  have hlt := natLtF_len (var 5) (var 6)
  have hsucc := succF_len_le (var 5) (var 4)
  have hnp1 := natPairF_len_le (var 5) (var 3) (var 1)
  have hnp2 := natPairF_len_le (var 4) (var 2) (var 0)
  have hm1 := memF_len (var 1) (liftTerm 7 T)
  have hm2 := memF_len (var 0) (liftTerm 7 T)
  simp only [fouIterStepRuleF, forallF_len, impF_len, andF_len]
  omega

private theorem fouIter10AtSF_len_le (res : ChoraTerm) :
    (fouIter10AtSF res).len ≤ 100000000000000 * (encodeChoraTerm res).length
      + 10 ^ 70 := by
  have hbase := fouIterBaseRuleF_len_le (var 0)
  have hstep := fouIterStepRuleF_len_le (var 0)
  have hres := liftTerm_len_le 3 res
  have h0 := var_len 0
  have h1 := var_len 1
  have h2 := var_len 2
  have hc := constNatF_len_le 10 (var 1)
  have hnp := natPairF_len_le (var 1) (liftTerm 3 res) (var 0)
  have hm := memF_len (var 0) (var 2)
  have hs := stdNatF_len_le res
  simp only [fouIter10AtSF, forallF_len, impF_len, andF_len,
    existsF_len]
  omega

/-- The top-level ten-step formula has length far below the googol bound. -/
theorem fou10Formula_len_le : fou10Formula.len ≤ 10 ^ 100 := by
  have hsat := fouSatClosedF_len_le
  have hiter := fouIter10AtSF_len_le .x
  have hlen : (encodeChoraTerm ChoraTerm.x).length = 1 := rfl
  have hmain : fou10Formula.len ≤ 10 ^ 75 := by
    simp only [fou10Formula, existsClassF_len, andF_len]
    omega
  exact le_trans hmain (by norm_num)

private theorem fouIter10AtSF_eval_x (M : UniverseModel.{u})
    (trPred : HigherObj M.Carrier → HigherObj M.Carrier → Prop)
    (h : WellScopedChora 0 1 (fouIter10AtSF .x) = true)
    (x : HigherObj M.Carrier) (cEnv : Fin 1 → MetaClass M.Carrier)
    (hclosed : FOUSatClosed M (cEnv 0)) :
    ChoraEvalWith M trPred (fouIter10AtSF .x) h x Fin.elim0 cEnv ↔
      x = baseObj M (M.natEmbed (FOU10 M)) := by
  unfold fouIter10AtSF at h ⊢
  have hStd := wf_andF_left h
  have hFor := wf_andF_right h
  have hForBody := wf_forallF_body hFor
  have hAnt := wf_impF_left hForBody
  have hCons := wf_impF_right hForBody
  have hBase := wf_andF_left hAnt
  have hStep := wf_andF_right hAnt
  have hEx1 := wf_existsF_body hCons
  have hEx2 := wf_existsF_body hEx1
  have hK10 := wf_andF_left hEx2
  have hR1 := wf_andF_right hEx2
  have hNP := wf_andF_left hR1
  have hMem := wf_andF_right hR1
  have hv0 : WellScopedChoraTerm 1 (var 0) = true :=
    wellScoped_var (d := 1) (by omega)
  have hStd0 : WellScopedChora 0 0 (stdNatF .x) = true := stdNatF_wellScoped rfl
  have hBase0 : WellScopedChora 1 0 (fouIterBaseRuleF (var 0)) = true :=
    fouIterBaseRuleF_wellScoped hv0
  have hv0_3 : WellScopedChoraTerm 3 (var 0) = true :=
    wellScoped_var (d := 3) (by omega)
  have hv1_3 : WellScopedChoraTerm 3 (var 1) = true :=
    wellScoped_var (d := 3) (k := 1) (by omega)
  have hv2_3 : WellScopedChoraTerm 3 (var 2) = true :=
    wellScoped_var (d := 3) (k := 2) (by omega)
  have hx3 : WellScopedChoraTerm 3 (liftTerm 3 ChoraTerm.x) = true := by
    rfl
  have hK10_0 : WellScopedChora 3 0 (constNatF 10 (var 1)) = true :=
    constNatF_wellScoped 10 hv1_3
  have hNP0 : WellScopedChora 3 0 (natPairF (var 1) (liftTerm 3 ChoraTerm.x) (var 0)) = true :=
    natPairF_wellScoped hv1_3 hx3 hv0_3
  have hMem0 : WellScopedChora 3 0 (.m (var 0) (var 2)) = true :=
    memF_wellScoped hv0_3 hv2_3
  rw [andF_eval_canon M trPred _ _ h hStd hFor]
  simp only [forallF_eval_canon M trPred _ hFor hForBody,
    impF_eval_canon M trPred _ _ hForBody hAnt hCons,
    andF_eval_canon M trPred _ _ hAnt hBase hStep,
    existsF_eval_canon M trPred _ hCons hEx1,
    existsF_eval_canon M trPred _ hEx1 hEx2,
    andF_eval_canon M trPred _ _ hEx2 hK10 hR1,
    andF_eval_canon M trPred _ _ hR1 hNP hMem,
    choraEvalWith_cd_drop M trPred (stdNatF .x) hStd0 hStd _ _ cEnv,
    choraEvalWith_cd_drop M trPred (fouIterBaseRuleF (var 0)) hBase0 hBase _ _ cEnv,
    choraEvalWith_cd_drop M trPred (constNatF 10 (var 1)) hK10_0 hK10 _ _ cEnv,
    choraEvalWith_cd_drop M trPred
      (natPairF (var 1) (liftTerm 3 ChoraTerm.x) (var 0)) hNP0 hNP _ _ cEnv,
    choraEvalWith_cd_drop M trPred (.m (var 0) (var 2)) hMem0 hMem _ _ cEnv,
    stdNatF_eval M trPred .x hStd0 rfl _ _ _,
    constNatF_eval M trPred 10 (var 1) hK10_0 hv1_3 _ _ _,
    natPairF_eval M trPred (var 1) (liftTerm 3 ChoraTerm.x) (var 0) hv1_3 hx3 hv0_3 hNP0 _ _ _,
    memF_eval_canon M trPred (var 0) (var 2) hv0_3 hv2_3 hMem0 _ _ _,
    choraEvalTerm_var_zero, choraEvalTerm_var_succ_auto,
    choraEvalTerm_liftTerm_succ, choraEvalTerm_liftTerm_zero_auto]
  simp only [ChoraEvalTerm]
  have hBaseChar : ∀ y : HigherObj M.Carrier,
      ChoraEvalWith M trPred (fouIterBaseRuleF (var 0)) hBase0 x
          (choraPushEnv y Fin.elim0) Fin.elim0 ↔
        higherMem M (baseObj M (M.natEmbed (Nat.pair 0 hyper10))) y := by
    intro y
    rw [fouIterBaseRuleF_eval_iff M trPred (var 0) hv0 hBase0 x
      (choraPushEnv y Fin.elim0)]
    simp [choraEvalTerm_var_zero]
  have hStepChar : ∀ y : HigherObj M.Carrier,
      ChoraEvalWith M trPred (fouIterStepRuleF (var 0)) hStep x
          (choraPushEnv y Fin.elim0) cEnv ↔
        ∀ (j v : ℕ), j < 10 →
          higherMem M (baseObj M (M.natEmbed (Nat.pair j v))) y →
          higherMem M (baseObj M (M.natEmbed (Nat.pair (j + 1) (FOUStep M v)))) y := by
    intro y
    rw [fouIterStepRuleF_eval_iff M trPred (var 0) hv0 hStep x
      (choraPushEnv y Fin.elim0) cEnv hclosed]
    simp [choraEvalTerm_var_zero]
  constructor
  · rintro ⟨hstd, hAll⟩
    let Tgood : HigherObj M.Carrier :=
      ⟨1, ⟨0, fun u : M.Carrier =>
        ∃ j : ℕ, j ≤ 10 ∧ u = M.natEmbed (Nat.pair j ((FOUStep M)^[j] hyper10))⟩⟩
    have hbaseGood : higherMem M (baseObj M (M.natEmbed (Nat.pair 0 hyper10))) Tgood := by
      have hlift := higherMem_lift (M := M) (m := 0)
        (x := M.natEmbed (Nat.pair 0 hyper10))
        (Y := fun u : M.Carrier =>
          ∃ j : ℕ, j ≤ 10 ∧ u = M.natEmbed (Nat.pair j ((FOUStep M)^[j] hyper10)))
      refine hlift.mpr ?_
      refine ⟨0, by omega, ?_⟩
      rw [Function.iterate_zero_apply]
    have hstepGood : ∀ (j v : ℕ), j < 10 →
        higherMem M (baseObj M (M.natEmbed (Nat.pair j v))) Tgood →
        higherMem M (baseObj M (M.natEmbed (Nat.pair (j + 1) (FOUStep M v)))) Tgood := by
      intro j v hj hmem
      simp only [Tgood, baseObj, higherMem_lift] at hmem ⊢
      rcases hmem with ⟨k, hk, hpairEq⟩
      rcases Nat.pair_eq_pair.mp (M.natEmbed_inj hpairEq) with ⟨hjk, hvk⟩
      subst k
      refine ⟨j + 1, by omega, ?_⟩
      rw [Function.iterate_succ_apply', ← hvk]
    have hpre : ChoraEvalWith M trPred (fouIterBaseRuleF (var 0)) hBase0 x
          (choraPushEnv Tgood Fin.elim0) Fin.elim0 ∧
        ChoraEvalWith M trPred (fouIterStepRuleF (var 0)) hStep x
          (choraPushEnv Tgood Fin.elim0) cEnv :=
      ⟨(hBaseChar Tgood).2 hbaseGood, (hStepChar Tgood).2 hstepGood⟩
    rcases hAll Tgood hpre with ⟨c10, p, hc10, hpair, hmem⟩
    rcases hpair with ⟨m, n, q, hc10m, hx, hpbase, hpairEq⟩
    have hm10 : m = 10 :=
      M.natEmbed_inj (baseObj_injective M (hc10m.symm.trans hc10))
    rw [hpbase] at hmem
    simp only [Tgood, baseObj, higherMem_lift] at hmem
    rcases hmem with ⟨k, hk, hkmem⟩
    have hqk : q = Nat.pair k ((FOUStep M)^[k] hyper10) :=
      M.natEmbed_inj hkmem
    have hmn : Nat.pair m n = Nat.pair k ((FOUStep M)^[k] hyper10) := by
      rw [hpairEq, hqk]
    rcases Nat.pair_eq_pair.mp hmn with ⟨hmk, hnk⟩
    have hk10 : k = 10 := by omega
    rw [hk10] at hnk
    rw [hnk] at hx
    simpa [FOU10] using hx
  · intro hx
    refine ⟨⟨FOU10 M, hx⟩, ?_⟩
    intro T hpre
    rcases hpre with ⟨hbaseEval, hstepEval⟩
    have hbaseSem := (hBaseChar T).1 hbaseEval
    have hstepSem := (hStepChar T).1 hstepEval
    have hreach : ∀ j : ℕ, j ≤ 10 →
        higherMem M (baseObj M
          (M.natEmbed (Nat.pair j ((FOUStep M)^[j] hyper10)))) T := by
      intro j hj
      induction j with
      | zero =>
          rw [Function.iterate_zero_apply]
          exact hbaseSem
      | succ j ih =>
          have hjlt : j < 10 := by omega
          have hprev := ih (by omega)
          have hnext := hstepSem j ((FOUStep M)^[j] hyper10) hjlt hprev
          rw [Function.iterate_succ_apply']
          exact hnext
    refine ⟨baseObj M (M.natEmbed 10),
      baseObj M (M.natEmbed (Nat.pair 10 (FOU10 M))), rfl, ?_, ?_⟩
    · exact ⟨10, FOU10 M, Nat.pair 10 (FOU10 M), rfl, hx, rfl, rfl⟩
    · exact hreach 10 le_rfl

/-- The closed formula built above names the tenth benchmark iterate. -/
theorem fou10Formula_name (M : UniverseModel.{u}) :
    ChoraName M 0 fou10Formula (FOU10 M) := by
  have hws : UnaryClosed fou10Formula = true := fou10Formula_unaryClosed
  refine ⟨hws, fun a => ?_⟩
  change ChoraEvalWith M (fun _ _ => False) fou10Formula hws a Fin.elim0 Fin.elim0 ↔
    a = baseObj M (M.natEmbed (FOU10 M))
  unfold fou10Formula at hws ⊢
  have hbody : WellScopedChora 0 1
      (andF fouSatClosedF (fouIter10AtSF .x)) = true := by
    apply andF_wellScoped
    · exact fouSatClosedF_wellScoped
    · exact fouIter10AtSF_wellScoped rfl
  rw [existsClassF_eval_canon M (fun _ _ => False)
    (andF fouSatClosedF (fouIter10AtSF .x)) hws hbody a Fin.elim0 Fin.elim0]
  have hsat := wf_andF_left hbody
  have hiter := wf_andF_right hbody
  constructor
  · rintro ⟨S, hE⟩
    rw [andF_eval_canon M (fun _ _ => False) _ _ hbody hsat hiter a Fin.elim0
      (choraPushEnv S Fin.elim0)] at hE
    rcases hE with ⟨hSatE, hIterE⟩
    have hclosedS : FOUSatClosed M (choraPushEnv S Fin.elim0 0) :=
      (fouSatClosedF_eval M (fun _ _ => False) hsat a
        (choraPushEnv S Fin.elim0)).1 hSatE
    exact (fouIter10AtSF_eval_x M (fun _ _ => False) hiter a
      (choraPushEnv S Fin.elim0) hclosedS).1 hIterE
  · intro ha
    let S := fouSatMetaClass M
    refine ⟨S, ?_⟩
    rw [andF_eval_canon M (fun _ _ => False) _ _ hbody hsat hiter a Fin.elim0
      (choraPushEnv S Fin.elim0)]
    constructor
    · exact (fouSatClosedF_eval M (fun _ _ => False) hsat a
        (choraPushEnv S Fin.elim0)).2 (fouSatClosed_fouSatMetaClass M)
    · exact (fouIter10AtSF_eval_x M (fun _ _ => False) hiter a
        (choraPushEnv S Fin.elim0) (fouSatClosed_fouSatMetaClass M)).2 ha

end
