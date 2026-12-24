/-
Copyright (c) 2026 Project Chora. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Project Chora
-/
module


public import Chora.OrigCnfAddBaseF
/-!
# The coded one-step Cantor-normal-form addition

The code-level graph of `omegaPowAdd` is assembled from the pairing and
successor relations.  The absorbing branch is selected by the public
comparison formula `preCnfLtF`; the remaining branch builds the plain sum.
-/
set_option linter.style.longLine false
set_option linter.unusedSimpArgs false
set_option linter.style.multiGoal false
set_option linter.style.numericProjections false
set_option linter.longDeclaration false
@[expose] public section
theorem omegaPowAddLeadF_eval (M : UniverseModel.{u})
    (trPred : HigherObj M.Carrier → HigherObj M.Carrier → Prop)
    {d : ℕ} (a b : ChoraTerm)
    (ha : WellScopedChoraTerm d a = true)
    (hb : WellScopedChoraTerm d b = true)
    (h : WellScopedChora d 0 (omegaPowAddLeadF a b) = true)
    (x : HigherObj M.Carrier) (env : Fin d → HigherObj M.Carrier)
    (cEnv : Fin 0 → MetaClass M.Carrier) :
    ChoraEvalWith M trPred (omegaPowAddLeadF a b) h x env cEnv ↔
      ∃ av bv c d : ℕ,
        ChoraEvalTerm M a ha x env = baseObj M (M.natEmbed av) ∧
        ChoraEvalTerm M b hb x env = baseObj M (M.natEmbed bv) ∧
        bv = Nat.pair c d + 1 ∧
        (PreCNF.decode av).lt (PreCNF.decode c) = true := by
  have hexws : WellScopedChora (d + 1) 0
      (existsF (andF (pairSuccF (var 1) (var 0) (liftTerm 2 b))
        (preCnfLtF (liftTerm 2 a) (var 1)))) = true := h
  have hbody : WellScopedChora (d + 2) 0
      (andF (pairSuccF (var 1) (var 0) (liftTerm 2 b))
        (preCnfLtF (liftTerm 2 a) (var 1))) = true := h
  have hpws : WellScopedChora (d + 2) 0
      (pairSuccF (var 1) (var 0) (liftTerm 2 b)) = true :=
    pairSuccF_wellScoped (wellScoped_var (d := d + 2) (by omega))
      (wellScoped_var (d := d + 2) (by omega)) (wellScoped_liftTerm 2 hb)
  have hlws : WellScopedChora (d + 2) 0
      (preCnfLtF (liftTerm 2 a) (var 1)) = true :=
    preCnfLtF_wellScoped (wellScoped_liftTerm 2 ha)
      (wellScoped_var (d := d + 2) (by omega))
  unfold omegaPowAddLeadF
  rw [existsF_eval_canon M trPred _ h hexws x env cEnv]
  constructor
  · rintro ⟨y, hy⟩
    rw [existsF_eval_canon M trPred _ hexws hbody x
      (choraPushEnv y env) cEnv] at hy
    rcases hy with ⟨z, hz⟩
    rw [andF_eval_canon M trPred _ _ hbody hpws hlws x
      (choraPushEnv z (choraPushEnv y env)) cEnv] at hz
    rcases hz with ⟨hp, hl⟩
    rcases (pairSuccF_eval M trPred (var 1) (var 0) (liftTerm 2 b)
      (wellScoped_var (d := d + 2) (by omega))
      (wellScoped_var (d := d + 2) (by omega)) (wellScoped_liftTerm 2 hb)
      hpws x (choraPushEnv z (choraPushEnv y env)) cEnv).1 hp with
      ⟨c, dd, bv, hc1, hd1, hb1, hqr⟩
    have hyv : ChoraEvalTerm M (var 1) (wellScoped_var (d := d + 2) (by omega)) x
        (choraPushEnv z (choraPushEnv y env)) = y := by
      rw [choraEvalTerm_var_succ_auto M z x (choraPushEnv y env)
        (wellScoped_var (d := d + 2) (by omega))]
      exact choraEvalTerm_var_zero M y x env _
    have hzv : ChoraEvalTerm M (var 0) (wellScoped_var (d := d + 2) (by omega)) x
        (choraPushEnv z (choraPushEnv y env)) = z :=
      choraEvalTerm_var_zero M z x (choraPushEnv y env) _
    rw [hyv] at hc1
    rw [hzv] at hd1
    rw [eval_lift2 M b (wellScoped_liftTerm 2 hb) z y x env hb] at hb1
    have hc1eval : ChoraEvalTerm M (var 1)
        (wellScoped_var (d := d + 2) (by omega)) x
        (choraPushEnv z (choraPushEnv y env)) =
        baseObj M (M.natEmbed c) := by
      rw [hyv]
      exact hc1
    rcases (preCnfLtF_eval M trPred (liftTerm 2 a) (var 1)
      (wellScoped_liftTerm 2 ha) (wellScoped_var (d := d + 2) (by omega))
      hlws x (choraPushEnv z (choraPushEnv y env)) cEnv).1 hl with
      ⟨av, cv, hae1, hcv1, hlt⟩
    have hcv : cv = c :=
      M.natEmbed_inj (baseObj_injective M (hcv1.symm.trans hc1eval))
    subst cv
    rw [eval_lift2 M a (wellScoped_liftTerm 2 ha) z y x env ha] at hae1
    exact ⟨av, bv, c, dd, hae1, hb1, hqr, hlt⟩
  · rintro ⟨av, bv, c, dd, hae, hbe, hbval, hlt⟩
    refine ⟨baseObj M (M.natEmbed c), ?_⟩
    rw [existsF_eval_canon M trPred _ hexws hbody x
      (choraPushEnv (baseObj M (M.natEmbed c)) env) cEnv]
    refine ⟨baseObj M (M.natEmbed dd), ?_⟩
    rw [andF_eval_canon M trPred _ _ hbody hpws hlws x
      (choraPushEnv (baseObj M (M.natEmbed dd))
        (choraPushEnv (baseObj M (M.natEmbed c)) env)) cEnv]
    constructor
    · have hyv : ChoraEvalTerm M (var 1) (wellScoped_var (d := d + 2) (by omega)) x
          (choraPushEnv (baseObj M (M.natEmbed dd))
            (choraPushEnv (baseObj M (M.natEmbed c)) env)) =
          baseObj M (M.natEmbed c) := by
        rw [choraEvalTerm_var_succ_auto M (baseObj M (M.natEmbed dd)) x
          (choraPushEnv (baseObj M (M.natEmbed c)) env)
          (wellScoped_var (d := d + 2) (by omega))]
        exact choraEvalTerm_var_zero M (baseObj M (M.natEmbed c)) x
          (choraPushEnv (baseObj M (M.natEmbed dd)) env)
          (wellScoped_var (d := d + 2) (by omega))
      have hzv : ChoraEvalTerm M (var 0) (wellScoped_var (d := d + 2) (by omega)) x
          (choraPushEnv (baseObj M (M.natEmbed dd))
            (choraPushEnv (baseObj M (M.natEmbed c)) env)) =
          baseObj M (M.natEmbed dd) :=
        choraEvalTerm_var_zero M (baseObj M (M.natEmbed dd)) x
          (choraPushEnv (baseObj M (M.natEmbed c)) env) _
      have hb1 : ChoraEvalTerm M (liftTerm 2 b) (wellScoped_liftTerm 2 hb) x
          (choraPushEnv (baseObj M (M.natEmbed dd))
            (choraPushEnv (baseObj M (M.natEmbed c)) env)) =
          baseObj M (M.natEmbed bv) := by
        rw [eval_lift2 M b (wellScoped_liftTerm 2 hb) _ _ x env hb, hbe]
      exact (pairSuccF_eval M trPred (var 1) (var 0) (liftTerm 2 b) _ _ _ hpws x _
        cEnv).2 ⟨c, dd, bv, hyv, hzv, hb1, hbval⟩
    · have hyv : ChoraEvalTerm M (var 1) (wellScoped_var (d := d + 2) (by omega)) x
          (choraPushEnv (baseObj M (M.natEmbed dd))
            (choraPushEnv (baseObj M (M.natEmbed c)) env)) =
          baseObj M (M.natEmbed c) := by
        rw [choraEvalTerm_var_succ_auto M (baseObj M (M.natEmbed dd)) x
          (choraPushEnv (baseObj M (M.natEmbed c)) env)
          (wellScoped_var (d := d + 2) (by omega))]
        exact choraEvalTerm_var_zero M (baseObj M (M.natEmbed c)) x
          (choraPushEnv (baseObj M (M.natEmbed dd)) env)
          (wellScoped_var (d := d + 2) (by omega))
      have ha1 : ChoraEvalTerm M (liftTerm 2 a) (wellScoped_liftTerm 2 ha) x
          (choraPushEnv (baseObj M (M.natEmbed dd))
            (choraPushEnv (baseObj M (M.natEmbed c)) env)) =
          baseObj M (M.natEmbed av) := by
        rw [eval_lift2 M a (wellScoped_liftTerm 2 ha) _ _ x env ha, hae]
      exact (preCnfLtF_eval_nat M trPred (liftTerm 2 a) (var 1)
        (wellScoped_liftTerm 2 ha) (wellScoped_var (d := d + 2) (by omega))
        hlws x _ cEnv av c ha1 hyv).2 hlt

theorem omegaPowAddCodeF_eval (M : UniverseModel.{u})
    (trPred : HigherObj M.Carrier → HigherObj M.Carrier → Prop)
    {d : ℕ} (a b r : ChoraTerm)
    (ha : WellScopedChoraTerm d a = true)
    (hb : WellScopedChoraTerm d b = true)
    (hr : WellScopedChoraTerm d r = true)
    (h : WellScopedChora d 0 (omegaPowAddCodeF a b r) = true)
    (x : HigherObj M.Carrier) (env : Fin d → HigherObj M.Carrier)
    (cEnv : Fin 0 → MetaClass M.Carrier) :
    ChoraEvalWith M trPred (omegaPowAddCodeF a b r) h x env cEnv ↔
      ∃ av bv rv : ℕ,
        ChoraEvalTerm M a ha x env = baseObj M (M.natEmbed av) ∧
        ChoraEvalTerm M b hb x env = baseObj M (M.natEmbed bv) ∧
        ChoraEvalTerm M r hr x env = baseObj M (M.natEmbed rv) ∧
        ((∃ c d : ℕ, bv = Nat.pair c d + 1 ∧
            (PreCNF.decode av).lt (PreCNF.decode c) = true) ∧ rv = bv ∨
          ¬ (∃ c d : ℕ, bv = Nat.pair c d + 1 ∧
            (PreCNF.decode av).lt (PreCNF.decode c) = true) ∧
            rv = Nat.pair av bv + 1) := by
  have hLws : WellScopedChora d 0 (omegaPowAddLeadF a b) = true :=
    omegaPowAddLeadF_wellScoped ha hb
  have hEws : WellScopedChora d 0 (.e r b) = true := eqF_wellScoped hr hb
  have hNws : WellScopedChora d 0 (notF (omegaPowAddLeadF a b)) = true :=
    notF_wellScoped hLws
  have hPws : WellScopedChora d 0 (pairSuccF a b r) = true :=
    pairSuccF_wellScoped ha hb hr
  have h1 : WellScopedChora d 0 (andF (omegaPowAddLeadF a b) (.e r b)) = true :=
    andF_wellScoped hLws hEws
  have h2 : WellScopedChora d 0
      (andF (notF (omegaPowAddLeadF a b)) (pairSuccF a b r)) = true :=
    andF_wellScoped hNws hPws
  unfold omegaPowAddCodeF
  rw [orF_eval_canon M trPred _ _ h h1 h2 x env cEnv]
  constructor
  · rintro (hl | hr')
    · rw [andF_eval_canon M trPred _ _ h1 hLws hEws] at hl
      rcases hl with ⟨hlead, heq⟩
      rcases (omegaPowAddLeadF_eval M trPred a b ha hb hLws x env cEnv).1 hlead with
        ⟨av, bv, c, dd, hae, hbe, hbval, hlt⟩
      have heq1 : ChoraEvalTerm M r
          ((Bool.and_eq_true _ _).mp hEws).1 x env =
          ChoraEvalTerm M b ((Bool.and_eq_true _ _).mp hEws).2 x env := heq
      have hre : ChoraEvalTerm M r hr x env = baseObj M (M.natEmbed bv) := by
        rw [← choraEvalTerm_proof_irrel M d r
            ((Bool.and_eq_true _ _).mp hEws).1 hr, heq1,
          choraEvalTerm_proof_irrel M d b
            ((Bool.and_eq_true _ _).mp hEws).2 hb, hbe]
      exact ⟨av, bv, bv, hae, hbe, hre, Or.inl ⟨⟨c, dd, hbval, hlt⟩, rfl⟩⟩
    · rw [andF_eval_canon M trPred _ _ h2 hNws hPws] at hr'
      rcases hr' with ⟨hnot, hp⟩
      rw [notF_eval_canon M trPred _ hNws hLws] at hnot
      rcases (pairSuccF_eval M trPred a b r ha hb hr hPws x env cEnv).1 hp with
        ⟨av, bv, rv, hae, hbe, hre, hpair⟩
      refine ⟨av, bv, rv, hae, hbe, hre, Or.inr ?_⟩
      constructor
      · intro hcond
        rcases hcond with ⟨c0, dd0, hbval0, hlt0⟩
        exact hnot ((omegaPowAddLeadF_eval M trPred a b ha hb hLws x env cEnv).2
          ⟨av, bv, c0, dd0, hae, hbe, hbval0, hlt0⟩)
      · exact hpair
  · rintro ⟨av, bv, rv, hae, hbe, hre, hd⟩
    rcases hd with ⟨⟨c, dd, hbval, hlt⟩, hrv⟩ | ⟨hnot, hpair⟩
    · left
      rw [andF_eval_canon M trPred _ _ h1 hLws hEws]
      constructor
      · exact (omegaPowAddLeadF_eval M trPred a b ha hb hLws x env cEnv).2
          ⟨av, bv, c, dd, hae, hbe, hbval, hlt⟩
      · have heq : ChoraEvalTerm M r hr x env = ChoraEvalTerm M b hb x env := by
          rw [hre, hbe, hrv]
        have heq1 : ChoraEvalTerm M r
            ((Bool.and_eq_true _ _).mp hEws).1 x env =
            ChoraEvalTerm M b ((Bool.and_eq_true _ _).mp hEws).2 x env := by
          rw [choraEvalTerm_proof_irrel M d r _ hr,
            choraEvalTerm_proof_irrel M d b _ hb]
          exact heq
        exact heq1
    · right
      rw [andF_eval_canon M trPred _ _ h2 hNws hPws]
      constructor
      · rw [notF_eval_canon M trPred _ hNws hLws]
        intro hlead
        rcases (omegaPowAddLeadF_eval M trPred a b ha hb hLws x env cEnv).1 hlead with
          ⟨av', bv', c, dd, hae', hbe', hbval, hlt⟩
        have hAv : av' = av :=
          M.natEmbed_inj (baseObj_injective M (hae'.symm.trans hae))
        have hBv : bv' = bv :=
          M.natEmbed_inj (baseObj_injective M (hbe'.symm.trans hbe))
        apply hnot
        refine ⟨c, dd, ?_, ?_⟩
        · rw [← hBv, hbval]
        · rwa [hAv] at hlt
      · exact (pairSuccF_eval M trPred a b r ha hb hr hPws x env cEnv).2
          ⟨av, bv, rv, hae, hbe, hre, hpair⟩

theorem omegaPowAddCodeF_eval_nat (M : UniverseModel.{u})
    (trPred : HigherObj M.Carrier → HigherObj M.Carrier → Prop)
    {d : ℕ} (a b r : ChoraTerm)
    (ha : WellScopedChoraTerm d a = true)
    (hb : WellScopedChoraTerm d b = true)
    (hr : WellScopedChoraTerm d r = true)
    (h : WellScopedChora d 0 (omegaPowAddCodeF a b r) = true)
    (x : HigherObj M.Carrier) (env : Fin d → HigherObj M.Carrier)
    (cEnv : Fin 0 → MetaClass M.Carrier) (α β : CNFOrd)
    (hae : ChoraEvalTerm M a ha x env =
      baseObj M (M.natEmbed (PreCNF.encode α.val)))
    (hbe : ChoraEvalTerm M b hb x env =
      baseObj M (M.natEmbed (PreCNF.encode β.val))) :
    ChoraEvalWith M trPred (omegaPowAddCodeF a b r) h x env cEnv ↔
      ∃ rv : ℕ, ChoraEvalTerm M r hr x env = baseObj M (M.natEmbed rv) ∧
        rv = PreCNF.encode (omegaPowAdd α β).val := by
  rw [omegaPowAddCodeF_eval M trPred a b r ha hb hr h x env cEnv]
  constructor
  · rintro ⟨av, bv, rv, hae', hbe', hre, hd⟩
    have hAv : av = PreCNF.encode α.val :=
      M.natEmbed_inj (baseObj_injective M (hae'.symm.trans hae))
    have hBv : bv = PreCNF.encode β.val :=
      M.natEmbed_inj (baseObj_injective M (hbe'.symm.trans hbe))
    refine ⟨rv, hre, ?_⟩
    rcases hd with ⟨⟨c, d, hbval, hlt⟩, hrv⟩ | ⟨hnot, hpair⟩
    · have hnat : ∃ c d : ℕ, PreCNF.encode β.val = Nat.pair c d + 1 ∧
          (PreCNF.decode (PreCNF.encode α.val)).lt (PreCNF.decode c) = true := by
        refine ⟨c, d, ?_, ?_⟩
        · rw [← hBv, hbval]
        · rwa [hAv] at hlt
      have hlead := (omegaPowAddLead_code_iff α β).1 hnat
      have hval : (omegaPowAdd α β).val = β.val := by
        have hres : omegaPowAdd α β = β := by
          unfold omegaPowAdd
          exact dite_eq_left hlead
        rw [hres]
      rw [hrv, hBv, hval]
    · have hnf : ¬ ∃ c d : PreCNF, β.val = PreCNF.add c d ∧
          PreCNF.lt α.val c = true := by
        intro hlead
        have hnat := (omegaPowAddLead_code_iff α β).2 hlead
        rw [← hBv, ← hAv] at hnat
        exact hnot hnat
      have hval : (omegaPowAdd α β).val = PreCNF.add α.val β.val := by
        exact omegaPowAdd_val_eq_add_of_no_lead α β hnf
      rw [hpair, hAv, hBv, hval]
      rfl
  · rintro ⟨rv, hre, hrv⟩
    refine ⟨PreCNF.encode α.val, PreCNF.encode β.val, rv, hae, hbe, hre, ?_⟩
    by_cases hlead : ∃ c d : PreCNF, β.val = PreCNF.add c d ∧
        PreCNF.lt α.val c = true
    · left
      constructor
      · exact (omegaPowAddLead_code_iff α β).2 hlead
      · have hval : (omegaPowAdd α β).val = β.val := by
          have hres : omegaPowAdd α β = β := by
            unfold omegaPowAdd
            exact dite_eq_left hlead
          rw [hres]
        rw [hrv, hval]
    · right
      constructor
      · intro hnat
        exact hlead ((omegaPowAddLead_code_iff α β).1 hnat)
      · have hval : (omegaPowAdd α β).val = PreCNF.add α.val β.val := by
          exact omegaPowAdd_val_eq_add_of_no_lead α β hlead
        rw [hrv, hval]
        rfl
