/-
Copyright (c) 2026 Project Chora. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Project Chora
-/
module

public import Chora.CNFOrdDefLt
public import Chora.OrigSeqF

/-!
# Helper relations for coded Cantor-normal-form addition

The pairing-successor relation detects the leading monomial of a coded
sum; the absorbing condition is decided by `preCnfLtF`, and the following
helper lemmas record the pure arithmetic content of that decision.
-/
set_option linter.style.longLine false
set_option linter.unusedSimpArgs false
set_option linter.style.multiGoal false
set_option linter.style.numericProjections false
set_option linter.longDeclaration false
@[expose] public section
/-- `r` is the successor of the pair of `a` and `b`. -/
noncomputable def pairSuccF (a b r : ChoraTerm) : ChoraFormula :=
  existsF (andF (natPairF (liftTerm 1 a) (liftTerm 1 b) (var 0))
    (succF (var 0) (liftTerm 1 r)))

theorem pairSuccF_wellScoped {d : ℕ} {a b r : ChoraTerm}
    (ha : WellScopedChoraTerm d a = true)
    (hb : WellScopedChoraTerm d b = true)
    (hr : WellScopedChoraTerm d r = true) :
    WellScopedChora d 0 (pairSuccF a b r) = true := by
  unfold pairSuccF
  apply existsF_wellScoped
  apply andF_wellScoped
  · exact natPairF_wellScoped (wellScoped_liftTerm 1 ha) (wellScoped_liftTerm 1 hb)
      (wellScoped_var (d := d + 1) (by omega))
  · exact succF_wellScoped (wellScoped_var (d := d + 1) (by omega))
      (wellScoped_liftTerm 1 hr)

theorem pairSuccF_noTr (a b r : ChoraTerm) : noTr (pairSuccF a b r) = true := by
  simp [pairSuccF, existsF, andF, noTr, natPairF_noTr, succF_noTr]

theorem pairSuccF_len_le (a b r : ChoraTerm) :
    (pairSuccF a b r).len ≤ 20000 *
      ((encodeChoraTerm a).length + (encodeChoraTerm b).length +
        (encodeChoraTerm r).length) + 2000000 := by
  have hp := natPairF_len_le (liftTerm 1 a) (liftTerm 1 b) (var 0)
  have hs := succF_len_le (var 0) (liftTerm 1 r)
  have ha := liftTerm_len_le 1 a
  have hb := liftTerm_len_le 1 b
  have hr := liftTerm_len_le 1 r
  have h0 := var_len 0
  simp only [pairSuccF, existsF_len, andF_len]
  omega

theorem pairSuccF_eval (M : UniverseModel.{u})
    (trPred : HigherObj M.Carrier → HigherObj M.Carrier → Prop)
    {d : ℕ} (a b r : ChoraTerm)
    (ha : WellScopedChoraTerm d a = true)
    (hb : WellScopedChoraTerm d b = true)
    (hr : WellScopedChoraTerm d r = true)
    (h : WellScopedChora d 0 (pairSuccF a b r) = true)
    (x : HigherObj M.Carrier) (env : Fin d → HigherObj M.Carrier)
    (cEnv : Fin 0 → MetaClass M.Carrier) :
    ChoraEvalWith M trPred (pairSuccF a b r) h x env cEnv ↔
      ∃ av bv rv : ℕ,
        ChoraEvalTerm M a ha x env = baseObj M (M.natEmbed av) ∧
        ChoraEvalTerm M b hb x env = baseObj M (M.natEmbed bv) ∧
        ChoraEvalTerm M r hr x env = baseObj M (M.natEmbed rv) ∧
        rv = Nat.pair av bv + 1 := by
  have hbody : WellScopedChora (d + 1) 0
      (andF (natPairF (liftTerm 1 a) (liftTerm 1 b) (var 0))
        (succF (var 0) (liftTerm 1 r))) = true := h
  have hpws : WellScopedChora (d + 1) 0
      (natPairF (liftTerm 1 a) (liftTerm 1 b) (var 0)) = true :=
    natPairF_wellScoped (wellScoped_liftTerm 1 ha) (wellScoped_liftTerm 1 hb)
      (wellScoped_var (d := d + 1) (by omega))
  have hsws : WellScopedChora (d + 1) 0
      (succF (var 0) (liftTerm 1 r)) = true :=
    succF_wellScoped (wellScoped_var (d := d + 1) (by omega))
      (wellScoped_liftTerm 1 hr)
  unfold pairSuccF
  rw [existsF_eval_canon M trPred _ h hbody x env cEnv]
  constructor
  · rintro ⟨y, hy⟩
    rw [andF_eval_canon M trPred _ _ hbody hpws hsws x
      (choraPushEnv y env) cEnv] at hy
    rcases hy with ⟨hp, hs⟩
    rcases (natPairF_eval M trPred (liftTerm 1 a) (liftTerm 1 b) (var 0)
      (wellScoped_liftTerm 1 ha) (wellScoped_liftTerm 1 hb)
      (wellScoped_var (d := d + 1) (by omega)) hpws x
      (choraPushEnv y env) cEnv).1 hp with ⟨av, bv, pv, hae1, hbe1, hve1, hpair⟩
    rw [eval_lift1 M a (wellScoped_liftTerm 1 ha) y x env ha] at hae1
    rw [eval_lift1 M b (wellScoped_liftTerm 1 hb) y x env hb] at hbe1
    have hsucc := (succF_eval_nat_left M trPred (var 0) (liftTerm 1 r)
      hsws (wellScoped_var (d := d + 1) (by omega))
      (wellScoped_liftTerm 1 hr) x (choraPushEnv y env) cEnv pv hve1).1 hs
    rw [eval_lift1 M r (wellScoped_liftTerm 1 hr) y x env hr] at hsucc
    refine ⟨av, bv, pv + 1, hae1, hbe1, hsucc, ?_⟩
    omega
  · rintro ⟨av, bv, rv, hae, hbe, hre, hrv⟩
    refine ⟨baseObj M (M.natEmbed (Nat.pair av bv)), ?_⟩
    rw [andF_eval_canon M trPred _ _ hbody hpws hsws x
      (choraPushEnv (baseObj M (M.natEmbed (Nat.pair av bv))) env) cEnv]
    constructor
    · have hae1 : ChoraEvalTerm M (liftTerm 1 a) (wellScoped_liftTerm 1 ha) x
          (choraPushEnv (baseObj M (M.natEmbed (Nat.pair av bv))) env) =
          baseObj M (M.natEmbed av) := by
        rw [eval_lift1 M a (wellScoped_liftTerm 1 ha) _ x env ha, hae]
      have hbe1 : ChoraEvalTerm M (liftTerm 1 b) (wellScoped_liftTerm 1 hb) x
          (choraPushEnv (baseObj M (M.natEmbed (Nat.pair av bv))) env) =
          baseObj M (M.natEmbed bv) := by
        rw [eval_lift1 M b (wellScoped_liftTerm 1 hb) _ x env hb, hbe]
      have hve1 : ChoraEvalTerm M (var 0) (wellScoped_var (d := d + 1) (by omega)) x
          (choraPushEnv (baseObj M (M.natEmbed (Nat.pair av bv))) env) =
          baseObj M (M.natEmbed (Nat.pair av bv)) :=
        choraEvalTerm_var_zero M _ x env _
      exact (natPairF_eval_nat M trPred (liftTerm 1 a) (liftTerm 1 b) (var 0)
        (wellScoped_liftTerm 1 ha) (wellScoped_liftTerm 1 hb)
        (wellScoped_var (d := d + 1) (by omega)) hpws x _ cEnv
        av bv (Nat.pair av bv) hae1 hbe1 hve1).2 rfl
    · have hve1 : ChoraEvalTerm M (var 0) (wellScoped_var (d := d + 1) (by omega)) x
          (choraPushEnv (baseObj M (M.natEmbed (Nat.pair av bv))) env) =
          baseObj M (M.natEmbed (Nat.pair av bv)) :=
        choraEvalTerm_var_zero M _ x env _
      have hre1 : ChoraEvalTerm M (liftTerm 1 r) (wellScoped_liftTerm 1 hr) x
          (choraPushEnv (baseObj M (M.natEmbed (Nat.pair av bv))) env) =
          baseObj M (M.natEmbed rv) := by
        rw [eval_lift1 M r (wellScoped_liftTerm 1 hr) _ x env hr, hre]
      exact (succF_eval_nat_left M trPred (var 0) (liftTerm 1 r) hsws
        (wellScoped_var (d := d + 1) (by omega)) (wellScoped_liftTerm 1 hr)
        x _ cEnv (Nat.pair av bv) hve1).2 (by rw [← hrv, hre1])

/-- The absorbing condition of `omegaPowAdd`: a leading exponent dominates `a`. -/
noncomputable def omegaPowAddLeadF (a b : ChoraTerm) : ChoraFormula :=
  existsF (existsF (andF
    (pairSuccF (var 1) (var 0) (liftTerm 2 b))
    (preCnfLtF (liftTerm 2 a) (var 1))))

theorem omegaPowAddLeadF_wellScoped {d : ℕ} {a b : ChoraTerm}
    (ha : WellScopedChoraTerm d a = true)
    (hb : WellScopedChoraTerm d b = true) :
    WellScopedChora d 0 (omegaPowAddLeadF a b) = true := by
  unfold omegaPowAddLeadF
  apply existsF_wellScoped
  apply existsF_wellScoped
  apply andF_wellScoped
  · exact pairSuccF_wellScoped (wellScoped_var (d := d + 2) (by omega))
      (wellScoped_var (d := d + 2) (by omega))
      (wellScoped_liftTerm 2 hb)
  · exact preCnfLtF_wellScoped (wellScoped_liftTerm 2 ha)
      (wellScoped_var (d := d + 2) (by omega))

theorem omegaPowAddLeadF_noTr (a b : ChoraTerm) :
    noTr (omegaPowAddLeadF a b) = true := by
  simp [omegaPowAddLeadF, existsF, andF, noTr, pairSuccF_noTr, preCnfLtF_noTr]

theorem omegaPowAddLeadF_len_le (a b : ChoraTerm) :
    (omegaPowAddLeadF a b).len ≤ 1000000000000 *
      ((encodeChoraTerm a).length + (encodeChoraTerm b).length) + 100000000000000 := by
  have hp := pairSuccF_len_le (var 1) (var 0) (liftTerm 2 b)
  have hl := preCnfLtF_len_le (liftTerm 2 a) (var 1)
  have ha := liftTerm_len_le 2 a
  have hb := liftTerm_len_le 2 b
  have h0 := var_len 0
  have h1 := var_len 1
  simp only [omegaPowAddLeadF, existsF_len, andF_len]
  omega

/-- Code-level graph of `omegaPowAdd`. -/
noncomputable def omegaPowAddCodeF (a b r : ChoraTerm) : ChoraFormula :=
  orF (andF (omegaPowAddLeadF a b) (.e r b))
    (andF (notF (omegaPowAddLeadF a b)) (pairSuccF a b r))

theorem omegaPowAddCodeF_wellScoped {d : ℕ} {a b r : ChoraTerm}
    (ha : WellScopedChoraTerm d a = true)
    (hb : WellScopedChoraTerm d b = true)
    (hr : WellScopedChoraTerm d r = true) :
    WellScopedChora d 0 (omegaPowAddCodeF a b r) = true := by
  unfold omegaPowAddCodeF
  apply orF_wellScoped
  · apply andF_wellScoped
    · exact omegaPowAddLeadF_wellScoped ha hb
    · exact eqF_wellScoped hr hb
  · apply andF_wellScoped
    · exact notF_wellScoped (omegaPowAddLeadF_wellScoped ha hb)
    · exact pairSuccF_wellScoped ha hb hr

theorem omegaPowAddCodeF_noTr (a b r : ChoraTerm) :
    noTr (omegaPowAddCodeF a b r) = true := by
  simp [omegaPowAddCodeF, orF, andF, notF, noTr, omegaPowAddLeadF_noTr,
    pairSuccF_noTr]

theorem omegaPowAddCodeF_len_le (a b r : ChoraTerm) :
    (omegaPowAddCodeF a b r).len ≤ 4000000000000 *
      ((encodeChoraTerm a).length + (encodeChoraTerm b).length +
        (encodeChoraTerm r).length) + 900000000000000 := by
  have hlead := omegaPowAddLeadF_len_le a b
  have hp := pairSuccF_len_le a b r
  have hr := eqF_len r b
  have hb := one_le_encodeChoraTerm_len b
  have hh := one_le_encodeChoraTerm_len r
  have ha := one_le_encodeChoraTerm_len a
  simp only [omegaPowAddCodeF, orF_len, andF_len, notF_len]
  omega

theorem omegaPowAddLead_code_iff (α β : CNFOrd) :
    (∃ c d : ℕ, PreCNF.encode β.val = Nat.pair c d + 1 ∧
      (PreCNF.decode (PreCNF.encode α.val)).lt (PreCNF.decode c) = true) ↔
      ∃ c d : PreCNF, β.val = PreCNF.add c d ∧
        PreCNF.lt α.val c = true := by
  constructor
  · rintro ⟨c, d, hb, hlt⟩
    refine ⟨PreCNF.decode c, PreCNF.decode d, ?_, ?_⟩
    · apply PreCNF.encode_injective
      rw [hb]
      simp only [PreCNF.encode, PreCNF.encode_decode]
    · simpa [PreCNF.decode_encode] using hlt
  · rintro ⟨c, d, hβ, hlt⟩
    refine ⟨PreCNF.encode c, PreCNF.encode d, ?_, ?_⟩
    · rw [hβ]
      rfl
    · simpa [PreCNF.decode_encode] using hlt

theorem omegaPowAdd_val_eq_add_of_no_lead (α β : CNFOrd)
    (hno : ¬ ∃ c d : PreCNF, β.val = PreCNF.add c d ∧
      PreCNF.lt α.val c = true) :
    (omegaPowAdd α β).val = PreCNF.add α.val β.val := by
  have hNF : (PreCNF.add α.val β.val).IsNF = true := by
    cases hb : β.val with
    | zero =>
        simp [PreCNF.IsNF, PreCNF.headLe, α.property]
    | add c d =>
        have hβn : (PreCNF.add c d).IsNF = true := by
          simpa [hb] using β.property
        have hltfalse : PreCNF.lt α.val c = false := by
          cases h : PreCNF.lt α.val c with
          | false => rfl
          | true => exact absurd ⟨c, d, hb, h⟩ hno
        have hhead : PreCNF.headLe α.val (PreCNF.add c d) = true := by
          simp [PreCNF.headLe, PreCNF.le, hltfalse]
        have hβn' := hβn
        simp only [PreCNF.IsNF, Bool.and_eq_true] at hβn'
        rcases hβn' with ⟨⟨hc, hd⟩, hle⟩
        simp [PreCNF.IsNF, α.property, hhead, hc, hd, hle]
  let y : CNFOrd := ⟨PreCNF.add α.val β.val, hNF⟩
  have hEq : omegaPowAdd α β = y := by
    apply cnf_toOrdinal_injective
    change (omegaPowAdd α β).val.toOrdinal = y.val.toOrdinal
    rw [omegaPowAdd_toOrdinal]
    rfl
  rw [hEq]
