/-
Copyright (c) 2026 Project Chora. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Project Chora
-/
module

public import Chora.OrigSyntaxCnfBodyF

/-!
# The canonical graph and evaluation of `origCnfF`

This helper module builds the canonical graph of `origCnf` inside the higher
tower, proves it is closed under the two graph branches, and deduces the
natural-number evaluation theorem for `origCnfF`.
-/
set_option linter.style.longLine false
set_option linter.unusedSimpArgs false
set_option linter.style.multiGoal false
set_option linter.style.numericProjections false
set_option linter.longDeclaration false
@[expose] public section

/-- The pure semantic form of the coded addition depends only on encodings. -/
theorem omegaPowAddSem_encode_iff (α β : CNFOrd) (cv : ℕ) :
    OmegaPowAddSem (PreCNF.encode α.val) (PreCNF.encode β.val) cv ↔
      cv = PreCNF.encode (omegaPowAdd α β).val := by
  unfold OmegaPowAddSem
  constructor
  · rintro (⟨hL, rfl⟩ | ⟨hN, rfl⟩)
    · have hlead := (omegaPowAddLead_code_iff α β).1 hL
      have hres : omegaPowAdd α β = β := by
        unfold omegaPowAdd
        exact dite_eq_left hlead
      rw [hres]
    · have hN' : ¬ ∃ c d : PreCNF, β.val = PreCNF.add c d ∧
          PreCNF.lt α.val c = true := fun h => hN ((omegaPowAddLead_code_iff α β).2 h)
      have hres := omegaPowAdd_val_eq_add_of_no_lead α β hN'
      rw [hres]
      rfl
  · intro hcv
    by_cases hlead : ∃ c d : PreCNF, β.val = PreCNF.add c d ∧ PreCNF.lt α.val c = true
    · left
      constructor
      · exact (omegaPowAddLead_code_iff α β).2 hlead
      · have hres : omegaPowAdd α β = β := by
          unfold omegaPowAdd
          exact dite_eq_left hlead
        rw [hcv, hres]
    · right
      constructor
      · intro hL
        exact hlead ((omegaPowAddLead_code_iff α β).1 hL)
      · have hres := omegaPowAdd_val_eq_add_of_no_lead α β hlead
        rw [hcv, hres]
        rfl
/-- The predecessor indices of a split of `i + 2` are below `i + 1`. -/
theorem minFacSplit_pred_lt (i : ℕ) :
    (minFacSplit (i + 2)).1 - 1 < i + 1 ∧ (minFacSplit (i + 2)).2 - 1 < i + 1 := by
  have hs := minFacSplit_spec (m := i + 2) (by omega)
  rcases hs with ⟨hm, hnd, hv1, hj1⟩
  have hp : Nat.Prime (i + 2).minFac := Nat.minFac_prime (by omega)
  have hbase : (i + 2).minFac ^ (minFacSplit (i + 2)).1 * (minFacSplit (i + 2)).2 = i + 2 := hm.symm
  have hp2 : 2 ≤ (i + 2).minFac := hp.two_le
  have hpow2 : 2 ^ (minFacSplit (i + 2)).1 ≤ (i + 2).minFac ^ (minFacSplit (i + 2)).1 :=
    Nat.pow_le_pow_left hp2 _
  have hmul : (i + 2).minFac ^ (minFacSplit (i + 2)).1 ≤ i + 2 := by
    calc (i + 2).minFac ^ (minFacSplit (i + 2)).1
        ≤ (i + 2).minFac ^ (minFacSplit (i + 2)).1 * (minFacSplit (i + 2)).2 :=
          Nat.le_mul_of_pos_right _ hj1
      _ = i + 2 := hbase
  have hfst : (minFacSplit (i + 2)).1 < i + 2 :=
    lt_of_lt_of_le Nat.lt_two_pow_self (le_trans hpow2 hmul)
  have hpowv2 : 2 ≤ (i + 2).minFac ^ (minFacSplit (i + 2)).1 := by
    obtain ⟨w, hw⟩ : ∃ w, (minFacSplit (i + 2)).1 = w + 1 :=
      ⟨(minFacSplit (i + 2)).1 - 1, by omega⟩
    rw [hw, pow_succ]
    have h1 : 1 ≤ (i + 2).minFac ^ w := Nat.one_le_pow _ _ hp.pos
    calc 2 = 1 * 2 := rfl
      _ ≤ (i + 2).minFac ^ w * (i + 2).minFac := Nat.mul_le_mul h1 hp2
  have hmul2 : 2 * (minFacSplit (i + 2)).2 ≤ i + 2 := by
    calc 2 * (minFacSplit (i + 2)).2
        ≤ (i + 2).minFac ^ (minFacSplit (i + 2)).1 * (minFacSplit (i + 2)).2 :=
          Nat.mul_le_mul_right _ hpowv2
      _ = i + 2 := hbase
  omega

/-- The canonical graph of `origCnf` inside the higher tower. -/
noncomputable def cnfCanonG (M : UniverseModel.{u}) : HigherObj M.Carrier :=
  ⟨1, ⟨0, fun x : M.Carrier =>
    ∃ n : ℕ, x = M.natEmbed (Nat.pair n (PreCNF.encode (origCnf n).val))⟩⟩

/-- Membership in the canonical graph. -/
theorem mem_cnfCanonG (M : UniverseModel.{u}) (p : HigherObj M.Carrier) :
    higherMem M p (cnfCanonG M) ↔
      ∃ n : ℕ, p = baseObj M (M.natEmbed (Nat.pair n (PreCNF.encode (origCnf n).val))) := by
  rcases p with ⟨mp, p2⟩
  cases mp with
  | zero =>
      rcases p2 with x
      simp [cnfCanonG, higherMem, baseObj]
  | succ mp =>
      rcases p2 with ⟨kp, S⟩
      cases mp <;> cases kp <;> simp [cnfCanonG, higherMem, baseObj]

/-- The canonical graph is closed under both branches of `origCnf`. -/
theorem cnfCanonG_closed (M : UniverseModel.{u}) : CnfClosedSem M (cnfCanonG M) := by
  constructor
  · unfold CnfBaseClosedSem
    rw [mem_cnfCanonG]
    exact ⟨0, by rw [show PreCNF.encode (origCnf 0).val = 0 from rfl]⟩
  · intro i c ac bc h2le hm1 hm2 hsem
    rw [mem_cnfCanonG] at hm1 hm2 ⊢
    rcases hm1 with ⟨n1, hn1⟩
    rcases hm2 with ⟨n2, hn2⟩
    have hp := Nat.pair_eq_pair.mp (M.natEmbed_inj (baseObj_injective M hn1))
    have hq := Nat.pair_eq_pair.mp (M.natEmbed_inj (baseObj_injective M hn2))
    have hi1 : (minFacSplit (i + 1)).1 - 1 = n1 := hp.1
    have hac : ac = PreCNF.encode (origCnf n1).val := hp.2
    have hi2 : (minFacSplit (i + 1)).2 - 1 = n2 := hq.1
    have hbc : bc = PreCNF.encode (origCnf n2).val := hq.2
    have hi1' : (minFacSplit (i + 1)).1 = n1 + 1 := by
      have h := (minFacSplit_spec (m := i + 1) (by omega)).2.2.1
      omega
    have hi2' : (minFacSplit (i + 1)).2 = n2 + 1 := by
      have h := (minFacSplit_spec (m := i + 1) (by omega)).2.2.2
      omega
    have hval : origCnf i = omegaPowAdd (origCnf n1) (origCnf n2) := by
      have hpos := origCnf_pos (i - 1)
      have heq : i - 1 + 1 = i := by omega
      have harg1 : i - 1 + 2 = i + 1 := by omega
      rw [heq] at hpos
      rw [hpos, harg1, hi1', hi2']
      rfl
    refine ⟨i, ?_⟩
    rw [hac, hbc] at hsem
    have hcval : c = PreCNF.encode (origCnf i).val := by
      rw [hval]
      exact (omegaPowAddSem_encode_iff (origCnf n1) (origCnf n2) c).1 hsem
    rw [← hcval]

/-- Every closed graph contains the canonical graph. -/
theorem mem_origCnf_of_closed (M : UniverseModel.{u}) (G : HigherObj M.Carrier)
    (hG : CnfClosedSem M G) :
    ∀ n : ℕ, higherMem M (baseObj M (M.natEmbed
      (Nat.pair n (PreCNF.encode (origCnf n).val)))) G := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
      cases n with
      | zero =>
          have h0 : PreCNF.encode (origCnf 0).val = 0 := rfl
          rw [h0]
          exact hG.1
      | succ n =>
          have hsem : OmegaPowAddSem
              (PreCNF.encode (origCnf ((minFacSplit (n + 2)).1 - 1)).val)
              (PreCNF.encode (origCnf ((minFacSplit (n + 2)).2 - 1)).val)
              (PreCNF.encode (origCnf (n + 1)).val) := by
            rw [origCnf_pos n]
            exact (omegaPowAddSem_encode_iff _ _ _).2 rfl
          have hmem := hG.2 (n + 1) (PreCNF.encode (origCnf (n + 1)).val)
            (PreCNF.encode (origCnf ((minFacSplit (n + 2)).1 - 1)).val)
            (PreCNF.encode (origCnf ((minFacSplit (n + 2)).2 - 1)).val)
            (by omega)
            (by simpa using ih ((minFacSplit (n + 2)).1 - 1) (by have := minFacSplit_pred_lt n; omega))
            (by simpa using ih ((minFacSplit (n + 2)).2 - 1) (by have := minFacSplit_pred_lt n; omega))
            hsem
          simpa using hmem

/-- Natural-number evaluation of the original prime-factorisation graph. -/
theorem origCnfF_eval_nat (M : UniverseModel.{u})
    (trPred : HigherObj M.Carrier → HigherObj M.Carrier → Prop) {d : ℕ}
    (i c : ChoraTerm) (hi : WellScopedChoraTerm d i = true)
    (hc : WellScopedChoraTerm d c = true)
    (h : WellScopedChora d 0 (origCnfF.{u} i c) = true)
    (x : HigherObj M.Carrier) (env : Fin d → HigherObj M.Carrier)
    (cEnv : Fin 0 → MetaClass M.Carrier) (iv cv : ℕ)
    (hie : ChoraEvalTerm M i hi x env = baseObj M (M.natEmbed iv))
    (hce : ChoraEvalTerm M c hc x env = baseObj M (M.natEmbed cv)) :
    ChoraEvalWith M trPred (origCnfF.{u} i c) h x env cEnv ↔
      cv = PreCNF.encode (origCnf iv).val := by
  have hsI := wf_andF_left h
  have hrest := wf_andF_right h
  have hsC := wf_andF_left hrest
  have hforall := wf_andF_right hrest
  have himp := wf_forallF_body hforall
  have hclosed := wf_impF_left himp
  have hpair := wf_impF_right himp
  have hliftI : WellScopedChoraTerm (d + 1) (liftTerm 1 i) = true :=
    wellScoped_liftTerm 1 hi
  have hliftC : WellScopedChoraTerm (d + 1) (liftTerm 1 c) = true :=
    wellScoped_liftTerm 1 hc
  have hvar0 : WellScopedChoraTerm (d + 1) (var 0) = true :=
    wellScoped_var (d := d + 1) (by omega)
  unfold origCnfF
  rw [andF_eval_canon M trPred _ _ h hsI hrest x env cEnv]
  rw [andF_eval_canon M trPred _ _ hrest hsC hforall x env cEnv]
  rw [forallF_eval_canon M trPred _ hforall himp x env cEnv]
  constructor
  · rintro ⟨_, _, H⟩
    have Hy := H (cnfCanonG M)
    rw [impF_eval_canon M trPred _ _ himp hclosed hpair x
      (choraPushEnv (cnfCanonG M) env) cEnv] at Hy
    have hcloseE : ChoraEvalWith M trPred (origCnfClosedF.{u} (var 0)) hclosed x
        (choraPushEnv (cnfCanonG M) env) cEnv := by
      rw [origCnfClosedF_eval M trPred (var 0) hvar0 hclosed x
        (choraPushEnv (cnfCanonG M) env) cEnv]
      rw [choraEvalTerm_var_zero M (cnfCanonG M) x env hvar0]
      exact cnfCanonG_closed M
    have hpairE := Hy hcloseE
    have hpairv := (origCnfPairMemF_eval_nat M trPred (liftTerm 1 i) (liftTerm 1 c) (var 0)
      hliftI hliftC hvar0 hpair x (choraPushEnv (cnfCanonG M) env) cEnv iv cv
      (by rw [eval_lift1 M i hliftI (cnfCanonG M) x env hi, hie])
      (by rw [eval_lift1 M c hliftC (cnfCanonG M) x env hc, hce])).1 hpairE
    rw [choraEvalTerm_var_zero M (cnfCanonG M) x env hvar0, mem_cnfCanonG] at hpairv
    rcases hpairv with ⟨n, hn⟩
    have hp := Nat.pair_eq_pair.mp (M.natEmbed_inj (baseObj_injective M hn))
    rw [hp.2, ← hp.1]
  · intro hcv
    refine ⟨?_, ?_, ?_⟩
    · exact (stdNatF_eval M trPred i hsI hi x env cEnv).2 ⟨iv, hie⟩
    · exact (stdNatF_eval M trPred c hsC hc x env cEnv).2 ⟨cv, hce⟩
    · intro y
      rw [impF_eval_canon M trPred _ _ himp hclosed hpair x
        (choraPushEnv y env) cEnv]
      intro hclosedE
      have hsem : CnfClosedSem M y := by
        have hcs := hclosedE
        rw [origCnfClosedF_eval M trPred (var 0) hvar0 hclosed x
          (choraPushEnv y env) cEnv] at hcs
        rwa [choraEvalTerm_var_zero M y x env hvar0] at hcs
      have hmem := mem_origCnf_of_closed M y hsem iv
      rw [← hcv] at hmem
      have hmem' : higherMem M (baseObj M (M.natEmbed (Nat.pair iv cv)))
          (ChoraEvalTerm M (var 0) hvar0 x (choraPushEnv y env)) := by
        rw [choraEvalTerm_var_zero M y x env hvar0]
        exact hmem
      exact (origCnfPairMemF_eval_nat M trPred (liftTerm 1 i) (liftTerm 1 c) (var 0)
        hliftI hliftC hvar0 hpair x (choraPushEnv y env) cEnv iv cv
        (by rw [eval_lift1 M i hliftI y x env hi, hie])
        (by rw [eval_lift1 M c hliftC y x env hc, hce])).2 hmem'
/-- General evaluation of `origCnfF` when only the index is known to be numeric. -/
theorem origCnfF_eval_gen (M : UniverseModel.{u})
    (trPred : HigherObj M.Carrier → HigherObj M.Carrier → Prop) {d : ℕ}
    (i c : ChoraTerm) (hi : WellScopedChoraTerm d i = true)
    (hc : WellScopedChoraTerm d c = true)
    (h : WellScopedChora d 0 (origCnfF.{u} i c) = true)
    (x : HigherObj M.Carrier) (env : Fin d → HigherObj M.Carrier)
    (cEnv : Fin 0 → MetaClass M.Carrier) (iv : ℕ)
    (hie : ChoraEvalTerm M i hi x env = baseObj M (M.natEmbed iv)) :
    ChoraEvalWith M trPred (origCnfF.{u} i c) h x env cEnv ↔
      ∃ cv : ℕ, ChoraEvalTerm M c hc x env = baseObj M (M.natEmbed cv) ∧
        cv = PreCNF.encode (origCnf iv).val := by
  have hsI := wf_andF_left h
  have hrest := wf_andF_right h
  have hsC := wf_andF_left hrest
  have hforall := wf_andF_right hrest
  unfold origCnfF
  rw [andF_eval_canon M trPred _ _ h hsI hrest x env cEnv]
  rw [andF_eval_canon M trPred _ _ hrest hsC hforall x env cEnv]
  constructor
  · rintro ⟨hstdI, hstdCE, hfor⟩
    rcases (stdNatF_eval M trPred c hsC hc x env cEnv).1 hstdCE with ⟨cv, hcv⟩
    have hcnfE : ChoraEvalWith M trPred (origCnfF.{u} i c) h x env cEnv := by
      unfold origCnfF
      rw [andF_eval_canon M trPred _ _ h hsI hrest x env cEnv]
      rw [andF_eval_canon M trPred _ _ hrest hsC hforall x env cEnv]
      exact ⟨hstdI, hstdCE, hfor⟩
    exact ⟨cv, hcv, (origCnfF_eval_nat M trPred i c hi hc h x env cEnv iv cv hie hcv).1 hcnfE⟩
  · rintro ⟨cv, hcv, hval⟩
    refine ⟨?_, ?_, ?_⟩
    · exact (stdNatF_eval M trPred i hsI hi x env cEnv).2 ⟨iv, hie⟩
    · exact (stdNatF_eval M trPred c hsC hc x env cEnv).2 ⟨cv, hcv⟩
    · have hcnfE := (origCnfF_eval_nat M trPred i c hi hc h x env cEnv iv cv hie hcv).2 hval
      unfold origCnfF at hcnfE
      rw [andF_eval_canon M trPred _ _ h hsI hrest x env cEnv] at hcnfE
      rw [andF_eval_canon M trPred _ _ hrest hsC hforall x env cEnv] at hcnfE
      exact hcnfE.2.2
