/-
Copyright (c) 2026 Project Chora. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Project Chora
-/
module

public import Chora.OrigCnfGraphF
public import Chora.OrigCNFSyntax

/-!
# Semantic evaluation of the original prime-factorisation graph

The formula `origCnfF` from `OrigCnfGraphF` is a least closure over a pairing
code.  This file evaluates it at natural-number arguments: it holds of `(iv,cv)`
exactly when `cv` is the binary code of the Cantor normal form `origCnf iv`.
It also defines the formatted unary truth predicate `origUnivAtIF` and its
evaluation theorem.
-/
set_option linter.style.longLine false
set_option linter.unusedSimpArgs false
set_option linter.style.multiGoal false
set_option linter.style.numericProjections false
set_option linter.longDeclaration false
@[expose] public section

/-! ## Elementary semantic evaluations -/

private theorem cnfMemFormula_eval (M : UniverseModel.{u})
    (trPred : HigherObj M.Carrier → HigherObj M.Carrier → Prop) {d : ℕ}
    (u v : ChoraTerm) (hu : WellScopedChoraTerm d u = true)
    (hv : WellScopedChoraTerm d v = true)
    (h : WellScopedChora d 0 (.m u v) = true)
    (x : HigherObj M.Carrier) (env : Fin d → HigherObj M.Carrier)
    (cEnv : Fin 0 → MetaClass M.Carrier) :
    ChoraEvalWith M trPred (.m u v) h x env cEnv ↔
      higherMem M (ChoraEvalTerm M u hu x env)
        (ChoraEvalTerm M v hv x env) := by
  unfold ChoraEvalWith
  rw [choraEvalTerm_proof_irrel M d u _ hu, choraEvalTerm_proof_irrel M d v _ hv]

/-- The semantic membership predicate of the pairing formula. -/
theorem origCnfPairMemF_eval (M : UniverseModel.{u})
    (trPred : HigherObj M.Carrier → HigherObj M.Carrier → Prop) {d : ℕ}
    (a b G : ChoraTerm) (ha : WellScopedChoraTerm d a = true)
    (hb : WellScopedChoraTerm d b = true) (hG : WellScopedChoraTerm d G = true)
    (h : WellScopedChora d 0 (origCnfPairMemF a b G) = true)
    (x : HigherObj M.Carrier) (env : Fin d → HigherObj M.Carrier)
    (cEnv : Fin 0 → MetaClass M.Carrier) :
    ChoraEvalWith M trPred (origCnfPairMemF a b G) h x env cEnv ↔
      ∃ av bv : ℕ,
        ChoraEvalTerm M a ha x env = baseObj M (M.natEmbed av) ∧
        ChoraEvalTerm M b hb x env = baseObj M (M.natEmbed bv) ∧
        higherMem M (baseObj M (M.natEmbed (Nat.pair av bv)))
          (ChoraEvalTerm M G hG x env) := by
  have hvar : WellScopedChoraTerm (d + 1) (var 0) = true :=
    wellScoped_var (d := d + 1) (by omega)
  have hla : WellScopedChoraTerm (d + 1) (liftTerm 1 a) = true :=
    wellScoped_liftTerm 1 ha
  have hlb : WellScopedChoraTerm (d + 1) (liftTerm 1 b) = true :=
    wellScoped_liftTerm 1 hb
  have hlG : WellScopedChoraTerm (d + 1) (liftTerm 1 G) = true :=
    wellScoped_liftTerm 1 hG
  have hpair : WellScopedChora (d + 1) 0
      (natPairF (liftTerm 1 a) (liftTerm 1 b) (var 0)) = true :=
    natPairF_wellScoped hla hlb hvar
  have hmem : WellScopedChora (d + 1) 0
      (.m (var 0) (liftTerm 1 G)) = true :=
    memF_wellScoped hvar hlG
  have hand : WellScopedChora (d + 1) 0
      (andF (natPairF (liftTerm 1 a) (liftTerm 1 b) (var 0))
        (.m (var 0) (liftTerm 1 G))) = true :=
    andF_wellScoped hpair hmem
  have hGv : ∀ y : HigherObj M.Carrier,
      ChoraEvalTerm M (liftTerm 1 G) hlG x (choraPushEnv y env) =
      ChoraEvalTerm M G hG x env := fun y => eval_lift1 M G hlG y x env hG
  unfold origCnfPairMemF
  rw [existsF_eval_canon M trPred _ h hand x env cEnv]
  constructor
  · rintro ⟨y, hy⟩
    rw [andF_eval_canon M trPred _ _ hand hpair hmem x
      (choraPushEnv y env) cEnv] at hy
    rcases hy with ⟨hpe, hme⟩
    rcases (natPairF_eval M trPred (liftTerm 1 a) (liftTerm 1 b) (var 0)
      hla hlb hvar hpair x (choraPushEnv y env) cEnv).1 hpe with
      ⟨m, n, q, hma, hnb, hqv, hpair⟩
    rw [cnfMemFormula_eval M trPred (var 0) (liftTerm 1 G) hvar hlG hmem x
      (choraPushEnv y env) cEnv] at hme
    rw [choraEvalTerm_var_zero M _ x env hvar, hGv y] at hme
    have hyv : y = baseObj M (M.natEmbed (Nat.pair m n)) := by
      rw [← choraEvalTerm_var_zero M y x env hvar, hqv, hpair]
    refine ⟨m, n, ?_, ?_, ?_⟩
    · rw [← eval_lift1 M a hla y x env ha]
      exact hma
    · rw [← eval_lift1 M b hlb y x env hb]
      exact hnb
    · rwa [hyv] at hme
  · rintro ⟨av, bv, hae, hbe, hmemv⟩
    refine ⟨baseObj M (M.natEmbed (Nat.pair av bv)), ?_⟩
    rw [andF_eval_canon M trPred _ _ hand hpair hmem x _ cEnv]
    constructor
    · refine (natPairF_eval M trPred (liftTerm 1 a) (liftTerm 1 b) (var 0)
        hla hlb hvar hpair x _ cEnv).2 ?_
      refine ⟨av, bv, Nat.pair av bv, ?_, ?_, ?_, rfl⟩
      · rw [eval_lift1 M a hla _ x env ha, hae]
      · rw [eval_lift1 M b hlb _ x env hb, hbe]
      · exact choraEvalTerm_var_zero M _ x env hvar
    · exact (cnfMemFormula_eval M trPred (var 0) (liftTerm 1 G) hvar hlG hmem x
        (choraPushEnv (baseObj M (M.natEmbed (Nat.pair av bv))) env) cEnv).2 (by
          rw [choraEvalTerm_var_zero M _ x env hvar, hGv _]
          exact hmemv)

/-- Numeric form of the pairing-membership evaluation. -/
theorem origCnfPairMemF_eval_nat (M : UniverseModel.{u})
    (trPred : HigherObj M.Carrier → HigherObj M.Carrier → Prop) {d : ℕ}
    (a b G : ChoraTerm) (ha : WellScopedChoraTerm d a = true)
    (hb : WellScopedChoraTerm d b = true) (hG : WellScopedChoraTerm d G = true)
    (h : WellScopedChora d 0 (origCnfPairMemF a b G) = true)
    (x : HigherObj M.Carrier) (env : Fin d → HigherObj M.Carrier)
    (cEnv : Fin 0 → MetaClass M.Carrier) (av bv : ℕ)
    (hae : ChoraEvalTerm M a ha x env = baseObj M (M.natEmbed av))
    (hbe : ChoraEvalTerm M b hb x env = baseObj M (M.natEmbed bv)) :
    ChoraEvalWith M trPred (origCnfPairMemF a b G) h x env cEnv ↔
      higherMem M (baseObj M (M.natEmbed (Nat.pair av bv)))
        (ChoraEvalTerm M G hG x env) := by
  rw [origCnfPairMemF_eval M trPred a b G ha hb hG h x env cEnv]
  constructor
  · rintro ⟨av', bv', hae', hbe', hm⟩
    have h1 : av' = av :=
      M.natEmbed_inj (baseObj_injective M (hae'.symm.trans hae))
    have h2 : bv' = bv :=
      M.natEmbed_inj (baseObj_injective M (hbe'.symm.trans hbe))
    subst h1
    subst h2
    exact hm
  · intro hm
    exact ⟨av, bv, hae, hbe, hm⟩

/-- The semantic reading of the coded addition formula. -/
def OmegaPowAddSem (av bv cv : ℕ) : Prop :=
  ((∃ c d : ℕ, bv = Nat.pair c d + 1 ∧
      (PreCNF.decode av).lt (PreCNF.decode c) = true) ∧ cv = bv) ∨
    (¬ (∃ c d : ℕ, bv = Nat.pair c d + 1 ∧
        (PreCNF.decode av).lt (PreCNF.decode c) = true) ∧
      cv = Nat.pair av bv + 1)

/-- Semantic evaluation of the split relation. -/
theorem origCnfSplitRelF_eval (M : UniverseModel.{u})
    (trPred : HigherObj M.Carrier → HigherObj M.Carrier → Prop) {d : ℕ}
    (m v0 j0 : ChoraTerm) (hm : WellScopedChoraTerm d m = true)
    (hv : WellScopedChoraTerm d v0 = true)
    (hj : WellScopedChoraTerm d j0 = true)
    (h : WellScopedChora d 0 (origCnfSplitRelF.{u} m v0 j0) = true)
    (x : HigherObj M.Carrier) (env : Fin d → HigherObj M.Carrier)
    (cEnv : Fin 0 → MetaClass M.Carrier) (mv vv jv : ℕ)
    (hme : ChoraEvalTerm M m hm x env = baseObj M (M.natEmbed mv))
    (hve : ChoraEvalTerm M v0 hv x env = baseObj M (M.natEmbed vv))
    (hje : ChoraEvalTerm M j0 hj x env = baseObj M (M.natEmbed jv)) :
    ChoraEvalWith M trPred (origCnfSplitRelF.{u} m v0 j0) h x env cEnv ↔
      2 ≤ mv ∧ minFacSplit mv = (vv + 1, jv + 1) := by
  have h1 : WellScopedChora (d + 1) 0
      (existsF (andF (minFacSplitR.{u}.form (liftTerm 2 m) (var 1) (var 0))
        (andF (succF (liftTerm 2 v0) (var 1))
          (succF (liftTerm 2 j0) (var 0))))) = true :=
    wf_existsF_body h
  have hbody : WellScopedChora (d + 2) 0
      (andF (minFacSplitR.{u}.form (liftTerm 2 m) (var 1) (var 0))
        (andF (succF (liftTerm 2 v0) (var 1))
          (succF (liftTerm 2 j0) (var 0)))) = true :=
    wf_existsF_body h1
  have hmin := wf_andF_left hbody
  have hrest := wf_andF_right hbody
  have hs1 := wf_andF_left hrest
  have hs2 := wf_andF_right hrest
  have hlm : WellScopedChoraTerm (d + 2) (liftTerm 2 m) = true :=
    wellScoped_liftTerm 2 hm
  have hlv : WellScopedChoraTerm (d + 2) (liftTerm 2 v0) = true :=
    wellScoped_liftTerm 2 hv
  have hlj : WellScopedChoraTerm (d + 2) (liftTerm 2 j0) = true :=
    wellScoped_liftTerm 2 hj
  have hv1 : WellScopedChoraTerm (d + 2) (var 1) = true :=
    wellScoped_var (d := d + 2) (k := 1) (by omega)
  have hv0 : WellScopedChoraTerm (d + 2) (var 0) = true :=
    wellScoped_var (d := d + 2) (by omega)
  unfold origCnfSplitRelF
  rw [existsF_eval_canon M trPred _ h h1 x env cEnv]
  constructor
  · rintro ⟨y1, hy1⟩
    rw [existsF_eval_canon M trPred _ h1 hbody x
      (choraPushEnv y1 env) cEnv] at hy1
    rcases hy1 with ⟨y0, hy0⟩
    rw [andF_eval_canon M trPred _ _ hbody hmin hrest x
      (choraPushEnv y0 (choraPushEnv y1 env)) cEnv] at hy0
    rcases hy0 with ⟨hmineval, hsuccs⟩
    rw [andF_eval_canon M trPred _ _ hrest hs1 hs2 x _ cEnv] at hsuccs
    rcases hsuccs with ⟨hsucc1, hsucc2⟩
    have hvl : ChoraEvalTerm M (liftTerm 2 v0) hlv x
        (choraPushEnv y0 (choraPushEnv y1 env)) = baseObj M (M.natEmbed vv) := by
      rw [eval_lift2 M v0 hlv y0 y1 x env hv, hve]
    have hjl : ChoraEvalTerm M (liftTerm 2 j0) hlj x
        (choraPushEnv y0 (choraPushEnv y1 env)) = baseObj M (M.natEmbed jv) := by
      rw [eval_lift2 M j0 hlj y0 y1 x env hj, hje]
    have hsucc1' := (succF_eval_nat_left M trPred (liftTerm 2 v0) (var 1)
      hs1 hlv hv1 x _ cEnv vv hvl).1 hsucc1
    have hsucc2' := (succF_eval_nat_left M trPred (liftTerm 2 j0) (var 0)
      hs2 hlj hv0 x _ cEnv jv hjl).1 hsucc2
    have hy1v : y1 = baseObj M (M.natEmbed (vv + 1)) := by
      have h1e : ChoraEvalTerm M (var 1) hv1 x
          (choraPushEnv y0 (choraPushEnv y1 env)) = y1 := by
        rw [choraEvalTerm_var_succ_auto M y0 x (choraPushEnv y1 env) hv1]
        exact choraEvalTerm_var_zero M y1 x env _
      rw [← h1e]
      exact hsucc1'
    have hy0v : y0 = baseObj M (M.natEmbed (jv + 1)) := by
      have h0e : ChoraEvalTerm M (var 0) hv0 x
          (choraPushEnv y0 (choraPushEnv y1 env)) = y0 :=
        choraEvalTerm_var_zero M y0 x (choraPushEnv y1 env) hv0
      rw [← h0e]
      exact hsucc2'
    have hml : ChoraEvalTerm M (liftTerm 2 m) hlm x
        (choraPushEnv y0 (choraPushEnv y1 env)) = baseObj M (M.natEmbed mv) := by
      rw [eval_lift2 M m hlm y0 y1 x env hm, hme]
    have hv1e : ChoraEvalTerm M (var 1) hv1 x
        (choraPushEnv y0 (choraPushEnv y1 env)) = baseObj M (M.natEmbed (vv + 1)) := by
      rw [← hy1v]
      rw [choraEvalTerm_var_succ_auto M y0 x (choraPushEnv y1 env) hv1]
      exact choraEvalTerm_var_zero M y1 x env _
    have hv0e : ChoraEvalTerm M (var 0) hv0 x
        (choraPushEnv y0 (choraPushEnv y1 env)) = baseObj M (M.natEmbed (jv + 1)) := by
      rw [← hy0v]
      exact choraEvalTerm_var_zero M y0 x (choraPushEnv y1 env) hv0
    have hsem := (minFacSplitR.{u}.eval_cd M trPred (liftTerm 2 m) (var 1) (var 0)
      hlm hv1 hv0 (h := hmin) x (choraPushEnv y0 (choraPushEnv y1 env)) cEnv
      mv (vv + 1) (jv + 1) hml hv1e hv0e).1 hmineval
    have hsemKeep := hsem
    rcases hsem with ⟨p, hbody⟩
    rcases hbody with ⟨⟨hm2, hpEq⟩, hpP, hm1, hmul, hnd⟩
    refine ⟨hm2, ?_⟩
    exact (minFacSplitR_iff (m := mv) (v := vv + 1) (j := jv + 1) hm2).1 hsemKeep
  · rintro ⟨hm2, hsplit⟩
    let y1 : HigherObj M.Carrier := baseObj M (M.natEmbed (vv + 1))
    let y0 : HigherObj M.Carrier := baseObj M (M.natEmbed (jv + 1))
    refine ⟨y1, ?_⟩
    rw [existsF_eval_canon M trPred _ h1 hbody x (choraPushEnv y1 env) cEnv]
    refine ⟨y0, ?_⟩
    rw [andF_eval_canon M trPred _ _ hbody hmin hrest x
      (choraPushEnv y0 (choraPushEnv y1 env)) cEnv]
    constructor
    · have hml : ChoraEvalTerm M (liftTerm 2 m) hlm x
          (choraPushEnv y0 (choraPushEnv y1 env)) = baseObj M (M.natEmbed mv) := by
        rw [eval_lift2 M m hlm y0 y1 x env hm, hme]
      have hv1e : ChoraEvalTerm M (var 1) hv1 x
          (choraPushEnv y0 (choraPushEnv y1 env)) = baseObj M (M.natEmbed (vv + 1)) := by
        rw [choraEvalTerm_var_succ_auto M y0 x (choraPushEnv y1 env) hv1]
        exact choraEvalTerm_var_zero M y1 x env _
      have hv0e : ChoraEvalTerm M (var 0) hv0 x
          (choraPushEnv y0 (choraPushEnv y1 env)) = baseObj M (M.natEmbed (jv + 1)) :=
        choraEvalTerm_var_zero M y0 x (choraPushEnv y1 env) hv0
      have hsem : ∃ p : ℕ, (2 ≤ mv ∧ p = Nat.minFac mv) ∧
          (Nat.Prime p ∧ 1 ≤ mv ∧ p ^ (vv + 1) * (jv + 1) = mv ∧ ¬ p ∣ (jv + 1)) :=
        (minFacSplitR_iff (m := mv) (v := vv + 1) (j := jv + 1) hm2).2 hsplit
      exact (minFacSplitR.{u}.eval_cd M trPred (liftTerm 2 m) (var 1) (var 0)
        hlm hv1 hv0 (h := hmin) x (choraPushEnv y0 (choraPushEnv y1 env)) cEnv
        mv (vv + 1) (jv + 1) hml hv1e hv0e).2 hsem
    · rw [andF_eval_canon M trPred _ _ hrest hs1 hs2 x
        (choraPushEnv y0 (choraPushEnv y1 env)) cEnv]
      constructor
      · have hvl : ChoraEvalTerm M (liftTerm 2 v0) hlv x
            (choraPushEnv y0 (choraPushEnv y1 env)) = baseObj M (M.natEmbed vv) := by
          rw [eval_lift2 M v0 hlv y0 y1 x env hv, hve]
        have hv1e : ChoraEvalTerm M (var 1) hv1 x
            (choraPushEnv y0 (choraPushEnv y1 env)) = baseObj M (M.natEmbed (vv + 1)) := by
          rw [choraEvalTerm_var_succ_auto M y0 x (choraPushEnv y1 env) hv1]
          exact choraEvalTerm_var_zero M y1 x env _
        exact (succF_eval_nat_left M trPred (liftTerm 2 v0) (var 1)
          hs1 hlv hv1 x _ cEnv vv hvl).2 hv1e
      · have hjl : ChoraEvalTerm M (liftTerm 2 j0) hlj x
            (choraPushEnv y0 (choraPushEnv y1 env)) = baseObj M (M.natEmbed jv) := by
          rw [eval_lift2 M j0 hlj y0 y1 x env hj, hje]
        have hv0e : ChoraEvalTerm M (var 0) hv0 x
            (choraPushEnv y0 (choraPushEnv y1 env)) = baseObj M (M.natEmbed (jv + 1)) :=
          choraEvalTerm_var_zero M y0 x (choraPushEnv y1 env) hv0
        exact (succF_eval_nat_left M trPred (liftTerm 2 j0) (var 0)
          hs2 hlj hv0 x _ cEnv jv hjl).2 hv0e

/-- Semantic evaluation of `succ i m` followed by the split of `m`. -/
theorem origCnfSplitFromF_eval (M : UniverseModel.{u})
    (trPred : HigherObj M.Carrier → HigherObj M.Carrier → Prop) {d : ℕ}
    (i v0 j0 : ChoraTerm) (hi : WellScopedChoraTerm d i = true)
    (hv : WellScopedChoraTerm d v0 = true)
    (hj : WellScopedChoraTerm d j0 = true)
    (h : WellScopedChora d 0 (origCnfSplitFromF.{u} i v0 j0) = true)
    (x : HigherObj M.Carrier) (env : Fin d → HigherObj M.Carrier)
    (cEnv : Fin 0 → MetaClass M.Carrier) (iv vv jv : ℕ)
    (hie : ChoraEvalTerm M i hi x env = baseObj M (M.natEmbed iv))
    (hve : ChoraEvalTerm M v0 hv x env = baseObj M (M.natEmbed vv))
    (hje : ChoraEvalTerm M j0 hj x env = baseObj M (M.natEmbed jv)) :
    ChoraEvalWith M trPred (origCnfSplitFromF.{u} i v0 j0) h x env cEnv ↔
      2 ≤ iv + 1 ∧ minFacSplit (iv + 1) = (vv + 1, jv + 1) := by
  have h1 : WellScopedChora (d + 1) 0
      (andF (succF (liftTerm 1 i) (var 0))
        (origCnfSplitRelF.{u} (var 0) (liftTerm 1 v0) (liftTerm 1 j0))) = true :=
    wf_existsF_body h
  have hsucc := wf_andF_left h1
  have hrel := wf_andF_right h1
  have hli : WellScopedChoraTerm (d + 1) (liftTerm 1 i) = true :=
    wellScoped_liftTerm 1 hi
  have hvar : WellScopedChoraTerm (d + 1) (var 0) = true :=
    wellScoped_var (d := d + 1) (by omega)
  have hlv : WellScopedChoraTerm (d + 1) (liftTerm 1 v0) = true :=
    wellScoped_liftTerm 1 hv
  have hlj : WellScopedChoraTerm (d + 1) (liftTerm 1 j0) = true :=
    wellScoped_liftTerm 1 hj
  unfold origCnfSplitFromF
  rw [existsF_eval_canon M trPred _ h h1 x env cEnv]
  constructor
  · rintro ⟨y, hy⟩
    rw [andF_eval_canon M trPred _ _ h1 hsucc hrel x
      (choraPushEnv y env) cEnv] at hy
    rcases hy with ⟨hse, hre⟩
    have hlie : ChoraEvalTerm M (liftTerm 1 i) hli x (choraPushEnv y env) =
        baseObj M (M.natEmbed iv) := by
      rw [eval_lift1 M i hli y x env hi, hie]
    have hse' := (succF_eval_nat_left M trPred (liftTerm 1 i) (var 0)
      hsucc hli hvar x (choraPushEnv y env) cEnv iv hlie).1 hse
    have hyv : y = baseObj M (M.natEmbed (iv + 1)) := by
      rw [← choraEvalTerm_var_zero M y x env hvar]
      exact hse'
    have hrel' := (origCnfSplitRelF_eval M trPred (var 0) (liftTerm 1 v0) (liftTerm 1 j0)
      hvar hlv hlj hrel x (choraPushEnv y env) cEnv (iv + 1) vv jv ?_ ?_ ?_).1 hre
    · exact hrel'
    · rw [← hyv]
      exact choraEvalTerm_var_zero M y x env hvar
    · rw [eval_lift1 M v0 hlv y x env hv, hve]
    · rw [eval_lift1 M j0 hlj y x env hj, hje]
  · rintro ⟨h2le, hsplit⟩
    refine ⟨baseObj M (M.natEmbed (iv + 1)), ?_⟩
    rw [andF_eval_canon M trPred _ _ h1 hsucc hrel x _ cEnv]
    have hlie : ChoraEvalTerm M (liftTerm 1 i) hli x
        (choraPushEnv (baseObj M (M.natEmbed (iv + 1))) env) =
        baseObj M (M.natEmbed iv) := by
      rw [eval_lift1 M i hli _ x env hi, hie]
    have hv0e : ChoraEvalTerm M (var 0) hvar x
        (choraPushEnv (baseObj M (M.natEmbed (iv + 1))) env) =
        baseObj M (M.natEmbed (iv + 1)) :=
      choraEvalTerm_var_zero M _ x env hvar
    constructor
    · exact (succF_eval_nat_left M trPred (liftTerm 1 i) (var 0)
        hsucc hli hvar x _ cEnv iv hlie).2 hv0e
    · refine (origCnfSplitRelF_eval M trPred (var 0) (liftTerm 1 v0) (liftTerm 1 j0)
        hvar hlv hlj hrel x _ cEnv (iv + 1) vv jv ?_ ?_ ?_).2 ⟨h2le, hsplit⟩
      · exact hv0e
      · rw [eval_lift1 M v0 hlv _ x env hv, hve]
      · rw [eval_lift1 M j0 hlj _ x env hj, hje]

/-- Semantic evaluation of the two recursive children. -/
theorem origCnfChildrenF_eval (M : UniverseModel.{u})
    (trPred : HigherObj M.Carrier → HigherObj M.Carrier → Prop) {d : ℕ}
    (v0 j0 c G : ChoraTerm) (hv : WellScopedChoraTerm d v0 = true)
    (hj : WellScopedChoraTerm d j0 = true) (hc : WellScopedChoraTerm d c = true)
    (hG : WellScopedChoraTerm d G = true)
    (h : WellScopedChora d 0 (origCnfChildrenF v0 j0 c G) = true)
    (x : HigherObj M.Carrier) (env : Fin d → HigherObj M.Carrier)
    (cEnv : Fin 0 → MetaClass M.Carrier) (vv jv cv : ℕ)
    (hve : ChoraEvalTerm M v0 hv x env = baseObj M (M.natEmbed vv))
    (hje : ChoraEvalTerm M j0 hj x env = baseObj M (M.natEmbed jv))
    (hce : ChoraEvalTerm M c hc x env = baseObj M (M.natEmbed cv)) :
    ChoraEvalWith M trPred (origCnfChildrenF v0 j0 c G) h x env cEnv ↔
      ∃ av bv : ℕ,
        higherMem M (baseObj M (M.natEmbed (Nat.pair vv av)))
          (ChoraEvalTerm M G hG x env) ∧
        higherMem M (baseObj M (M.natEmbed (Nat.pair jv bv)))
          (ChoraEvalTerm M G hG x env) ∧
        OmegaPowAddSem av bv cv := by
  have h1 : WellScopedChora (d + 1) 0
      (existsF (andF
        (origCnfPairMemF (liftTerm 2 v0) (var 1) (liftTerm 2 G))
        (andF (origCnfPairMemF (liftTerm 2 j0) (var 0) (liftTerm 2 G))
          (omegaPowAddCodeF (var 1) (var 0) (liftTerm 2 c))))) = true :=
    wf_existsF_body h
  have h2 : WellScopedChora (d + 2) 0
      (andF
        (origCnfPairMemF (liftTerm 2 v0) (var 1) (liftTerm 2 G))
        (andF (origCnfPairMemF (liftTerm 2 j0) (var 0) (liftTerm 2 G))
          (omegaPowAddCodeF (var 1) (var 0) (liftTerm 2 c)))) = true :=
    wf_existsF_body h1
  have hp1 := wf_andF_left h2
  have hrest := wf_andF_right h2
  have hp2 := wf_andF_left hrest
  have homega := wf_andF_right hrest
  have hv2 : WellScopedChoraTerm (d + 2) (liftTerm 2 v0) = true :=
    wellScoped_liftTerm 2 hv
  have hj2 : WellScopedChoraTerm (d + 2) (liftTerm 2 j0) = true :=
    wellScoped_liftTerm 2 hj
  have hc2 : WellScopedChoraTerm (d + 2) (liftTerm 2 c) = true :=
    wellScoped_liftTerm 2 hc
  have hG2 : WellScopedChoraTerm (d + 2) (liftTerm 2 G) = true :=
    wellScoped_liftTerm 2 hG
  have hv1 : WellScopedChoraTerm (d + 2) (var 1) = true :=
    wellScoped_var (d := d + 2) (k := 1) (by omega)
  have hv0 : WellScopedChoraTerm (d + 2) (var 0) = true :=
    wellScoped_var (d := d + 2) (by omega)
  unfold origCnfChildrenF
  rw [existsF_eval_canon M trPred _ h h1 x env cEnv]
  constructor
  · rintro ⟨y1, hy1⟩
    rw [existsF_eval_canon M trPred _ h1 h2 x (choraPushEnv y1 env) cEnv] at hy1
    rcases hy1 with ⟨y0, hy0⟩
    rw [andF_eval_canon M trPred _ _ h2 hp1 hrest x
      (choraPushEnv y0 (choraPushEnv y1 env)) cEnv] at hy0
    rcases hy0 with ⟨he1, hrestE⟩
    rw [andF_eval_canon M trPred _ _ hrest hp2 homega x _ cEnv] at hrestE
    rcases hrestE with ⟨he2, homegaE⟩
    rcases (origCnfPairMemF_eval M trPred (liftTerm 2 v0) (var 1) (liftTerm 2 G)
      hv2 hv1 hG2 hp1 x (choraPushEnv y0 (choraPushEnv y1 env)) cEnv).1 he1 with
      ⟨a1, av, ha1, hav, hmem1⟩
    rcases (origCnfPairMemF_eval M trPred (liftTerm 2 j0) (var 0) (liftTerm 2 G)
      hj2 hv0 hG2 hp2 x (choraPushEnv y0 (choraPushEnv y1 env)) cEnv).1 he2 with
      ⟨a2, bv, ha2, hbv, hmem2⟩
    have hv0lift : ChoraEvalTerm M (liftTerm 2 v0) hv2 x
        (choraPushEnv y0 (choraPushEnv y1 env)) = baseObj M (M.natEmbed vv) := by
      rw [eval_lift2 M v0 hv2 y0 y1 x env hv, hve]
    have hj0lift : ChoraEvalTerm M (liftTerm 2 j0) hj2 x
        (choraPushEnv y0 (choraPushEnv y1 env)) = baseObj M (M.natEmbed jv) := by
      rw [eval_lift2 M j0 hj2 y0 y1 x env hj, hje]
    have ha1v : a1 = vv := M.natEmbed_inj (baseObj_injective M (ha1.symm.trans hv0lift))
    have ha2v : a2 = jv := M.natEmbed_inj (baseObj_injective M (ha2.symm.trans hj0lift))
    subst ha1v
    subst ha2v
    have hcl : ChoraEvalTerm M (liftTerm 2 c) hc2 x
        (choraPushEnv y0 (choraPushEnv y1 env)) = baseObj M (M.natEmbed cv) := by
      rw [eval_lift2 M c hc2 y0 y1 x env hc, hce]
    have hvar1e : ChoraEvalTerm M (var 1) hv1 x
        (choraPushEnv y0 (choraPushEnv y1 env)) = y1 := by
      rw [choraEvalTerm_var_succ_auto M y0 x (choraPushEnv y1 env) hv1]
      exact choraEvalTerm_var_zero M y1 x env _
    have hvar0e : ChoraEvalTerm M (var 0) hv0 x
        (choraPushEnv y0 (choraPushEnv y1 env)) = y0 :=
      choraEvalTerm_var_zero M y0 x (choraPushEnv y1 env) hv0
    rcases (omegaPowAddCodeF_eval M trPred (var 1) (var 0) (liftTerm 2 c)
      hv1 hv0 hc2 homega x (choraPushEnv y0 (choraPushEnv y1 env)) cEnv).1 homegaE with
      ⟨a3, b3, r3, ha3, hb3, hc3, hsem⟩
    have ha3v : a3 = av :=
      M.natEmbed_inj (baseObj_injective M (ha3.symm.trans (by rw [hvar1e]; exact hav)))
    have hb3v : b3 = bv :=
      M.natEmbed_inj (baseObj_injective M (hb3.symm.trans (by rw [hvar0e]; exact hbv)))
    have hc3v : r3 = cv :=
      M.natEmbed_inj (baseObj_injective M (hc3.symm.trans hcl))
    rw [ha3v, hb3v, hc3v] at hsem
    rw [eval_lift2 M G hG2 y0 y1 x env hG] at hmem1 hmem2
    exact ⟨av, bv, hmem1, hmem2, hsem⟩
  · rintro ⟨av, bv, hmem1, hmem2, hsem⟩
    let y1 : HigherObj M.Carrier := baseObj M (M.natEmbed av)
    let y0 : HigherObj M.Carrier := baseObj M (M.natEmbed bv)
    refine ⟨y1, ?_⟩
    rw [existsF_eval_canon M trPred _ h1 h2 x (choraPushEnv y1 env) cEnv]
    refine ⟨y0, ?_⟩
    rw [andF_eval_canon M trPred _ _ h2 hp1 hrest x
      (choraPushEnv y0 (choraPushEnv y1 env)) cEnv]
    constructor
    · refine (origCnfPairMemF_eval M trPred (liftTerm 2 v0) (var 1) (liftTerm 2 G)
        hv2 hv1 hG2 hp1 x _ cEnv).2 ⟨vv, av, ?_, ?_, ?_⟩
      · rw [eval_lift2 M v0 hv2 y0 y1 x env hv, hve]
      · rw [choraEvalTerm_var_succ_auto M y0 x (choraPushEnv y1 env) hv1]
        exact choraEvalTerm_var_zero M y1 x env _
      · rw [eval_lift2 M G hG2 y0 y1 x env hG]
        exact hmem1
    · rw [andF_eval_canon M trPred _ _ hrest hp2 homega x _ cEnv]
      constructor
      · refine (origCnfPairMemF_eval M trPred (liftTerm 2 j0) (var 0) (liftTerm 2 G)
          hj2 hv0 hG2 hp2 x _ cEnv).2 ⟨jv, bv, ?_, ?_, ?_⟩
        · rw [eval_lift2 M j0 hj2 y0 y1 x env hj, hje]
        · exact choraEvalTerm_var_zero M y0 x (choraPushEnv y1 env) hv0
        · rw [eval_lift2 M G hG2 y0 y1 x env hG]
          exact hmem2
      · refine (omegaPowAddCodeF_eval M trPred (var 1) (var 0) (liftTerm 2 c)
          hv1 hv0 hc2 homega x _ cEnv).2 ⟨av, bv, cv, ?_, ?_, ?_, hsem⟩
        · rw [choraEvalTerm_var_succ_auto M y0 x (choraPushEnv y1 env) hv1]
          exact choraEvalTerm_var_zero M y1 x env _
        · exact choraEvalTerm_var_zero M y0 x (choraPushEnv y1 env) hv0
        · rw [eval_lift2 M c hc2 y0 y1 x env hc, hce]
