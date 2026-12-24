/-
Copyright (c) 2026 Project Chora. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Project Chora
-/
module

public import Chora.BinNatDef
public import Chora.ChoraAstLenDef
public import Chora.ChoraEngine

/-!
# The strict truth-jump formula

This module formalises the four-part Chora formula which, above the fixed
threshold `10 ^ 10`, names the next level of the Chora hierarchy.  The proof
uses the compactness presentation of `ChoraHier`: every candidate below the
code bound lies below the next step, and the predecessor of the step is zero
or itself a candidate.
-/

set_option linter.style.longLine false
set_option linter.unusedSimpArgs false
set_option linter.style.multiGoal false
@[expose] public section

universe u

/-- The truth predicate of the preceding external level, phrased internally. -/
def levelTrPred (M : UniverseModel.{u}) (m : ℕ) :
    HigherObj M.Carrier → HigherObj M.Carrier → Prop :=
  fun x y => ∃ ψ : ChoraFormula, ∃ hws : UnaryClosed ψ = true,
    x = baseObj M (M.natEmbed (astNat ψ)) ∧
      ChoraEval M m ψ hws y Fin.elim0 Fin.elim0

/-- Successor-level evaluation is evaluation with the preceding-level truth predicate. -/
theorem choraEval_succ_eq_evalWith (M : UniverseModel.{u}) (m : ℕ)
    {d cd : ℕ} (φ : ChoraFormula) (h : WellScopedChora d cd φ = true)
    (a : HigherObj M.Carrier) (env : Fin d → HigherObj M.Carrier)
    (cEnv : Fin cd → MetaClass M.Carrier) :
    ChoraEval M (m + 1) φ h a env cEnv ↔
      ChoraEvalWith M (levelTrPred M m) φ h a env cEnv := Iff.rfl

/-- At the canonical code of a formula, the internal truth predicate is the
formula's truth at the preceding level. -/
theorem levelTrPred_astNat_iff (M : UniverseModel.{u}) (m : ℕ)
    (ψ : ChoraFormula) (hws : UnaryClosed ψ = true)
    (y : HigherObj M.Carrier) :
    levelTrPred M m (baseObj M (M.natEmbed (astNat ψ))) y ↔
      ChoraEval M m ψ hws y Fin.elim0 Fin.elim0 := by
  constructor
  · rintro ⟨ψ', hws', hx, hy⟩
    have hbase := hx.symm
    have heq := M.natEmbed_inj (baseObj_injective M hbase)
    have hψ : ψ' = ψ := astNat_injective heq
    cases hψ
    exact (choraEval_proof_irrel M m ψ hws' hws y Fin.elim0 Fin.elim0).1 hy
  · intro h
    exact ⟨ψ, hws, rfl, h⟩

/-- The formula saying that the closed formula coded by `c` names `k` at level `m`. -/
def choraNameAtTrF (c k : ChoraTerm) : ChoraFormula :=
  andF (stdNatF c) (andF (stdNatF k)
    (forallF (iffF (.tr (liftTerm 1 c) (var 0))
                   (.e (var 0) (liftTerm 1 k)))))

theorem choraNameAtTrF_wellScoped {d : ℕ} {c k : ChoraTerm}
    (hc : WellScopedChoraTerm d c = true)
    (hk : WellScopedChoraTerm d k = true) :
    WellScopedChora d 0 (choraNameAtTrF c k) = true := by
  unfold choraNameAtTrF
  apply andF_wellScoped
  · exact stdNatF_wellScoped hc
  apply andF_wellScoped
  · exact stdNatF_wellScoped hk
  apply forallF_wellScoped
  apply iffF_wellScoped
  · simp only [WellScopedChora, Bool.and_eq_true]
    exact ⟨wellScoped_liftTerm 1 hc,
      wellScoped_var (d := d + 1) (by omega)⟩
  · simp only [WellScopedChora, Bool.and_eq_true]
    exact ⟨wellScoped_var (d := d + 1) (by omega),
      wellScoped_liftTerm 1 hk⟩

theorem choraNameAtTrF_len_le (c k : ChoraTerm) :
    (choraNameAtTrF c k).len ≤
      100 * ((encodeChoraTerm c).length + (encodeChoraTerm k).length) + 5000 := by
  have hstdc := stdNatF_len_le c
  have hstdk := stdNatF_len_le k
  have hlc := liftTerm_len_le 1 c
  have hlk := liftTerm_len_le 1 k
  have hv := var_len 0
  have htrlen : (ChoraFormula.tr (liftTerm 1 c) (var 0)).len =
      (encodeChoraTerm (liftTerm 1 c)).length +
        (encodeChoraTerm (var 0)).length + 1 := by
    simp [ChoraFormula.len, ChoraFormula.encode]
  have helen : (ChoraFormula.e (var 0) (liftTerm 1 k)).len =
      (encodeChoraTerm (var 0)).length +
        (encodeChoraTerm (liftTerm 1 k)).length + 1 :=
    eqF_len (var 0) (liftTerm 1 k)
  unfold choraNameAtTrF
  simp only [andF_len, forallF_len, iffF_len, htrlen, helen]
  omega

/-- Exact meaning of `choraNameAtTrF` at the canonical code of a closed formula. -/
theorem choraNameAtTrF_eval_ast (M : UniverseModel.{u}) (m : ℕ)
    {d : ℕ} (c k : ChoraTerm)
    (hc : WellScopedChoraTerm d c = true)
    (hk : WellScopedChoraTerm d k = true)
    (h : WellScopedChora d 0 (choraNameAtTrF c k) = true)
    (a : HigherObj M.Carrier) (env : Fin d → HigherObj M.Carrier)
    (cEnv : Fin 0 → MetaClass M.Carrier)
    (ψ : ChoraFormula) (hws : UnaryClosed ψ = true) (kv : ℕ)
    (hcEval : ChoraEvalTerm M c hc a env =
      baseObj M (M.natEmbed (astNat ψ)))
    (hkEval : ChoraEvalTerm M k hk a env =
      baseObj M (M.natEmbed kv)) :
    ChoraEvalWith M (levelTrPred M m) (choraNameAtTrF c k) h a env cEnv ↔
      ChoraName M m ψ kv := by
  let tr := levelTrPred M m
  let φ : ChoraFormula := .tr (liftTerm 1 c) (var 0)
  let ψf : ChoraFormula := .e (var 0) (liftTerm 1 k)
  have hφws : WellScopedChora (d + 1) 0 φ = true := by
    simp only [φ, WellScopedChora, Bool.and_eq_true]
    exact ⟨wellScoped_liftTerm 1 hc,
      wellScoped_var (d := d + 1) (by omega)⟩
  have hψws : WellScopedChora (d + 1) 0 ψf = true := by
    simp only [ψf, WellScopedChora, Bool.and_eq_true]
    exact ⟨wellScoped_var (d := d + 1) (by omega),
      wellScoped_liftTerm 1 hk⟩
  have hExp := h
  unfold choraNameAtTrF at hExp
  have hStdC := wf_andF_left hExp
  have hRest := wf_andF_right hExp
  have hStdK := wf_andF_left hRest
  have hForall := wf_andF_right hRest
  have hBody := wf_forallF_body hForall
  rw [choraEvalWith_proof_irrel M tr (choraNameAtTrF c k) h hExp a env cEnv]
  unfold choraNameAtTrF
  rw [andF_eval_canonical M tr (stdNatF c) _ (h := hExp) hStdC hRest a env cEnv]
  rw [andF_eval_canonical M tr (stdNatF k) _ (h := hRest) hStdK hForall a env cEnv]
  rw [forallF_eval_canon M tr _ hForall hBody a env cEnv]
  have hCtrue : ChoraEvalWith M tr (stdNatF c) hStdC a env cEnv :=
    (stdNatF_eval M tr c hStdC hc a env cEnv).2 ⟨astNat ψ, hcEval⟩
  have hKtrue : ChoraEvalWith M tr (stdNatF k) hStdK a env cEnv :=
    (stdNatF_eval M tr k hStdK hk a env cEnv).2 ⟨kv, hkEval⟩
  simp only [hCtrue, hKtrue, true_and]
  have hIff (y : HigherObj M.Carrier) :
      ChoraEvalWith M tr (iffF φ ψf) hBody a
          (choraPushEnv y env) cEnv ↔
        (ChoraEvalWith M tr φ hφws a (choraPushEnv y env) cEnv ↔
          ChoraEvalWith M tr ψf hψws a (choraPushEnv y env) cEnv) := by
    exact (iffF_eval M tr φ ψf hBody a (choraPushEnv y env) cEnv).trans
      (iff_congr
        (choraEvalWith_proof_irrel M tr φ _ hφws a (choraPushEnv y env) cEnv)
        (choraEvalWith_proof_irrel M tr ψf _ hψws a (choraPushEnv y env) cEnv))
  have hTrEval (y : HigherObj M.Carrier) :
      ChoraEvalWith M tr φ hφws a (choraPushEnv y env) cEnv ↔
        ChoraEval M m ψ hws y Fin.elim0 Fin.elim0 := by
    simp only [φ, ChoraEvalWith]
    have h1 : ChoraEvalTerm M (liftTerm 1 c) (wellScoped_liftTerm 1 hc)
        a (choraPushEnv y env) = baseObj M (M.natEmbed (astNat ψ)) := by
      simp only [choraEvalTerm_liftTerm_succ, choraEvalTerm_liftTerm_zero_auto,
        choraEvalTerm_proof_irrel M d c _ hc, hcEval]
    have h2 : ChoraEvalTerm M (var 0) (wellScoped_var (d := d + 1) (by omega))
        a (choraPushEnv y env) = y := by
      simp only [choraEvalTerm_var_zero]
    simp only [choraEvalTerm_proof_irrel M (d + 1) (liftTerm 1 c) _ _,
      choraEvalTerm_proof_irrel M (d + 1) (var 0) _ _, h1, h2]
    exact levelTrPred_astNat_iff M m ψ hws y
  have hEqEval (y : HigherObj M.Carrier) :
      ChoraEvalWith M tr ψf hψws a (choraPushEnv y env) cEnv ↔
        y = baseObj M (M.natEmbed kv) := by
    simp only [ψf, ChoraEvalWith]
    have h1 : ChoraEvalTerm M (var 0) (wellScoped_var (d := d + 1) (by omega))
        a (choraPushEnv y env) = y := by
      simp only [choraEvalTerm_var_zero]
    have h2 : ChoraEvalTerm M (liftTerm 1 k) (wellScoped_liftTerm 1 hk)
        a (choraPushEnv y env) = baseObj M (M.natEmbed kv) := by
      simp only [choraEvalTerm_liftTerm_succ, choraEvalTerm_liftTerm_zero_auto,
        choraEvalTerm_proof_irrel M d k _ hk, hkEval]
    simp only [choraEvalTerm_proof_irrel M (d + 1) (var 0) _ _,
      choraEvalTerm_proof_irrel M (d + 1) (liftTerm 1 k) _ _, h1, h2]
  constructor
  · intro hAll
    refine ⟨hws, fun y => ?_⟩
    have hy := (hIff y).1 (hAll y)
    exact (hTrEval y).symm.trans (hy.trans (hEqEval y))
  · rintro ⟨hws', H⟩
    intro y
    have hAB : ChoraEval M m ψ hws y Fin.elim0 Fin.elim0 ↔
        y = baseObj M (M.natEmbed kv) :=
      (choraEval_proof_irrel M m ψ hws' hws y Fin.elim0 Fin.elim0).trans (H y)
    exact (hIff y).2 ((hTrEval y).trans (hAB.trans (hEqEval y).symm))

/-- The formula saying that the term `k` is a candidate for the code bound `n`. -/
def choraCandAtTrF (n k : ChoraTerm) : ChoraFormula :=
  andF (stdNatF n) (andF (stdNatF k)
    (existsF (andF (choraClosedLenLeF (var 0) (liftTerm 1 n))
                   (choraNameAtTrF (var 0) (liftTerm 1 k)))))

theorem choraCandAtTrF_wellScoped {d : ℕ} {n k : ChoraTerm}
    (hn : WellScopedChoraTerm d n = true)
    (hk : WellScopedChoraTerm d k = true) :
    WellScopedChora d 0 (choraCandAtTrF n k) = true := by
  unfold choraCandAtTrF
  apply andF_wellScoped
  · exact stdNatF_wellScoped hn
  apply andF_wellScoped
  · exact stdNatF_wellScoped hk
  apply existsF_wellScoped
  apply andF_wellScoped
  · exact choraClosedLenLeF_wellScoped
      (wellScoped_var (d := d + 1) (by omega))
      (wellScoped_liftTerm 1 hn)
  · exact choraNameAtTrF_wellScoped
      (wellScoped_var (d := d + 1) (by omega))
      (wellScoped_liftTerm 1 hk)

theorem choraCandAtTrF_len_le {n k : ChoraTerm}
    (hn : (encodeChoraTerm n).length ≤ 9)
    (hk : (encodeChoraTerm k).length ≤ 9) :
    (choraCandAtTrF n k).len ≤ 10 ^ 9 + 10 ^ 7 := by
  have hv := var_len 0
  have hln := liftTerm_len_le 1 n
  have hlk := liftTerm_len_le 1 k
  have hbudget : (choraClosedLenLeF (var 0) (liftTerm 1 n)).len ≤ 10 ^ 9 :=
    choraClosedLenLeF_len_le_budget
      (c := var 0) (n := liftTerm 1 n) (by rw [hv]; omega) (by omega)
  have hname := choraNameAtTrF_len_le (var 0) (liftTerm 1 k)
  have hstdn := stdNatF_len_le n
  have hstdk := stdNatF_len_le k
  have hp9 : (10 : ℕ) ^ 9 = 1000000000 := by norm_num
  have hp7 : (10 : ℕ) ^ 7 = 10000000 := by norm_num
  rw [hp9] at hbudget ⊢
  rw [hp7]
  unfold choraCandAtTrF
  simp only [andF_len, existsF_len]
  omega

/-- Exact candidate semantics at the preceding truth level. -/
theorem choraCandAtTrF_eval_nat (M : UniverseModel.{u}) (m : ℕ)
    {d : ℕ} (n k : ChoraTerm)
    (hn : WellScopedChoraTerm d n = true)
    (hk : WellScopedChoraTerm d k = true)
    (h : WellScopedChora d 0 (choraCandAtTrF n k) = true)
    (a : HigherObj M.Carrier) (env : Fin d → HigherObj M.Carrier)
    (cEnv : Fin 0 → MetaClass M.Carrier) (nv kv : ℕ)
    (hnv : ChoraEvalTerm M n hn a env = baseObj M (M.natEmbed nv))
    (hkv : ChoraEvalTerm M k hk a env = baseObj M (M.natEmbed kv)) :
    ChoraEvalWith M (levelTrPred M m) (choraCandAtTrF n k) h a env cEnv ↔
      kv ∈ ChoraCandidates M m nv := by
  let tr := levelTrPred M m
  have hExp := h
  unfold choraCandAtTrF at hExp
  have hStdN := wf_andF_left hExp
  have hRest := wf_andF_right hExp
  have hStdK := wf_andF_left hRest
  have hExists := wf_andF_right hRest
  have hBody := wf_existsF_body hExists
  have hClosed := wf_andF_left hBody
  have hName := wf_andF_right hBody
  have hv0 : WellScopedChoraTerm (d + 1) (var 0) = true :=
    wellScoped_var (d := d + 1) (by omega)
  have hLn : WellScopedChoraTerm (d + 1) (liftTerm 1 n) = true :=
    wellScoped_liftTerm 1 hn
  have hLk : WellScopedChoraTerm (d + 1) (liftTerm 1 k) = true :=
    wellScoped_liftTerm 1 hk
  rw [choraEvalWith_proof_irrel M tr (choraCandAtTrF n k) h hExp a env cEnv]
  unfold choraCandAtTrF
  rw [andF_eval_canonical M tr (stdNatF n) _ (h := hExp) hStdN hRest a env cEnv]
  rw [andF_eval_canonical M tr (stdNatF k) _ (h := hRest) hStdK hExists a env cEnv]
  rw [existsF_eval_canon M tr _ hExists hBody a env cEnv]
  have hNtrue : ChoraEvalWith M tr (stdNatF n) hStdN a env cEnv :=
    (stdNatF_eval M tr n hStdN hn a env cEnv).2 ⟨nv, hnv⟩
  have hKtrue : ChoraEvalWith M tr (stdNatF k) hStdK a env cEnv :=
    (stdNatF_eval M tr k hStdK hk a env cEnv).2 ⟨kv, hkv⟩
  simp only [hNtrue, hKtrue, true_and]
  have hNLift : ChoraEvalTerm M (liftTerm 1 n) hLn a
      (choraPushEnv (baseObj M (M.natEmbed 0)) env) =
        baseObj M (M.natEmbed nv) := by
    simp only [choraEvalTerm_liftTerm_succ, choraEvalTerm_liftTerm_zero_auto,
      choraEvalTerm_proof_irrel M d n _ hn, hnv]
  have hKLift : ChoraEvalTerm M (liftTerm 1 k) hLk a
      (choraPushEnv (baseObj M (M.natEmbed 0)) env) =
        baseObj M (M.natEmbed kv) := by
    simp only [choraEvalTerm_liftTerm_succ, choraEvalTerm_liftTerm_zero_auto,
      choraEvalTerm_proof_irrel M d k _ hk, hkv]
  have hBodyEval (y : HigherObj M.Carrier) :
      ChoraEvalWith M tr
        (andF (choraClosedLenLeF (var 0) (liftTerm 1 n))
          (choraNameAtTrF (var 0) (liftTerm 1 k))) hBody
        a (choraPushEnv y env) cEnv ↔
        ∃ φ : ChoraFormula,
          y = baseObj M (M.natEmbed (astNat φ)) ∧
            UnaryClosed φ = true ∧ φ.len ≤ nv ∧
            ChoraName M m φ kv := by
    rw [andF_eval_canonical M tr _ _ (h := hBody) hClosed hName
      a (choraPushEnv y env) cEnv]
    constructor
    · rintro ⟨hCE, hNE⟩
      rcases (choraClosedLenLeF_eval M tr (var 0) (liftTerm 1 n)
          hv0 hLn hClosed a (choraPushEnv y env) cEnv).1 hCE with
        ⟨cv, nv', hcv, hnv', φ, hwsφ, hcast, hlen⟩
      have hvEval : ChoraEvalTerm M (var 0) hv0 a (choraPushEnv y env) = y := by
        simp only [choraEvalTerm_var_zero]
      simp only [hvEval] at hcv
      have hNLift' : ChoraEvalTerm M (liftTerm 1 n) hLn a
          (choraPushEnv y env) = baseObj M (M.natEmbed nv) := by
        simp only [choraEvalTerm_liftTerm_succ, choraEvalTerm_liftTerm_zero_auto,
          choraEvalTerm_proof_irrel M d n _ hn, hnv]
      have hnvEq : nv' = nv :=
        M.natEmbed_inj (baseObj_injective M (hnv'.symm.trans hNLift'))
      have hyφ : y = baseObj M (M.natEmbed (astNat φ)) := by
        rw [hcv, hcast]
      have hKLift' : ChoraEvalTerm M (liftTerm 1 k) hLk a
          (choraPushEnv y env) = baseObj M (M.natEmbed kv) := by
        simp only [choraEvalTerm_liftTerm_succ, choraEvalTerm_liftTerm_zero_auto,
          choraEvalTerm_proof_irrel M d k _ hk, hkv]
      have hNE' := (choraNameAtTrF_eval_ast M m (var 0) (liftTerm 1 k)
        hv0 hLk hName a (choraPushEnv y env) cEnv φ hwsφ kv
        (by rw [hvEval, hyφ]) hKLift').1 hNE
      refine ⟨φ, hyφ, hwsφ, ?_, hNE'⟩
      simpa only [hnvEq] using hlen
    · rintro ⟨φ, hyφ, hwsφ, hlen, hNameφ⟩
      constructor
      · apply (choraClosedLenLeF_eval M tr (var 0) (liftTerm 1 n)
          hv0 hLn hClosed a (choraPushEnv y env) cEnv).2
        have hvEval : ChoraEvalTerm M (var 0) hv0 a (choraPushEnv y env) = y := by
          simp only [choraEvalTerm_var_zero]
        have hvNat : ChoraEvalTerm M (var 0) hv0 a (choraPushEnv y env) =
            baseObj M (M.natEmbed (astNat φ)) := by
          rw [hvEval, hyφ]
        have hNLift' : ChoraEvalTerm M (liftTerm 1 n) hLn a
            (choraPushEnv y env) = baseObj M (M.natEmbed nv) := by
          simp only [choraEvalTerm_liftTerm_succ, choraEvalTerm_liftTerm_zero_auto,
            choraEvalTerm_proof_irrel M d n _ hn, hnv]
        exact ⟨astNat φ, nv, hvNat, hNLift', φ, hwsφ, rfl, hlen⟩
      · have hKLift' : ChoraEvalTerm M (liftTerm 1 k) hLk a
            (choraPushEnv y env) = baseObj M (M.natEmbed kv) := by
          simp only [choraEvalTerm_liftTerm_succ, choraEvalTerm_liftTerm_zero_auto,
            choraEvalTerm_proof_irrel M d k _ hk, hkv]
        have hvEval : ChoraEvalTerm M (var 0) hv0 a (choraPushEnv y env) = y := by
          simp only [choraEvalTerm_var_zero]
        have hvNat : ChoraEvalTerm M (var 0) hv0 a (choraPushEnv y env) =
            baseObj M (M.natEmbed (astNat φ)) := by
          rw [hvEval, hyφ]
        exact (choraNameAtTrF_eval_ast M m (var 0) (liftTerm 1 k)
          hv0 hLk hName a (choraPushEnv y env) cEnv φ hwsφ kv
          hvNat hKLift').2 hNameφ
  constructor
  · rintro ⟨y, hy⟩
    rcases (hBodyEval y).1 hy with ⟨φ, hyφ, hwsφ, hlen, hNameφ⟩
    exact ⟨φ, hlen, hNameφ⟩
  · rintro ⟨φ, hlen, hNameφ⟩
    rcases hNameφ with ⟨hwsφ, hNameφ⟩
    refine ⟨baseObj M (M.natEmbed (astNat φ)), ?_⟩
    exact (hBodyEval _).2 ⟨φ, rfl, hwsφ, hlen, ⟨hwsφ, hNameφ⟩⟩

/-- The upper-bound clause: every candidate below `n` is strictly below `r`. -/
def choraHierUpperTrF (n r : ChoraTerm) : ChoraFormula :=
  forallF (impF (andF (stdNatF (var 0))
      (choraCandAtTrF (liftTerm 1 n) (var 0)))
    (natLtF (var 0) (liftTerm 1 r)))

theorem choraHierUpperTrF_wellScoped {d : ℕ} {n r : ChoraTerm}
    (hn : WellScopedChoraTerm d n = true)
    (hr : WellScopedChoraTerm d r = true) :
    WellScopedChora d 0 (choraHierUpperTrF n r) = true := by
  unfold choraHierUpperTrF
  apply forallF_wellScoped
  apply impF_wellScoped
  · apply andF_wellScoped
    · exact stdNatF_wellScoped (wellScoped_var (d := d + 1) (by omega))
    · exact choraCandAtTrF_wellScoped
        (wellScoped_liftTerm 1 hn)
        (wellScoped_var (d := d + 1) (by omega))
  · exact natLtF_wellScoped
      (wellScoped_var (d := d + 1) (by omega))
      (wellScoped_liftTerm 1 hr)

theorem choraHierUpperTrF_len_le (n r : ChoraTerm)
    (hn : (encodeChoraTerm (liftTerm 1 n)).length ≤ 9) :
    (choraHierUpperTrF n r).len ≤
      10 ^ 9 + 10 ^ 7 + 100 * (encodeChoraTerm (liftTerm 1 r)).length + 10000 := by
  have hstd := stdNatF_len_le (var 0)
  have hcand := choraCandAtTrF_len_le
    (n := liftTerm 1 n) (k := var 0) hn (by rw [var_len 0]; omega)
  have hlt := natLtF_len (var 0) (liftTerm 1 r)
  have hv := var_len 0
  have hp9 : (10 : ℕ) ^ 9 = 1000000000 := by norm_num
  have hp7 : (10 : ℕ) ^ 7 = 10000000 := by norm_num
  rw [hp9, hp7] at hcand ⊢
  unfold choraHierUpperTrF
  simp only [andF_len, forallF_len, impF_len]
  rw [hv] at hstd hlt
  omega

/-- Exact upper-bound semantics at the preceding truth level. -/
theorem choraHierUpperTrF_eval_nat (M : UniverseModel.{u}) (m : ℕ)
    {d : ℕ} (n r : ChoraTerm)
    (hn : WellScopedChoraTerm d n = true)
    (hr : WellScopedChoraTerm d r = true)
    (h : WellScopedChora d 0 (choraHierUpperTrF n r) = true)
    (a : HigherObj M.Carrier) (env : Fin d → HigherObj M.Carrier)
    (cEnv : Fin 0 → MetaClass M.Carrier) (nv rv : ℕ)
    (hnv : ChoraEvalTerm M n hn a env = baseObj M (M.natEmbed nv))
    (hrv : ChoraEvalTerm M r hr a env = baseObj M (M.natEmbed rv)) :
    ChoraEvalWith M (levelTrPred M m) (choraHierUpperTrF n r) h a env cEnv ↔
      ∀ kv, kv ∈ ChoraCandidates M m nv → kv < rv := by
  let tr := levelTrPred M m
  have hExp := h
  unfold choraHierUpperTrF at hExp
  have hv0 : WellScopedChoraTerm (d + 1) (var 0) = true :=
    wellScoped_var (d := d + 1) (by omega)
  have hLn : WellScopedChoraTerm (d + 1) (liftTerm 1 n) = true :=
    wellScoped_liftTerm 1 hn
  have hLr : WellScopedChoraTerm (d + 1) (liftTerm 1 r) = true :=
    wellScoped_liftTerm 1 hr
  have hStdVar := stdNatF_wellScoped hv0
  have hCand := choraCandAtTrF_wellScoped hLn hv0
  have hLhs := andF_wellScoped hStdVar hCand
  have hRhs := natLtF_wellScoped hv0 hLr
  rw [choraEvalWith_proof_irrel M tr (choraHierUpperTrF n r) h hExp a env cEnv]
  unfold choraHierUpperTrF
  rw [forallF_eval_canon M tr _ hExp (wf_forallF_body hExp) a env cEnv]
  have hNLift : ∀ y : HigherObj M.Carrier,
      ChoraEvalTerm M (liftTerm 1 n) hLn a (choraPushEnv y env) =
        baseObj M (M.natEmbed nv) := by
    intro y
    simp only [choraEvalTerm_liftTerm_succ, choraEvalTerm_liftTerm_zero_auto,
      choraEvalTerm_proof_irrel M d n _ hn, hnv]
  have hRLift : ∀ y : HigherObj M.Carrier,
      ChoraEvalTerm M (liftTerm 1 r) hLr a (choraPushEnv y env) =
        baseObj M (M.natEmbed rv) := by
    intro y
    simp only [choraEvalTerm_liftTerm_succ, choraEvalTerm_liftTerm_zero_auto,
      choraEvalTerm_proof_irrel M d r _ hr, hrv]
  have hLhsEval (y : HigherObj M.Carrier) :
      ChoraEvalWith M tr
        (andF (stdNatF (var 0))
          (choraCandAtTrF (liftTerm 1 n) (var 0))) hLhs
        a (choraPushEnv y env) cEnv ↔
        ∃ kv : ℕ, y = baseObj M (M.natEmbed kv) ∧
          kv ∈ ChoraCandidates M m nv := by
    rw [andF_eval_canonical M tr (stdNatF (var 0))
      (choraCandAtTrF (liftTerm 1 n) (var 0)) (h := hLhs) hStdVar hCand
      a (choraPushEnv y env) cEnv]
    constructor
    · rintro ⟨hStdE, hCandE⟩
      rcases (stdNatF_eval M tr (var 0) hStdVar hv0
        a (choraPushEnv y env) cEnv).1 hStdE with ⟨kv, hkv⟩
      have hy : y = baseObj M (M.natEmbed kv) := by
        simpa only [choraEvalTerm_var_zero] using hkv
      have hkvVar : ChoraEvalTerm M (var 0) hv0 a
          (choraPushEnv y env) = baseObj M (M.natEmbed kv) := by
        simpa only [choraEvalTerm_var_zero] using hy
      refine ⟨kv, hy, ?_⟩
      exact (choraCandAtTrF_eval_nat M m (liftTerm 1 n) (var 0)
        hLn hv0 hCand a (choraPushEnv y env) cEnv nv kv
        (hNLift y) hkvVar).1 hCandE
    · rintro ⟨kv, hy, hkv⟩
      constructor
      · apply (stdNatF_eval M tr (var 0) hStdVar hv0
          a (choraPushEnv y env) cEnv).2
        refine ⟨kv, ?_⟩
        simpa only [choraEvalTerm_var_zero] using hy
      · apply (choraCandAtTrF_eval_nat M m (liftTerm 1 n) (var 0)
          hLn hv0 hCand a (choraPushEnv y env) cEnv nv kv
          (hNLift y) (by simpa only [choraEvalTerm_var_zero] using hy)).2 hkv
  have hRhsEval (y : HigherObj M.Carrier) (kv : ℕ)
      (hy : y = baseObj M (M.natEmbed kv)) :
      ChoraEvalWith M tr (natLtF (var 0) (liftTerm 1 r)) hRhs
        a (choraPushEnv y env) cEnv ↔ kv < rv := by
    have hk : ChoraEvalTerm M (var 0) hv0 a (choraPushEnv y env) =
        baseObj M (M.natEmbed kv) := by
      simpa only [choraEvalTerm_var_zero] using hy
    exact natLtF_eval_nat M tr (var 0) (liftTerm 1 r) hRhs hv0 hLr
      a (choraPushEnv y env) cEnv kv rv hk (hRLift y)
  constructor
  · intro hAll kv hkv
    have himp := (impF_eval_canon M tr
      (andF (stdNatF (var 0))
        (choraCandAtTrF (liftTerm 1 n) (var 0)))
      (natLtF (var 0) (liftTerm 1 r))
      (wf_forallF_body hExp) hLhs hRhs
      a (choraPushEnv (baseObj M (M.natEmbed kv)) env) cEnv).1
      (hAll (baseObj M (M.natEmbed kv)))
    have hlhs : ChoraEvalWith M tr
        (andF (stdNatF (var 0))
          (choraCandAtTrF (liftTerm 1 n) (var 0))) hLhs a
        (choraPushEnv (baseObj M (M.natEmbed kv)) env) cEnv :=
      (hLhsEval _).2 ⟨kv, rfl, hkv⟩
    exact (hRhsEval _ kv rfl).1 (himp hlhs)
  · intro hAll y
    apply (impF_eval_canon M tr
      (andF (stdNatF (var 0))
        (choraCandAtTrF (liftTerm 1 n) (var 0)))
      (natLtF (var 0) (liftTerm 1 r))
      (wf_forallF_body hExp) hLhs hRhs
      a (choraPushEnv y env) cEnv).2
    intro hLhsY
    rcases (hLhsEval y).1 hLhsY with ⟨kv, hy, hkv⟩
    exact (hRhsEval y kv hy).2 (hAll kv hkv)

/-- The successor-step clause of the strict jump. -/
def choraHierStepTrF (n r : ChoraTerm) : ChoraFormula :=
  andF (stdNatF n) (andF (stdNatF r)
    (existsF (andF (stdNatF (var 0))
      (andF (succF (var 0) (liftTerm 1 r))
        (andF (choraHierUpperTrF (liftTerm 1 n) (liftTerm 1 r))
          (orF (zeroF (var 0))
            (choraCandAtTrF (liftTerm 1 n) (var 0))))))))

theorem choraHierStepTrF_wellScoped {d : ℕ} {n r : ChoraTerm}
    (hn : WellScopedChoraTerm d n = true)
    (hr : WellScopedChoraTerm d r = true) :
    WellScopedChora d 0 (choraHierStepTrF n r) = true := by
  unfold choraHierStepTrF
  apply andF_wellScoped
  · exact stdNatF_wellScoped hn
  apply andF_wellScoped
  · exact stdNatF_wellScoped hr
  apply existsF_wellScoped
  apply andF_wellScoped
  · exact stdNatF_wellScoped (wellScoped_var (d := d + 1) (by omega))
  apply andF_wellScoped
  · exact succF_wellScoped
      (wellScoped_var (d := d + 1) (by omega))
      (wellScoped_liftTerm 1 hr)
  apply andF_wellScoped
  · exact choraHierUpperTrF_wellScoped
      (wellScoped_liftTerm 1 hn) (wellScoped_liftTerm 1 hr)
  · apply orF_wellScoped
    · exact zeroF_wellScoped (wellScoped_var (d := d + 1) (by omega))
    · exact choraCandAtTrF_wellScoped
        (wellScoped_liftTerm 1 hn)
        (wellScoped_var (d := d + 1) (by omega))

theorem choraHierStepTrF_len_le_var0_x :
    (choraHierStepTrF (var 0) .x).len ≤ 3 * 10 ^ 9 := by
  have hStdN := stdNatF_len_le (var 0)
  have hStdR := stdNatF_len_le (ChoraTerm.x)
  have hStdZ := stdNatF_len_le (var 0)
  have hSucc := succF_len_le (var 0) (liftTerm 1 ChoraTerm.x)
  have hZero := zeroF_len_le (var 0)
  have hlenx : (encodeChoraTerm ChoraTerm.x).length = 1 := rfl
  have hlenN : (encodeChoraTerm (var 0)).length = 2 := by rw [var_len 0]
  have hlenLiftN : (encodeChoraTerm (liftTerm 1 (var 0))).length ≤ 9 := by
    have := liftTerm_len_le 1 (var 0)
    omega
  have hlenLift2N : (encodeChoraTerm (liftTerm 1 (liftTerm 1 (var 0)))).length ≤ 9 := by
    have h1 := liftTerm_len_le 1 (var 0)
    have h2 := liftTerm_len_le 1 (liftTerm 1 (var 0))
    omega
  have hCandDirect := choraCandAtTrF_len_le
    (n := liftTerm 1 (var 0)) (k := var 0) hlenLiftN (by rw [var_len 0]; omega)
  have hUpper := choraHierUpperTrF_len_le
    (liftTerm 1 (var 0)) (liftTerm 1 ChoraTerm.x)
    (by
      have h := liftTerm_len_le 1 (liftTerm 1 (var 0))
      omega)
  have hLiftX : (encodeChoraTerm (liftTerm 1 (liftTerm 1 ChoraTerm.x))).length ≤ 9 := by
    have h1 := liftTerm_len_le 1 ChoraTerm.x
    have h2 := liftTerm_len_le 1 (liftTerm 1 ChoraTerm.x)
    omega
  have hLiftX1 : (encodeChoraTerm (liftTerm 1 ChoraTerm.x)).length ≤ 9 := by
    have h1 := liftTerm_len_le 1 ChoraTerm.x
    omega
  have hUpper' : (choraHierUpperTrF (liftTerm 1 (var 0))
      (liftTerm 1 ChoraTerm.x)).len ≤ 10 ^ 9 + 10 ^ 7 + 10000 + 900 := by
    have := hUpper
    omega
  unfold choraHierStepTrF
  simp only [andF_len, existsF_len, orF_len]
  omega

private theorem choraHier_iff_step (M : UniverseModel.{u}) (m nv rv : ℕ) :
    rv = ChoraHier M m nv ↔
      ∃ q : ℕ, rv = q + 1 ∧
        (q = 0 ∨ q ∈ ChoraCandidates M m nv) ∧
        ∀ kv, kv ∈ ChoraCandidates M m nv → kv < rv := by
  constructor
  · intro hrv
    refine ⟨ChoraHier M m nv - 1, ?_,
      pred_choraHier_eq_zero_or_mem M m nv, ?_⟩
    · have hpos := one_le_choraHier M m nv
      omega
    · intro kv hkv
      rw [hrv]
      exact (choraHier_le_iff M m nv (ChoraHier M m nv)).1 le_rfl kv
        (Or.inr hkv)
  · rintro ⟨q, rfl, hq, hall⟩
    have hqmem : q ∈ insert 0 (ChoraCandidates M m nv) := by
      rcases hq with hq0 | hq
      · rw [hq0]
        exact Or.inl rfl
      · exact Or.inr hq
    have hle : ChoraHier M m nv ≤ q + 1 := by
      apply (choraHier_le_iff M m nv (q + 1)).2
      intro k hk
      rcases hk with hk0 | hk
      · rw [hk0]
        omega
      · exact hall k hk
    have hsup : q ≤ sSup (insert 0 (ChoraCandidates M m nv)) := by
      have hfin : (insert 0 (ChoraCandidates M m nv)).Finite :=
        (finite_choraCandidates M m nv).insert 0
      exact le_csSup hfin.bddAbove hqmem
    have hge : q + 1 ≤ ChoraHier M m nv := by
      unfold ChoraHier
      omega
    omega

/-- Exact natural-number semantics of the successor-step clause. -/
theorem choraHierStepTrF_eval_nat (M : UniverseModel.{u}) (m : ℕ)
    {d : ℕ} (n r : ChoraTerm)
    (hn : WellScopedChoraTerm d n = true)
    (hr : WellScopedChoraTerm d r = true)
    (h : WellScopedChora d 0 (choraHierStepTrF n r) = true)
    (a : HigherObj M.Carrier) (env : Fin d → HigherObj M.Carrier)
    (cEnv : Fin 0 → MetaClass M.Carrier) (nv : ℕ)
    (hnv : ChoraEvalTerm M n hn a env = baseObj M (M.natEmbed nv)) :
    ChoraEvalWith M (levelTrPred M m) (choraHierStepTrF n r) h a env cEnv ↔
      ChoraEvalTerm M r hr a env =
        baseObj M (M.natEmbed (ChoraHier M m nv)) := by
  let tr := levelTrPred M m
  have hExp := h
  unfold choraHierStepTrF at hExp
  have hStdN := wf_andF_left hExp
  have hRest1 := wf_andF_right hExp
  have hStdR := wf_andF_left hRest1
  have hExists := wf_andF_right hRest1
  have hBody := wf_existsF_body hExists
  have hv0 : WellScopedChoraTerm (d + 1) (var 0) = true :=
    wellScoped_var (d := d + 1) (by omega)
  have hLn : WellScopedChoraTerm (d + 1) (liftTerm 1 n) = true :=
    wellScoped_liftTerm 1 hn
  have hLr : WellScopedChoraTerm (d + 1) (liftTerm 1 r) = true :=
    wellScoped_liftTerm 1 hr
  have hStdPos := wf_andF_left hBody
  have hAfter := wf_andF_right hBody
  have hSucc := wf_andF_left hAfter
  have hAfter2 := wf_andF_right hAfter
  have hUpper := wf_andF_left hAfter2
  have hOr := wf_andF_right hAfter2
  have hZero := wf_andF_left hOr
  have hCand := wf_andF_right hOr
  rw [choraEvalWith_proof_irrel M tr (choraHierStepTrF n r) h hExp a env cEnv]
  unfold choraHierStepTrF
  rw [andF_eval_canonical M tr (stdNatF n) _ (h := hExp) hStdN hRest1
    a env cEnv]
  rw [andF_eval_canonical M tr (stdNatF r) _ (h := hRest1) hStdR hExists
    a env cEnv]
  rw [existsF_eval_canon M tr _ hExists hBody a env cEnv]
  have hNLift : ∀ y : HigherObj M.Carrier,
      ChoraEvalTerm M (liftTerm 1 n) hLn a (choraPushEnv y env) =
        baseObj M (M.natEmbed nv) := by
    intro y
    simp only [choraEvalTerm_liftTerm_succ, choraEvalTerm_liftTerm_zero_auto,
      choraEvalTerm_proof_irrel M d n _ hn, hnv]
  have hExistsEval :
      (∃ y, ChoraEvalWith M tr
        (andF (stdNatF (var 0))
          (andF (succF (var 0) (liftTerm 1 r))
            (andF (choraHierUpperTrF (liftTerm 1 n) (liftTerm 1 r))
              (orF (zeroF (var 0))
                (choraCandAtTrF (liftTerm 1 n) (var 0)))))) hBody
        a (choraPushEnv y env) cEnv) ↔
        ∃ q : ℕ, ChoraEvalTerm M r hr a env =
            baseObj M (M.natEmbed (q + 1)) ∧
          (q = 0 ∨ q ∈ ChoraCandidates M m nv) ∧
          ∀ kv, kv ∈ ChoraCandidates M m nv → kv < q + 1 := by
    constructor
    · rintro ⟨y, hy⟩
      rw [andF_eval_canonical M tr (stdNatF (var 0)) _ (h := hBody)
        hStdPos hAfter a (choraPushEnv y env) cEnv] at hy
      rcases hy with ⟨hPosE, hRestE⟩
      rcases (stdNatF_eval M tr (var 0) hStdPos hv0 a
        (choraPushEnv y env) cEnv).1 hPosE with ⟨q, hq⟩
      rw [andF_eval_canonical M tr (succF (var 0) (liftTerm 1 r)) _
        (h := hAfter) hSucc hAfter2 a (choraPushEnv y env) cEnv] at hRestE
      rcases hRestE with ⟨hSuccE, hRest2E⟩
      rw [andF_eval_canonical M tr
        (choraHierUpperTrF (liftTerm 1 n) (liftTerm 1 r)) _
        (h := hAfter2) hUpper hOr a (choraPushEnv y env) cEnv] at hRest2E
      rcases hRest2E with ⟨hUpperE, hOrE⟩
      have hSuccR : ChoraEvalTerm M (liftTerm 1 r) hLr a
          (choraPushEnv y env) = baseObj M (M.natEmbed (q + 1)) :=
        (succF_eval_nat_rewrite M tr (var 0) (liftTerm 1 r)
          (hu := hv0) (hv := hLr) (h := hSucc) (a := a)
          (env := choraPushEnv y env) (cEnv := cEnv) q hq).1 hSuccE
      have hUpperAll : ∀ kv, kv ∈ ChoraCandidates M m nv → kv < q + 1 :=
        (choraHierUpperTrF_eval_nat M m (liftTerm 1 n) (liftTerm 1 r)
          hLn hLr hUpper a (choraPushEnv y env) cEnv nv (q + 1)
          (hNLift y) hSuccR).1 hUpperE
      have hrq : ChoraEvalTerm M r hr a env =
          baseObj M (M.natEmbed (q + 1)) := by
        simpa only [choraEvalTerm_liftTerm_succ, choraEvalTerm_liftTerm_zero_auto,
          choraEvalTerm_proof_irrel M d r _ hr] using hSuccR
      rw [orF_eval_canonical M tr (zeroF (var 0))
        (choraCandAtTrF (liftTerm 1 n) (var 0)) (h := hOr) hZero hCand
        a (choraPushEnv y env) cEnv] at hOrE
      rcases hOrE with hZeroE | hCandE
      · have hq0 : q = 0 :=
          (zeroF_eval_nat_eq M tr (var 0) (ht := hv0) (h := hZero)
            (a := a) (env := choraPushEnv y env) (cEnv := cEnv) q hq).1 hZeroE
        exact ⟨q, hrq, Or.inl hq0, hUpperAll⟩
      · have hqCand : q ∈ ChoraCandidates M m nv :=
          (choraCandAtTrF_eval_nat M m (liftTerm 1 n) (var 0) hLn hv0 hCand
            a (choraPushEnv y env) cEnv nv q (hNLift y) hq).1 hCandE
        exact ⟨q, hrq, Or.inr hqCand, hUpperAll⟩
    · rintro ⟨q, hrq, hq, hUpperAll⟩
      let y : HigherObj M.Carrier := baseObj M (M.natEmbed q)
      refine ⟨y, ?_⟩
      have hqEval : ChoraEvalTerm M (var 0) hv0 a (choraPushEnv y env) =
          baseObj M (M.natEmbed q) := by
        simp only [y, choraEvalTerm_var_zero]
      have hrqLift : ChoraEvalTerm M (liftTerm 1 r) hLr a
          (choraPushEnv y env) = baseObj M (M.natEmbed (q + 1)) := by
        simp only [choraEvalTerm_liftTerm_succ, choraEvalTerm_liftTerm_zero_auto,
          choraEvalTerm_proof_irrel M d r _ hr, hrq]
      rw [andF_eval_canonical M tr (stdNatF (var 0)) _ (h := hBody)
        hStdPos hAfter a (choraPushEnv y env) cEnv]
      constructor
      · exact (stdNatF_eval M tr (var 0) hStdPos hv0 a
          (choraPushEnv y env) cEnv).2 ⟨q, hqEval⟩
      rw [andF_eval_canonical M tr (succF (var 0) (liftTerm 1 r)) _
        (h := hAfter) hSucc hAfter2 a (choraPushEnv y env) cEnv]
      constructor
      · exact (succF_eval_nat_rewrite M tr (var 0) (liftTerm 1 r)
          (hu := hv0) (hv := hLr) (h := hSucc) (a := a)
          (env := choraPushEnv y env) (cEnv := cEnv) q hqEval).2 hrqLift
      rw [andF_eval_canonical M tr
        (choraHierUpperTrF (liftTerm 1 n) (liftTerm 1 r)) _
        (h := hAfter2) hUpper hOr a (choraPushEnv y env) cEnv]
      constructor
      · exact (choraHierUpperTrF_eval_nat M m (liftTerm 1 n) (liftTerm 1 r)
          hLn hLr hUpper a (choraPushEnv y env) cEnv nv (q + 1)
          (hNLift y) hrqLift).2 hUpperAll
      rw [orF_eval_canonical M tr (zeroF (var 0))
        (choraCandAtTrF (liftTerm 1 n) (var 0)) (h := hOr) hZero hCand
        a (choraPushEnv y env) cEnv]
      rcases hq with hq0 | hqCand
      · left
        exact (zeroF_eval_nat_eq M tr (var 0) (ht := hv0) (h := hZero)
          (a := a) (env := choraPushEnv y env) (cEnv := cEnv) q hqEval).2 hq0
      · right
        exact (choraCandAtTrF_eval_nat M m (liftTerm 1 n) (var 0) hLn hv0
          hCand a (choraPushEnv y env) cEnv nv q (hNLift y) hqEval).2 hqCand
  have hNtrue : ChoraEvalWith M tr (stdNatF n) hStdN a env cEnv :=
    (stdNatF_eval M tr n hStdN hn a env cEnv).2 ⟨nv, hnv⟩
  rw [hExistsEval]
  constructor
  · rintro ⟨_, _, q, hrq, hq, hUpperAll⟩
    have heq : q + 1 = ChoraHier M m nv :=
      (choraHier_iff_step M m nv (q + 1)).2 ⟨q, rfl, hq, hUpperAll⟩
    rw [heq] at hrq
    exact hrq
  · intro hrval
    refine ⟨hNtrue, ?_, ?_⟩
    · exact (stdNatF_eval M tr r hStdR hr a env cEnv).2
        ⟨ChoraHier M m nv, hrval⟩
    let q : ℕ := ChoraHier M m nv - 1
    have hq1 : q + 1 = ChoraHier M m nv := by
      have hpos := one_le_choraHier M m nv
      unfold q
      omega
    refine ⟨q, ?_, pred_choraHier_eq_zero_or_mem M m nv, ?_⟩
    · rw [hq1]
      exact hrval
    · intro kv hkv
      have hklt := (choraHier_le_iff M m nv (ChoraHier M m nv)).1 le_rfl kv
        (Or.inr hkv)
      rw [hq1]
      exact hklt

/-- The closed jump formula for code bound `n`. -/
def choraJumpFormula (n : ℕ) : ChoraFormula :=
  existsF (andF (binNatF n (var 0)) (choraHierStepTrF (var 0) .x))

theorem choraJumpFormula_unaryClosed (n : ℕ) :
    UnaryClosed (choraJumpFormula n) = true := by
  unfold choraJumpFormula UnaryClosed
  apply existsF_wellScoped
  apply andF_wellScoped
  · exact binNatF_wellScoped (wellScoped_var (d := 1) (by omega))
  · exact choraHierStepTrF_wellScoped
      (wellScoped_var (d := 1) (by omega)) rfl

theorem choraJumpFormula_len_le {n : ℕ} (hn : 10 ^ 10 ≤ n) :
    (choraJumpFormula n).len ≤ n := by
  have hbin := binNatF_len_le_div_eight (n := n) hn
    (t := var 0) (by rw [var_len 0]; norm_num)
  have hstep := choraHierStepTrF_len_le_var0_x
  unfold choraJumpFormula
  simp only [existsF_len, andF_len]
  omega

/-- The jump formula names the next hierarchy value. -/
theorem choraJumpFormula_name (M : UniverseModel.{u}) (m n : ℕ) :
    ChoraName M (m + 1) (choraJumpFormula n) (ChoraHier M m n) := by
  refine ⟨choraJumpFormula_unaryClosed n, fun a => ?_⟩
  let hws : WellScopedChora 0 0 (choraJumpFormula n) = true :=
    choraJumpFormula_unaryClosed n
  change ChoraEval M (m + 1) (choraJumpFormula n) hws a Fin.elim0 Fin.elim0 ↔
    a = baseObj M (M.natEmbed (ChoraHier M m n))
  rw [choraEval_succ_eq_evalWith M m (choraJumpFormula n) hws a Fin.elim0 Fin.elim0]
  let tr := levelTrPred M m
  have hExp := hws
  unfold choraJumpFormula at hExp
  have hBody := wf_existsF_body hExp
  have hBin := wf_andF_left hBody
  have hStep := wf_andF_right hBody
  have hvar0ws : WellScopedChoraTerm 1 (var 0) = true :=
    wellScoped_var (d := 1) (by omega)
  rw [choraEvalWith_proof_irrel M tr (choraJumpFormula n) hws hExp a
    Fin.elim0 Fin.elim0]
  unfold choraJumpFormula
  rw [existsF_eval_canon M tr _ hExp hBody a Fin.elim0 Fin.elim0]
  constructor
  · rintro ⟨y, hy⟩
    rw [andF_eval_canonical M tr (binNatF n (var 0)) _ (h := hBody)
      hBin hStep a (choraPushEnv y Fin.elim0) Fin.elim0] at hy
    rcases hy with ⟨hBinE, hStepE⟩
    have hyVal : y = baseObj M (M.natEmbed n) := by
      have h := (binNatF_eval M tr (d := 1) (cd := 0) n (var 0) hvar0ws
        hBin a (choraPushEnv y Fin.elim0) Fin.elim0).1 hBinE
      simpa only [choraEvalTerm_var_zero] using h
    have hStepVal := (choraHierStepTrF_eval_nat M m (n := var 0) (r := .x)
      hvar0ws rfl hStep a (choraPushEnv y Fin.elim0) Fin.elim0 n hyVal).1 hStepE
    simpa only [ChoraEvalTerm] using hStepVal
  · intro ha
    refine ⟨baseObj M (M.natEmbed n), ?_⟩
    rw [andF_eval_canonical M tr (binNatF n (var 0)) _ (h := hBody)
      hBin hStep a (choraPushEnv (baseObj M (M.natEmbed n)) Fin.elim0)
      Fin.elim0]
    constructor
    · exact (binNatF_eval M tr (d := 1) (cd := 0) n (var 0) hvar0ws
        hBin a (choraPushEnv (baseObj M (M.natEmbed n)) Fin.elim0)
        Fin.elim0).2 (by simp only [choraEvalTerm_var_zero])
    · have hvarVal : ChoraEvalTerm M (var 0) hvar0ws a
          (choraPushEnv (baseObj M (M.natEmbed n)) Fin.elim0) =
            baseObj M (M.natEmbed n) := by
        simp only [choraEvalTerm_var_zero]
      apply (choraHierStepTrF_eval_nat M m (n := var 0) (r := .x)
        hvar0ws rfl hStep a
        (choraPushEnv (baseObj M (M.natEmbed n)) Fin.elim0) Fin.elim0 n
        hvarVal).2
      simpa only [ChoraEvalTerm] using ha

/-- The strict truth-jump theorem for every level and every code bound at least `10 ^ 10`. -/
theorem choraHier_step_strict_lt (M : UniverseModel.{u}) (m n : ℕ)
    (hn : 10 ^ 10 ≤ n) :
    ChoraHier M m n < ChoraHier M (m + 1) n :=
  lt_choraHier_of_name M (level := m + 1) (choraJumpFormula n)
    (choraJumpFormula_len_le hn) (choraJumpFormula_name M m n)
