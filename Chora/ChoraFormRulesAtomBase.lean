/-
Copyright (c) 2026 Project Chora. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Project Chora
-/
module

public import Chora.ChoraAstCode
public import Chora.CNFOrdDefAux

/-!
# Atomic closure rules for Chora formula codes

The five non-class atomic constructors share one tagged-pair rule, while the
class-membership atom has a separate rule.
-/

set_option linter.style.longLine false
set_option linter.unusedSimpArgs false
set_option linter.style.multiGoal false
@[expose] public section

universe u

def choraFormBinAnteF : ChoraFormula :=
  andF (stdNatF (var 6))
    (andF (existsF (andF (constNatF 5 (var 0)) (natLeF (var 7) (var 0))))
      (andF (notF (constNatF 4 (var 6)))
        (andF (stdNatF (var 2))
          (andF (choraTermOkF (var 5) (var 3) (var 1))
            (choraTermOkF (var 4) (var 3) (var 0))))))

def choraFormBinConseqF (S9 : ChoraTerm) : ChoraFormula :=
  existsF (existsF
    (andF (pairTaggedVarF (var 8) (var 7) (var 6) (var 1))
      (andF (addSuccF (var 3) (var 2) (var 0))
        (choraCode4MemF (var 1) (var 5) (var 4) (var 0) S9))))

def choraFormCMemAnteF : ChoraFormula :=
  andF (stdNatF (var 4))
    (andF (stdNatF (var 1))
      (andF (natLtF (var 4) (var 1))
        (choraTermOkF (var 3) (var 2) (var 0))))

def choraFormCMemConseqF (S8 : ChoraTerm) : ChoraFormula :=
  existsF (existsF (existsF
    (andF (succF (var 7) (var 2))
      (andF (choraTagPairF 4 (var 7) (var 6) (var 1))
        (andF (addSuccF (var 2) (var 3) (var 0))
          (choraCode4MemF (var 1) (var 5) (var 4) (var 0) S8))))))

/-- One rule covers the tags `0,1,2,3,5` of the atomic constructors. -/
def choraFormRuleBinTermF (S : ChoraTerm) : ChoraFormula :=
  forallF (forallF (forallF (forallF (forallF (forallF (forallF
    (impF choraFormBinAnteF (choraFormBinConseqF (liftTerm 9 S)))))))))

/-- The class-membership atom rule, tag `4`. -/
def choraFormRuleCMemF (S : ChoraTerm) : ChoraFormula :=
  forallF (forallF (forallF (forallF (forallF
    (impF choraFormCMemAnteF (choraFormCMemConseqF (liftTerm 8 S)))))))

private theorem choraFormBinAnteF_wellScoped {d : ℕ} (hd : 7 ≤ d) :
    WellScopedChora d 0 choraFormBinAnteF = true := by
  unfold choraFormBinAnteF
  apply andF_wellScoped
  · exact stdNatF_wellScoped (wellScoped_var (d := d) (k := 6) (by omega))
  apply andF_wellScoped
  · apply existsF_wellScoped
    apply andF_wellScoped
    · exact constNatF_wellScoped 5 (wellScoped_var (d := d + 1) (by omega))
    · exact natLeF_wellScoped (wellScoped_var (d := d + 1) (k := 7) (by omega))
        (wellScoped_var (d := d + 1) (by omega))
  apply andF_wellScoped
  · exact notF_wellScoped
      (constNatF_wellScoped 4 (wellScoped_var (d := d) (k := 6) (by omega)))
  apply andF_wellScoped
  · exact stdNatF_wellScoped (wellScoped_var (d := d) (k := 2) (by omega))
  apply andF_wellScoped
  · exact choraTermOkF_wellScoped (wellScoped_var (d := d) (k := 5) (by omega))
      (wellScoped_var (d := d) (k := 3) (by omega))
      (wellScoped_var (d := d) (k := 1) (by omega))
  · exact choraTermOkF_wellScoped (wellScoped_var (d := d) (k := 4) (by omega))
      (wellScoped_var (d := d) (k := 3) (by omega))
      (wellScoped_var (d := d) (by omega))

private theorem choraFormBinConseqF_wellScoped {d : ℕ} {S9 : ChoraTerm}
    (hd : 7 ≤ d) (hS : WellScopedChoraTerm (d + 2) S9 = true) :
    WellScopedChora d 0 (choraFormBinConseqF S9) = true := by
  unfold choraFormBinConseqF
  apply existsF_wellScoped
  apply existsF_wellScoped
  apply andF_wellScoped
  · exact pairTaggedVarF_wellScoped
      (wellScoped_var (d := d + 2) (k := 8) (by omega))
      (wellScoped_var (d := d + 2) (k := 7) (by omega))
      (wellScoped_var (d := d + 2) (k := 6) (by omega))
      (wellScoped_var (d := d + 2) (k := 1) (by omega))
  apply andF_wellScoped
  · exact addSuccF_wellScoped
      (wellScoped_var (d := d + 2) (k := 3) (by omega))
      (wellScoped_var (d := d + 2) (k := 2) (by omega))
      (wellScoped_var (d := d + 2) (by omega))
  · exact choraCode4MemF_wellScoped
      (wellScoped_var (d := d + 2) (k := 1) (by omega))
      (wellScoped_var (d := d + 2) (k := 5) (by omega))
      (wellScoped_var (d := d + 2) (k := 4) (by omega))
      (wellScoped_var (d := d + 2) (by omega)) hS

private theorem choraFormCMemAnteF_wellScoped {d : ℕ} (hd : 5 ≤ d) :
    WellScopedChora d 0 choraFormCMemAnteF = true := by
  unfold choraFormCMemAnteF
  apply andF_wellScoped
  · exact stdNatF_wellScoped (wellScoped_var (d := d) (k := 4) (by omega))
  apply andF_wellScoped
  · exact stdNatF_wellScoped (wellScoped_var (d := d) (k := 1) (by omega))
  apply andF_wellScoped
  · exact natLtF_wellScoped (wellScoped_var (d := d) (k := 4) (by omega))
      (wellScoped_var (d := d) (k := 1) (by omega))
  · exact choraTermOkF_wellScoped (wellScoped_var (d := d) (k := 3) (by omega))
      (wellScoped_var (d := d) (k := 2) (by omega))
      (wellScoped_var (d := d) (by omega))

private theorem choraFormCMemConseqF_wellScoped {d : ℕ} {S8 : ChoraTerm}
    (hd : 5 ≤ d) (hS : WellScopedChoraTerm (d + 3) S8 = true) :
    WellScopedChora d 0 (choraFormCMemConseqF S8) = true := by
  unfold choraFormCMemConseqF
  apply existsF_wellScoped
  apply existsF_wellScoped
  apply existsF_wellScoped
  apply andF_wellScoped
  · exact succF_wellScoped
      (wellScoped_var (d := d + 3) (k := 7) (by omega))
      (wellScoped_var (d := d + 3) (k := 2) (by omega))
  apply andF_wellScoped
  · exact choraTagPairF_wellScoped
      (wellScoped_var (d := d + 3) (k := 7) (by omega))
      (wellScoped_var (d := d + 3) (k := 6) (by omega))
      (wellScoped_var (d := d + 3) (k := 1) (by omega))
  apply andF_wellScoped
  · exact addSuccF_wellScoped
      (wellScoped_var (d := d + 3) (k := 2) (by omega))
      (wellScoped_var (d := d + 3) (k := 3) (by omega))
      (wellScoped_var (d := d + 3) (by omega))
  · exact choraCode4MemF_wellScoped
      (wellScoped_var (d := d + 3) (k := 1) (by omega))
      (wellScoped_var (d := d + 3) (k := 5) (by omega))
      (wellScoped_var (d := d + 3) (k := 4) (by omega))
      (wellScoped_var (d := d + 3) (by omega)) hS

theorem choraFormRuleBinTermF_wellScoped {dep : ℕ} {S : ChoraTerm}
    (hS : WellScopedChoraTerm dep S = true) :
    WellScopedChora dep 0 (choraFormRuleBinTermF S) = true := by
  unfold choraFormRuleBinTermF
  apply forallF_wellScoped; apply forallF_wellScoped; apply forallF_wellScoped
  apply forallF_wellScoped; apply forallF_wellScoped; apply forallF_wellScoped
  apply forallF_wellScoped
  apply impF_wellScoped
  · exact choraFormBinAnteF_wellScoped (d := dep + 7) (by omega)
  · exact choraFormBinConseqF_wellScoped (d := dep + 7) (by omega)
      (wellScoped_liftTerm 9 hS)

theorem choraFormRuleCMemF_wellScoped {dep : ℕ} {S : ChoraTerm}
    (hS : WellScopedChoraTerm dep S = true) :
    WellScopedChora dep 0 (choraFormRuleCMemF S) = true := by
  unfold choraFormRuleCMemF
  apply forallF_wellScoped; apply forallF_wellScoped; apply forallF_wellScoped
  apply forallF_wellScoped; apply forallF_wellScoped
  apply impF_wellScoped
  · exact choraFormCMemAnteF_wellScoped (d := dep + 5) (by omega)
  · exact choraFormCMemConseqF_wellScoped (d := dep + 5) (by omega)
      (wellScoped_liftTerm 8 hS)

private theorem choraFormBinAnteF_noTr : noTr choraFormBinAnteF = true := by
  simp [choraFormBinAnteF, noTr, andF, existsF, notF, stdNatF_noTr,
    constNatF_noTr, natLeF_noTr, choraTermOkF_noTr]

private theorem choraFormBinConseqF_noTr (S9 : ChoraTerm) :
    noTr (choraFormBinConseqF S9) = true := by
  simp [choraFormBinConseqF, noTr, existsF, andF, pairTaggedVarF_noTr,
    addSuccF_noTr, choraCode4MemF_noTr]

private theorem choraFormCMemAnteF_noTr : noTr choraFormCMemAnteF = true := by
  simp [choraFormCMemAnteF, noTr, andF, stdNatF_noTr, natLtF_noTr,
    choraTermOkF_noTr]

private theorem choraFormCMemConseqF_noTr (S8 : ChoraTerm) :
    noTr (choraFormCMemConseqF S8) = true := by
  simp [choraFormCMemConseqF, noTr, existsF, andF, succF_noTr,
    choraTagPairF_noTr, addSuccF_noTr, choraCode4MemF_noTr]

theorem choraFormRuleBinTermF_noTr (S : ChoraTerm) :
    noTr (choraFormRuleBinTermF S) = true := by
  simp [choraFormRuleBinTermF, noTr, forallF, impF,
    choraFormBinAnteF_noTr, choraFormBinConseqF_noTr]

theorem choraFormRuleCMemF_noTr (S : ChoraTerm) :
    noTr (choraFormRuleCMemF S) = true := by
  simp [choraFormRuleCMemF, noTr, forallF, impF,
    choraFormCMemAnteF_noTr, choraFormCMemConseqF_noTr]

private theorem choraFormBinAnteF_len_le : choraFormBinAnteF.len ≤ 100000 := by
  have hTag := stdNatF_len_le (var 6)
  have hC5 := constNatF_len_le 5 (var 0)
  have hLe5 := natLeF_len_le (var 7) (var 0)
  have hC4 := constNatF_len_le 4 (var 6)
  have hNot := notF_len (constNatF 4 (var 6))
  have hCd := stdNatF_len_le (var 2)
  have hOk1 := choraTermOkF_len_le (var 5) (var 3) (var 1)
  have hOk2 := choraTermOkF_len_le (var 4) (var 3) (var 0)
  have h6 := var_len 6
  have h0 := var_len 0
  have h7 := var_len 7
  have h2 := var_len 2
  have h5 := var_len 5
  have h3 := var_len 3
  have h1 := var_len 1
  have h4 := var_len 4
  simp only [choraFormBinAnteF, andF_len, existsF_len]
  omega

private theorem choraFormBinConseqF_len_le (S9 : ChoraTerm) :
    (choraFormBinConseqF S9).len ≤
      6000000 + (encodeChoraTerm S9).length := by
  have hPair := pairTaggedVarF_len_le (var 8) (var 7) (var 6) (var 1)
  have hAdd := addSuccF_len_le (var 3) (var 2) (var 0)
  have hCode := choraCode4MemF_len_le (var 1) (var 5) (var 4) (var 0) S9
  have h8 := var_len 8
  have h7 := var_len 7
  have h6 := var_len 6
  have h5 := var_len 5
  have h4 := var_len 4
  have h3 := var_len 3
  have h2 := var_len 2
  have h1 := var_len 1
  have h0 := var_len 0
  simp only [choraFormBinConseqF, existsF_len, andF_len]
  omega

private theorem choraFormCMemAnteF_len_le : choraFormCMemAnteF.len ≤ 50000 := by
  have hI := stdNatF_len_le (var 4)
  have hCd := stdNatF_len_le (var 1)
  have hLt := natLtF_len (var 4) (var 1)
  have hOk := choraTermOkF_len_le (var 3) (var 2) (var 0)
  have h4 := var_len 4
  have h1 := var_len 1
  have h3 := var_len 3
  have h2 := var_len 2
  have h0 := var_len 0
  simp only [choraFormCMemAnteF, andF_len]
  omega

private theorem choraFormCMemConseqF_len_le (S8 : ChoraTerm) :
    (choraFormCMemConseqF S8).len ≤
      17000000 + (encodeChoraTerm S8).length := by
  have hSucc := succF_len_le (var 7) (var 2)
  have hTag := choraTagPairF_len_le 4 (var 7) (var 6) (var 1)
  have hAdd := addSuccF_len_le (var 2) (var 3) (var 0)
  have hCode := choraCode4MemF_len_le (var 1) (var 5) (var 4) (var 0) S8
  have h7 := var_len 7
  have h6 := var_len 6
  have h5 := var_len 5
  have h4 := var_len 4
  have h3 := var_len 3
  have h2 := var_len 2
  have h1 := var_len 1
  have h0 := var_len 0
  simp only [choraFormCMemConseqF, existsF_len, andF_len]
  omega

theorem choraFormRuleBinTermF_len_le (S : ChoraTerm) :
    (choraFormRuleBinTermF S).len ≤
      100000 * (encodeChoraTerm S).length + 7000000 := by
  have hA := choraFormBinAnteF_len_le
  have hC := choraFormBinConseqF_len_le (liftTerm 9 S)
  have hL := liftTerm_len_le 9 S
  simp only [choraFormRuleBinTermF, forallF_len, impF_len]
  omega

theorem choraFormRuleCMemF_len_le (S : ChoraTerm) :
    (choraFormRuleCMemF S).len ≤
      100000 * (encodeChoraTerm S).length + 18000000 := by
  have hA := choraFormCMemAnteF_len_le
  have hC := choraFormCMemConseqF_len_le (liftTerm 8 S)
  have hL := liftTerm_len_le 8 S
  simp only [choraFormRuleCMemF, forallF_len, impF_len]
  omega

/-- Semantic closure under the five shared atomic codes. -/
def ChoraFormClosedBinTerm (M : UniverseModel.{u}) (S : HigherObj M.Carrier) : Prop :=
  ∀ (tag t₁ t₂ d cd l₁ l₂ : ℕ),
    tag ≤ 5 → tag ≠ 4 → t₁ ≤ d → t₂ ≤ d →
    l₁ = choraTermLen t₁ → l₂ = choraTermLen t₂ →
    higherMem M (baseObj M (M.natEmbed
      (code4 (1 + Nat.pair tag (Nat.pair t₁ t₂)) d cd (l₁ + l₂ + 1)))) S

/-- Semantic closure under the class-membership atom code. -/
def ChoraFormClosedCMem (M : UniverseModel.{u}) (S : HigherObj M.Carrier) : Prop :=
  ∀ (i t d cd lt : ℕ),
    i < cd → t ≤ d → lt = choraTermLen t →
    higherMem M (baseObj M (M.natEmbed
      (code4 (1 + Nat.pair 4 (Nat.pair i t)) d cd ((i + 1) + lt + 1)))) S

private theorem choraFormBinExists_eval (M : UniverseModel.{u})
    (trPred : HigherObj M.Carrier → HigherObj M.Carrier → Prop) {d : ℕ}
    (hd : 7 ≤ d)
    (hEx : WellScopedChora d 0
      (existsF (andF (constNatF 5 (var 0)) (natLeF (var 7) (var 0)))) = true)
    (x : HigherObj M.Carrier) (env : Fin d → HigherObj M.Carrier)
    (cEnv : Fin 0 → MetaClass M.Carrier) (tv : ℕ)
    (htv : ChoraEvalTerm M (var 6)
      (wellScoped_var (d := d) (k := 6) (by omega)) x env =
        baseObj M (M.natEmbed tv)) :
    ChoraEvalWith M trPred
      (existsF (andF (constNatF 5 (var 0)) (natLeF (var 7) (var 0))))
      hEx x env cEnv ↔ tv ≤ 5 := by
  have hBody : WellScopedChora (d + 1) 0
      (andF (constNatF 5 (var 0)) (natLeF (var 7) (var 0))) = true :=
    wf_existsF_body hEx
  have hC5 : WellScopedChora (d + 1) 0 (constNatF 5 (var 0)) = true :=
    wf_andF_left hBody
  have hLe : WellScopedChora (d + 1) 0 (natLeF (var 7) (var 0)) = true :=
    wf_andF_right hBody
  have hv6 : WellScopedChoraTerm d (var 6) = true :=
    wellScoped_var (d := d) (k := 6) (by omega)
  have hv7 : WellScopedChoraTerm (d + 1) (var 7) = true :=
    wellScoped_var (d := d + 1) (k := 7) (by omega)
  have hv0 : WellScopedChoraTerm (d + 1) (var 0) = true :=
    wellScoped_var (d := d + 1) (by omega)
  rw [existsF_eval_canon M trPred _ hEx hBody x env cEnv]
  constructor
  · rintro ⟨c5Val, hc⟩
    rw [andF_eval_canonical M trPred (constNatF 5 (var 0)) _ hC5 hLe
      x (choraPushEnv c5Val env) cEnv] at hc
    rcases hc with ⟨hconst, hle⟩
    have hc5 : c5Val = baseObj M (M.natEmbed 5) := by
      have h1 := (constNatF_eval M trPred 5 (var 0) hC5 hv0
        x (choraPushEnv c5Val env) cEnv).1 hconst
      simpa only [choraEvalTerm_var_zero] using h1
    have hv7eq : ChoraEvalTerm M (var 7) hv7 x (choraPushEnv c5Val env) =
        ChoraEvalTerm M (var 6) hv6 x env := by
      have hstep := choraEvalTerm_var_succ_auto M (d := d) (k := 6) c5Val x env hv7
      have hp := choraEvalTerm_proof_irrel M d (var 6)
        (wellScoped_var_of_succ hv7) hv6 x env
      exact hstep.trans hp
    have hm : ChoraEvalTerm M (var 7) hv7 x (choraPushEnv c5Val env) =
        baseObj M (M.natEmbed tv) := by
      rw [hv7eq]
      exact htv
    have hn : ChoraEvalTerm M (var 0) hv0 x (choraPushEnv c5Val env) =
        baseObj M (M.natEmbed 5) := by
      rw [choraEvalTerm_var_zero]
      exact hc5
    exact (natLeF_eval_nat M trPred (var 7) (var 0) hLe hv7 hv0
      x (choraPushEnv c5Val env) cEnv tv 5 hm hn).1 hle
  · intro hle
    refine ⟨baseObj M (M.natEmbed 5), ?_⟩
    rw [andF_eval_canonical M trPred (constNatF 5 (var 0)) _ hC5 hLe
      x (choraPushEnv (baseObj M (M.natEmbed 5)) env) cEnv]
    constructor
    · apply (constNatF_eval M trPred 5 (var 0) hC5 hv0
        x (choraPushEnv (baseObj M (M.natEmbed 5)) env) cEnv).2
      simp [choraEvalTerm_var_zero]
    · apply (natLeF_eval_nat M trPred (var 7) (var 0) hLe hv7 hv0
        x (choraPushEnv (baseObj M (M.natEmbed 5)) env) cEnv tv 5 ?_ ?_).2 hle
      · have hv7eq : ChoraEvalTerm M (var 7) hv7 x
            (choraPushEnv (baseObj M (M.natEmbed 5)) env) =
            ChoraEvalTerm M (var 6) hv6 x env := by
          have hstep := choraEvalTerm_var_succ_auto M (d := d) (k := 6)
            (baseObj M (M.natEmbed 5)) x env hv7
          have hp := choraEvalTerm_proof_irrel M d (var 6)
            (wellScoped_var_of_succ hv7) hv6 x env
          exact hstep.trans hp
        rw [hv7eq]
        exact htv
      · simp [choraEvalTerm_var_zero]

theorem choraFormBinAnte_eval (M : UniverseModel.{u})
    (trPred : HigherObj M.Carrier → HigherObj M.Carrier → Prop) {d : ℕ}
    (hd : 7 ≤ d)
    (h : WellScopedChora d 0 choraFormBinAnteF = true)
    (x : HigherObj M.Carrier) (env : Fin d → HigherObj M.Carrier)
    (cEnv : Fin 0 → MetaClass M.Carrier) :
    ChoraEvalWith M trPred choraFormBinAnteF h x env cEnv ↔
      ∃ tv t1v t2v dv cdv l1v l2v : ℕ,
        ChoraEvalTerm M (var 6)
          (wellScoped_var (d := d) (k := 6) (by omega)) x env =
            baseObj M (M.natEmbed tv) ∧
        ChoraEvalTerm M (var 5)
          (wellScoped_var (d := d) (k := 5) (by omega)) x env =
            baseObj M (M.natEmbed t1v) ∧
        ChoraEvalTerm M (var 4)
          (wellScoped_var (d := d) (k := 4) (by omega)) x env =
            baseObj M (M.natEmbed t2v) ∧
        ChoraEvalTerm M (var 3)
          (wellScoped_var (d := d) (k := 3) (by omega)) x env =
            baseObj M (M.natEmbed dv) ∧
        ChoraEvalTerm M (var 2)
          (wellScoped_var (d := d) (k := 2) (by omega)) x env =
            baseObj M (M.natEmbed cdv) ∧
        ChoraEvalTerm M (var 1)
          (wellScoped_var (d := d) (k := 1) (by omega)) x env =
            baseObj M (M.natEmbed l1v) ∧
        ChoraEvalTerm M (var 0)
          (wellScoped_var (d := d) (by omega)) x env =
            baseObj M (M.natEmbed l2v) ∧
        tv ≤ 5 ∧ tv ≠ 4 ∧ t1v ≤ dv ∧ l1v = choraTermLen t1v ∧
        t2v ≤ dv ∧ l2v = choraTermLen t2v := by
  have hExp : WellScopedChora d 0 choraFormBinAnteF = true := h
  unfold choraFormBinAnteF at hExp
  rw [choraEvalWith_proof_irrel M trPred choraFormBinAnteF h hExp x env cEnv]
  unfold choraFormBinAnteF
  have hStdTag := wf_andF_left hExp
  have hR1 := wf_andF_right hExp
  have hEx := wf_andF_left hR1
  have hR2 := wf_andF_right hR1
  have hNot := wf_andF_left hR2
  have hR3 := wf_andF_right hR2
  have hStdCd := wf_andF_left hR3
  have hR4 := wf_andF_right hR3
  have hOk1 := wf_andF_left hR4
  have hOk2 := wf_andF_right hR4
  rw [andF_eval_canonical M trPred (stdNatF (var 6)) _ hStdTag hR1 x env cEnv]
  rw [andF_eval_canonical M trPred
    (existsF (andF (constNatF 5 (var 0)) (natLeF (var 7) (var 0))))
    _ hEx hR2 x env cEnv]
  rw [andF_eval_canonical M trPred (notF (constNatF 4 (var 6)))
    _ hNot hR3 x env cEnv]
  rw [andF_eval_canonical M trPred (stdNatF (var 2))
    _ hStdCd hR4 x env cEnv]
  rw [andF_eval_canonical M trPred
    (choraTermOkF (var 5) (var 3) (var 1))
    _ hOk1 hOk2 x env cEnv]
  constructor
  · rintro ⟨hTagEval, hExEval, hNotEval, hCdEval, hOk1Eval, hOk2Eval⟩
    have hv6 : WellScopedChoraTerm d (var 6) = true :=
      wellScoped_var (d := d) (k := 6) (by omega)
    have hv5 : WellScopedChoraTerm d (var 5) = true :=
      wellScoped_var (d := d) (k := 5) (by omega)
    have hv4 : WellScopedChoraTerm d (var 4) = true :=
      wellScoped_var (d := d) (k := 4) (by omega)
    have hv3 : WellScopedChoraTerm d (var 3) = true :=
      wellScoped_var (d := d) (k := 3) (by omega)
    have hv2 : WellScopedChoraTerm d (var 2) = true :=
      wellScoped_var (d := d) (k := 2) (by omega)
    have hv1 : WellScopedChoraTerm d (var 1) = true :=
      wellScoped_var (d := d) (k := 1) (by omega)
    have hv0 : WellScopedChoraTerm d (var 0) = true :=
      wellScoped_var (d := d) (by omega)
    rcases (stdNatF_eval M trPred (var 6) hStdTag hv6 x env cEnv).1 hTagEval with
      ⟨tv, htv⟩
    have hle5 := (choraFormBinExists_eval M trPred hd hEx x env cEnv tv htv).1 hExEval
    have hne4 : tv ≠ 4 := by
      intro ht4
      have hNotEval' := (notF_eval_canonical M trPred (constNatF 4 (var 6))
        (constNatF_wellScoped 4 hv6) x env cEnv).1 hNotEval
      apply hNotEval'
      apply (constNatF_eval M trPred 4 (var 6)
        (constNatF_wellScoped 4 hv6) hv6 x env cEnv).2
      simpa [ht4] using htv
    rcases (stdNatF_eval M trPred (var 2) hStdCd hv2 x env cEnv).1 hCdEval with
      ⟨cdv, hcdv⟩
    rcases (choraTermOkF_eval M trPred (var 5) (var 3) (var 1)
      hv5 hv3 hv1 hOk1 x env cEnv).1 hOk1Eval with
      ⟨t1v, dv1, l1v, hvt1, hvd1, hvl1, ht1le, hl1if⟩
    rcases (choraTermOkF_eval M trPred (var 4) (var 3) (var 0)
      hv4 hv3 hv0 hOk2 x env cEnv).1 hOk2Eval with
      ⟨t2v, dv2, l2v, hvt2, hvd2, hvl2, ht2le, hl2if⟩
    have hdv : dv2 = dv1 := by
      have heq := baseObj_injective M (hvd1.symm.trans hvd2)
      exact (M.natEmbed_inj heq).symm
    refine ⟨tv, t1v, t2v, dv1, cdv, l1v, l2v,
      htv, hvt1, hvt2, hvd1, hcdv, hvl1, hvl2,
      hle5, hne4, ht1le, ?_, ?_, ?_⟩
    · simpa only [choraTermLen_eq] using hl1if
    · omega
    · simpa only [choraTermLen_eq] using hl2if
  · rintro ⟨tv, t1v, t2v, dv, cdv, l1v, l2v,
      htv, hvt1, hvt2, hvd, hcdv, hvl1, hvl2,
      hle5, hne4, ht1le, hl1, ht2le, hl2⟩
    have hv6 : WellScopedChoraTerm d (var 6) = true :=
      wellScoped_var (d := d) (k := 6) (by omega)
    have hv5 : WellScopedChoraTerm d (var 5) = true :=
      wellScoped_var (d := d) (k := 5) (by omega)
    have hv4 : WellScopedChoraTerm d (var 4) = true :=
      wellScoped_var (d := d) (k := 4) (by omega)
    have hv3 : WellScopedChoraTerm d (var 3) = true :=
      wellScoped_var (d := d) (k := 3) (by omega)
    have hv2 : WellScopedChoraTerm d (var 2) = true :=
      wellScoped_var (d := d) (k := 2) (by omega)
    have hv1 : WellScopedChoraTerm d (var 1) = true :=
      wellScoped_var (d := d) (k := 1) (by omega)
    have hv0 : WellScopedChoraTerm d (var 0) = true :=
      wellScoped_var (d := d) (by omega)
    constructor
    · exact (stdNatF_eval M trPred (var 6) hStdTag hv6 x env cEnv).2 ⟨tv, htv⟩
    constructor
    · exact (choraFormBinExists_eval M trPred hd hEx x env cEnv tv htv).2 hle5
    constructor
    · apply (notF_eval_canonical M trPred (constNatF 4 (var 6))
        (constNatF_wellScoped 4 hv6) x env cEnv).2
      intro hconstEval
      have h4 := (constNatF_eval M trPred 4 (var 6)
        (constNatF_wellScoped 4 hv6) hv6 x env cEnv).1 hconstEval
      rw [htv] at h4
      have hv4 : tv = 4 := M.natEmbed_inj (baseObj_injective M h4)
      exact hne4 hv4
    constructor
    · exact (stdNatF_eval M trPred (var 2) hStdCd hv2 x env cEnv).2 ⟨cdv, hcdv⟩
    constructor
    · apply (choraTermOkF_eval M trPred (var 5) (var 3) (var 1)
        hv5 hv3 hv1 hOk1 x env cEnv).2
      refine ⟨t1v, dv, l1v, hvt1, hvd, hvl1, ht1le, ?_⟩
      simpa only [choraTermLen_eq] using hl1
    · apply (choraTermOkF_eval M trPred (var 4) (var 3) (var 0)
        hv4 hv3 hv0 hOk2 x env cEnv).2
      refine ⟨t2v, dv, l2v, hvt2, hvd, hvl2, ht2le, ?_⟩
      simpa only [choraTermLen_eq] using hl2

theorem choraFormCMemAnte_eval (M : UniverseModel.{u})
    (trPred : HigherObj M.Carrier → HigherObj M.Carrier → Prop) {d : ℕ}
    (hd : 5 ≤ d)
    (h : WellScopedChora d 0 choraFormCMemAnteF = true)
    (x : HigherObj M.Carrier) (env : Fin d → HigherObj M.Carrier)
    (cEnv : Fin 0 → MetaClass M.Carrier) :
    ChoraEvalWith M trPred choraFormCMemAnteF h x env cEnv ↔
      ∃ iv tv dv cdv ltv : ℕ,
        ChoraEvalTerm M (var 4)
          (wellScoped_var (d := d) (k := 4) (by omega)) x env =
            baseObj M (M.natEmbed iv) ∧
        ChoraEvalTerm M (var 3)
          (wellScoped_var (d := d) (k := 3) (by omega)) x env =
            baseObj M (M.natEmbed tv) ∧
        ChoraEvalTerm M (var 2)
          (wellScoped_var (d := d) (k := 2) (by omega)) x env =
            baseObj M (M.natEmbed dv) ∧
        ChoraEvalTerm M (var 1)
          (wellScoped_var (d := d) (k := 1) (by omega)) x env =
            baseObj M (M.natEmbed cdv) ∧
        ChoraEvalTerm M (var 0)
          (wellScoped_var (d := d) (by omega)) x env =
            baseObj M (M.natEmbed ltv) ∧
        iv < cdv ∧ tv ≤ dv ∧ ltv = choraTermLen tv := by
  have hExp : WellScopedChora d 0 choraFormCMemAnteF = true := h
  unfold choraFormCMemAnteF at hExp
  rw [choraEvalWith_proof_irrel M trPred choraFormCMemAnteF h hExp x env cEnv]
  unfold choraFormCMemAnteF
  have hStdI := wf_andF_left hExp
  have hR1 := wf_andF_right hExp
  have hStdCd := wf_andF_left hR1
  have hR2 := wf_andF_right hR1
  have hLt := wf_andF_left hR2
  have hOk := wf_andF_right hR2
  rw [andF_eval_canonical M trPred (stdNatF (var 4)) _ hStdI hR1 x env cEnv]
  rw [andF_eval_canonical M trPred (stdNatF (var 1)) _ hStdCd hR2 x env cEnv]
  rw [andF_eval_canonical M trPred (natLtF (var 4) (var 1))
    _ hLt hOk x env cEnv]
  constructor
  · rintro ⟨hIEval, hCdEval, hLtEval, hOkEval⟩
    have hv4 : WellScopedChoraTerm d (var 4) = true :=
      wellScoped_var (d := d) (k := 4) (by omega)
    have hv3 : WellScopedChoraTerm d (var 3) = true :=
      wellScoped_var (d := d) (k := 3) (by omega)
    have hv2 : WellScopedChoraTerm d (var 2) = true :=
      wellScoped_var (d := d) (k := 2) (by omega)
    have hv1 : WellScopedChoraTerm d (var 1) = true :=
      wellScoped_var (d := d) (k := 1) (by omega)
    have hv0 : WellScopedChoraTerm d (var 0) = true :=
      wellScoped_var (d := d) (by omega)
    rcases (stdNatF_eval M trPred (var 4) hStdI hv4 x env cEnv).1 hIEval with
      ⟨iv, hiv⟩
    rcases (stdNatF_eval M trPred (var 1) hStdCd hv1 x env cEnv).1 hCdEval with
      ⟨cdv, hcdv⟩
    have hlt := (natLtF_eval_nat M trPred (var 4) (var 1) hLt hv4 hv1
      x env cEnv iv cdv hiv hcdv).1 hLtEval
    rcases (choraTermOkF_eval M trPred (var 3) (var 2) (var 0)
      hv3 hv2 hv0 hOk x env cEnv).1 hOkEval with
      ⟨tv, dv, ltv, hvt, hvd, hvl, htle, hlif⟩
    refine ⟨iv, tv, dv, cdv, ltv, hiv, hvt, hvd, hcdv, hvl, hlt, htle, ?_⟩
    simpa only [choraTermLen_eq] using hlif
  · rintro ⟨iv, tv, dv, cdv, ltv, hiv, hvt, hvd, hcdv, hvl, hlt, htle, hl⟩
    have hv4 : WellScopedChoraTerm d (var 4) = true :=
      wellScoped_var (d := d) (k := 4) (by omega)
    have hv3 : WellScopedChoraTerm d (var 3) = true :=
      wellScoped_var (d := d) (k := 3) (by omega)
    have hv2 : WellScopedChoraTerm d (var 2) = true :=
      wellScoped_var (d := d) (k := 2) (by omega)
    have hv1 : WellScopedChoraTerm d (var 1) = true :=
      wellScoped_var (d := d) (k := 1) (by omega)
    have hv0 : WellScopedChoraTerm d (var 0) = true :=
      wellScoped_var (d := d) (by omega)
    constructor
    · exact (stdNatF_eval M trPred (var 4) hStdI hv4 x env cEnv).2 ⟨iv, hiv⟩
    constructor
    · exact (stdNatF_eval M trPred (var 1) hStdCd hv1 x env cEnv).2 ⟨cdv, hcdv⟩
    constructor
    · apply (natLtF_eval_nat M trPred (var 4) (var 1) hLt hv4 hv1
        x env cEnv iv cdv hiv hcdv).2 hlt
    · apply (choraTermOkF_eval M trPred (var 3) (var 2) (var 0)
        hv3 hv2 hv0 hOk x env cEnv).2
      refine ⟨tv, dv, ltv, hvt, hvd, hvl, htle, ?_⟩
      simpa only [choraTermLen_eq] using hl

theorem choraEvalTerm_var_two_pushes (M : UniverseModel.{u}) {d : ℕ}
    (cVal lVal x : HigherObj M.Carrier) (env : Fin d → HigherObj M.Carrier)
    (k : ℕ) (hk : k < d) (v : ℕ)
    (h : ChoraEvalTerm M (var k)
      (wellScoped_var (d := d) (k := k) (by omega)) x env =
        baseObj M (M.natEmbed v)) :
    ChoraEvalTerm M (var (k + 2))
      (wellScoped_var (d := d + 2) (k := k + 2) (by omega))
      x (choraPushEnv lVal (choraPushEnv cVal env)) =
        baseObj M (M.natEmbed v) := by
  have hkproof : WellScopedChoraTerm (d + 2) (var (k + 2)) = true :=
    wellScoped_var (d := d + 2) (k := k + 2) (by omega)
  have hstep1 := choraEvalTerm_var_succ_auto M (d := d + 1) (k := k + 1)
    lVal x (choraPushEnv cVal env) hkproof
  have hstep2 := choraEvalTerm_var_succ_auto M (d := d) (k := k)
    cVal x env (wellScoped_var_of_succ hkproof)
  have hp := choraEvalTerm_proof_irrel M d (var k)
    (wellScoped_var_of_succ (wellScoped_var_of_succ hkproof))
    (wellScoped_var (d := d) (k := k) (by omega)) x env
  calc
    ChoraEvalTerm M (var (k + 2)) hkproof x
        (choraPushEnv lVal (choraPushEnv cVal env)) =
      ChoraEvalTerm M (var (k + 1)) (wellScoped_var_of_succ hkproof) x
        (choraPushEnv cVal env) := hstep1
    _ = ChoraEvalTerm M (var k)
        (wellScoped_var_of_succ (wellScoped_var_of_succ hkproof)) x env := hstep2
    _ = ChoraEvalTerm M (var k)
        (wellScoped_var (d := d) (k := k) (by omega)) x env := hp
    _ = baseObj M (M.natEmbed v) := h

theorem choraEvalTerm_var_three_pushes (M : UniverseModel.{u}) {d : ℕ}
    (liVal cVal lVal x : HigherObj M.Carrier) (env : Fin d → HigherObj M.Carrier)
    (k : ℕ) (hk : k < d) (v : ℕ)
    (h : ChoraEvalTerm M (var k)
      (wellScoped_var (d := d) (k := k) (by omega)) x env =
        baseObj M (M.natEmbed v)) :
    ChoraEvalTerm M (var (k + 3))
      (wellScoped_var (d := d + 3) (k := k + 3) (by omega))
      x (choraPushEnv lVal (choraPushEnv cVal (choraPushEnv liVal env))) =
        baseObj M (M.natEmbed v) := by
  have hkproof : WellScopedChoraTerm (d + 3) (var (k + 3)) = true :=
    wellScoped_var (d := d + 3) (k := k + 3) (by omega)
  have hstep1 := choraEvalTerm_var_succ_auto M (d := d + 2) (k := k + 2)
    lVal x (choraPushEnv cVal (choraPushEnv liVal env)) hkproof
  have hstep2 := choraEvalTerm_var_succ_auto M (d := d + 1) (k := k + 1)
    cVal x (choraPushEnv liVal env) (wellScoped_var_of_succ hkproof)
  have hstep3 := choraEvalTerm_var_succ_auto M (d := d) (k := k)
    liVal x env (wellScoped_var_of_succ (wellScoped_var_of_succ hkproof))
  have hp := choraEvalTerm_proof_irrel M d (var k)
    (wellScoped_var_of_succ
      (wellScoped_var_of_succ (wellScoped_var_of_succ hkproof)))
    (wellScoped_var (d := d) (k := k) (by omega)) x env
  calc
    ChoraEvalTerm M (var (k + 3)) hkproof x
        (choraPushEnv lVal (choraPushEnv cVal (choraPushEnv liVal env))) =
      ChoraEvalTerm M (var (k + 2)) (wellScoped_var_of_succ hkproof) x
        (choraPushEnv cVal (choraPushEnv liVal env)) := hstep1
    _ = ChoraEvalTerm M (var (k + 1))
        (wellScoped_var_of_succ (wellScoped_var_of_succ hkproof)) x
        (choraPushEnv liVal env) := hstep2
    _ = ChoraEvalTerm M (var k)
        (wellScoped_var_of_succ
          (wellScoped_var_of_succ (wellScoped_var_of_succ hkproof))) x env := hstep3
    _ = ChoraEvalTerm M (var k)
        (wellScoped_var (d := d) (k := k) (by omega)) x env := hp
    _ = baseObj M (M.natEmbed v) := h
