/-
Copyright (c) 2026 Project Chora. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Project Chora
-/
module

public import Chora.LNGNRefSatTermClauses
public import Chora.FiniteSumDef
public import Chora.Hyper10Formula

/-!
# The relative step and its ten-fold iteration

This is the relative analogue of `Chora.FOUStepDef`.  The absolute truth
predicate is replaced by the relative one, `refFormSatF`, and the absolute
step is replaced by the relative step `refStepAtSF`.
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

/-- `fc` defines `m` inside `U(CNF(i))` through the relative formula truth. -/
def refDefInAtSF (i fc m : ChoraTerm) : ChoraFormula :=
  andF (stdNatF i) (andF (stdNatF fc) (andF (stdNatF m)
    (existsF (existsF (andF (univCarrierAtF (liftTerm 2 i) (var 1))
      (andF (isBlock1F (var 0))
        (andF (isLayer12LikeF (var 0))
          (andF (envEmptyF (var 0))
            (forallF (impF (andF (baseF (var 0)) (.m (var 0) (var 2)))
              (iffF (refFormSatF (liftTerm 3 i) (liftTerm 3 fc) (var 0) (var 1))
                (.e (var 0) (liftTerm 3 m)))))))))))))

/-- A number named by a relative closed formula of length at most `n`. -/
def refCandAtSF (n k : ChoraTerm) : ChoraFormula :=
  andF (stdNatF n) (andF (stdNatF k)
    (existsF (existsF (andF (stdNatF (var 1))
      (andF (natLtF (var 1) (liftTerm 2 n))
        (andF (lngnClosedLenLeF (var 0) (liftTerm 2 n))
          (refDefInAtSF (var 1) (var 0) (liftTerm 2 k))))))))

/-- The compact relative step, using an exact finite sum over the candidate set. -/
def refStepAtSF (n m : ChoraTerm) : ChoraFormula :=
  andF (stdNatF n) (andF (stdNatF m)
    (existsF (existsF
      (andF (forallF (impF (stdNatF (var 0))
        (iffF (.m (var 0) (var 2)) (refCandAtSF (liftTerm 3 n) (var 0)))))
        (andF (finiteSumF (var 1) (var 0))
          (succF (var 0) (liftTerm 2 m)))))))

/-- Base closure rule for the ten-step chain of pairs `(j, ref j)`. -/
def refIterBaseRuleF (T : ChoraTerm) : ChoraFormula :=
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

/-- Step closure rule for the ten-step relative chain. -/
def refIterStepRuleF (T : ChoraTerm) : ChoraFormula :=
  forallF (forallF (forallF (forallF (forallF (forallF (forallF
    (impF
      (andF (constNatF 10 (var 6))
        (andF (stdNatF (var 5))
          (andF (natLtF (var 5) (var 6))
            (andF (succF (var 5) (var 4))
              (andF (natPairF (var 5) (var 3) (var 1))
                (andF (.m (var 1) (liftTerm 7 T))
                  (andF (refStepAtSF (var 3) (var 2))
                    (natPairF (var 4) (var 2) (var 0)))))))))
      (.m (var 0) (liftTerm 7 T)))))))))

/-- `res` is the tenth iterate of the relative step above `hyper10`. -/
def refIter10AtSF (res : ChoraTerm) : ChoraFormula :=
  andF (stdNatF res)
    (forallF (impF
      (andF (refIterBaseRuleF (var 0)) (refIterStepRuleF (var 0)))
      (existsF (existsF (andF (constNatF 10 (var 1))
        (andF (natPairF (var 1) (liftTerm 3 res) (var 0))
          (.m (var 0) (var 2))))))))

theorem refDefInAtSF_wellScoped {d : ℕ} {i fc m : ChoraTerm}
    (hi : WellScopedChoraTerm d i = true)
    (hfc : WellScopedChoraTerm d fc = true)
    (hm : WellScopedChoraTerm d m = true) :
    WellScopedChora d 1 (refDefInAtSF i fc m) = true := by
  unfold refDefInAtSF
  apply andF_wellScoped
  · exact stdNatF_wellScoped hi
  apply andF_wellScoped
  · exact stdNatF_wellScoped hfc
  apply andF_wellScoped
  · exact stdNatF_wellScoped hm
  apply existsF_wellScoped
  apply existsF_wellScoped
  apply andF_wellScoped
  · exact wellScopedChora_mono_cd (Nat.zero_le 1)
      (univCarrierAtF_wellScoped (wellScoped_liftTerm 2 hi)
        (wellScoped_var (d := d + 2) (k := 1) (by omega)))
  apply andF_wellScoped
  · exact wellScopedChora_mono_cd (Nat.zero_le 1)
      (isBlock1F_wellScoped (wellScoped_var (d := d + 2) (by omega)))
  apply andF_wellScoped
  · exact wellScopedChora_mono_cd (Nat.zero_le 1)
      (isLayer12LikeF_wellScoped (wellScoped_var (d := d + 2) (by omega)))
  apply andF_wellScoped
  · exact wellScopedChora_mono_cd (Nat.zero_le 1)
      (envEmptyF_wellScoped (wellScoped_var (d := d + 2) (by omega)))
  apply forallF_wellScoped
  apply impF_wellScoped
  · apply andF_wellScoped
    · exact wellScopedChora_mono_cd (Nat.zero_le 1)
        (baseF_wellScoped (wellScoped_var (d := d + 3) (by omega)))
    · exact wellScopedChora_mono_cd (Nat.zero_le 1)
        (memF_wellScoped (wellScoped_var (d := d + 3) (by omega))
          (wellScoped_var (d := d + 3) (k := 2) (by omega)))
  apply iffF_wellScoped
  · exact refFormSatF_wellScoped (wellScoped_liftTerm 3 hi)
      (wellScoped_liftTerm 3 hfc) (wellScoped_var (d := d + 3) (by omega))
      (wellScoped_var (d := d + 3) (k := 1) (by omega))
  · exact wellScopedChora_mono_cd (Nat.zero_le 1)
      (eqF_wellScoped (wellScoped_var (d := d + 3) (by omega))
        (wellScoped_liftTerm 3 hm))

theorem refCandAtSF_wellScoped {d : ℕ} {n k : ChoraTerm}
    (hn : WellScopedChoraTerm d n = true) (hk : WellScopedChoraTerm d k = true) :
    WellScopedChora d 1 (refCandAtSF n k) = true := by
  unfold refCandAtSF
  apply andF_wellScoped
  · exact stdNatF_wellScoped hn
  apply andF_wellScoped
  · exact stdNatF_wellScoped hk
  apply existsF_wellScoped
  apply existsF_wellScoped
  apply andF_wellScoped
  · exact stdNatF_wellScoped (wellScoped_var (d := d + 2) (k := 1) (by omega))
  apply andF_wellScoped
  · exact natLtF_wellScoped (wellScoped_var (d := d + 2) (k := 1) (by omega))
      (wellScoped_liftTerm 2 hn)
  apply andF_wellScoped
  · exact wellScopedChora_mono_cd (Nat.zero_le 1)
      (lngnClosedLenLeF_wellScoped (wellScoped_var (d := d + 2) (by omega))
        (wellScoped_liftTerm 2 hn))
  · exact refDefInAtSF_wellScoped (wellScoped_var (d := d + 2) (k := 1) (by omega))
      (wellScoped_var (d := d + 2) (by omega)) (wellScoped_liftTerm 2 hk)

theorem refStepAtSF_wellScoped {d : ℕ} {n m : ChoraTerm}
    (hn : WellScopedChoraTerm d n = true) (hm : WellScopedChoraTerm d m = true) :
    WellScopedChora d 1 (refStepAtSF n m) = true := by
  unfold refStepAtSF
  apply andF_wellScoped
  · exact stdNatF_wellScoped hn
  apply andF_wellScoped
  · exact stdNatF_wellScoped hm
  apply existsF_wellScoped
  apply existsF_wellScoped
  apply andF_wellScoped
  · apply forallF_wellScoped
    apply impF_wellScoped
    · exact stdNatF_wellScoped (wellScoped_var (d := d + 3) (by omega))
    · apply iffF_wellScoped
      · exact memF_wellScoped (wellScoped_var (d := d + 3) (by omega))
          (wellScoped_var (d := d + 3) (k := 2) (by omega))
      · exact refCandAtSF_wellScoped (wellScoped_liftTerm 3 hn)
          (wellScoped_var (d := d + 3) (by omega))
  apply andF_wellScoped
  · exact wellScopedChora_mono_cd (Nat.zero_le 1)
      (finiteSumF_wellScoped (wellScoped_var (d := d + 2) (k := 1) (by omega))
        (wellScoped_var (d := d + 2) (by omega)))
  · exact succF_wellScoped (wellScoped_var (d := d + 2) (by omega))
      (wellScoped_liftTerm 2 hm)

theorem refIterBaseRuleF_wellScoped {d : ℕ} {T : ChoraTerm}
    (hT : WellScopedChoraTerm d T = true) :
    WellScopedChora d 0 (refIterBaseRuleF T) = true := by
  unfold refIterBaseRuleF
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

theorem refIterStepRuleF_wellScoped {d : ℕ} {T : ChoraTerm}
    (hT : WellScopedChoraTerm d T = true) :
    WellScopedChora d 1 (refIterStepRuleF T) = true := by
  unfold refIterStepRuleF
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
    · exact refStepAtSF_wellScoped (wellScoped_var (d := d + 7) (k := 3) (by omega))
        (wellScoped_var (d := d + 7) (k := 2) (by omega))
    · exact wellScopedChora_mono_cd (Nat.zero_le 1)
        (natPairF_wellScoped (wellScoped_var (d := d + 7) (k := 4) (by omega))
          (wellScoped_var (d := d + 7) (k := 2) (by omega))
          (wellScoped_var (d := d + 7) (by omega)))
  · exact wellScopedChora_mono_cd (Nat.zero_le 1)
      (memF_wellScoped (wellScoped_var (d := d + 7) (by omega))
        (wellScoped_liftTerm 7 hT))

theorem refIter10AtSF_wellScoped {d : ℕ} {res : ChoraTerm}
    (hres : WellScopedChoraTerm d res = true) :
    WellScopedChora d 1 (refIter10AtSF res) = true := by
  unfold refIter10AtSF
  apply andF_wellScoped
  · exact wellScopedChora_mono_cd (Nat.zero_le 1) (stdNatF_wellScoped hres)
  apply forallF_wellScoped
  apply impF_wellScoped
  · apply andF_wellScoped
    · exact wellScopedChora_mono_cd (Nat.zero_le 1)
        (refIterBaseRuleF_wellScoped (wellScoped_var (d := d + 1) (by omega)))
    · exact refIterStepRuleF_wellScoped (wellScoped_var (d := d + 1) (by omega))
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

theorem refDefInAtSF_noTr (i fc m : ChoraTerm) :
    noTr (refDefInAtSF i fc m) = true := by
  simp [refDefInAtSF, andF, existsF, forallF, impF, iffF, notF, noTr,
    stdNatF_noTr, univCarrierAtF_noTr, isBlock1F_noTr, isLayer12LikeF_noTr,
    envEmptyF_noTr, baseF_noTr, refFormSatF_noTr]

theorem refCandAtSF_noTr (n k : ChoraTerm) :
    noTr (refCandAtSF n k) = true := by
  simp [refCandAtSF, andF, existsF, noTr, stdNatF_noTr, natLtF_noTr,
    lngnClosedLenLeF_noTr, refDefInAtSF_noTr]

theorem refStepAtSF_noTr (n m : ChoraTerm) :
    noTr (refStepAtSF n m) = true := by
  simp [refStepAtSF, andF, existsF, forallF, impF, iffF, notF, noTr,
    stdNatF_noTr, finiteSumF_noTr, succF_noTr, refCandAtSF_noTr]

theorem refIterBaseRuleF_noTr (T : ChoraTerm) :
    noTr (refIterBaseRuleF T) = true := by
  simp [refIterBaseRuleF, andF, existsF, forallF, impF, notF, noTr,
    constNatF_noTr, hyperGraphF_noTr, zeroF_noTr, natPairF_noTr]

theorem refIterStepRuleF_noTr (T : ChoraTerm) :
    noTr (refIterStepRuleF T) = true := by
  simp [refIterStepRuleF, andF, forallF, impF, notF, noTr,
    constNatF_noTr, stdNatF_noTr, natLtF_noTr, succF_noTr,
    natPairF_noTr, refStepAtSF_noTr]

theorem refIter10AtSF_noTr (res : ChoraTerm) :
    noTr (refIter10AtSF res) = true := by
  simp [refIter10AtSF, andF, forallF, impF, notF, existsF, noTr,
    stdNatF_noTr, constNatF_noTr, natPairF_noTr,
    refIterBaseRuleF_noTr, refIterStepRuleF_noTr]

theorem refDefInAtSF_len_le (i fc m : ChoraTerm) :
    (refDefInAtSF i fc m).len ≤ 100000000000000 *
      ((encodeChoraTerm i).length + (encodeChoraTerm fc).length +
        (encodeChoraTerm m).length) + 10 ^ 30 := by
  have huc := univCarrierAtF_len_le (liftTerm 2 i) (var 1)
  have hi2 := liftTerm_len_le 2 i
  have hblk := isBlock1F_len_le (var 0)
  have hlay := isLayer12LikeF_len_le (var 0)
  have hempty := envEmptyF_len_le (var 0)
  have hbase := baseF_len_le (var 0)
  have hmem := memF_len (var 0) (var 2)
  have h0 := var_len 0
  have h1 := var_len 1
  have h2 := var_len 2
  have hfs := refFormSatF_len_le (liftTerm 3 i) (liftTerm 3 fc) (var 0) (var 1)
  have hi3 := liftTerm_len_le 3 i
  have hfc3 := liftTerm_len_le 3 fc
  have hm3 := liftTerm_len_le 3 m
  have hs1 := stdNatF_len_le i
  have hs2 := stdNatF_len_le fc
  have hs3 := stdNatF_len_le m
  simp only [refDefInAtSF, existsF_len, andF_len, forallF_len, impF_len,
    iffF_len, eqF_len]
  omega

theorem refCandAtSF_len_le (n k : ChoraTerm) :
    (refCandAtSF n k).len ≤ 1000000000000000 *
      ((encodeChoraTerm n).length + (encodeChoraTerm k).length) + 10 ^ 40 := by
  have hdef := refDefInAtSF_len_le (var 1) (var 0) (liftTerm 2 k)
  have hcl := lngnClosedLenLeF_len_le (var 0) (liftTerm 2 n)
  have hn2 := liftTerm_len_le 2 n
  have hk2 := liftTerm_len_le 2 k
  have h0 := var_len 0
  have h1 := var_len 1
  have hs1 := stdNatF_len_le n
  have hs2 := stdNatF_len_le k
  have hs3 := stdNatF_len_le (var 1)
  have hlt := natLtF_len (var 1) (liftTerm 2 n)
  simp only [refCandAtSF, existsF_len, andF_len]
  omega

theorem refStepAtSF_len_le (n m : ChoraTerm) :
    (refStepAtSF n m).len ≤ 10000000000000000 *
      ((encodeChoraTerm n).length + (encodeChoraTerm m).length) + 10 ^ 50 := by
  have hcand := refCandAtSF_len_le (liftTerm 3 n) (var 0)
  have hn3 := liftTerm_len_le 3 n
  have h0 := var_len 0
  have h1 := var_len 1
  have h2 := var_len 2
  have hmem := memF_len (var 0) (var 2)
  have hs0 := stdNatF_len_le (var 0)
  have hs1 := stdNatF_len_le n
  have hs2 := stdNatF_len_le m
  have hfs := finiteSumF_len_le (var 1) (var 0)
  have hsucc := succF_len_le (var 0) (liftTerm 2 m)
  have hm2 := liftTerm_len_le 2 m
  simp only [refStepAtSF, existsF_len, andF_len, forallF_len, impF_len,
    iffF_len]
  omega

theorem refIterBaseRuleF_len_le (T : ChoraTerm) :
    (refIterBaseRuleF T).len ≤ 100000000000000 * (encodeChoraTerm T).length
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
  simp only [refIterBaseRuleF, forallF_len, impF_len, andF_len,
    existsF_len, memF_len]
  omega

theorem refIterStepRuleF_len_le (T : ChoraTerm) :
    (refIterStepRuleF T).len ≤ 100000000000000 * (encodeChoraTerm T).length
      + 10 ^ 60 := by
  have hstep := refStepAtSF_len_le (var 3) (var 2)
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
  simp only [refIterStepRuleF, forallF_len, impF_len, andF_len]
  omega

theorem refIter10AtSF_len_le (res : ChoraTerm) :
    (refIter10AtSF res).len ≤ 100000000000000 * (encodeChoraTerm res).length
      + 10 ^ 70 := by
  have hbase := refIterBaseRuleF_len_le (var 0)
  have hstep := refIterStepRuleF_len_le (var 0)
  have hres := liftTerm_len_le 3 res
  have h0 := var_len 0
  have h1 := var_len 1
  have h2 := var_len 2
  have hc := constNatF_len_le 10 (var 1)
  have hnp := natPairF_len_le (var 1) (liftTerm 3 res) (var 0)
  have hm := memF_len (var 0) (var 2)
  have hs := stdNatF_len_le res
  simp only [refIter10AtSF, forallF_len, impF_len, andF_len,
    existsF_len]
  omega

end
