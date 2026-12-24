/-
Copyright (c) 2026 Project Chora. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Project Chora
-/
module

public import Chora.ChoraAST
public import Chora.LNGNAstCode

/-!
# Chora term codes and object-language components

This module recovers Chora terms from natural numbers, records the exact
length equations of the ten constructors, and provides the reusable
object-language components used by the Stage 3C closure rules.
-/

set_option linter.style.longLine false
set_option linter.unusedSimpArgs false
set_option linter.style.multiGoal false
@[expose] public section

universe u

/-- Recover a Chora term from its natural-number code. -/
def choraTermOfNat : ℕ → ChoraTerm
  | 0 => .x
  | k + 1 => .b (idxOfNat k)

private theorem idxOfNat_toChoraIndex (i : ChoraIndex) : idxOfNat i.toNat = i := by
  induction i with
  | z => rfl
  | s i ih => simp [ChoraIndex.toNat, idxOfNat, ih]

/-- The recovered term has the original natural code. -/
theorem astNatTerm_choraTermOfNat (k : ℕ) : astNatTerm (choraTermOfNat k) = k := by
  cases k with
  | zero => rfl
  | succ k => simp [choraTermOfNat, astNatTerm, idxOfNat_toNat]

/-- Recovering the code of a term gives back the term. -/
theorem choraTermOfNat_astNatTerm (t : ChoraTerm) :
    choraTermOfNat (astNatTerm t) = t := by
  cases t with
  | x => rfl
  | b i => simp [choraTermOfNat, astNatTerm, idxOfNat_toChoraIndex]

/-- A recovered term is well-scoped exactly when its code fits below `d`. -/
theorem wellScopedChoraTerm_choraTermOfNat_iff (d k : ℕ) :
    WellScopedChoraTerm d (choraTermOfNat k) = true ↔ k ≤ d := by
  cases k with
  | zero => simp [choraTermOfNat, WellScopedChoraTerm]
  | succ k =>
      simp only [choraTermOfNat, WellScopedChoraTerm, idxOfNat_toNat, decide_eq_true_eq]
      omega

/-- Encoded length of a recovered term. -/
theorem encodeChoraTerm_len_choraTermOfNat (k : ℕ) :
    (encodeChoraTerm (choraTermOfNat k)).length = if k = 0 then 1 else k + 1 := by
  cases k with
  | zero => rfl
  | succ k =>
      simp [choraTermOfNat, encodeChoraTerm, encodeChoraIdx_len, idxOfNat_toNat]

/-- Encoded length of the term recovered from a natural code. -/
def choraTermLen (n : ℕ) : ℕ :=
  (encodeChoraTerm (choraTermOfNat n)).length

theorem choraTermLen_eq (n : ℕ) :
    choraTermLen n = if n = 0 then 1 else n + 1 :=
  encodeChoraTerm_len_choraTermOfNat n

theorem choraLen_e (t₁ t₂ : ChoraTerm) :
    (ChoraFormula.e t₁ t₂).len =
      (encodeChoraTerm t₁).length + (encodeChoraTerm t₂).length + 1 := by
  simp [ChoraFormula.len, ChoraFormula.encode, List.length_append, Nat.add_assoc, Nat.add_comm]

theorem choraLen_m (t₁ t₂ : ChoraTerm) :
    (ChoraFormula.m t₁ t₂).len =
      (encodeChoraTerm t₁).length + (encodeChoraTerm t₂).length + 1 := by
  simp [ChoraFormula.len, ChoraFormula.encode, List.length_append, Nat.add_assoc, Nat.add_comm]

theorem choraLen_u (t₁ t₂ : ChoraTerm) :
    (ChoraFormula.u t₁ t₂).len =
      (encodeChoraTerm t₁).length + (encodeChoraTerm t₂).length + 1 := by
  simp [ChoraFormula.len, ChoraFormula.encode, List.length_append, Nat.add_assoc, Nat.add_comm]

theorem choraLen_h (t₁ t₂ : ChoraTerm) :
    (ChoraFormula.h t₁ t₂).len =
      (encodeChoraTerm t₁).length + (encodeChoraTerm t₂).length + 1 := by
  simp [ChoraFormula.len, ChoraFormula.encode, List.length_append, Nat.add_assoc, Nat.add_comm]

theorem choraLen_cMem (i : ChoraIndex) (t : ChoraTerm) :
    (ChoraFormula.cMem i t).len = (i.toNat + 1) + (encodeChoraTerm t).length + 1 := by
  simp [ChoraFormula.len, ChoraFormula.encode, encodeChoraIdx_len]

theorem choraLen_tr (t₁ t₂ : ChoraTerm) :
    (ChoraFormula.tr t₁ t₂).len =
      (encodeChoraTerm t₁).length + (encodeChoraTerm t₂).length + 1 := by
  simp [ChoraFormula.len, ChoraFormula.encode, List.length_append, Nat.add_assoc, Nat.add_comm]

theorem choraLen_n (φ : ChoraFormula) : (ChoraFormula.n φ).len = φ.len + 1 := rfl

theorem choraLen_c (φ ψ : ChoraFormula) :
    (ChoraFormula.c φ ψ).len = φ.len + ψ.len + 1 := by
  simp [ChoraFormula.len, ChoraFormula.encode, List.length_append]

theorem choraLen_q (φ : ChoraFormula) : (ChoraFormula.q φ).len = φ.len + 1 := rfl

theorem choraLen_qClass (φ : ChoraFormula) :
    (ChoraFormula.qClass φ).len = φ.len + 1 := rfl

/-- The zero-quantifier check that a term is a standard natural and `l` is its
exact encoded length. -/
def choraTermOkF (t d l : ChoraTerm) : ChoraFormula :=
  andF (stdNatF t)
    (andF (stdNatF d)
      (andF (stdNatF l)
        (andF (natLeF t d)
          (orF (andF (zeroF t) (constNatF 1 l))
            (andF (notF (zeroF t)) (succF t l))))))

theorem choraTermOkF_wellScoped {dep : ℕ} {t d l : ChoraTerm}
    (ht : WellScopedChoraTerm dep t = true)
    (hd : WellScopedChoraTerm dep d = true)
    (hl : WellScopedChoraTerm dep l = true) :
    WellScopedChora dep 0 (choraTermOkF t d l) = true := by
  unfold choraTermOkF
  apply andF_wellScoped
  · exact stdNatF_wellScoped ht
  apply andF_wellScoped
  · exact stdNatF_wellScoped hd
  apply andF_wellScoped
  · exact stdNatF_wellScoped hl
  apply andF_wellScoped
  · exact natLeF_wellScoped ht hd
  apply orF_wellScoped
  · exact andF_wellScoped (zeroF_wellScoped ht) (constNatF_wellScoped 1 hl)
  · exact andF_wellScoped (notF_wellScoped (zeroF_wellScoped ht))
      (succF_wellScoped ht hl)

theorem choraTermOkF_noTr (t d l : ChoraTerm) :
    noTr (choraTermOkF t d l) = true := by
  simp [choraTermOkF, noTr, andF, orF, notF, stdNatF_noTr, natLeF_noTr, zeroF_noTr,
    constNatF_noTr, succF_noTr]

theorem choraTermOkF_len_le (t d l : ChoraTerm) :
    (choraTermOkF t d l).len ≤
      100 * ((encodeChoraTerm t).length + (encodeChoraTerm d).length +
        (encodeChoraTerm l).length) + 6000 := by
  have ht := stdNatF_len_le t
  have hd := stdNatF_len_le d
  have hl := stdNatF_len_le l
  have hle := natLeF_len_le t d
  have hz := zeroF_len_le t
  have hc := constNatF_len_le 1 l
  have hnot := notF_len (zeroF t)
  have hs := succF_len_le t l
  simp only [choraTermOkF, andF_len, orF_len, notF_len]
  omega

/-- Add two terms and then take a successor: `c = a + b + 1`. -/
def addSuccF (a b c : ChoraTerm) : ChoraFormula :=
  existsF (andF (addF (liftTerm 1 a) (liftTerm 1 b) (var 0))
    (succF (var 0) (liftTerm 1 c)))

theorem addSuccF_wellScoped {dep : ℕ} {a b c : ChoraTerm}
    (ha : WellScopedChoraTerm dep a = true)
    (hb : WellScopedChoraTerm dep b = true)
    (hc : WellScopedChoraTerm dep c = true) :
    WellScopedChora dep 0 (addSuccF a b c) = true := by
  unfold addSuccF
  apply existsF_wellScoped
  apply andF_wellScoped
  · exact addF_wellScoped (wellScoped_liftTerm 1 ha) (wellScoped_liftTerm 1 hb)
      (wellScoped_var (d := dep + 1) (by omega))
  · exact succF_wellScoped (wellScoped_var (d := dep + 1) (by omega))
      (wellScoped_liftTerm 1 hc)

theorem addSuccF_noTr (a b c : ChoraTerm) : noTr (addSuccF a b c) = true := by
  simp [addSuccF, noTr, existsF, andF, addF_noTr, succF_noTr]

theorem addSuccF_len_le (a b c : ChoraTerm) :
    (addSuccF a b c).len ≤
      400 * ((encodeChoraTerm a).length + (encodeChoraTerm b).length +
        (encodeChoraTerm c).length) + 40000 := by
  have ha := liftTerm_len_le 1 a
  have hb := liftTerm_len_le 1 b
  have hc := liftTerm_len_le 1 c
  have hv := var_len 0
  have hadd := addF_len_le (liftTerm 1 a) (liftTerm 1 b) (var 0)
  have hsucc := succF_len_le (var 0) (liftTerm 1 c)
  simp only [addSuccF, existsF_len, andF_len]
  omega

/-- Pair two terms, pair the tag with the result, and take a successor. -/
def pairTaggedVarF (tag a b res : ChoraTerm) : ChoraFormula :=
  existsF (existsF
    (andF (natPairF (liftTerm 2 a) (liftTerm 2 b) (var 1))
      (andF (natPairF (liftTerm 2 tag) (var 1) (var 0))
        (succF (var 0) (liftTerm 2 res)))))

theorem pairTaggedVarF_wellScoped {dep : ℕ} {tag a b res : ChoraTerm}
    (htag : WellScopedChoraTerm dep tag = true)
    (ha : WellScopedChoraTerm dep a = true)
    (hb : WellScopedChoraTerm dep b = true)
    (hr : WellScopedChoraTerm dep res = true) :
    WellScopedChora dep 0 (pairTaggedVarF tag a b res) = true := by
  unfold pairTaggedVarF
  apply existsF_wellScoped
  apply existsF_wellScoped
  apply andF_wellScoped
  · exact natPairF_wellScoped (wellScoped_liftTerm 2 ha) (wellScoped_liftTerm 2 hb)
      (wellScoped_var (d := dep + 2) (k := 1) (by omega))
  apply andF_wellScoped
  · exact natPairF_wellScoped (wellScoped_liftTerm 2 htag)
      (wellScoped_var (d := dep + 2) (k := 1) (by omega))
      (wellScoped_var (d := dep + 2) (by omega))
  · exact succF_wellScoped (wellScoped_var (d := dep + 2) (by omega))
      (wellScoped_liftTerm 2 hr)

theorem pairTaggedVarF_noTr (tag a b res : ChoraTerm) :
    noTr (pairTaggedVarF tag a b res) = true := by
  simp [pairTaggedVarF, noTr, existsF, andF, natPairF_noTr, succF_noTr]

theorem pairTaggedVarF_len_le (tag a b res : ChoraTerm) :
    (pairTaggedVarF tag a b res).len ≤
      20000 * ((encodeChoraTerm tag).length + (encodeChoraTerm a).length +
        (encodeChoraTerm b).length + (encodeChoraTerm res).length) + 2000000 := by
  have hp1 := natPairF_len_le (liftTerm 2 a) (liftTerm 2 b) (var 1)
  have hp2 := natPairF_len_le (liftTerm 2 tag) (var 1) (var 0)
  have hs := succF_len_le (var 0) (liftTerm 2 res)
  have htag := liftTerm_len_le 2 tag
  have ha := liftTerm_len_le 2 a
  have hb := liftTerm_len_le 2 b
  have hr := liftTerm_len_le 2 res
  have hv0 := var_len 0
  have hv1 := var_len 1
  simp only [pairTaggedVarF, existsF_len, andF_len]
  omega

/-- Pair two terms and wrap the pair in the fixed tagged code `tag`. -/
def choraTagPairF (tag : ℕ) (a b res : ChoraTerm) : ChoraFormula :=
  existsF (andF (natPairF (liftTerm 1 a) (liftTerm 1 b) (var 0))
    (taggedCodeF tag (var 0) (liftTerm 1 res)))

theorem choraTagPairF_wellScoped {dep : ℕ} {tag : ℕ} {a b res : ChoraTerm}
    (ha : WellScopedChoraTerm dep a = true)
    (hb : WellScopedChoraTerm dep b = true)
    (hr : WellScopedChoraTerm dep res = true) :
    WellScopedChora dep 0 (choraTagPairF tag a b res) = true := by
  unfold choraTagPairF
  apply existsF_wellScoped
  apply andF_wellScoped
  · exact natPairF_wellScoped (wellScoped_liftTerm 1 ha) (wellScoped_liftTerm 1 hb)
      (wellScoped_var (d := dep + 1) (by omega))
  · exact taggedCodeF_wellScoped (tag := tag)
      (wellScoped_var (d := dep + 1) (by omega)) (wellScoped_liftTerm 1 hr)

theorem choraTagPairF_noTr (tag : ℕ) (a b res : ChoraTerm) :
    noTr (choraTagPairF tag a b res) = true := by
  simp [choraTagPairF, noTr, existsF, andF, natPairF_noTr, taggedCodeF_noTr]

theorem choraTagPairF_len_le (tag : ℕ) (a b res : ChoraTerm) :
    (choraTagPairF tag a b res).len ≤
      100000 * ((encodeChoraTerm a).length + (encodeChoraTerm b).length +
        (encodeChoraTerm res).length) + 1000 * tag + 12000000 := by
  have hp := natPairF_len_le (liftTerm 1 a) (liftTerm 1 b) (var 0)
  have ht := taggedCodeF_len_le tag (var 0) (liftTerm 1 res)
  have ha := liftTerm_len_le 1 a
  have hb := liftTerm_len_le 1 b
  have hr := liftTerm_len_le 1 res
  have hv := var_len 0
  simp only [choraTagPairF, existsF_len, andF_len]
  omega

/-- `p` is the four-tuple code of `c,d,cd,l` and belongs to `S`. -/
def choraCode4MemF (c d cd l S : ChoraTerm) : ChoraFormula :=
  existsF (andF
    (code4F (liftTerm 1 c) (liftTerm 1 d) (liftTerm 1 cd) (liftTerm 1 l) (var 0))
    (.m (var 0) (liftTerm 1 S)))

theorem choraCode4MemF_wellScoped {dep : ℕ} {c d cd l S : ChoraTerm}
    (hc : WellScopedChoraTerm dep c = true)
    (hd : WellScopedChoraTerm dep d = true)
    (hcd : WellScopedChoraTerm dep cd = true)
    (hl : WellScopedChoraTerm dep l = true)
    (hS : WellScopedChoraTerm dep S = true) :
    WellScopedChora dep 0 (choraCode4MemF c d cd l S) = true := by
  unfold choraCode4MemF
  apply existsF_wellScoped
  apply andF_wellScoped
  · exact code4F_wellScoped (wellScoped_liftTerm 1 hc) (wellScoped_liftTerm 1 hd)
      (wellScoped_liftTerm 1 hcd) (wellScoped_liftTerm 1 hl)
      (wellScoped_var (d := dep + 1) (by omega))
  · exact memF_wellScoped (wellScoped_var (d := dep + 1) (by omega))
      (wellScoped_liftTerm 1 hS)

theorem choraCode4MemF_noTr (c d cd l S : ChoraTerm) :
    noTr (choraCode4MemF c d cd l S) = true := by
  simp [choraCode4MemF, noTr, existsF, andF, code4F_noTr]

theorem choraCode4MemF_len_le (c d cd l S : ChoraTerm) :
    (choraCode4MemF c d cd l S).len ≤
      20000 * ((encodeChoraTerm c).length + (encodeChoraTerm d).length +
        (encodeChoraTerm cd).length + (encodeChoraTerm l).length) +
        (encodeChoraTerm S).length + 2200000 := by
  have hcode := code4F_len_le (liftTerm 1 c) (liftTerm 1 d) (liftTerm 1 cd)
    (liftTerm 1 l) (var 0)
  have hc := liftTerm_len_le 1 c
  have hd := liftTerm_len_le 1 d
  have hcd := liftTerm_len_le 1 cd
  have hl := liftTerm_len_le 1 l
  have hS := liftTerm_len_le 1 S
  have hv := var_len 0
  have hmem := memF_len (var 0) (liftTerm 1 S)
  simp only [choraCode4MemF, existsF_len, andF_len]
  omega

theorem stdNatF_eval_nat_true (M : UniverseModel.{u})
    (trPred : HigherObj M.Carrier → HigherObj M.Carrier → Prop) {dep : ℕ}
    (t : ChoraTerm) {ht : WellScopedChoraTerm dep t = true}
    {h : WellScopedChora dep 0 (stdNatF t) = true}
    {a : HigherObj M.Carrier} {env : Fin dep → HigherObj M.Carrier}
    {cEnv : Fin 0 → MetaClass M.Carrier} (k : ℕ)
    (hk : ChoraEvalTerm M t ht a env = baseObj M (M.natEmbed k)) :
    ChoraEvalWith M trPred (stdNatF t) h a env cEnv ↔ True := by
  rw [stdNatF_eval M trPred t h ht a env cEnv]
  constructor
  · intro _
    trivial
  · intro _
    exact ⟨k, hk⟩

theorem zeroF_eval_nat_eq (M : UniverseModel.{u})
    (trPred : HigherObj M.Carrier → HigherObj M.Carrier → Prop) {dep : ℕ}
    (t : ChoraTerm) {ht : WellScopedChoraTerm dep t = true}
    {h : WellScopedChora dep 0 (zeroF t) = true}
    {a : HigherObj M.Carrier} {env : Fin dep → HigherObj M.Carrier}
    {cEnv : Fin 0 → MetaClass M.Carrier} (k : ℕ)
    (hk : ChoraEvalTerm M t ht a env = baseObj M (M.natEmbed k)) :
    ChoraEvalWith M trPred (zeroF t) h a env cEnv ↔ k = 0 := by
  rw [zeroF_eval M trPred t h ht a env cEnv, hk]
  simp only [(baseObj_injective M).eq_iff, M.natEmbed_inj.eq_iff]

theorem constNatF_eval_nat_eq (M : UniverseModel.{u})
    (trPred : HigherObj M.Carrier → HigherObj M.Carrier → Prop) {dep : ℕ}
    (k : ℕ) (t : ChoraTerm) {ht : WellScopedChoraTerm dep t = true}
    {h : WellScopedChora dep 0 (constNatF k t) = true}
    {a : HigherObj M.Carrier} {env : Fin dep → HigherObj M.Carrier}
    {cEnv : Fin 0 → MetaClass M.Carrier} (m : ℕ)
    (hm : ChoraEvalTerm M t ht a env = baseObj M (M.natEmbed m)) :
    ChoraEvalWith M trPred (constNatF k t) h a env cEnv ↔ m = k := by
  rw [constNatF_eval M trPred k t h ht a env cEnv, hm]
  simp only [(baseObj_injective M).eq_iff, M.natEmbed_inj.eq_iff]

theorem natLeF_eval_nat_rewrite (M : UniverseModel.{u})
    (trPred : HigherObj M.Carrier → HigherObj M.Carrier → Prop) {dep : ℕ}
    (u v : ChoraTerm) {hu : WellScopedChoraTerm dep u = true}
    {hv : WellScopedChoraTerm dep v = true}
    {h : WellScopedChora dep 0 (natLeF u v) = true}
    {a : HigherObj M.Carrier} {env : Fin dep → HigherObj M.Carrier}
    {cEnv : Fin 0 → MetaClass M.Carrier} (m n : ℕ)
    (hm : ChoraEvalTerm M u hu a env = baseObj M (M.natEmbed m))
    (hn : ChoraEvalTerm M v hv a env = baseObj M (M.natEmbed n)) :
    ChoraEvalWith M trPred (natLeF u v) h a env cEnv ↔ m ≤ n :=
  natLeF_eval_nat M trPred u v h hu hv a env cEnv m n hm hn

theorem succF_eval_nat_rewrite (M : UniverseModel.{u})
    (trPred : HigherObj M.Carrier → HigherObj M.Carrier → Prop) {dep : ℕ}
    (u v : ChoraTerm) {hu : WellScopedChoraTerm dep u = true}
    {hv : WellScopedChoraTerm dep v = true}
    {h : WellScopedChora dep 0 (succF u v) = true}
    {a : HigherObj M.Carrier} {env : Fin dep → HigherObj M.Carrier}
    {cEnv : Fin 0 → MetaClass M.Carrier} (k : ℕ)
    (hk : ChoraEvalTerm M u hu a env = baseObj M (M.natEmbed k)) :
    ChoraEvalWith M trPred (succF u v) h a env cEnv ↔
      ChoraEvalTerm M v hv a env = baseObj M (M.natEmbed (k + 1)) :=
  succF_eval_nat_left M trPred u v h hu hv a env cEnv k hk

theorem andF_eval_canonical (M : UniverseModel.{u})
    (trPred : HigherObj M.Carrier → HigherObj M.Carrier → Prop) {dep : ℕ}
    (φ ψ : ChoraFormula)
    {h : WellScopedChora dep 0 (andF φ ψ) = true}
    (hφ : WellScopedChora dep 0 φ = true)
    (hψ : WellScopedChora dep 0 ψ = true)
    (x : HigherObj M.Carrier) (env : Fin dep → HigherObj M.Carrier)
    (cEnv : Fin 0 → MetaClass M.Carrier) :
    ChoraEvalWith M trPred (andF φ ψ) h x env cEnv ↔
      ChoraEvalWith M trPred φ hφ x env cEnv ∧
      ChoraEvalWith M trPred ψ hψ x env cEnv :=
  andF_eval M trPred φ ψ h x env cEnv

theorem orF_eval_canonical (M : UniverseModel.{u})
    (trPred : HigherObj M.Carrier → HigherObj M.Carrier → Prop) {dep : ℕ}
    (φ ψ : ChoraFormula)
    {h : WellScopedChora dep 0 (orF φ ψ) = true}
    (hφ : WellScopedChora dep 0 φ = true)
    (hψ : WellScopedChora dep 0 ψ = true)
    (x : HigherObj M.Carrier) (env : Fin dep → HigherObj M.Carrier)
    (cEnv : Fin 0 → MetaClass M.Carrier) :
    ChoraEvalWith M trPred (orF φ ψ) h x env cEnv ↔
      ChoraEvalWith M trPred φ hφ x env cEnv ∨
      ChoraEvalWith M trPred ψ hψ x env cEnv :=
  orF_eval M trPred φ ψ h x env cEnv

theorem notF_eval_canonical (M : UniverseModel.{u})
    (trPred : HigherObj M.Carrier → HigherObj M.Carrier → Prop) {dep : ℕ}
    (φ : ChoraFormula)
    {h : WellScopedChora dep 0 (notF φ) = true}
    (hφ : WellScopedChora dep 0 φ = true)
    (x : HigherObj M.Carrier) (env : Fin dep → HigherObj M.Carrier)
    (cEnv : Fin 0 → MetaClass M.Carrier) :
    ChoraEvalWith M trPred (notF φ) h x env cEnv ↔
      ¬ ChoraEvalWith M trPred φ hφ x env cEnv :=
  notF_eval M trPred φ h x env cEnv

/-- Exact evaluation of `addSuccF`. -/
theorem addSuccF_eval (M : UniverseModel.{u})
    (trPred : HigherObj M.Carrier → HigherObj M.Carrier → Prop) {dep : ℕ}
    (a b c : ChoraTerm)
    (ha : WellScopedChoraTerm dep a = true)
    (hb : WellScopedChoraTerm dep b = true)
    (hc : WellScopedChoraTerm dep c = true)
    (h : WellScopedChora dep 0 (addSuccF a b c) = true)
    (x : HigherObj M.Carrier) (env : Fin dep → HigherObj M.Carrier)
    (cEnv : Fin 0 → MetaClass M.Carrier) :
    ChoraEvalWith M trPred (addSuccF a b c) h x env cEnv ↔
      ∃ av bv cv : ℕ,
        ChoraEvalTerm M a ha x env = baseObj M (M.natEmbed av) ∧
        ChoraEvalTerm M b hb x env = baseObj M (M.natEmbed bv) ∧
        ChoraEvalTerm M c hc x env = baseObj M (M.natEmbed cv) ∧
        cv = av + bv + 1 := by
  have hExp : WellScopedChora dep 0 (addSuccF a b c) = true := h
  unfold addSuccF at hExp
  rw [choraEvalWith_proof_irrel M trPred (addSuccF a b c) h hExp x env cEnv]
  unfold addSuccF
  have hBody : WellScopedChora (dep + 1) 0
      (andF (addF (liftTerm 1 a) (liftTerm 1 b) (var 0))
        (succF (var 0) (liftTerm 1 c))) = true := hExp
  have hAdd : WellScopedChora (dep + 1) 0
      (addF (liftTerm 1 a) (liftTerm 1 b) (var 0)) = true := wf_andF_left hBody
  have hSucc : WellScopedChora (dep + 1) 0
      (succF (var 0) (liftTerm 1 c)) = true := wf_andF_right hBody
  rw [existsF_eval_canon M trPred _ hExp hBody]
  constructor
  · rintro ⟨y, hy⟩
    rw [andF_eval M trPred] at hy
    rcases hy with ⟨hyAdd, hySucc⟩
    rcases (addF_eval_auto M trPred (liftTerm 1 a) (liftTerm 1 b) (var 0)
      hAdd x (choraPushEnv y env) cEnv).1 hyAdd with
      ⟨av, bv, pv, hav, hbv, hpv, hsum⟩
    simp only [choraEvalTerm_liftTerm_succ, choraEvalTerm_liftTerm_zero_auto,
      choraEvalTerm_proof_irrel M dep a _ ha] at hav
    simp only [choraEvalTerm_liftTerm_succ, choraEvalTerm_liftTerm_zero_auto,
      choraEvalTerm_proof_irrel M dep b _ hb] at hbv
    simp only [choraEvalTerm_var_zero] at hpv
    have hkVar : ChoraEvalTerm M (var 0)
        (wellScoped_var (d := dep + 1) (by omega)) x (choraPushEnv y env) =
        baseObj M (M.natEmbed pv) := by
      simpa only [choraEvalTerm_var_zero] using hpv
    have hcE := (succF_eval_nat_left M trPred (var 0) (liftTerm 1 c)
      hSucc (wellScoped_var (d := dep + 1) (by omega))
      (wellScoped_liftTerm 1 hc) x (choraPushEnv y env) cEnv pv hkVar).1 hySucc
    simp only [choraEvalTerm_liftTerm_succ, choraEvalTerm_liftTerm_zero_auto,
      choraEvalTerm_proof_irrel M dep c _ hc] at hcE
    refine ⟨av, bv, pv + 1, hav, hbv, hcE, ?_⟩
    omega
  · rintro ⟨av, bv, cv, hav, hbv, hcv, hcvEq⟩
    refine ⟨baseObj M (M.natEmbed (av + bv)), ?_⟩
    rw [andF_eval M trPred]
    constructor
    · apply (addF_eval_auto M trPred (liftTerm 1 a) (liftTerm 1 b) (var 0)
        hAdd x (choraPushEnv (baseObj M (M.natEmbed (av + bv))) env) cEnv).2
      refine ⟨av, bv, av + bv, ?_, ?_, ?_, rfl⟩
      · simp only [choraEvalTerm_liftTerm_succ, choraEvalTerm_liftTerm_zero_auto,
          choraEvalTerm_proof_irrel M dep a _ ha]
        exact hav
      · simp only [choraEvalTerm_liftTerm_succ, choraEvalTerm_liftTerm_zero_auto,
          choraEvalTerm_proof_irrel M dep b _ hb]
        exact hbv
      · simp [choraEvalTerm_var_zero]
    · apply (succF_eval_nat_left M trPred (var 0) (liftTerm 1 c)
        hSucc (wellScoped_var (d := dep + 1) (by omega))
        (wellScoped_liftTerm 1 hc) x
        (choraPushEnv (baseObj M (M.natEmbed (av + bv))) env) cEnv
        (av + bv) (by simp [choraEvalTerm_var_zero])).2
      simp only [choraEvalTerm_liftTerm_succ, choraEvalTerm_liftTerm_zero_auto,
        choraEvalTerm_proof_irrel M dep c _ hc]
      have hcv' : cv = av + bv + 1 := hcvEq
      simpa [hcv'] using hcv

/-- Exact evaluation of the variable-argument tagged-pair code. -/
theorem pairTaggedVarF_eval (M : UniverseModel.{u})
    (trPred : HigherObj M.Carrier → HigherObj M.Carrier → Prop) {dep : ℕ}
    (tag a b res : ChoraTerm)
    (htag : WellScopedChoraTerm dep tag = true)
    (ha : WellScopedChoraTerm dep a = true)
    (hb : WellScopedChoraTerm dep b = true)
    (hr : WellScopedChoraTerm dep res = true)
    (h : WellScopedChora dep 0 (pairTaggedVarF tag a b res) = true)
    (x : HigherObj M.Carrier) (env : Fin dep → HigherObj M.Carrier)
    (cEnv : Fin 0 → MetaClass M.Carrier) :
    ChoraEvalWith M trPred (pairTaggedVarF tag a b res) h x env cEnv ↔
      ∃ tv av bv rv : ℕ,
        ChoraEvalTerm M tag htag x env = baseObj M (M.natEmbed tv) ∧
        ChoraEvalTerm M a ha x env = baseObj M (M.natEmbed av) ∧
        ChoraEvalTerm M b hb x env = baseObj M (M.natEmbed bv) ∧
        ChoraEvalTerm M res hr x env = baseObj M (M.natEmbed rv) ∧
        rv = 1 + Nat.pair tv (Nat.pair av bv) := by
  have hExp : WellScopedChora dep 0 (pairTaggedVarF tag a b res) = true := h
  unfold pairTaggedVarF at hExp
  rw [choraEvalWith_proof_irrel M trPred (pairTaggedVarF tag a b res) h hExp x env cEnv]
  unfold pairTaggedVarF
  have hE1 : WellScopedChora (dep + 1) 0
      (existsF (andF (natPairF (liftTerm 2 a) (liftTerm 2 b) (var 1))
        (andF (natPairF (liftTerm 2 tag) (var 1) (var 0))
          (succF (var 0) (liftTerm 2 res))))) = true := wf_existsF_body hExp
  have hBody : WellScopedChora (dep + 2) 0
      (andF (natPairF (liftTerm 2 a) (liftTerm 2 b) (var 1))
        (andF (natPairF (liftTerm 2 tag) (var 1) (var 0))
          (succF (var 0) (liftTerm 2 res)))) = true := wf_existsF_body hE1
  have hPair1 : WellScopedChora (dep + 2) 0
      (natPairF (liftTerm 2 a) (liftTerm 2 b) (var 1)) = true := wf_andF_left hBody
  have hRest : WellScopedChora (dep + 2) 0
      (andF (natPairF (liftTerm 2 tag) (var 1) (var 0))
        (succF (var 0) (liftTerm 2 res))) = true := wf_andF_right hBody
  have hPair2 : WellScopedChora (dep + 2) 0
      (natPairF (liftTerm 2 tag) (var 1) (var 0)) = true := wf_andF_left hRest
  have hSucc : WellScopedChora (dep + 2) 0
      (succF (var 0) (liftTerm 2 res)) = true := wf_andF_right hRest
  rw [existsF_eval_canon M trPred _ hExp hE1]
  constructor
  · rintro ⟨ph, hph⟩
    rw [existsF_eval_canon M trPred _ hE1 hBody] at hph
    rcases hph with ⟨qh, hqh⟩
    rw [andF_eval M trPred] at hqh
    rcases hqh with ⟨hq1, hqRest⟩
    rw [andF_eval M trPred] at hqRest
    rcases hqRest with ⟨hq2, hqSucc⟩
    rcases (natPairF_eval_auto M trPred (liftTerm 2 a) (liftTerm 2 b) (var 1)
      hPair1 x (choraPushEnv qh (choraPushEnv ph env)) cEnv).1 hq1 with
      ⟨av, bv, pv, hav, hbv, hpvE, hpair1⟩
    simp only [choraEvalTerm_liftTerm_succ, choraEvalTerm_liftTerm_zero_auto,
      choraEvalTerm_proof_irrel M dep a _ ha] at hav
    simp only [choraEvalTerm_liftTerm_succ, choraEvalTerm_liftTerm_zero_auto,
      choraEvalTerm_proof_irrel M dep b _ hb] at hbv
    simp only [choraEvalTerm_var_succ_auto, choraEvalTerm_var_zero] at hpvE
    rcases (natPairF_eval_auto M trPred (liftTerm 2 tag) (var 1) (var 0)
      hPair2 x (choraPushEnv qh (choraPushEnv ph env)) cEnv).1 hq2 with
      ⟨tv, pv', qv, htagE, hpv'E, hqvE, hpair2⟩
    simp only [choraEvalTerm_liftTerm_succ, choraEvalTerm_liftTerm_zero_auto,
      choraEvalTerm_proof_irrel M dep tag _ htag] at htagE
    simp only [choraEvalTerm_var_succ_auto, choraEvalTerm_var_zero] at hpv'E hqvE
    have hpvEq : pv' = pv := by
      have hb := baseObj_injective M (hpvE.symm.trans hpv'E)
      exact (M.natEmbed_inj hb).symm
    rw [hpvEq] at hpair2
    have hkVar : ChoraEvalTerm M (var 0)
        (wellScoped_var (d := dep + 2) (by omega)) x
        (choraPushEnv qh (choraPushEnv ph env)) = baseObj M (M.natEmbed qv) := by
      simpa only [choraEvalTerm_var_zero] using hqvE
    have hresE := (succF_eval_nat_left M trPred (var 0) (liftTerm 2 res)
      hSucc (wellScoped_var (d := dep + 2) (by omega))
      (wellScoped_liftTerm 2 hr) x (choraPushEnv qh (choraPushEnv ph env))
      cEnv qv hkVar).1 hqSucc
    simp only [choraEvalTerm_liftTerm_succ, choraEvalTerm_liftTerm_zero_auto,
      choraEvalTerm_proof_irrel M dep res _ hr] at hresE
    have hqpair : qv = Nat.pair tv (Nat.pair av bv) := by
      have hpair2' : Nat.pair tv pv = qv := hpair2
      rw [← hpair1] at hpair2'
      exact hpair2'.symm
    refine ⟨tv, av, bv, qv + 1, htagE, hav, hbv, hresE, ?_⟩
    omega
  · rintro ⟨tv, av, bv, rv, htagE, hav, hbv, hresE, hrvEq⟩
    let pv := Nat.pair av bv
    let qv := Nat.pair tv pv
    refine ⟨baseObj M (M.natEmbed pv), ?_⟩
    rw [existsF_eval_canon M trPred _ hE1 hBody]
    refine ⟨baseObj M (M.natEmbed qv), ?_⟩
    rw [andF_eval M trPred, andF_eval M trPred]
    constructor
    · apply (natPairF_eval_auto M trPred (liftTerm 2 a) (liftTerm 2 b) (var 1)
        hPair1 x (choraPushEnv (baseObj M (M.natEmbed qv))
          (choraPushEnv (baseObj M (M.natEmbed pv)) env)) cEnv).2
      refine ⟨av, bv, pv, ?_, ?_, ?_, rfl⟩
      · simp only [choraEvalTerm_liftTerm_succ, choraEvalTerm_liftTerm_zero_auto,
          choraEvalTerm_proof_irrel M dep a _ ha]
        exact hav
      · simp only [choraEvalTerm_liftTerm_succ, choraEvalTerm_liftTerm_zero_auto,
          choraEvalTerm_proof_irrel M dep b _ hb]
        exact hbv
      · simp [choraEvalTerm_var_succ_auto, choraEvalTerm_var_zero]
    constructor
    · apply (natPairF_eval_auto M trPred (liftTerm 2 tag) (var 1) (var 0)
        hPair2 x (choraPushEnv (baseObj M (M.natEmbed qv))
          (choraPushEnv (baseObj M (M.natEmbed pv)) env)) cEnv).2
      refine ⟨tv, pv, qv, ?_, ?_, ?_, rfl⟩
      · simp only [choraEvalTerm_liftTerm_succ, choraEvalTerm_liftTerm_zero_auto,
          choraEvalTerm_proof_irrel M dep tag _ htag]
        exact htagE
      · simp [choraEvalTerm_var_succ_auto, choraEvalTerm_var_zero]
      · simp [choraEvalTerm_var_zero]
    · apply (succF_eval_nat_left M trPred (var 0) (liftTerm 2 res)
        hSucc (wellScoped_var (d := dep + 2) (by omega))
        (wellScoped_liftTerm 2 hr) x
        (choraPushEnv (baseObj M (M.natEmbed qv))
          (choraPushEnv (baseObj M (M.natEmbed pv)) env)) cEnv qv
        (by simp [choraEvalTerm_var_zero])).2
      simp only [choraEvalTerm_liftTerm_succ, choraEvalTerm_liftTerm_zero_auto,
        choraEvalTerm_proof_irrel M dep res _ hr]
      have hrv' : rv = qv + 1 := by
        dsimp [qv, pv]
        omega
      simpa [hrv'] using hresE

/-- Exact evaluation of the fixed-tag pair code. -/
theorem choraTagPairF_eval (M : UniverseModel.{u})
    (trPred : HigherObj M.Carrier → HigherObj M.Carrier → Prop) {dep : ℕ}
    (tag : ℕ) (a b res : ChoraTerm)
    (ha : WellScopedChoraTerm dep a = true)
    (hb : WellScopedChoraTerm dep b = true)
    (hr : WellScopedChoraTerm dep res = true)
    (h : WellScopedChora dep 0 (choraTagPairF tag a b res) = true)
    (x : HigherObj M.Carrier) (env : Fin dep → HigherObj M.Carrier)
    (cEnv : Fin 0 → MetaClass M.Carrier) :
    ChoraEvalWith M trPred (choraTagPairF tag a b res) h x env cEnv ↔
      ∃ av bv rv : ℕ,
        ChoraEvalTerm M a ha x env = baseObj M (M.natEmbed av) ∧
        ChoraEvalTerm M b hb x env = baseObj M (M.natEmbed bv) ∧
        ChoraEvalTerm M res hr x env = baseObj M (M.natEmbed rv) ∧
        rv = 1 + Nat.pair tag (Nat.pair av bv) := by
  have hExp : WellScopedChora dep 0 (choraTagPairF tag a b res) = true := h
  unfold choraTagPairF at hExp
  rw [choraEvalWith_proof_irrel M trPred (choraTagPairF tag a b res) h hExp x env cEnv]
  unfold choraTagPairF
  have hBody : WellScopedChora (dep + 1) 0
      (andF (natPairF (liftTerm 1 a) (liftTerm 1 b) (var 0))
        (taggedCodeF tag (var 0) (liftTerm 1 res))) = true := hExp
  have hPair : WellScopedChora (dep + 1) 0
      (natPairF (liftTerm 1 a) (liftTerm 1 b) (var 0)) = true := wf_andF_left hBody
  have hTag : WellScopedChora (dep + 1) 0
      (taggedCodeF tag (var 0) (liftTerm 1 res)) = true := wf_andF_right hBody
  rw [existsF_eval_canon M trPred _ hExp hBody]
  constructor
  · rintro ⟨ph, hph⟩
    rw [andF_eval M trPred] at hph
    rcases hph with ⟨hpair, htag⟩
    rcases (natPairF_eval_auto M trPred (liftTerm 1 a) (liftTerm 1 b) (var 0)
      hPair x (choraPushEnv ph env) cEnv).1 hpair with
      ⟨av, bv, pv, hav, hbv, hpvE, hpairEq⟩
    simp only [choraEvalTerm_liftTerm_succ, choraEvalTerm_liftTerm_zero_auto,
      choraEvalTerm_proof_irrel M dep a _ ha] at hav
    simp only [choraEvalTerm_liftTerm_succ, choraEvalTerm_liftTerm_zero_auto,
      choraEvalTerm_proof_irrel M dep b _ hb] at hbv
    simp only [choraEvalTerm_var_zero] at hpvE
    rcases (taggedCodeF_eval M trPred tag (var 0) (liftTerm 1 res)
      (wellScoped_var (d := dep + 1) (by omega))
      (wellScoped_liftTerm 1 hr) hTag x (choraPushEnv ph env) cEnv).1 htag with
      ⟨pv', rv, hpv'E, hresE, hrvEq⟩
    simp only [choraEvalTerm_var_zero] at hpv'E
    simp only [choraEvalTerm_liftTerm_succ, choraEvalTerm_liftTerm_zero_auto,
      choraEvalTerm_proof_irrel M dep res _ hr] at hresE
    have hpvEq : pv' = pv := by
      have hb := baseObj_injective M (hpvE.symm.trans hpv'E)
      exact (M.natEmbed_inj hb).symm
    subst hpvEq
    refine ⟨av, bv, rv, hav, hbv, hresE, ?_⟩
    rw [hrvEq, hpairEq]
  · rintro ⟨av, bv, rv, hav, hbv, hresE, hrvEq⟩
    let pv := Nat.pair av bv
    refine ⟨baseObj M (M.natEmbed pv), ?_⟩
    rw [andF_eval M trPred]
    constructor
    · apply (natPairF_eval_auto M trPred (liftTerm 1 a) (liftTerm 1 b) (var 0)
        hPair x (choraPushEnv (baseObj M (M.natEmbed pv)) env) cEnv).2
      refine ⟨av, bv, pv, ?_, ?_, ?_, rfl⟩
      · simp only [choraEvalTerm_liftTerm_succ, choraEvalTerm_liftTerm_zero_auto,
          choraEvalTerm_proof_irrel M dep a _ ha]
        exact hav
      · simp only [choraEvalTerm_liftTerm_succ, choraEvalTerm_liftTerm_zero_auto,
          choraEvalTerm_proof_irrel M dep b _ hb]
        exact hbv
      · simp [choraEvalTerm_var_zero]
    · apply (taggedCodeF_eval M trPred tag (var 0) (liftTerm 1 res)
        (wellScoped_var (d := dep + 1) (by omega))
        (wellScoped_liftTerm 1 hr) hTag x
        (choraPushEnv (baseObj M (M.natEmbed pv)) env) cEnv).2
      refine ⟨pv, rv, ?_, ?_, ?_⟩
      · simp [choraEvalTerm_var_zero]
      · simp only [choraEvalTerm_liftTerm_succ, choraEvalTerm_liftTerm_zero_auto,
          choraEvalTerm_proof_irrel M dep res _ hr]
        exact hresE
      · simpa [pv] using hrvEq

/-- Exact evaluation of `choraCode4MemF`. -/
theorem choraCode4MemF_eval (M : UniverseModel.{u})
    (trPred : HigherObj M.Carrier → HigherObj M.Carrier → Prop) {dep : ℕ}
    (c d cd l S : ChoraTerm)
    (hc : WellScopedChoraTerm dep c = true)
    (hd : WellScopedChoraTerm dep d = true)
    (hcd : WellScopedChoraTerm dep cd = true)
    (hl : WellScopedChoraTerm dep l = true)
    (hS : WellScopedChoraTerm dep S = true)
    (h : WellScopedChora dep 0 (choraCode4MemF c d cd l S) = true)
    (x : HigherObj M.Carrier) (env : Fin dep → HigherObj M.Carrier)
    (cEnv : Fin 0 → MetaClass M.Carrier) :
    ChoraEvalWith M trPred (choraCode4MemF c d cd l S) h x env cEnv ↔
      ∃ cv dv cdv lv pv : ℕ,
        ChoraEvalTerm M c hc x env = baseObj M (M.natEmbed cv) ∧
        ChoraEvalTerm M d hd x env = baseObj M (M.natEmbed dv) ∧
        ChoraEvalTerm M cd hcd x env = baseObj M (M.natEmbed cdv) ∧
        ChoraEvalTerm M l hl x env = baseObj M (M.natEmbed lv) ∧
        code4 cv dv cdv lv = pv ∧
        higherMem M (baseObj M (M.natEmbed pv)) (ChoraEvalTerm M S hS x env) := by
  have hExp : WellScopedChora dep 0 (choraCode4MemF c d cd l S) = true := h
  unfold choraCode4MemF at hExp
  rw [choraEvalWith_proof_irrel M trPred (choraCode4MemF c d cd l S) h hExp x env cEnv]
  unfold choraCode4MemF
  have hBody : WellScopedChora (dep + 1) 0
      (andF (code4F (liftTerm 1 c) (liftTerm 1 d) (liftTerm 1 cd) (liftTerm 1 l) (var 0))
        (.m (var 0) (liftTerm 1 S))) = true := hExp
  have hCode : WellScopedChora (dep + 1) 0
      (code4F (liftTerm 1 c) (liftTerm 1 d) (liftTerm 1 cd) (liftTerm 1 l) (var 0)) = true :=
    wf_andF_left hBody
  have hMem : WellScopedChora (dep + 1) 0
      (.m (var 0) (liftTerm 1 S)) = true := wf_andF_right hBody
  rw [existsF_eval_canon M trPred _ hExp hBody]
  constructor
  · rintro ⟨ph, hph⟩
    rw [andF_eval M trPred] at hph
    rcases hph with ⟨hcode, hmem⟩
    rcases (code4F_eval M trPred (liftTerm 1 c) (liftTerm 1 d)
      (liftTerm 1 cd) (liftTerm 1 l) (var 0)
      (wellScoped_liftTerm 1 hc) (wellScoped_liftTerm 1 hd)
      (wellScoped_liftTerm 1 hcd) (wellScoped_liftTerm 1 hl)
      (wellScoped_var (d := dep + 1) (by omega)) hCode
      x (choraPushEnv ph env) cEnv).1 hcode with
      ⟨cv, dv, cdv, lv, pv, hcE, hdE, hcdE, hlE, hpE, hcodeEq⟩
    simp only [choraEvalTerm_liftTerm_succ, choraEvalTerm_liftTerm_zero_auto,
      choraEvalTerm_proof_irrel M dep c _ hc] at hcE
    simp only [choraEvalTerm_liftTerm_succ, choraEvalTerm_liftTerm_zero_auto,
      choraEvalTerm_proof_irrel M dep d _ hd] at hdE
    simp only [choraEvalTerm_liftTerm_succ, choraEvalTerm_liftTerm_zero_auto,
      choraEvalTerm_proof_irrel M dep cd _ hcd] at hcdE
    simp only [choraEvalTerm_liftTerm_succ, choraEvalTerm_liftTerm_zero_auto,
      choraEvalTerm_proof_irrel M dep l _ hl] at hlE
    simp only [choraEvalTerm_var_zero] at hpE
    change higherMem M (ChoraEvalTerm M (var 0)
      ((Bool.and_eq_true _ _).mp hMem).1 x (choraPushEnv ph env))
      (ChoraEvalTerm M (liftTerm 1 S) ((Bool.and_eq_true _ _).mp hMem).2
        x (choraPushEnv ph env)) at hmem
    simp only [choraEvalTerm_var_zero, choraEvalTerm_liftTerm_succ,
      choraEvalTerm_liftTerm_zero_auto,
      choraEvalTerm_proof_irrel M dep S _ hS] at hmem
    rw [hpE] at hmem
    exact ⟨cv, dv, cdv, lv, pv, hcE, hdE, hcdE, hlE, hcodeEq, hmem⟩
  · rintro ⟨cv, dv, cdv, lv, pv, hcE, hdE, hcdE, hlE, hcodeEq, hmem⟩
    refine ⟨baseObj M (M.natEmbed pv), ?_⟩
    rw [andF_eval M trPred]
    constructor
    · apply (code4F_eval M trPred (liftTerm 1 c) (liftTerm 1 d)
        (liftTerm 1 cd) (liftTerm 1 l) (var 0)
        (wellScoped_liftTerm 1 hc) (wellScoped_liftTerm 1 hd)
        (wellScoped_liftTerm 1 hcd) (wellScoped_liftTerm 1 hl)
        (wellScoped_var (d := dep + 1) (by omega)) hCode
        x (choraPushEnv (baseObj M (M.natEmbed pv)) env) cEnv).2
      refine ⟨cv, dv, cdv, lv, pv, ?_, ?_, ?_, ?_, ?_, hcodeEq⟩
      · simp only [choraEvalTerm_liftTerm_succ, choraEvalTerm_liftTerm_zero_auto,
          choraEvalTerm_proof_irrel M dep c _ hc]
        exact hcE
      · simp only [choraEvalTerm_liftTerm_succ, choraEvalTerm_liftTerm_zero_auto,
          choraEvalTerm_proof_irrel M dep d _ hd]
        exact hdE
      · simp only [choraEvalTerm_liftTerm_succ, choraEvalTerm_liftTerm_zero_auto,
          choraEvalTerm_proof_irrel M dep cd _ hcd]
        exact hcdE
      · simp only [choraEvalTerm_liftTerm_succ, choraEvalTerm_liftTerm_zero_auto,
          choraEvalTerm_proof_irrel M dep l _ hl]
        exact hlE
      · simp [choraEvalTerm_var_zero]
    · change higherMem M (ChoraEvalTerm M (var 0)
        ((Bool.and_eq_true _ _).mp hMem).1 x
        (choraPushEnv (baseObj M (M.natEmbed pv)) env))
        (ChoraEvalTerm M (liftTerm 1 S) ((Bool.and_eq_true _ _).mp hMem).2
          x (choraPushEnv (baseObj M (M.natEmbed pv)) env))
      simp only [choraEvalTerm_var_zero, choraEvalTerm_liftTerm_succ,
        choraEvalTerm_liftTerm_zero_auto,
        choraEvalTerm_proof_irrel M dep S _ hS]
      exact hmem

private theorem choraTermOkF_eval_std (M : UniverseModel.{u})
    (trPred : HigherObj M.Carrier → HigherObj M.Carrier → Prop) {dep : ℕ}
    (t dd l : ChoraTerm)
    (ht : WellScopedChoraTerm dep t = true)
    (hd : WellScopedChoraTerm dep dd = true)
    (hl : WellScopedChoraTerm dep l = true)
    (h : WellScopedChora dep 0 (choraTermOkF t dd l) = true)
    (x : HigherObj M.Carrier) (env : Fin dep → HigherObj M.Carrier)
    (cEnv : Fin 0 → MetaClass M.Carrier) :
    ChoraEvalWith M trPred (choraTermOkF t dd l) h x env cEnv →
      (∃ tv : ℕ, ChoraEvalTerm M t ht x env = baseObj M (M.natEmbed tv)) ∧
      (∃ dv : ℕ, ChoraEvalTerm M dd hd x env = baseObj M (M.natEmbed dv)) ∧
      (∃ lv : ℕ, ChoraEvalTerm M l hl x env = baseObj M (M.natEmbed lv)) := by
  intro he
  have hExp : WellScopedChora dep 0 (choraTermOkF t dd l) = true := h
  unfold choraTermOkF at hExp
  have he' := (choraEvalWith_proof_irrel M trPred (choraTermOkF t dd l)
    h hExp x env cEnv).1 he
  unfold choraTermOkF at he'
  rw [andF_eval M trPred] at he'
  rcases he' with ⟨htE, he'⟩
  rw [andF_eval M trPred] at he'
  rcases he' with ⟨hdE, he'⟩
  rw [andF_eval M trPred] at he'
  rcases he' with ⟨hlE, _⟩
  have hStdT : WellScopedChora dep 0 (stdNatF t) = true := wf_andF_left hExp
  have hRest1 : WellScopedChora dep 0
      (andF (stdNatF dd)
        (andF (stdNatF l)
          (andF (natLeF t dd)
            (orF (andF (zeroF t) (constNatF 1 l))
              (andF (notF (zeroF t)) (succF t l)))))) = true := wf_andF_right hExp
  have hStdD : WellScopedChora dep 0 (stdNatF dd) = true := wf_andF_left hRest1
  have hRest2 : WellScopedChora dep 0
      (andF (stdNatF l)
        (andF (natLeF t dd)
          (orF (andF (zeroF t) (constNatF 1 l))
            (andF (notF (zeroF t)) (succF t l))))) = true := wf_andF_right hRest1
  have hStdL : WellScopedChora dep 0 (stdNatF l) = true := wf_andF_left hRest2
  have htE' : ChoraEvalWith M trPred (stdNatF t) hStdT x env cEnv := htE
  have hdE' : ChoraEvalWith M trPred (stdNatF dd) hStdD x env cEnv := hdE
  have hlE' : ChoraEvalWith M trPred (stdNatF l) hStdL x env cEnv := hlE
  have htv := (stdNatF_eval M trPred t hStdT ht x env cEnv).1 htE'
  have hdv := (stdNatF_eval M trPred dd hStdD hd x env cEnv).1 hdE'
  have hlv := (stdNatF_eval M trPred l hStdL hl x env cEnv).1 hlE'
  exact ⟨htv, hdv, hlv⟩

/-- Exact numeric evaluation of the zero-quantifier term check. -/
theorem choraTermOkF_eval_nat (M : UniverseModel.{u})
    (trPred : HigherObj M.Carrier → HigherObj M.Carrier → Prop) {dep : ℕ}
    (t dd l : ChoraTerm)
    (ht : WellScopedChoraTerm dep t = true)
    (hd : WellScopedChoraTerm dep dd = true)
    (hl : WellScopedChoraTerm dep l = true)
    (h : WellScopedChora dep 0 (choraTermOkF t dd l) = true)
    (x : HigherObj M.Carrier) (env : Fin dep → HigherObj M.Carrier)
    (cEnv : Fin 0 → MetaClass M.Carrier) (tv dv lv : ℕ)
    (htv : ChoraEvalTerm M t ht x env = baseObj M (M.natEmbed tv))
    (hdv : ChoraEvalTerm M dd hd x env = baseObj M (M.natEmbed dv))
    (hlv : ChoraEvalTerm M l hl x env = baseObj M (M.natEmbed lv)) :
    ChoraEvalWith M trPred (choraTermOkF t dd l) h x env cEnv ↔
      tv ≤ dv ∧ lv = if tv = 0 then 1 else tv + 1 := by
  have hExp : WellScopedChora dep 0 (choraTermOkF t dd l) = true := h
  unfold choraTermOkF at hExp
  have hStdT : WellScopedChora dep 0 (stdNatF t) = true := wf_andF_left hExp
  have hR1 : WellScopedChora dep 0
      (andF (stdNatF dd)
        (andF (stdNatF l)
          (andF (natLeF t dd)
            (orF (andF (zeroF t) (constNatF 1 l))
              (andF (notF (zeroF t)) (succF t l)))))) = true := wf_andF_right hExp
  have hStdD : WellScopedChora dep 0 (stdNatF dd) = true := wf_andF_left hR1
  have hR2 : WellScopedChora dep 0
      (andF (stdNatF l)
        (andF (natLeF t dd)
          (orF (andF (zeroF t) (constNatF 1 l))
            (andF (notF (zeroF t)) (succF t l))))) = true := wf_andF_right hR1
  have hStdL : WellScopedChora dep 0 (stdNatF l) = true := wf_andF_left hR2
  have hR3 : WellScopedChora dep 0
      (andF (natLeF t dd)
        (orF (andF (zeroF t) (constNatF 1 l))
          (andF (notF (zeroF t)) (succF t l)))) = true := wf_andF_right hR2
  have hNatLe : WellScopedChora dep 0 (natLeF t dd) = true := wf_andF_left hR3
  have hOr : WellScopedChora dep 0
      (orF (andF (zeroF t) (constNatF 1 l))
        (andF (notF (zeroF t)) (succF t l))) = true := wf_andF_right hR3
  rw [choraEvalWith_proof_irrel M trPred (choraTermOkF t dd l) h hExp x env cEnv]
  unfold choraTermOkF
  rw [andF_eval_canonical M trPred (stdNatF t) _ hStdT hR1 x env cEnv]
  rw [andF_eval_canonical M trPred (stdNatF dd) _ hStdD hR2 x env cEnv]
  rw [andF_eval_canonical M trPred (stdNatF l) _ hStdL hR3 x env cEnv]
  rw [andF_eval_canonical M trPred (natLeF t dd) _ hNatLe hOr x env cEnv]
  rw [stdNatF_eval_nat_true M trPred t tv htv]
  rw [stdNatF_eval_nat_true M trPred dd dv hdv]
  rw [stdNatF_eval_nat_true M trPred l lv hlv]
  rw [natLeF_eval_nat_rewrite M trPred t dd tv dv htv hdv]
  have hBranch1 : WellScopedChora dep 0
      (andF (zeroF t) (constNatF 1 l)) = true :=
    andF_wellScoped (zeroF_wellScoped ht) (constNatF_wellScoped 1 hl)
  have hBranch2 : WellScopedChora dep 0
      (andF (notF (zeroF t)) (succF t l)) = true :=
    andF_wellScoped (notF_wellScoped (zeroF_wellScoped ht)) (succF_wellScoped ht hl)
  rw [orF_eval_canonical M trPred (andF (zeroF t) (constNatF 1 l))
    (andF (notF (zeroF t)) (succF t l)) hBranch1 hBranch2 x env cEnv]
  rw [andF_eval_canonical M trPred (zeroF t) _
    (zeroF_wellScoped ht) (constNatF_wellScoped 1 hl) x env cEnv]
  rw [andF_eval_canonical M trPred (notF (zeroF t)) _
    (notF_wellScoped (zeroF_wellScoped ht)) (succF_wellScoped ht hl) x env cEnv]
  rw [zeroF_eval_nat_eq M trPred t tv htv]
  rw [constNatF_eval_nat_eq M trPred 1 l lv hlv]
  rw [notF_eval_canonical M trPred (zeroF t) (zeroF_wellScoped ht) x env cEnv]
  rw [zeroF_eval_nat_eq M trPred t tv htv]
  rw [succF_eval_nat_rewrite M trPred t l (hv := hl) tv htv, hlv]
  simp only [(baseObj_injective M).eq_iff, M.natEmbed_inj.eq_iff]
  simp only [true_and]
  constructor
  · intro h
    rcases h with ⟨hle, hcases⟩
    refine ⟨hle, ?_⟩
    by_cases hzero : tv = 0
    · rw [ite_eq_left hzero]
      rcases hcases with ⟨hz, hc⟩ | ⟨hnz, hs⟩
      · exact hc
      · exact absurd hzero hnz
    · rw [ite_eq_right hzero]
      rcases hcases with ⟨hz, hc⟩ | ⟨hnz, hs⟩
      · exact absurd hz hzero
      · exact hs
  · rintro ⟨hle, hlen⟩
    refine ⟨hle, ?_⟩
    by_cases hzero : tv = 0
    · left
      refine ⟨hzero, ?_⟩
      rw [hlen, ite_eq_left hzero]
    · right
      refine ⟨hzero, ?_⟩
      rw [hlen, ite_eq_right hzero]

/-- Exact evaluation of the zero-quantifier term check. -/
theorem choraTermOkF_eval (M : UniverseModel.{u})
    (trPred : HigherObj M.Carrier → HigherObj M.Carrier → Prop) {dep : ℕ}
    (t dd l : ChoraTerm)
    (ht : WellScopedChoraTerm dep t = true)
    (hd : WellScopedChoraTerm dep dd = true)
    (hl : WellScopedChoraTerm dep l = true)
    (h : WellScopedChora dep 0 (choraTermOkF t dd l) = true)
    (x : HigherObj M.Carrier) (env : Fin dep → HigherObj M.Carrier)
    (cEnv : Fin 0 → MetaClass M.Carrier) :
    ChoraEvalWith M trPred (choraTermOkF t dd l) h x env cEnv ↔
      ∃ tv dv lv : ℕ,
        ChoraEvalTerm M t ht x env = baseObj M (M.natEmbed tv) ∧
        ChoraEvalTerm M dd hd x env = baseObj M (M.natEmbed dv) ∧
        ChoraEvalTerm M l hl x env = baseObj M (M.natEmbed lv) ∧
        tv ≤ dv ∧ lv = if tv = 0 then 1 else tv + 1 := by
  constructor
  · intro he
    rcases choraTermOkF_eval_std M trPred t dd l ht hd hl h x env cEnv he with
      ⟨⟨tv, htv⟩, ⟨dv, hdv⟩, ⟨lv, hlv⟩⟩
    refine ⟨tv, dv, lv, htv, hdv, hlv, ?_⟩
    exact (choraTermOkF_eval_nat M trPred t dd l ht hd hl h x env cEnv
      tv dv lv htv hdv hlv).1 he
  · rintro ⟨tv, dv, lv, htv, hdv, hlv, hcond⟩
    exact (choraTermOkF_eval_nat M trPred t dd l ht hd hl h x env cEnv
      tv dv lv htv hdv hlv).2 hcond

/-- Numeric reading with an explicit recovered well-scoped Chora term. -/
theorem choraTermOkF_eval_nat_exists (M : UniverseModel.{u})
    (trPred : HigherObj M.Carrier → HigherObj M.Carrier → Prop) {dep : ℕ}
    (t dd l : ChoraTerm)
    (ht : WellScopedChoraTerm dep t = true)
    (hd : WellScopedChoraTerm dep dd = true)
    (hl : WellScopedChoraTerm dep l = true)
    (h : WellScopedChora dep 0 (choraTermOkF t dd l) = true)
    (x : HigherObj M.Carrier) (env : Fin dep → HigherObj M.Carrier)
    (cEnv : Fin 0 → MetaClass M.Carrier) (tv dv lv : ℕ)
    (htv : ChoraEvalTerm M t ht x env = baseObj M (M.natEmbed tv))
    (hdv : ChoraEvalTerm M dd hd x env = baseObj M (M.natEmbed dv))
    (hlv : ChoraEvalTerm M l hl x env = baseObj M (M.natEmbed lv)) :
    ChoraEvalWith M trPred (choraTermOkF t dd l) h x env cEnv ↔
      ∃ u : ChoraTerm, WellScopedChoraTerm dv u = true ∧
        tv = astNatTerm u ∧ lv = (encodeChoraTerm u).length := by
  rw [choraTermOkF_eval_nat M trPred t dd l ht hd hl h x env cEnv
    tv dv lv htv hdv hlv]
  constructor
  · rintro ⟨hle, hlen⟩
    refine ⟨choraTermOfNat tv, ?_, ?_, ?_⟩
    · rw [wellScopedChoraTerm_choraTermOfNat_iff]
      exact hle
    · exact (astNatTerm_choraTermOfNat tv).symm
    · rw [encodeChoraTerm_len_choraTermOfNat]
      exact hlen
  · rintro ⟨u, hu, htvEq, hlvEq⟩
    have huEq : u = choraTermOfNat (astNatTerm u) :=
      (choraTermOfNat_astNatTerm u).symm
    have hle' : astNatTerm u ≤ dv := by
      apply (wellScopedChoraTerm_choraTermOfNat_iff dv (astNatTerm u)).1
      rw [← huEq]
      exact hu
    constructor
    · rw [htvEq]
      exact hle'
    · rw [hlvEq, encodeChoraTerm_len_eq_astNatTerm, ← htvEq]
