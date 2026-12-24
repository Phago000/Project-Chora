/-
Copyright (c) 2026 Project Chora. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Project Chora
-/
module

public import Chora.CNFOrd
public import Chora.LNGNAstCode

/-!
# Object-language internal order and normality for Cantor normal forms

We expose a decoding function on natural codes, prove the two inverse laws
with `PreCNF.encode`, and realize `PreCNF.lt` and `PreCNF.IsNF` by finitely
closed `Order1` relations.  The final formulas `cnfNormF` and `cnfLtF` define
the internal order `cnfOfNat i < cnfOfNat j`.
-/

set_option linter.style.longLine false
set_option linter.unusedSimpArgs false
set_option linter.style.multiGoal false
set_option linter.constructorNameAsVariable false
@[expose] public section

universe u

namespace PreCNF

/-- Decode a natural number into a binary CNF tree, by the Stage 0 fuel decoder. -/
def decode (n : ℕ) : PreCNF :=
  match decodeAux n n with
  | some p => p
  | none => zero

theorem decodeAux_total (f n : ℕ) (h : n ≤ f) :
    ∃ p : PreCNF, decodeAux f n = some p ∧ p.encode = n := by
  induction f generalizing n with
  | zero =>
      have hn : n = 0 := Nat.eq_zero_of_le_zero h
      subst hn
      exact ⟨zero, rfl, rfl⟩
  | succ f ih =>
      cases n with
      | zero => exact ⟨zero, rfl, rfl⟩
      | succ n =>
          have hn : n ≤ f := by omega
          have hleft : (Nat.unpair n).1 ≤ f :=
            le_trans (Nat.unpair_left_le n) hn
          have hright : (Nat.unpair n).2 ≤ f :=
            le_trans (Nat.unpair_right_le n) hn
          rcases ih (Nat.unpair n).1 hleft with ⟨a, ha, hena⟩
          rcases ih (Nat.unpair n).2 hright with ⟨b, hb, henb⟩
          refine ⟨add a b, ?_, ?_⟩
          · simp [decodeAux, ha, hb]
          · simp [encode, hena, henb, Nat.pair_unpair]

/-- Decoding inverts encoding on every tree. -/
theorem decode_encode (t : PreCNF) : decode (t.encode) = t := by
  have h := decodeAux_encode t (t.encode) le_rfl
  simp [decode, h]

/-- Every natural number is the code of its decoded tree. -/
theorem encode_decode (n : ℕ) : (decode n).encode = n := by
  rcases decodeAux_total n n le_rfl with ⟨p, hp, hpe⟩
  simp [decode, hp, hpe]

/-- The encoding is injective on arbitrary binary CNF trees. -/
theorem encode_injective : Function.Injective encode := by
  intro a b h
  have := congrArg decode h
  simpa [decode_encode] using this

theorem cmp_self_aux : ∀ x : PreCNF, cmp x x = .eq
  | zero => rfl
  | add a b => by
      simp only [cmp]
      rw [cmp_self_aux a]
      exact cmp_self_aux b

theorem lt_self_false (x : PreCNF) : x.lt x = false := by
  simp [lt, cmp_self_aux x]

/-- A strict comparison never relates a tree to itself. -/
theorem lt_irrefl_aux (x : PreCNF) : x.lt x = false := lt_self_false x

end PreCNF

/-! ### Evaluation helpers for tagged pairs -/

/-- A natural result is the successor of a paired code. -/
def taggedCodeF_pair (a b r : ChoraTerm) : ChoraFormula :=
  existsF (andF (natPairF (liftTerm 1 a) (liftTerm 1 b) (var 0))
    (succF (var 0) (liftTerm 1 r)))

theorem taggedCodeF_pair_wellScoped {d : ℕ} {a b r : ChoraTerm}
    (ha : WellScopedChoraTerm d a = true) (hb : WellScopedChoraTerm d b = true)
    (hr : WellScopedChoraTerm d r = true) :
    WellScopedChora d 0 (taggedCodeF_pair a b r) = true := by
  unfold taggedCodeF_pair
  apply existsF_wellScoped
  apply andF_wellScoped
  · exact natPairF_wellScoped (wellScoped_liftTerm 1 ha) (wellScoped_liftTerm 1 hb)
      (wellScoped_var (d := d + 1) (by omega))
  · exact succF_wellScoped (wellScoped_var (d := d + 1) (by omega))
      (wellScoped_liftTerm 1 hr)

theorem taggedCodeF_pair_noTr (a b r : ChoraTerm) :
    noTr (taggedCodeF_pair a b r) = true := by
  simp [taggedCodeF_pair, existsF, andF, noTr, natPairF_noTr, succF_noTr]

theorem taggedCodeF_pair_len_le (a b r : ChoraTerm) :
    (taggedCodeF_pair a b r).len ≤
      100000 * ((encodeChoraTerm a).length + (encodeChoraTerm b).length +
        (encodeChoraTerm r).length) + 10000000 := by
  have hp := natPairF_len_le (liftTerm 1 a) (liftTerm 1 b) (var 0)
  have hs := succF_len_le (var 0) (liftTerm 1 r)
  have ha := liftTerm_len_le 1 a
  have hb := liftTerm_len_le 1 b
  have hr := liftTerm_len_le 1 r
  have h0 := var_len 0
  simp only [taggedCodeF_pair, existsF_len, andF_len]
  omega

theorem taggedCodeF_pair_eval (M : UniverseModel.{u})
    (trPred : HigherObj M.Carrier → HigherObj M.Carrier → Prop) {d : ℕ}
    (a b r : ChoraTerm) (ha : WellScopedChoraTerm d a = true)
    (hb : WellScopedChoraTerm d b = true) (hr : WellScopedChoraTerm d r = true)
    (h : WellScopedChora d 0 (taggedCodeF_pair a b r) = true)
    (x : HigherObj M.Carrier) (env : Fin d → HigherObj M.Carrier)
    (cEnv : Fin 0 → MetaClass M.Carrier) (av bv rv : ℕ)
    (hav : ChoraEvalTerm M a ha x env = baseObj M (M.natEmbed av))
    (hbv : ChoraEvalTerm M b hb x env = baseObj M (M.natEmbed bv))
    (hrv : ChoraEvalTerm M r hr x env = baseObj M (M.natEmbed rv)) :
    ChoraEvalWith M trPred (taggedCodeF_pair a b r) h x env cEnv ↔
      rv = 1 + Nat.pair av bv := by
  have h' : WellScopedChora d 0
      (existsF (andF (natPairF (liftTerm 1 a) (liftTerm 1 b) (var 0))
        (succF (var 0) (liftTerm 1 r)))) = true := by
    simpa only [taggedCodeF_pair] using h
  rw [choraEvalWith_proof_irrel M trPred (taggedCodeF_pair a b r) h h' x env cEnv]
  delta taggedCodeF_pair
  have hand : WellScopedChora (d + 1) 0
      (andF (natPairF (liftTerm 1 a) (liftTerm 1 b) (var 0))
        (succF (var 0) (liftTerm 1 r))) = true := h'
  simp only [existsF_eval M trPred]
  change (∃ y : HigherObj M.Carrier, ChoraEvalWith M trPred
    (andF (natPairF (liftTerm 1 a) (liftTerm 1 b) (var 0))
      (succF (var 0) (liftTerm 1 r))) hand x
      (choraPushEnv y env) cEnv) ↔ _
  simp only [andF_eval M trPred, natPairF_eval_auto M trPred (liftTerm 1 a)
      (liftTerm 1 b) (var 0), succF_eval_auto M trPred (var 0) (liftTerm 1 r),
    choraEvalTerm_var_zero, choraEvalTerm_liftTerm_succ,
    choraEvalTerm_liftTerm_zero_auto,
    choraEvalTerm_proof_irrel M d a _ ha, choraEvalTerm_proof_irrel M d b _ hb,
    choraEvalTerm_proof_irrel M d r _ hr]
  constructor
  · rintro ⟨y, ⟨m, n, q, hm, hn, hy, hpair⟩, hsuccAll⟩
    have hq : q = Nat.pair m n := hpair.symm
    have hyq : y = baseObj M (M.natEmbed q) := hy
    rw [hyq] at hsuccAll
    have hsm : m = av := M.natEmbed_inj (baseObj_injective M (hm.symm.trans hav))
    have hsn : n = bv := M.natEmbed_inj (baseObj_injective M (hn.symm.trans hbv))
    subst hsm
    subst hsn
    have hsucc := succObj_eq_of_base_left M (k := q) (u := baseObj M (M.natEmbed q))
      (v := ChoraEvalTerm M r hr x env) rfl hsuccAll
    rw [hrv] at hsucc
    have hrvEq : rv = q + 1 := M.natEmbed_inj (baseObj_injective M hsucc)
    omega
  · intro hrvEq
    let q := Nat.pair av bv
    refine ⟨baseObj M (M.natEmbed q), ⟨av, bv, q, hav, hbv, rfl, rfl⟩, ?_⟩
    · have hsucc : rv = q + 1 := by omega
      rw [hrv, hsucc]
      refine ⟨rfl, rfl, ?_⟩
      intro z
      exact succObj_iff_base M q z

theorem taggedCodeF_pair_eval_exists (M : UniverseModel.{u})
    (trPred : HigherObj M.Carrier → HigherObj M.Carrier → Prop) {d : ℕ}
    (a b r : ChoraTerm) (ha : WellScopedChoraTerm d a = true)
    (hb : WellScopedChoraTerm d b = true) (hr : WellScopedChoraTerm d r = true)
    (h : WellScopedChora d 0 (taggedCodeF_pair a b r) = true)
    (x : HigherObj M.Carrier) (env : Fin d → HigherObj M.Carrier)
    (cEnv : Fin 0 → MetaClass M.Carrier) :
    ChoraEvalWith M trPred (taggedCodeF_pair a b r) h x env cEnv ↔
      ∃ av bv rv : ℕ,
        ChoraEvalTerm M a ha x env = baseObj M (M.natEmbed av) ∧
        ChoraEvalTerm M b hb x env = baseObj M (M.natEmbed bv) ∧
        ChoraEvalTerm M r hr x env = baseObj M (M.natEmbed rv) ∧
        rv = 1 + Nat.pair av bv := by
  have h' : WellScopedChora d 0
      (existsF (andF (natPairF (liftTerm 1 a) (liftTerm 1 b) (var 0))
        (succF (var 0) (liftTerm 1 r)))) = true := by
    simpa only [taggedCodeF_pair] using h
  rw [choraEvalWith_proof_irrel M trPred (taggedCodeF_pair a b r) h h' x env cEnv]
  delta taggedCodeF_pair
  have hand : WellScopedChora (d + 1) 0
      (andF (natPairF (liftTerm 1 a) (liftTerm 1 b) (var 0))
        (succF (var 0) (liftTerm 1 r))) = true := h'
  simp only [existsF_eval M trPred]
  change (∃ y : HigherObj M.Carrier, ChoraEvalWith M trPred
    (andF (natPairF (liftTerm 1 a) (liftTerm 1 b) (var 0))
      (succF (var 0) (liftTerm 1 r))) hand x
      (choraPushEnv y env) cEnv) ↔ _
  simp only [andF_eval M trPred, natPairF_eval_auto M trPred (liftTerm 1 a)
      (liftTerm 1 b) (var 0), succF_eval_auto M trPred (var 0) (liftTerm 1 r),
    choraEvalTerm_var_zero, choraEvalTerm_liftTerm_succ,
    choraEvalTerm_liftTerm_zero_auto,
    choraEvalTerm_proof_irrel M d a _ ha, choraEvalTerm_proof_irrel M d b _ hb,
    choraEvalTerm_proof_irrel M d r _ hr]
  constructor
  · rintro ⟨y, ⟨m, n, q, hm, hn, hy, hpair⟩, hsuccAll⟩
    have hyq : y = baseObj M (M.natEmbed q) := hy
    rw [hyq] at hsuccAll
    have hv : ChoraEvalTerm M r hr x env = baseObj M (M.natEmbed (q + 1)) := by
      have := succObj_eq_of_base_left M (k := q) (u := baseObj M (M.natEmbed q))
        (v := ChoraEvalTerm M r hr x env) rfl hsuccAll
      simpa [choraEvalTerm_proof_irrel M d r _ hr] using this
    exact ⟨m, n, q + 1, hm, hn, hv, by omega⟩
  · rintro ⟨av, bv, rv, hav, hbv, hrv, hrvEq⟩
    let q := Nat.pair av bv
    have hrv' : rv = q + 1 := by simp [q]; omega
    refine ⟨baseObj M (M.natEmbed q), ⟨av, bv, q, hav, hbv, rfl, rfl⟩,
      rfl, ?_, ?_⟩
    · rw [hrv]
      rfl
    · rw [hrv, hrv']
      intro z
      exact succObj_iff_base M q z

/-! ### The internal strict order -/

theorem forallF_eval_canon2 (M : UniverseModel.{u})
    (trPred : HigherObj M.Carrier → HigherObj M.Carrier → Prop) {d cd : ℕ}
    (φ : ChoraFormula) (h : WellScopedChora d cd (forallF φ) = true)
    (h' : WellScopedChora (d + 1) cd φ = true)
    (x : HigherObj M.Carrier) (env : Fin d → HigherObj M.Carrier)
    (cEnv : Fin cd → MetaClass M.Carrier) :
    ChoraEvalWith M trPred (forallF φ) h x env cEnv ↔
      ∀ y : HigherObj M.Carrier,
        ChoraEvalWith M trPred φ h' x (choraPushEnv y env) cEnv := by
  rw [forallF_eval M trPred]

/-- Rule L1: zero is below every positive code. -/
def preCnfLtRule1F (S : ChoraTerm) : ChoraFormula :=
  forallF (forallF (forallF (forallF (impF
    (andF (zeroF (var 3)) (andF (succF (var 1) (var 2))
      (andF (stdNatF (var 1)) (natPairF (var 3) (var 2) (var 0)))))
    (.m (var 0) (liftTerm 4 S))))))

/-- Rule L2: equal heads reduce to the tails. -/
def preCnfLtRule2F (S : ChoraTerm) : ChoraFormula :=
  forallF (forallF (forallF (forallF (forallF (forallF (forallF (impF
    (andF (taggedCodeF_pair (var 6) (var 5) (var 3))
      (andF (taggedCodeF_pair (var 6) (var 4) (var 2))
        (andF (natPairF (var 5) (var 4) (var 1))
          (andF (.m (var 1) (liftTerm 7 S))
            (natPairF (var 3) (var 2) (var 0))))))
    (.m (var 0) (liftTerm 7 S)))))))))

/-- Rule L3: a smaller head dominates regardless of the tails. -/
def preCnfLtRule3F (S : ChoraTerm) : ChoraFormula :=
  forallF (forallF (forallF (forallF (forallF (forallF (forallF (forallF (impF
    (andF (taggedCodeF_pair (var 7) (var 6) (var 3))
      (andF (taggedCodeF_pair (var 5) (var 4) (var 2))
        (andF (natPairF (var 7) (var 5) (var 1))
          (andF (.m (var 1) (liftTerm 8 S))
            (natPairF (var 3) (var 2) (var 0))))))
    (.m (var 0) (liftTerm 8 S))))))))))

def preCnfLtBodyF (S : ChoraTerm) : ChoraFormula :=
  andF (preCnfLtRule1F S) (andF (preCnfLtRule2F S) (preCnfLtRule3F S))

/-- The least relation closed under the three comparison rules. -/
def preCnfLtF (x y : ChoraTerm) : ChoraFormula :=
  andF (stdNatF x) (andF (stdNatF y)
    (forallF (impF (preCnfLtBodyF (var 0))
      (existsF (andF (natPairF (liftTerm 2 x) (liftTerm 2 y) (var 0))
        (.m (var 0) (var 1)))))))

def PreCnfLtClosed (M : UniverseModel.{u}) (S : HigherObj M.Carrier) : Prop :=
  (∀ z y y' p : ℕ, z = 0 → y = y' + 1 → Nat.pair z y = p →
      higherMem M (baseObj M (M.natEmbed p)) S) ∧
  (∀ a b₁ b₂ x y p₀ p : ℕ, 1 + Nat.pair a b₁ = x → 1 + Nat.pair a b₂ = y →
      Nat.pair b₁ b₂ = p₀ → higherMem M (baseObj M (M.natEmbed p₀)) S →
      Nat.pair x y = p → higherMem M (baseObj M (M.natEmbed p)) S) ∧
  (∀ a₁ b₁ a₂ b₂ x y p₀ p : ℕ, 1 + Nat.pair a₁ b₁ = x → 1 + Nat.pair a₂ b₂ = y →
      Nat.pair a₁ a₂ = p₀ → higherMem M (baseObj M (M.natEmbed p₀)) S →
      Nat.pair x y = p → higherMem M (baseObj M (M.natEmbed p)) S)

theorem preCnfLtRule1F_wellScoped {d : ℕ} {S : ChoraTerm}
    (hS : WellScopedChoraTerm d S = true) :
    WellScopedChora d 0 (preCnfLtRule1F S) = true := by
  unfold preCnfLtRule1F
  apply forallF_wellScoped; apply forallF_wellScoped
  apply forallF_wellScoped; apply forallF_wellScoped
  apply impF_wellScoped
  · apply andF_wellScoped
    · exact zeroF_wellScoped (wellScoped_var (d := d + 4) (by omega))
    apply andF_wellScoped
    · exact succF_wellScoped (wellScoped_var (d := d + 4) (k := 1) (by omega))
        (wellScoped_var (d := d + 4) (k := 2) (by omega))
    apply andF_wellScoped
    · exact stdNatF_wellScoped (wellScoped_var (d := d + 4) (k := 1) (by omega))
    · exact natPairF_wellScoped (wellScoped_var (d := d + 4) (k := 3) (by omega))
        (wellScoped_var (d := d + 4) (k := 2) (by omega))
        (wellScoped_var (d := d + 4) (by omega))
  · exact memF_wellScoped (wellScoped_var (d := d + 4) (by omega))
      (wellScoped_liftTerm 4 hS)

theorem preCnfLtRule1F_noTr (S : ChoraTerm) :
    noTr (preCnfLtRule1F S) = true := by
  simp [preCnfLtRule1F, forallF, impF, andF, noTr, zeroF_noTr,
    succF_noTr, stdNatF_noTr, natPairF_noTr]

theorem preCnfLtRule1F_len_le (S : ChoraTerm) :
    (preCnfLtRule1F S).len ≤ 100000 * (encodeChoraTerm S).length + 10000000 := by
  have hz := zeroF_len_le (var 3)
  have hs := succF_len_le (var 1) (var 2)
  have hsn := stdNatF_len_le (var 1)
  have hp := natPairF_len_le (var 3) (var 2) (var 0)
  have hm := memF_len (var 0) (liftTerm 4 S)
  have hl := liftTerm_len_le 4 S
  have h0 := var_len 0; have h1 := var_len 1
  have h2 := var_len 2; have h3 := var_len 3
  simp only [preCnfLtRule1F, forallF_len, impF_len, andF_len]
  omega

theorem preCnfLtRule1F_eval (M : UniverseModel.{u})
    (trPred : HigherObj M.Carrier → HigherObj M.Carrier → Prop) {d : ℕ}
    (S : ChoraTerm) (hS : WellScopedChoraTerm d S = true)
    (h : WellScopedChora d 0 (preCnfLtRule1F S) = true)
    (x : HigherObj M.Carrier) (env : Fin d → HigherObj M.Carrier)
    (cEnv : Fin 0 → MetaClass M.Carrier) :
    ChoraEvalWith M trPred (preCnfLtRule1F S) h x env cEnv ↔
      ∀ z y y' p : ℕ, z = 0 → y = y' + 1 → Nat.pair z y = p →
        higherMem M (baseObj M (M.natEmbed p)) (ChoraEvalTerm M S hS x env) := by
  let body : ChoraFormula := impF
    (andF (zeroF (var 3)) (andF (succF (var 1) (var 2))
      (andF (stdNatF (var 1)) (natPairF (var 3) (var 2) (var 0)))))
    (.m (var 0) (liftTerm 4 S))
  have h' : WellScopedChora d 0
      (forallF (forallF (forallF (forallF body)))) = true := by
    simpa only [preCnfLtRule1F, body] using h
  rw [choraEvalWith_proof_irrel M trPred (preCnfLtRule1F S) h h' x env cEnv]
  delta preCnfLtRule1F
  have h1 : WellScopedChora (d + 1) 0 (forallF (forallF (forallF body))) = true := h'
  have h2 : WellScopedChora (d + 2) 0 (forallF (forallF body)) = true := h1
  have h3 : WellScopedChora (d + 3) 0 (forallF body) = true := h2
  have h4 : WellScopedChora (d + 4) 0 body = true := h3
  change ChoraEvalWith M trPred (forallF (forallF (forallF (forallF body)))) h' x env cEnv ↔ _
  simp only [forallF_eval_canon2 M trPred (forallF (forallF (forallF body))) h' h1,
    forallF_eval_canon2 M trPred (forallF (forallF body)) h1 h2,
    forallF_eval_canon2 M trPred (forallF body) h2 h3,
    forallF_eval_canon2 M trPred body h3 h4]
  simp only [body, impF_eval M trPred, andF_eval M trPred,
    zeroF_eval_auto M trPred (var 3),
    succF_eval_auto M trPred (var 1) (var 2),
    stdNatF_eval_auto M trPred (var 1),
    natPairF_eval_auto M trPred (var 3) (var 2) (var 0),
    choraEvalTerm_var_zero, choraEvalTerm_var_succ_auto,
    choraEvalTerm_liftTerm_succ, choraEvalTerm_liftTerm_zero_auto]
  simp only [ChoraEvalWith, choraEvalTerm_var_zero,
    choraEvalTerm_liftTerm_succ, choraEvalTerm_liftTerm_zero_auto]
  constructor
  · intro H z y y' p hz hy hp
    subst hz
    have hAnt : (baseObj M (M.natEmbed 0) = baseObj M (M.natEmbed 0) ∧
        ((baseObj M (M.natEmbed y')).fst = 0 ∧ (baseObj M (M.natEmbed y)).fst = 0 ∧
          ∀ w : HigherObj M.Carrier,
            higherMem M w (baseObj M (M.natEmbed y)) ↔
              higherMem M w (baseObj M (M.natEmbed y')) ∨
                w = baseObj M (M.natEmbed y')) ∧
        (∃ k, baseObj M (M.natEmbed y') = baseObj M (M.natEmbed k)) ∧
        ∃ m n q : ℕ, baseObj M (M.natEmbed 0) = baseObj M (M.natEmbed m) ∧
          baseObj M (M.natEmbed y) = baseObj M (M.natEmbed n) ∧
          baseObj M (M.natEmbed p) = baseObj M (M.natEmbed q) ∧
          Nat.pair m n = q) := by
      refine ⟨rfl, ⟨rfl, rfl, ?_⟩, ⟨y', rfl⟩, ⟨0, y, p, rfl, rfl, rfl, hp⟩⟩
      intro w
      rw [hy]
      exact succObj_iff_base M y' w
    exact H (baseObj M (M.natEmbed 0)) (baseObj M (M.natEmbed y))
      (baseObj M (M.natEmbed y')) (baseObj M (M.natEmbed p)) hAnt
  · intro H y y1 y2 y3 hante
    rcases hante with ⟨hy0, hsucc, hstd, hp⟩
    rcases hsucc with ⟨hy2f, hy1f, hrel⟩
    rcases hstd with ⟨k, hk⟩
    have hy1 : y1 = baseObj M (M.natEmbed (k + 1)) :=
      succObj_eq_of_base_left M (u := y2) (v := y1) hk ⟨hy2f, hy1f, hrel⟩
    rcases hp with ⟨m, n, q, hm, hn, hpv, hpair⟩
    have hm0 : m = 0 :=
      M.natEmbed_inj (baseObj_injective M (hm.symm.trans hy0))
    have hn_eq : n = k + 1 :=
      M.natEmbed_inj (baseObj_injective M (hn.symm.trans hy1))
    have hH := H m n k q hm0 hn_eq hpair
    rw [hpv]
    exact hH

theorem preCnfLtRule2F_wellScoped {d : ℕ} {S : ChoraTerm}
    (hS : WellScopedChoraTerm d S = true) :
    WellScopedChora d 0 (preCnfLtRule2F S) = true := by
  unfold preCnfLtRule2F
  apply forallF_wellScoped; apply forallF_wellScoped
  apply forallF_wellScoped; apply forallF_wellScoped
  apply forallF_wellScoped; apply forallF_wellScoped
  apply forallF_wellScoped
  apply impF_wellScoped
  · apply andF_wellScoped
    · exact taggedCodeF_pair_wellScoped
        (wellScoped_var (d := d + 7) (k := 6) (by omega))
        (wellScoped_var (d := d + 7) (k := 5) (by omega))
        (wellScoped_var (d := d + 7) (k := 3) (by omega))
    apply andF_wellScoped
    · exact taggedCodeF_pair_wellScoped
        (wellScoped_var (d := d + 7) (k := 6) (by omega))
        (wellScoped_var (d := d + 7) (k := 4) (by omega))
        (wellScoped_var (d := d + 7) (k := 2) (by omega))
    apply andF_wellScoped
    · exact natPairF_wellScoped
        (wellScoped_var (d := d + 7) (k := 5) (by omega))
        (wellScoped_var (d := d + 7) (k := 4) (by omega))
        (wellScoped_var (d := d + 7) (k := 1) (by omega))
    apply andF_wellScoped
    · exact memF_wellScoped (wellScoped_var (d := d + 7) (k := 1) (by omega))
        (wellScoped_liftTerm 7 hS)
    · exact natPairF_wellScoped
        (wellScoped_var (d := d + 7) (k := 3) (by omega))
        (wellScoped_var (d := d + 7) (k := 2) (by omega))
        (wellScoped_var (d := d + 7) (k := 0) (by omega))
  · exact memF_wellScoped (wellScoped_var (d := d + 7) (k := 0) (by omega))
      (wellScoped_liftTerm 7 hS)

theorem preCnfLtRule3F_wellScoped {d : ℕ} {S : ChoraTerm}
    (hS : WellScopedChoraTerm d S = true) :
    WellScopedChora d 0 (preCnfLtRule3F S) = true := by
  unfold preCnfLtRule3F
  apply forallF_wellScoped; apply forallF_wellScoped
  apply forallF_wellScoped; apply forallF_wellScoped
  apply forallF_wellScoped; apply forallF_wellScoped
  apply forallF_wellScoped; apply forallF_wellScoped
  apply impF_wellScoped
  · apply andF_wellScoped
    · exact taggedCodeF_pair_wellScoped
        (wellScoped_var (d := d + 8) (k := 7) (by omega))
        (wellScoped_var (d := d + 8) (k := 6) (by omega))
        (wellScoped_var (d := d + 8) (k := 3) (by omega))
    apply andF_wellScoped
    · exact taggedCodeF_pair_wellScoped
        (wellScoped_var (d := d + 8) (k := 5) (by omega))
        (wellScoped_var (d := d + 8) (k := 4) (by omega))
        (wellScoped_var (d := d + 8) (k := 2) (by omega))
    apply andF_wellScoped
    · exact natPairF_wellScoped
        (wellScoped_var (d := d + 8) (k := 7) (by omega))
        (wellScoped_var (d := d + 8) (k := 5) (by omega))
        (wellScoped_var (d := d + 8) (k := 1) (by omega))
    apply andF_wellScoped
    · exact memF_wellScoped (wellScoped_var (d := d + 8) (k := 1) (by omega))
        (wellScoped_liftTerm 8 hS)
    · exact natPairF_wellScoped
        (wellScoped_var (d := d + 8) (k := 3) (by omega))
        (wellScoped_var (d := d + 8) (k := 2) (by omega))
        (wellScoped_var (d := d + 8) (k := 0) (by omega))
  · exact memF_wellScoped (wellScoped_var (d := d + 8) (k := 0) (by omega))
      (wellScoped_liftTerm 8 hS)

theorem preCnfLtRule2F_noTr (S : ChoraTerm) :
    noTr (preCnfLtRule2F S) = true := by
  simp [preCnfLtRule2F, forallF, impF, andF, noTr, taggedCodeF_pair_noTr,
    natPairF_noTr]

theorem preCnfLtRule3F_noTr (S : ChoraTerm) :
    noTr (preCnfLtRule3F S) = true := by
  simp [preCnfLtRule3F, forallF, impF, andF, noTr, taggedCodeF_pair_noTr,
    natPairF_noTr]

theorem preCnfLtRule2F_len_le (S : ChoraTerm) :
    (preCnfLtRule2F S).len ≤ 20000000 * (encodeChoraTerm S).length + 50000000 := by
  have ht1 := taggedCodeF_pair_len_le (var 6) (var 5) (var 3)
  have ht2 := taggedCodeF_pair_len_le (var 6) (var 4) (var 2)
  have hp1 := natPairF_len_le (var 5) (var 4) (var 1)
  have hp2 := natPairF_len_le (var 3) (var 2) (var 0)
  have hm1 := memF_len (var 1) (liftTerm 7 S)
  have hm2 := memF_len (var 0) (liftTerm 7 S)
  have hl := liftTerm_len_le 7 S
  have h0 := var_len 0; have h1 := var_len 1; have h2 := var_len 2
  have h3 := var_len 3; have h4 := var_len 4; have h5 := var_len 5
  have h6 := var_len 6
  simp only [preCnfLtRule2F, forallF_len, impF_len, andF_len, hm1, hm2]
  omega

theorem preCnfLtRule3F_len_le (S : ChoraTerm) :
    (preCnfLtRule3F S).len ≤ 20000000 * (encodeChoraTerm S).length + 50000000 := by
  have ht1 := taggedCodeF_pair_len_le (var 7) (var 6) (var 3)
  have ht2 := taggedCodeF_pair_len_le (var 5) (var 4) (var 2)
  have hp1 := natPairF_len_le (var 7) (var 5) (var 1)
  have hp2 := natPairF_len_le (var 3) (var 2) (var 0)
  have hm1 := memF_len (var 1) (liftTerm 8 S)
  have hm2 := memF_len (var 0) (liftTerm 8 S)
  have hl := liftTerm_len_le 8 S
  have h0 := var_len 0; have h1 := var_len 1; have h2 := var_len 2
  have h3 := var_len 3; have h4 := var_len 4; have h5 := var_len 5
  have h6 := var_len 6; have h7 := var_len 7
  simp only [preCnfLtRule3F, forallF_len, impF_len, andF_len, hm1, hm2]
  omega

theorem preCnfLtBodyF_len_le (S : ChoraTerm) :
    (preCnfLtBodyF S).len ≤ 100000000 * (encodeChoraTerm S).length + 200000000 := by
  have h1 := preCnfLtRule1F_len_le S
  have h2 := preCnfLtRule2F_len_le S
  have h3 := preCnfLtRule3F_len_le S
  simp only [preCnfLtBodyF, andF_len]
  omega

theorem preCnfLtBodyF_wellScoped {d : ℕ} {S : ChoraTerm}
    (hS : WellScopedChoraTerm d S = true) :
    WellScopedChora d 0 (preCnfLtBodyF S) = true := by
  unfold preCnfLtBodyF
  apply andF_wellScoped
  · exact preCnfLtRule1F_wellScoped hS
  apply andF_wellScoped
  · exact preCnfLtRule2F_wellScoped hS
  · exact preCnfLtRule3F_wellScoped hS

theorem preCnfLtRule2F_eval (M : UniverseModel.{u})
    (trPred : HigherObj M.Carrier → HigherObj M.Carrier → Prop) {d : ℕ}
    (S : ChoraTerm) (hS : WellScopedChoraTerm d S = true)
    (h : WellScopedChora d 0 (preCnfLtRule2F S) = true)
    (pt : HigherObj M.Carrier) (env : Fin d → HigherObj M.Carrier)
    (cEnv : Fin 0 → MetaClass M.Carrier) :
    ChoraEvalWith M trPred (preCnfLtRule2F S) h pt env cEnv ↔
      ∀ a b₁ b₂ xv yv p₀ p : ℕ,
        1 + Nat.pair a b₁ = xv → 1 + Nat.pair a b₂ = yv →
          Nat.pair b₁ b₂ = p₀ →
          higherMem M (baseObj M (M.natEmbed p₀)) (ChoraEvalTerm M S hS pt env) →
          Nat.pair xv yv = p →
          higherMem M (baseObj M (M.natEmbed p)) (ChoraEvalTerm M S hS pt env) := by
  let body : ChoraFormula := impF
    (andF (taggedCodeF_pair (var 6) (var 5) (var 3))
      (andF (taggedCodeF_pair (var 6) (var 4) (var 2))
        (andF (natPairF (var 5) (var 4) (var 1))
          (andF (.m (var 1) (liftTerm 7 S))
            (natPairF (var 3) (var 2) (var 0))))))
    (.m (var 0) (liftTerm 7 S))
  have h' : WellScopedChora d 0
      (forallF (forallF (forallF (forallF (forallF (forallF (forallF body))))))) = true := by
    simpa only [preCnfLtRule2F, body] using h
  rw [choraEvalWith_proof_irrel M trPred (preCnfLtRule2F S) h h' pt env cEnv]
  delta preCnfLtRule2F
  have h1 : WellScopedChora (d + 1) 0
      (forallF (forallF (forallF (forallF (forallF (forallF body)))))) = true := h'
  have h2 : WellScopedChora (d + 2) 0
      (forallF (forallF (forallF (forallF (forallF body))))) = true := h1
  have h3 : WellScopedChora (d + 3) 0
      (forallF (forallF (forallF (forallF body)))) = true := h2
  have h4 : WellScopedChora (d + 4) 0
      (forallF (forallF (forallF body))) = true := h3
  have h5 : WellScopedChora (d + 5) 0
      (forallF (forallF body)) = true := h4
  have h6 : WellScopedChora (d + 6) 0 (forallF body) = true := h5
  have h7 : WellScopedChora (d + 7) 0 body = true := h6
  change ChoraEvalWith M trPred
    (forallF (forallF (forallF (forallF (forallF (forallF (forallF body))))))) h' pt env cEnv ↔ _
  simp only [forallF_eval_canon2 M trPred (forallF (forallF (forallF (forallF (forallF (forallF body)))))) h' h1,
    forallF_eval_canon2 M trPred (forallF (forallF (forallF (forallF (forallF body))))) h1 h2,
    forallF_eval_canon2 M trPred (forallF (forallF (forallF (forallF body)))) h2 h3,
    forallF_eval_canon2 M trPred (forallF (forallF (forallF body))) h3 h4,
    forallF_eval_canon2 M trPred (forallF (forallF body)) h4 h5,
    forallF_eval_canon2 M trPred (forallF body) h5 h6,
    forallF_eval_canon2 M trPred body h6 h7]
  simp only [body, impF_eval M trPred, andF_eval M trPred,
    taggedCodeF_pair_eval_exists M trPred (var 6) (var 5) (var 3)
      (wellScoped_var (d := d + 7) (k := 6) (by omega))
      (wellScoped_var (d := d + 7) (k := 5) (by omega))
      (wellScoped_var (d := d + 7) (k := 3) (by omega)),
    taggedCodeF_pair_eval_exists M trPred (var 6) (var 4) (var 2)
      (wellScoped_var (d := d + 7) (k := 6) (by omega))
      (wellScoped_var (d := d + 7) (k := 4) (by omega))
      (wellScoped_var (d := d + 7) (k := 2) (by omega)),
    natPairF_eval M trPred (var 5) (var 4) (var 1)
      (wellScoped_var (d := d + 7) (k := 5) (by omega))
      (wellScoped_var (d := d + 7) (k := 4) (by omega))
      (wellScoped_var (d := d + 7) (k := 1) (by omega)),
    natPairF_eval M trPred (var 3) (var 2) (var 0)
      (wellScoped_var (d := d + 7) (k := 3) (by omega))
      (wellScoped_var (d := d + 7) (k := 2) (by omega))
      (wellScoped_var (d := d + 7) (k := 0) (by omega)),
    choraEvalTerm_var_zero, choraEvalTerm_var_succ_auto,
    choraEvalTerm_liftTerm_succ, choraEvalTerm_liftTerm_zero_auto]
  simp only [ChoraEvalWith, choraEvalTerm_var_zero, choraEvalTerm_var_succ_auto,
    choraEvalTerm_liftTerm_succ, choraEvalTerm_liftTerm_zero_auto]
  constructor
  · intro H a b₁ b₂ xv yv p₀ p hxv hyv hp₀ hmem hp
    refine H (baseObj M (M.natEmbed a)) (baseObj M (M.natEmbed b₁))
      (baseObj M (M.natEmbed b₂)) (baseObj M (M.natEmbed xv))
      (baseObj M (M.natEmbed yv)) (baseObj M (M.natEmbed p₀))
      (baseObj M (M.natEmbed p)) ?_
    exact ⟨⟨a, b₁, xv, rfl, rfl, rfl, hxv.symm⟩,
      ⟨a, b₂, yv, rfl, rfl, rfl, hyv.symm⟩,
      ⟨b₁, b₂, p₀, rfl, rfl, rfl, hp₀⟩, hmem,
      ⟨xv, yv, p, rfl, rfl, rfl, hp⟩⟩
  · intro H y y1 y2 y3 y4 y5 y6 hante
    rcases hante with ⟨ht1, ht2, hp1, hmem, hp2⟩
    rcases ht1 with ⟨a, b1, xv, hyA, hy1, hy3, hxv⟩
    rcases ht2 with ⟨a', b2, yv, hyA', hy2, hy4, hyv⟩
    rcases hp1 with ⟨m1, n1, q1, hy1', hy2', hy5, hpair1⟩
    rcases hp2 with ⟨m2, n2, q2, hy3', hy4', hy6, hpair2⟩
    have ha' : a' = a :=
      (M.natEmbed_inj (baseObj_injective M (hyA.symm.trans hyA'))).symm
    subst a'
    have hb1 : m1 = b1 :=
      (M.natEmbed_inj (baseObj_injective M (hy1.symm.trans hy1'))).symm
    subst m1
    have hb2 : n1 = b2 :=
      (M.natEmbed_inj (baseObj_injective M (hy2.symm.trans hy2'))).symm
    subst n1
    have hx : m2 = xv :=
      (M.natEmbed_inj (baseObj_injective M (hy3.symm.trans hy3'))).symm
    subst m2
    have hy : n2 = yv :=
      (M.natEmbed_inj (baseObj_injective M (hy4.symm.trans hy4'))).symm
    subst n2
    have hmem0 : higherMem M (baseObj M (M.natEmbed (Nat.pair b1 b2)))
        (ChoraEvalTerm M S hS pt env) := by
      simpa [hy5, hpair1] using hmem
    have hcon := H a b1 b2 xv yv (Nat.pair b1 b2) q2 hxv.symm hyv.symm rfl hmem0 hpair2
    rw [hy6]
    exact hcon

theorem preCnfLtRule3F_eval (M : UniverseModel.{u})
    (trPred : HigherObj M.Carrier → HigherObj M.Carrier → Prop) {d : ℕ}
    (S : ChoraTerm) (hS : WellScopedChoraTerm d S = true)
    (h : WellScopedChora d 0 (preCnfLtRule3F S) = true)
    (pt : HigherObj M.Carrier) (env : Fin d → HigherObj M.Carrier)
    (cEnv : Fin 0 → MetaClass M.Carrier) :
    ChoraEvalWith M trPred (preCnfLtRule3F S) h pt env cEnv ↔
      ∀ a₁ b₁ a₂ b₂ xv yv p₀ p : ℕ,
        1 + Nat.pair a₁ b₁ = xv → 1 + Nat.pair a₂ b₂ = yv →
          Nat.pair a₁ a₂ = p₀ →
          higherMem M (baseObj M (M.natEmbed p₀)) (ChoraEvalTerm M S hS pt env) →
          Nat.pair xv yv = p →
          higherMem M (baseObj M (M.natEmbed p)) (ChoraEvalTerm M S hS pt env) := by
  let body : ChoraFormula := impF
    (andF (taggedCodeF_pair (var 7) (var 6) (var 3))
      (andF (taggedCodeF_pair (var 5) (var 4) (var 2))
        (andF (natPairF (var 7) (var 5) (var 1))
          (andF (.m (var 1) (liftTerm 8 S))
            (natPairF (var 3) (var 2) (var 0))))))
    (.m (var 0) (liftTerm 8 S))
  have h' : WellScopedChora d 0
      (forallF (forallF (forallF (forallF (forallF (forallF (forallF (forallF body)))))))) = true := by
    simpa only [preCnfLtRule3F, body] using h
  rw [choraEvalWith_proof_irrel M trPred (preCnfLtRule3F S) h h' pt env cEnv]
  delta preCnfLtRule3F
  have h1 : WellScopedChora (d + 1) 0
      (forallF (forallF (forallF (forallF (forallF (forallF (forallF body))))))) = true := h'
  have h2 : WellScopedChora (d + 2) 0
      (forallF (forallF (forallF (forallF (forallF (forallF body)))))) = true := h1
  have h3 : WellScopedChora (d + 3) 0
      (forallF (forallF (forallF (forallF (forallF body))))) = true := h2
  have h4 : WellScopedChora (d + 4) 0
      (forallF (forallF (forallF (forallF body)))) = true := h3
  have h5 : WellScopedChora (d + 5) 0
      (forallF (forallF (forallF body))) = true := h4
  have h6 : WellScopedChora (d + 6) 0
      (forallF (forallF body)) = true := h5
  have h7 : WellScopedChora (d + 7) 0 (forallF body) = true := h6
  have h8 : WellScopedChora (d + 8) 0 body = true := h7
  change ChoraEvalWith M trPred
    (forallF (forallF (forallF (forallF (forallF (forallF (forallF (forallF body)))))))) h' pt env cEnv ↔ _
  simp only [forallF_eval_canon2 M trPred (forallF (forallF (forallF (forallF (forallF (forallF (forallF body))))))) h' h1,
    forallF_eval_canon2 M trPred (forallF (forallF (forallF (forallF (forallF (forallF body)))))) h1 h2,
    forallF_eval_canon2 M trPred (forallF (forallF (forallF (forallF (forallF body))))) h2 h3,
    forallF_eval_canon2 M trPred (forallF (forallF (forallF (forallF body)))) h3 h4,
    forallF_eval_canon2 M trPred (forallF (forallF (forallF body))) h4 h5,
    forallF_eval_canon2 M trPred (forallF (forallF body)) h5 h6,
    forallF_eval_canon2 M trPred (forallF body) h6 h7,
    forallF_eval_canon2 M trPred body h7 h8]
  simp only [body, impF_eval M trPred, andF_eval M trPred,
    taggedCodeF_pair_eval_exists M trPred (var 7) (var 6) (var 3)
      (wellScoped_var (d := d + 8) (k := 7) (by omega))
      (wellScoped_var (d := d + 8) (k := 6) (by omega))
      (wellScoped_var (d := d + 8) (k := 3) (by omega)),
    taggedCodeF_pair_eval_exists M trPred (var 5) (var 4) (var 2)
      (wellScoped_var (d := d + 8) (k := 5) (by omega))
      (wellScoped_var (d := d + 8) (k := 4) (by omega))
      (wellScoped_var (d := d + 8) (k := 2) (by omega)),
    natPairF_eval M trPred (var 7) (var 5) (var 1)
      (wellScoped_var (d := d + 8) (k := 7) (by omega))
      (wellScoped_var (d := d + 8) (k := 5) (by omega))
      (wellScoped_var (d := d + 8) (k := 1) (by omega)),
    natPairF_eval M trPred (var 3) (var 2) (var 0)
      (wellScoped_var (d := d + 8) (k := 3) (by omega))
      (wellScoped_var (d := d + 8) (k := 2) (by omega))
      (wellScoped_var (d := d + 8) (k := 0) (by omega)),
    choraEvalTerm_var_zero, choraEvalTerm_var_succ_auto,
    choraEvalTerm_liftTerm_succ, choraEvalTerm_liftTerm_zero_auto]
  simp only [ChoraEvalWith, choraEvalTerm_var_zero, choraEvalTerm_var_succ_auto,
    choraEvalTerm_liftTerm_succ, choraEvalTerm_liftTerm_zero_auto]
  constructor
  · intro H a₁ b₁ a₂ b₂ xv yv p₀ p hxv hyv hp₀ hmem hp
    refine H (baseObj M (M.natEmbed a₁)) (baseObj M (M.natEmbed b₁))
      (baseObj M (M.natEmbed a₂)) (baseObj M (M.natEmbed b₂))
      (baseObj M (M.natEmbed xv)) (baseObj M (M.natEmbed yv))
      (baseObj M (M.natEmbed p₀)) (baseObj M (M.natEmbed p)) ?_
    exact ⟨⟨a₁, b₁, xv, rfl, rfl, rfl, hxv.symm⟩,
      ⟨a₂, b₂, yv, rfl, rfl, rfl, hyv.symm⟩,
      ⟨a₁, a₂, p₀, rfl, rfl, rfl, hp₀⟩, hmem,
      ⟨xv, yv, p, rfl, rfl, rfl, hp⟩⟩
  · intro H y y1 y2 y3 y4 y5 y6 y7 hante
    rcases hante with ⟨ht1, ht2, hp1, hmem, hp2⟩
    rcases ht1 with ⟨a1, b1, xv, hyA1, hyB1, hyX, hxv⟩
    rcases ht2 with ⟨a2, b2, yv, hyA2, hyB2, hyY, hyv⟩
    rcases hp1 with ⟨m1, n1, q1, hyM1, hyN1, hyQ1, hpair1⟩
    rcases hp2 with ⟨m2, n2, q2, hyM2, hyN2, hyQ2, hpair2⟩
    have hm1 : m1 = a1 :=
      (M.natEmbed_inj (baseObj_injective M (hyA1.symm.trans hyM1))).symm
    subst m1
    have hn1 : n1 = a2 :=
      (M.natEmbed_inj (baseObj_injective M (hyA2.symm.trans hyN1))).symm
    subst n1
    have hm2 : m2 = xv :=
      (M.natEmbed_inj (baseObj_injective M (hyX.symm.trans hyM2))).symm
    subst m2
    have hn2 : n2 = yv :=
      (M.natEmbed_inj (baseObj_injective M (hyY.symm.trans hyN2))).symm
    subst n2
    have hmem0 : higherMem M (baseObj M (M.natEmbed (Nat.pair a1 a2)))
        (ChoraEvalTerm M S hS pt env) := by
      simpa [hyQ1, hpair1] using hmem
    have hcon := H a1 b1 a2 b2 xv yv (Nat.pair a1 a2) q2 hxv.symm hyv.symm rfl
      hmem0 hpair2
    rw [hyQ2]
    exact hcon
