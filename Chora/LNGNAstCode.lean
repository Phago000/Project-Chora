/-
Copyright (c) 2026 Project Chora. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Project Chora
-/
module

public import Chora.NatPairDef
public import Chora.LNGNSyntax

/-!
# Strictly decreasing natural-number codes for LNGN syntax

This module recovers unary indices from natural numbers, codes terms and
formulas by strictly increasing tagged pairs, and defines the closed
`Order1` relation for lawful terms with exact encoded lengths.
-/

set_option linter.style.longLine false
set_option linter.unusedSimpArgs false
set_option linter.style.multiGoal false
@[expose] public section

universe u

/-- Recover a unary index from its finite natural value. -/
def lngnIdxOfNat : ℕ → LNGNIndex
  | 0 => .z
  | k + 1 => .s (lngnIdxOfNat k)

/-- Natural code of an LNGN term. -/
def lngnAstTerm : LNGNTerm → ℕ
  | .x => 1 + Nat.pair 0 0
  | .b i => 1 + Nat.pair 1 i.toNat
  | .u t => 1 + Nat.pair 2 (lngnAstTerm t)
  | .theta t => 1 + Nat.pair 3 (lngnAstTerm t)

/-- Natural code of an LNGN formula. -/
def lngnAst : LNGNFormula → ℕ
  | .e t₁ t₂ => 1 + Nat.pair 0 (Nat.pair (lngnAstTerm t₁) (lngnAstTerm t₂))
  | .m t₁ t₂ => 1 + Nat.pair 1 (Nat.pair (lngnAstTerm t₁) (lngnAstTerm t₂))
  | .n φ => 1 + Nat.pair 2 (lngnAst φ)
  | .c φ ψ => 1 + Nat.pair 3 (Nat.pair (lngnAst φ) (lngnAst ψ))
  | .q φ => 1 + Nat.pair 4 (lngnAst φ)

theorem lngnIdxOfNat_toNat (n : ℕ) : (lngnIdxOfNat n).toNat = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [lngnIdxOfNat, LNGNIndex.toNat, ih]

theorem lngnIdx_toNat_injective : Function.Injective LNGNIndex.toNat := by
  intro i
  induction i with
  | z =>
      intro j h
      cases j with
      | z => rfl
      | s j => simp [LNGNIndex.toNat] at h
  | s i ih =>
      intro j h
      cases j with
      | z => simp [LNGNIndex.toNat] at h
      | s j =>
          apply congrArg LNGNIndex.s
          apply ih
          simp [LNGNIndex.toNat] at h
          omega

theorem encodeIdx_len (i : LNGNIndex) : (encodeIdx i).length = i.toNat + 1 := by
  induction i with
  | z => rfl
  | s i ih => simp [encodeIdx, LNGNIndex.toNat, ih]

theorem encodeTerm_len_x : (encodeTerm .x).length = 1 := rfl

theorem encodeTerm_len_b (i : LNGNIndex) :
    (encodeTerm (.b i)).length = i.toNat + 2 := by
  simp [encodeTerm, encodeIdx_len]

theorem encodeTerm_len_u (t : LNGNTerm) :
    (encodeTerm (.u t)).length = (encodeTerm t).length + 1 := rfl

theorem encodeTerm_len_theta (t : LNGNTerm) :
    (encodeTerm (.theta t)).length = (encodeTerm t).length + 1 := rfl

theorem lngnLen_e (t₁ t₂ : LNGNTerm) :
    (LNGNFormula.e t₁ t₂).len = (encodeTerm t₁).length + (encodeTerm t₂).length + 1 := by
  simp [LNGNFormula.len, LNGNFormula.encode, List.length_append, Nat.add_assoc, Nat.add_comm]

theorem lngnLen_m (t₁ t₂ : LNGNTerm) :
    (LNGNFormula.m t₁ t₂).len = (encodeTerm t₁).length + (encodeTerm t₂).length + 1 := by
  simp [LNGNFormula.len, LNGNFormula.encode, List.length_append, Nat.add_assoc, Nat.add_comm]

theorem lngnLen_n (φ : LNGNFormula) : (LNGNFormula.n φ).len = φ.len + 1 := rfl

theorem lngnLen_c (φ ψ : LNGNFormula) :
    (LNGNFormula.c φ ψ).len = φ.len + ψ.len + 1 := by
  simp [LNGNFormula.len, LNGNFormula.encode, List.length_append, Nat.add_assoc, Nat.add_comm]

theorem lngnLen_q (φ : LNGNFormula) : (LNGNFormula.q φ).len = φ.len + 1 := rfl

theorem one_le_lngnAstTerm (t : LNGNTerm) : 1 ≤ lngnAstTerm t := by
  cases t <;> simp [lngnAstTerm]

theorem lngnAstTerm_injective : Function.Injective lngnAstTerm := by
  intro t
  induction t with
  | x =>
      intro s h
      cases s with
      | x => rfl
      | b _ => simp [lngnAstTerm, Nat.pair_eq_pair] at h
      | u _ => simp [lngnAstTerm, Nat.pair_eq_pair] at h
      | theta _ => simp [lngnAstTerm, Nat.pair_eq_pair] at h
  | b i =>
      intro s h
      cases s with
      | x => simp [lngnAstTerm, Nat.pair_eq_pair] at h
      | b j =>
          simp [lngnAstTerm, Nat.pair_eq_pair] at h
          apply congrArg LNGNTerm.b
          apply lngnIdx_toNat_injective
          exact h
      | u t => simp [lngnAstTerm, Nat.pair_eq_pair] at h
      | theta t => simp [lngnAstTerm, Nat.pair_eq_pair] at h
  | u t ih =>
      intro s h
      cases s with
      | x => simp [lngnAstTerm, Nat.pair_eq_pair] at h
      | b i => simp [lngnAstTerm, Nat.pair_eq_pair] at h
      | u s =>
          simp [lngnAstTerm, Nat.pair_eq_pair] at h
          apply congrArg LNGNTerm.u
          exact ih h
      | theta s => simp [lngnAstTerm, Nat.pair_eq_pair] at h
  | theta t ih =>
      intro s h
      cases s with
      | x => simp [lngnAstTerm, Nat.pair_eq_pair] at h
      | b i => simp [lngnAstTerm, Nat.pair_eq_pair] at h
      | u s => simp [lngnAstTerm, Nat.pair_eq_pair] at h
      | theta s =>
          simp [lngnAstTerm, Nat.pair_eq_pair] at h
          apply congrArg LNGNTerm.theta
          exact ih h

theorem one_le_lngnAst (φ : LNGNFormula) : 1 ≤ lngnAst φ := by
  cases φ <;> simp [lngnAst]

theorem lngnAst_injective : Function.Injective lngnAst := by
  intro φ
  induction φ with
  | e t₁ t₂ =>
      intro ψ h
      cases ψ <;> simp [lngnAst, Nat.pair_eq_pair] at h
      rcases h with ⟨h₁, h₂⟩
      rw [lngnAstTerm_injective h₁, lngnAstTerm_injective h₂]
  | m t₁ t₂ =>
      intro ψ h
      cases ψ <;> simp [lngnAst, Nat.pair_eq_pair] at h
      rcases h with ⟨h₁, h₂⟩
      rw [lngnAstTerm_injective h₁, lngnAstTerm_injective h₂]
  | n φ ih =>
      intro ψ h
      cases ψ <;> simp [lngnAst, Nat.pair_eq_pair] at h
      rw [ih h]
  | c φ ψ ihφ ihψ =>
      intro θ h
      cases θ <;> simp [lngnAst, Nat.pair_eq_pair] at h
      rcases h with ⟨h₁, h₂⟩
      rw [ihφ h₁, ihψ h₂]
  | q φ ih =>
      intro ψ h
      cases ψ <;> simp [lngnAst, Nat.pair_eq_pair] at h
      rw [ih h]

theorem lngnAstTerm_lt_u (t : LNGNTerm) : lngnAstTerm t < lngnAstTerm (.u t) := by
  have h := Nat.add_le_pair 2 (lngnAstTerm t)
  simp only [lngnAstTerm]
  omega

theorem lngnAstTerm_lt_theta (t : LNGNTerm) :
    lngnAstTerm t < lngnAstTerm (.theta t) := by
  have h := Nat.add_le_pair 3 (lngnAstTerm t)
  simp only [lngnAstTerm]
  omega

theorem lngnAst_lt_n (φ : LNGNFormula) : lngnAst φ < lngnAst (.n φ) := by
  have h := Nat.add_le_pair 2 (lngnAst φ)
  simp only [lngnAst]
  omega

theorem lngnAst_lt_c_left (φ ψ : LNGNFormula) :
    lngnAst φ < lngnAst (.c φ ψ) := by
  have h₁ := Nat.add_le_pair (lngnAst φ) (lngnAst ψ)
  have h₂ := Nat.add_le_pair 3 (Nat.pair (lngnAst φ) (lngnAst ψ))
  simp only [lngnAst]
  omega

theorem lngnAst_lt_c_right (φ ψ : LNGNFormula) :
    lngnAst ψ < lngnAst (.c φ ψ) := by
  have h₁ := Nat.add_le_pair (lngnAst φ) (lngnAst ψ)
  have h₂ := Nat.add_le_pair 3 (Nat.pair (lngnAst φ) (lngnAst ψ))
  simp only [lngnAst]
  omega

theorem lngnAst_lt_q (φ : LNGNFormula) : lngnAst φ < lngnAst (.q φ) := by
  have h := Nat.add_le_pair 4 (lngnAst φ)
  simp only [lngnAst]
  omega

/-- Natural code of a tagged triple using two pairing levels. -/
def code3 (a b c : ℕ) : ℕ := Nat.pair a (Nat.pair b c)

theorem code3_injective {a₁ b₁ c₁ a₂ b₂ c₂ : ℕ}
    (h : code3 a₁ b₁ c₁ = code3 a₂ b₂ c₂) :
    a₁ = a₂ ∧ b₁ = b₂ ∧ c₁ = c₂ := by
  simp only [code3] at h
  have h₁ := Nat.pair_eq_pair.mp h
  have h₂ := Nat.pair_eq_pair.mp h₁.2
  exact ⟨h₁.1, h₂.1, h₂.2⟩

/-- Code a triple of natural terms. -/
def code3F (a b c r : ChoraTerm) : ChoraFormula :=
  existsF (andF (natPairF (liftTerm 1 b) (liftTerm 1 c) (var 0))
    (natPairF (liftTerm 1 a) (var 0) (liftTerm 1 r)))

theorem code3F_wellScoped {d : ℕ} {a b c r : ChoraTerm}
    (ha : WellScopedChoraTerm d a = true) (hb : WellScopedChoraTerm d b = true)
    (hc : WellScopedChoraTerm d c = true) (hr : WellScopedChoraTerm d r = true) :
    WellScopedChora d 0 (code3F a b c r) = true := by
  unfold code3F
  apply existsF_wellScoped
  apply andF_wellScoped
  · exact natPairF_wellScoped (wellScoped_liftTerm 1 hb) (wellScoped_liftTerm 1 hc)
      (wellScoped_var (d := d + 1) (by omega))
  · exact natPairF_wellScoped (wellScoped_liftTerm 1 ha) (wellScoped_var (d := d + 1) (by omega))
      (wellScoped_liftTerm 1 hr)

theorem code3F_noTr (a b c r : ChoraTerm) : noTr (code3F a b c r) = true := by
  simp [code3F, existsF, andF, noTr, natPairF_noTr]

theorem code3F_len_le (a b c r : ChoraTerm) :
    (code3F a b c r).len ≤ 100000 * ((encodeChoraTerm a).length +
      (encodeChoraTerm b).length + (encodeChoraTerm c).length +
      (encodeChoraTerm r).length) + 2000000 := by
  have h1 := natPairF_len_le (liftTerm 1 b) (liftTerm 1 c) (var 0)
  have h2 := natPairF_len_le (liftTerm 1 a) (var 0) (liftTerm 1 r)
  have ha := liftTerm_len_le 1 a
  have hb := liftTerm_len_le 1 b
  have hc := liftTerm_len_le 1 c
  have hr := liftTerm_len_le 1 r
  have h0 := var_len 0
  simp only [code3F, existsF_len, andF_len]
  omega

theorem code3F_eval (M : UniverseModel.{u})
    (trPred : HigherObj M.Carrier → HigherObj M.Carrier → Prop) {d : ℕ} (a b c r : ChoraTerm)
    (ha : WellScopedChoraTerm d a = true) (hb : WellScopedChoraTerm d b = true)
    (hc : WellScopedChoraTerm d c = true) (hr : WellScopedChoraTerm d r = true)
    (h : WellScopedChora d 0 (code3F a b c r) = true)
    (x : HigherObj M.Carrier) (env : Fin d → HigherObj M.Carrier)
    (cEnv : Fin 0 → MetaClass M.Carrier) :
    ChoraEvalWith M trPred (code3F a b c r) h x env cEnv ↔
      ∃ av bv cv rv : ℕ,
        ChoraEvalTerm M a ha x env = baseObj M (M.natEmbed av) ∧
        ChoraEvalTerm M b hb x env = baseObj M (M.natEmbed bv) ∧
        ChoraEvalTerm M c hc x env = baseObj M (M.natEmbed cv) ∧
        ChoraEvalTerm M r hr x env = baseObj M (M.natEmbed rv) ∧
        code3 av bv cv = rv := by
  have h' : WellScopedChora d 0
      (existsF (andF (natPairF (liftTerm 1 b) (liftTerm 1 c) (var 0))
        (natPairF (liftTerm 1 a) (var 0) (liftTerm 1 r)))) = true := by
    simpa only [code3F] using h
  rw [choraEvalWith_proof_irrel M trPred (code3F a b c r) h h' x env cEnv]
  delta code3F
  have hand : WellScopedChora (d + 1) 0
      (andF (natPairF (liftTerm 1 b) (liftTerm 1 c) (var 0))
        (natPairF (liftTerm 1 a) (var 0) (liftTerm 1 r))) = true := h'
  simp only [existsF_eval M trPred]
  change (∃ y : HigherObj M.Carrier, ChoraEvalWith M trPred
    (andF (natPairF (liftTerm 1 b) (liftTerm 1 c) (var 0))
      (natPairF (liftTerm 1 a) (var 0) (liftTerm 1 r))) hand x
      (choraPushEnv y env) cEnv) ↔ _
  simp only [andF_eval M trPred,
    natPairF_eval M trPred (liftTerm 1 b) (liftTerm 1 c) (var 0)
      (wellScoped_liftTerm 1 hb) (wellScoped_liftTerm 1 hc)
      (wellScoped_var (d := d + 1) (by omega)),
    natPairF_eval M trPred (liftTerm 1 a) (var 0) (liftTerm 1 r)
      (wellScoped_liftTerm 1 ha) (wellScoped_var (d := d + 1) (by omega))
      (wellScoped_liftTerm 1 hr),
    choraEvalTerm_var_zero, choraEvalTerm_liftTerm_succ,
    choraEvalTerm_liftTerm_zero_auto,
    choraEvalTerm_proof_irrel M d a _ ha, choraEvalTerm_proof_irrel M d b _ hb,
    choraEvalTerm_proof_irrel M d c _ hc, choraEvalTerm_proof_irrel M d r _ hr]
  constructor
  · rintro ⟨p, hbc, har⟩
    rcases hbc with ⟨bv, cv, qbc, hb', hc', hpbc, hpairbc⟩
    rcases har with ⟨av, pv, rv, ha', hpv, hr', hpairar⟩
    have hq : qbc = pv := M.natEmbed_inj (baseObj_injective M (hpbc.symm.trans hpv))
    exact ⟨av, bv, cv, rv, ha', hb', hc', hr',
      by simp [code3, hpairbc, hq, hpairar]⟩
  · rintro ⟨av, bv, cv, rv, ha', hb', hc', hr', hcode⟩
    refine ⟨baseObj M (M.natEmbed (Nat.pair bv cv)), ?_, ?_⟩
    · exact ⟨bv, cv, Nat.pair bv cv, hb', hc', rfl, rfl⟩
    · exact ⟨av, Nat.pair bv cv, rv, ha', rfl, hr', by simpa [code3] using hcode⟩

/-- Code a tagged pair plus one using a natural payload. -/
def taggedCodeF (tag : ℕ) (payload res : ChoraTerm) : ChoraFormula :=
  existsF (existsF (andF (constNatF tag (var 1))
    (andF (natPairF (var 1) (liftTerm 2 payload) (var 0))
      (succF (var 0) (liftTerm 2 res)))))

theorem taggedCodeF_wellScoped {d : ℕ} {tag : ℕ} {payload res : ChoraTerm}
    (hp : WellScopedChoraTerm d payload = true) (hr : WellScopedChoraTerm d res = true) :
    WellScopedChora d 0 (taggedCodeF tag payload res) = true := by
  unfold taggedCodeF
  apply existsF_wellScoped
  apply existsF_wellScoped
  apply andF_wellScoped
  · exact constNatF_wellScoped tag (wellScoped_var (d := d + 2) (k := 1) (by omega))
  apply andF_wellScoped
  · exact natPairF_wellScoped (wellScoped_var (d := d + 2) (k := 1) (by omega))
      (wellScoped_liftTerm 2 hp) (wellScoped_var (d := d + 2) (by omega))
  · exact succF_wellScoped (wellScoped_var (d := d + 2) (by omega))
      (wellScoped_liftTerm 2 hr)

theorem taggedCodeF_noTr (tag : ℕ) (payload res : ChoraTerm) :
    noTr (taggedCodeF tag payload res) = true := by
  simp [taggedCodeF, existsF, andF, noTr, constNatF_noTr, natPairF_noTr, succF_noTr]

theorem taggedCodeF_len_le (tag : ℕ) (payload res : ChoraTerm) :
    (taggedCodeF tag payload res).len ≤ 100000 * ((encodeChoraTerm payload).length +
      (encodeChoraTerm res).length) + 1000 * tag + 10000000 := by
  have hc := constNatF_len_le tag (var 1)
  have hp := natPairF_len_le (var 1) (liftTerm 2 payload) (var 0)
  have hs := succF_len_le (var 0) (liftTerm 2 res)
  have h0 := var_len 0
  have h1 := var_len 1
  have hlp := liftTerm_len_le 2 payload
  have hlr := liftTerm_len_le 2 res
  simp only [taggedCodeF, existsF_len, andF_len]
  omega

theorem taggedCodeF_eval (M : UniverseModel.{u})
    (trPred : HigherObj M.Carrier → HigherObj M.Carrier → Prop) {d : ℕ} (tag : ℕ)
    (payload res : ChoraTerm) (hp : WellScopedChoraTerm d payload = true)
    (hr : WellScopedChoraTerm d res = true)
    (h : WellScopedChora d 0 (taggedCodeF tag payload res) = true)
    (x : HigherObj M.Carrier) (env : Fin d → HigherObj M.Carrier)
    (cEnv : Fin 0 → MetaClass M.Carrier) :
    ChoraEvalWith M trPred (taggedCodeF tag payload res) h x env cEnv ↔
      ∃ pv rv : ℕ,
        ChoraEvalTerm M payload hp x env = baseObj M (M.natEmbed pv) ∧
        ChoraEvalTerm M res hr x env = baseObj M (M.natEmbed rv) ∧
        rv = 1 + Nat.pair tag pv := by
  have h' : WellScopedChora d 0
      (existsF (existsF (andF (constNatF tag (var 1))
        (andF (natPairF (var 1) (liftTerm 2 payload) (var 0))
          (succF (var 0) (liftTerm 2 res)))))) = true := by
    simpa only [taggedCodeF] using h
  rw [choraEvalWith_proof_irrel M trPred (taggedCodeF tag payload res) h h' x env cEnv]
  delta taggedCodeF
  have hand1 : WellScopedChora (d + 1) 0
      (existsF (andF (constNatF tag (var 1))
        (andF (natPairF (var 1) (liftTerm 2 payload) (var 0))
          (succF (var 0) (liftTerm 2 res))))) = true := h'
  simp only [existsF_eval M trPred]
  change (∃ t : HigherObj M.Carrier, ChoraEvalWith M trPred
    (existsF (andF (constNatF tag (var 1))
      (andF (natPairF (var 1) (liftTerm 2 payload) (var 0))
        (succF (var 0) (liftTerm 2 res))))) hand1 x (choraPushEnv t env) cEnv) ↔ _
  simp only [existsF_eval M trPred]
  have hbody : WellScopedChora (d + 2) 0
      (andF (constNatF tag (var 1))
        (andF (natPairF (var 1) (liftTerm 2 payload) (var 0))
          (succF (var 0) (liftTerm 2 res)))) = true := hand1
  change (∃ t p : HigherObj M.Carrier, ChoraEvalWith M trPred
    (andF (constNatF tag (var 1))
      (andF (natPairF (var 1) (liftTerm 2 payload) (var 0))
        (succF (var 0) (liftTerm 2 res)))) hbody x
      (choraPushEnv p (choraPushEnv t env)) cEnv) ↔ _
  simp only [andF_eval M trPred,
    constNatF_eval M trPred tag (var 1) _ (wellScoped_var (d := d + 2) (k := 1) (by omega)),
    natPairF_eval M trPred (var 1) (liftTerm 2 payload) (var 0)
      (wellScoped_var (d := d + 2) (k := 1) (by omega))
      (wellScoped_liftTerm 2 hp) (wellScoped_var (d := d + 2) (by omega)),
    succF_eval M trPred (var 0) (liftTerm 2 res) _
      (wellScoped_var (d := d + 2) (by omega)) (wellScoped_liftTerm 2 hr),
    choraEvalTerm_var_zero, choraEvalTerm_var_succ_auto,
    choraEvalTerm_liftTerm_succ, choraEvalTerm_liftTerm_zero_auto,
    choraEvalTerm_proof_irrel M d payload _ hp, choraEvalTerm_proof_irrel M d res _ hr]
  constructor
  · rintro ⟨t, p, ht, ⟨m, n, q, ht2, hpE, hpq, hpair⟩, hp0, hr0, hsucc⟩
    have hm : m = tag := (M.natEmbed_inj (baseObj_injective M (ht.symm.trans ht2))).symm
    have hq : q = Nat.pair tag n := by simpa [hm] using hpair.symm
    have hresEq := succObj_eq_of_base_left M (u := p)
      (v := ChoraEvalTerm M res hr x env) (k := q) hpq ⟨hp0, hr0, hsucc⟩
    refine ⟨n, q + 1, hpE, hresEq, by omega⟩
  · rintro ⟨pv, rv, hpv, hrv, hrvEq⟩
    let q0 := Nat.pair tag pv
    have hrvAdd : rv = q0 + 1 := by dsimp only [q0]; omega
    refine ⟨baseObj M (M.natEmbed tag), baseObj M (M.natEmbed q0), rfl, ?_, rfl, ?_, ?_⟩
    · exact ⟨tag, pv, q0, rfl, hpv, rfl, rfl⟩
    · rw [hrv]
      rfl
    · rw [hrv, hrvAdd]
      exact fun z => succObj_iff_base M q0 z

/-- A triple of natural terms has a code belonging to the set `S`. -/
def lngnTripleMemF (a b c S : ChoraTerm) : ChoraFormula :=
  existsF (andF (code3F (liftTerm 1 a) (liftTerm 1 b) (liftTerm 1 c) (var 0))
    (.m (var 0) (liftTerm 1 S)))

theorem lngnTripleMemF_eval (M : UniverseModel.{u})
    (trPred : HigherObj M.Carrier → HigherObj M.Carrier → Prop) {d : ℕ}
    (a b c S : ChoraTerm)
    (ha : WellScopedChoraTerm d a = true) (hb : WellScopedChoraTerm d b = true)
    (hc : WellScopedChoraTerm d c = true) (hS : WellScopedChoraTerm d S = true)
    (h : WellScopedChora d 0 (lngnTripleMemF a b c S) = true)
    (x : HigherObj M.Carrier) (env : Fin d → HigherObj M.Carrier)
    (cEnv : Fin 0 → MetaClass M.Carrier) :
    ChoraEvalWith M trPred (lngnTripleMemF a b c S) h x env cEnv ↔
      ∃ av bv cv code : ℕ,
        ChoraEvalTerm M a ha x env = baseObj M (M.natEmbed av) ∧
        ChoraEvalTerm M b hb x env = baseObj M (M.natEmbed bv) ∧
        ChoraEvalTerm M c hc x env = baseObj M (M.natEmbed cv) ∧
        code3 av bv cv = code ∧
        higherMem M (baseObj M (M.natEmbed code)) (ChoraEvalTerm M S hS x env) := by
  have h' : WellScopedChora d 0
      (existsF (andF (code3F (liftTerm 1 a) (liftTerm 1 b) (liftTerm 1 c) (var 0))
        (.m (var 0) (liftTerm 1 S)))) = true := by
    simpa only [lngnTripleMemF] using h
  rw [choraEvalWith_proof_irrel M trPred (lngnTripleMemF a b c S) h h' x env cEnv]
  delta lngnTripleMemF
  have hand : WellScopedChora (d + 1) 0
      (andF (code3F (liftTerm 1 a) (liftTerm 1 b) (liftTerm 1 c) (var 0))
        (.m (var 0) (liftTerm 1 S))) = true := h'
  simp only [existsF_eval M trPred]
  change (∃ y : HigherObj M.Carrier, ChoraEvalWith M trPred
    (andF (code3F (liftTerm 1 a) (liftTerm 1 b) (liftTerm 1 c) (var 0))
      (.m (var 0) (liftTerm 1 S))) hand x (choraPushEnv y env) cEnv) ↔ _
  simp only [andF_eval M trPred,
    code3F_eval M trPred (liftTerm 1 a) (liftTerm 1 b) (liftTerm 1 c) (var 0)
      (wellScoped_liftTerm 1 ha) (wellScoped_liftTerm 1 hb)
      (wellScoped_liftTerm 1 hc) (wellScoped_var (d := d + 1) (by omega)),
    ChoraEvalWith, choraEvalTerm_var_zero, choraEvalTerm_liftTerm_succ,
    choraEvalTerm_liftTerm_zero_auto,
    choraEvalTerm_proof_irrel M d a _ ha, choraEvalTerm_proof_irrel M d b _ hb,
    choraEvalTerm_proof_irrel M d c _ hc, choraEvalTerm_proof_irrel M d S _ hS]
  constructor
  · rintro ⟨y, ⟨av, bv, cv, rv, ha', hb', hc', hy, hcode⟩, hmem⟩
    refine ⟨av, bv, cv, rv, ha', hb', hc', hcode, ?_⟩
    simpa [hy] using hmem
  · rintro ⟨av, bv, cv, code, ha', hb', hc', hcode, hmem⟩
    refine ⟨baseObj M (M.natEmbed code), ⟨av, bv, cv, code, ha', hb', hc', rfl, hcode⟩, hmem⟩

/-- The four semantic closure conditions for well-scoped LNGN terms. -/
def LngnTermClosedX (M : UniverseModel.{u}) (S : HigherObj M.Carrier) : Prop :=
  ∀ d : ℕ, higherMem M (baseObj M (M.natEmbed (code3 (1 + Nat.pair 0 0) d 1))) S

def LngnTermClosedB (M : UniverseModel.{u}) (S : HigherObj M.Carrier) : Prop :=
  ∀ i d : ℕ, i < d →
    higherMem M (baseObj M (M.natEmbed (code3 (1 + Nat.pair 1 i) d (i + 2)))) S

def LngnTermClosedU (M : UniverseModel.{u}) (S : HigherObj M.Carrier) : Prop :=
  ∀ c d l : ℕ, higherMem M (baseObj M (M.natEmbed (code3 c d l))) S →
    higherMem M (baseObj M (M.natEmbed (code3 (1 + Nat.pair 2 c) d (l + 1)))) S

def LngnTermClosedH (M : UniverseModel.{u}) (S : HigherObj M.Carrier) : Prop :=
  ∀ c d l : ℕ, higherMem M (baseObj M (M.natEmbed (code3 c d l))) S →
    higherMem M (baseObj M (M.natEmbed (code3 (1 + Nat.pair 3 c) d (l + 1)))) S

def LngnTermClosed (M : UniverseModel.{u}) (S : HigherObj M.Carrier) : Prop :=
  LngnTermClosedX M S ∧ LngnTermClosedB M S ∧ LngnTermClosedU M S ∧ LngnTermClosedH M S

/-- Base rule: the empty context accepts the variable term `x`. -/
def lngnTermRuleXF (S : ChoraTerm) : ChoraFormula :=
  forallF (impF (stdNatF (var 0))
    (existsF (existsF (existsF (andF (zeroF (var 1))
      (andF (taggedCodeF 0 (var 1) (var 2))
        (andF (constNatF 1 (var 0))
          (lngnTripleMemF (var 2) (var 3) (var 0) (liftTerm 4 S)))))))))

/-- Bound-variable rule: a bound index below the active depth is accepted. -/
def lngnTermRuleBF (S : ChoraTerm) : ChoraFormula :=
  forallF (forallF (impF
    (andF (stdNatF (var 1)) (andF (stdNatF (var 0)) (natLtF (var 1) (var 0))))
    (existsF (existsF (existsF (andF (taggedCodeF 1 (var 4) (var 2))
      (andF (succF (var 4) (var 0))
        (andF (succF (var 0) (var 1))
          (lngnTripleMemF (var 2) (var 3) (var 1) (liftTerm 5 S))))))))))

/-- Unary `u` constructor rule. -/
def lngnTermRuleUF (S : ChoraTerm) : ChoraFormula :=
  forallF (forallF (forallF (impF
    (lngnTripleMemF (var 2) (var 1) (var 0) (liftTerm 3 S))
    (existsF (existsF (andF (taggedCodeF 2 (var 4) (var 1))
      (andF (succF (var 2) (var 0))
        (lngnTripleMemF (var 1) (var 3) (var 0) (liftTerm 5 S)))))))))

/-- Unary `theta` constructor rule. -/
def lngnTermRuleHF (S : ChoraTerm) : ChoraFormula :=
  forallF (forallF (forallF (impF
    (lngnTripleMemF (var 2) (var 1) (var 0) (liftTerm 3 S))
    (existsF (existsF (andF (taggedCodeF 3 (var 4) (var 1))
      (andF (succF (var 2) (var 0))
        (lngnTripleMemF (var 1) (var 3) (var 0) (liftTerm 5 S)))))))))

/-- The least closed ternary relation of well-scoped LNGN terms with exact lengths. -/
def wLngnTermF (c d l : ChoraTerm) : ChoraFormula :=
  andF (stdNatF c) (andF (stdNatF d) (andF (stdNatF l)
    (forallF (impF
      (andF (lngnTermRuleXF (var 0))
        (andF (lngnTermRuleBF (var 0))
          (andF (lngnTermRuleUF (var 0)) (lngnTermRuleHF (var 0)))))
      (existsF (andF (code3F (liftTerm 2 c) (liftTerm 2 d) (liftTerm 2 l) (var 0))
        (.m (var 0) (var 1))))))))


theorem lngnTripleMemF_wellScoped {d : ℕ} {a b c S : ChoraTerm}
    (ha : WellScopedChoraTerm d a = true) (hb : WellScopedChoraTerm d b = true)
    (hc : WellScopedChoraTerm d c = true) (hS : WellScopedChoraTerm d S = true) :
    WellScopedChora d 0 (lngnTripleMemF a b c S) = true := by
  unfold lngnTripleMemF
  apply existsF_wellScoped
  apply andF_wellScoped
  · exact code3F_wellScoped (wellScoped_liftTerm 1 ha) (wellScoped_liftTerm 1 hb)
      (wellScoped_liftTerm 1 hc) (wellScoped_var (d := d + 1) (by omega))
  · exact memF_wellScoped (wellScoped_var (d := d + 1) (by omega)) (wellScoped_liftTerm 1 hS)

theorem lngnTripleMemF_noTr (a b c S : ChoraTerm) :
    noTr (lngnTripleMemF a b c S) = true := by
  simp [lngnTripleMemF, existsF, andF, noTr, code3F_noTr]

theorem lngnTripleMemF_len_le (a b c S : ChoraTerm) :
    (lngnTripleMemF a b c S).len ≤ 1000000 *
      ((encodeChoraTerm a).length + (encodeChoraTerm b).length +
        (encodeChoraTerm c).length + (encodeChoraTerm S).length) + 10000000 := by
  have hc := code3F_len_le (liftTerm 1 a) (liftTerm 1 b) (liftTerm 1 c) (var 0)
  have hm := memF_len (var 0) (liftTerm 1 S)
  have ha := liftTerm_len_le 1 a
  have hb := liftTerm_len_le 1 b
  have hcc := liftTerm_len_le 1 c
  have hS := liftTerm_len_le 1 S
  have h0 := var_len 0
  simp only [lngnTripleMemF, existsF_len, andF_len]
  omega

theorem andF_eval_canon (M : UniverseModel.{u})
    (trPred : HigherObj M.Carrier → HigherObj M.Carrier → Prop) {d cd : ℕ}
    (φ ψ : ChoraFormula) (h : WellScopedChora d cd (andF φ ψ) = true)
    (hφ : WellScopedChora d cd φ = true) (hψ : WellScopedChora d cd ψ = true)
    (x : HigherObj M.Carrier) (env : Fin d → HigherObj M.Carrier)
    (cEnv : Fin cd → MetaClass M.Carrier) :
    ChoraEvalWith M trPred (andF φ ψ) h x env cEnv ↔
      ChoraEvalWith M trPred φ hφ x env cEnv ∧
        ChoraEvalWith M trPred ψ hψ x env cEnv := by
  rw [andF_eval M trPred]

theorem orF_eval_canon (M : UniverseModel.{u})
    (trPred : HigherObj M.Carrier → HigherObj M.Carrier → Prop) {d cd : ℕ}
    (φ ψ : ChoraFormula) (h : WellScopedChora d cd (orF φ ψ) = true)
    (hφ : WellScopedChora d cd φ = true) (hψ : WellScopedChora d cd ψ = true)
    (x : HigherObj M.Carrier) (env : Fin d → HigherObj M.Carrier)
    (cEnv : Fin cd → MetaClass M.Carrier) :
    ChoraEvalWith M trPred (orF φ ψ) h x env cEnv ↔
      ChoraEvalWith M trPred φ hφ x env cEnv ∨
        ChoraEvalWith M trPred ψ hψ x env cEnv := by
  rw [orF_eval M trPred]

theorem impF_eval_canon (M : UniverseModel.{u})
    (trPred : HigherObj M.Carrier → HigherObj M.Carrier → Prop) {d cd : ℕ}
    (φ ψ : ChoraFormula) (h : WellScopedChora d cd (impF φ ψ) = true)
    (hφ : WellScopedChora d cd φ = true) (hψ : WellScopedChora d cd ψ = true)
    (x : HigherObj M.Carrier) (env : Fin d → HigherObj M.Carrier)
    (cEnv : Fin cd → MetaClass M.Carrier) :
    ChoraEvalWith M trPred (impF φ ψ) h x env cEnv ↔
      (ChoraEvalWith M trPred φ hφ x env cEnv →
        ChoraEvalWith M trPred ψ hψ x env cEnv) := by
  rw [impF_eval M trPred]

theorem notF_eval_canon (M : UniverseModel.{u})
    (trPred : HigherObj M.Carrier → HigherObj M.Carrier → Prop) {d cd : ℕ}
    (φ : ChoraFormula) (h : WellScopedChora d cd (notF φ) = true)
    (hφ : WellScopedChora d cd φ = true)
    (x : HigherObj M.Carrier) (env : Fin d → HigherObj M.Carrier)
    (cEnv : Fin cd → MetaClass M.Carrier) :
    ChoraEvalWith M trPred (notF φ) h x env cEnv ↔
      ¬ ChoraEvalWith M trPred φ hφ x env cEnv := by
  rw [notF_eval M trPred]

theorem existsF_eval_canon (M : UniverseModel.{u})
    (trPred : HigherObj M.Carrier → HigherObj M.Carrier → Prop) {d cd : ℕ}
    (φ : ChoraFormula) (h : WellScopedChora d cd (existsF φ) = true)
    (hφ : WellScopedChora (d + 1) cd φ = true)
    (x : HigherObj M.Carrier) (env : Fin d → HigherObj M.Carrier)
    (cEnv : Fin cd → MetaClass M.Carrier) :
    ChoraEvalWith M trPred (existsF φ) h x env cEnv ↔
      ∃ y : HigherObj M.Carrier,
        ChoraEvalWith M trPred φ hφ x (choraPushEnv y env) cEnv := by
  rw [existsF_eval M trPred]

theorem forallF_eval_canon (M : UniverseModel.{u})
    (trPred : HigherObj M.Carrier → HigherObj M.Carrier → Prop) {d cd : ℕ}
    (φ : ChoraFormula) (h : WellScopedChora d cd (forallF φ) = true)
    (hφ : WellScopedChora (d + 1) cd φ = true)
    (x : HigherObj M.Carrier) (env : Fin d → HigherObj M.Carrier)
    (cEnv : Fin cd → MetaClass M.Carrier) :
    ChoraEvalWith M trPred (forallF φ) h x env cEnv ↔
      ∀ y : HigherObj M.Carrier,
        ChoraEvalWith M trPred φ hφ x (choraPushEnv y env) cEnv := by
  rw [forallF_eval M trPred]

theorem wf_andF_left {d cd : ℕ} {φ ψ : ChoraFormula}
    (h : WellScopedChora d cd (andF φ ψ) = true) : WellScopedChora d cd φ = true := by
  have hh := h
  simp only [andF, WellScopedChora, Bool.and_eq_true] at hh
  exact hh.1

theorem wf_andF_right {d cd : ℕ} {φ ψ : ChoraFormula}
    (h : WellScopedChora d cd (andF φ ψ) = true) : WellScopedChora d cd ψ = true := by
  have hh := h
  simp only [andF, WellScopedChora, Bool.and_eq_true] at hh
  exact hh.2

theorem wf_impF_left {d cd : ℕ} {φ ψ : ChoraFormula}
    (h : WellScopedChora d cd (impF φ ψ) = true) : WellScopedChora d cd φ = true := by
  have hh := h
  simp only [impF, WellScopedChora, Bool.and_eq_true] at hh
  exact hh.1

theorem wf_impF_right {d cd : ℕ} {φ ψ : ChoraFormula}
    (h : WellScopedChora d cd (impF φ ψ) = true) : WellScopedChora d cd ψ = true := by
  have hh := h
  simp only [impF, WellScopedChora, Bool.and_eq_true] at hh
  exact hh.2

theorem wf_existsF_body {d cd : ℕ} {φ : ChoraFormula}
    (h : WellScopedChora d cd (existsF φ) = true) :
    WellScopedChora (d + 1) cd φ = true := by
  simpa only [existsF, WellScopedChora] using h

theorem wf_forallF_body {d cd : ℕ} {φ : ChoraFormula}
    (h : WellScopedChora d cd (forallF φ) = true) :
    WellScopedChora (d + 1) cd φ = true := by
  simpa only [forallF, WellScopedChora] using h

private theorem lngnTermRuleXF_wellScoped {d : ℕ} {S : ChoraTerm}
    (hS : WellScopedChoraTerm d S = true) :
    WellScopedChora d 0 (lngnTermRuleXF S) = true := by
  unfold lngnTermRuleXF
  apply forallF_wellScoped
  apply impF_wellScoped
  · exact stdNatF_wellScoped (wellScoped_var (d := d + 1) (by omega))
  apply existsF_wellScoped; apply existsF_wellScoped; apply existsF_wellScoped
  apply andF_wellScoped
  · exact zeroF_wellScoped (wellScoped_var (d := d + 4) (by omega))
  apply andF_wellScoped
  · exact taggedCodeF_wellScoped (tag := 0)
      (wellScoped_var (d := d + 4) (k := 1) (by omega))
      (wellScoped_var (d := d + 4) (k := 2) (by omega))
  apply andF_wellScoped
  · exact constNatF_wellScoped 1 (wellScoped_var (d := d + 4) (by omega))
  · exact lngnTripleMemF_wellScoped (wellScoped_var (d := d + 4) (k := 2) (by omega))
      (wellScoped_var (d := d + 4) (k := 3) (by omega))
      (wellScoped_var (d := d + 4) (by omega)) (wellScoped_liftTerm 4 hS)

private theorem lngnTermRuleXF_noTr (S : ChoraTerm) :
    noTr (lngnTermRuleXF S) = true := by
  simp [lngnTermRuleXF, forallF, impF, existsF, andF, noTr, stdNatF_noTr,
    zeroF_noTr, taggedCodeF_noTr, constNatF_noTr, lngnTripleMemF_noTr]

private theorem lngnTermRuleXF_len_le (S : ChoraTerm) :
    (lngnTermRuleXF S).len ≤ 1000000 * (encodeChoraTerm S).length + 80000000 := by
  have hstd := stdNatF_len_le (var 0)
  have hz := zeroF_len_le (var 1)
  have ht := taggedCodeF_len_le 0 (var 1) (var 2)
  have hc := constNatF_len_le 1 (var 0)
  have hm := lngnTripleMemF_len_le (var 2) (var 3) (var 0) (liftTerm 4 S)
  have hS := liftTerm_len_le 4 S
  have h0 := var_len 0; have h1 := var_len 1; have h2 := var_len 2; have h3 := var_len 3
  simp only [lngnTermRuleXF, forallF_len, impF_len, existsF_len, andF_len]
  omega

/-- Value-level reading of the `x`-rule. -/
private def LngnTermStepX (M : UniverseModel.{u}) (S : HigherObj M.Carrier)
    (dv : HigherObj M.Carrier) : Prop :=
  ∃ k : ℕ, dv = baseObj M (M.natEmbed k) ∧
    higherMem M (baseObj M (M.natEmbed (code3 (1 + Nat.pair 0 0) k 1))) S

private theorem lngnTermRuleX_step (M : UniverseModel.{u})
    (trPred : HigherObj M.Carrier → HigherObj M.Carrier → Prop) {d : ℕ}
    (S : ChoraTerm) (hS : WellScopedChoraTerm d S = true)
    (dv : HigherObj M.Carrier) (x : HigherObj M.Carrier)
    (env : Fin d → HigherObj M.Carrier) (cEnv : Fin 0 → MetaClass M.Carrier)
    (h : WellScopedChora (d + 1) 0
      (existsF (existsF (existsF (andF (zeroF (var 1))
        (andF (taggedCodeF 0 (var 1) (var 2))
          (andF (constNatF 1 (var 0))
            (lngnTripleMemF (var 2) (var 3) (var 0) (liftTerm 4 S)))))))) = true) :
    ChoraEvalWith M trPred
      (existsF (existsF (existsF (andF (zeroF (var 1))
        (andF (taggedCodeF 0 (var 1) (var 2))
          (andF (constNatF 1 (var 0))
            (lngnTripleMemF (var 2) (var 3) (var 0) (liftTerm 4 S))))))))
      h x (choraPushEnv dv env) cEnv ↔
        LngnTermStepX M (ChoraEvalTerm M S hS x env) dv := by
  have h1 : WellScopedChora (d + 2) 0
      (existsF (existsF (andF (zeroF (var 1))
        (andF (taggedCodeF 0 (var 1) (var 2))
          (andF (constNatF 1 (var 0))
            (lngnTripleMemF (var 2) (var 3) (var 0) (liftTerm 4 S))))))) = true :=
    wf_existsF_body h
  have h2 : WellScopedChora (d + 3) 0
      (existsF (andF (zeroF (var 1))
        (andF (taggedCodeF 0 (var 1) (var 2))
          (andF (constNatF 1 (var 0))
            (lngnTripleMemF (var 2) (var 3) (var 0) (liftTerm 4 S)))))) = true :=
    wf_existsF_body h1
  have h3 : WellScopedChora (d + 4) 0
      (andF (zeroF (var 1))
        (andF (taggedCodeF 0 (var 1) (var 2))
          (andF (constNatF 1 (var 0))
            (lngnTripleMemF (var 2) (var 3) (var 0) (liftTerm 4 S))))) = true :=
    wf_existsF_body h2
  simp only [existsF_eval_canon M trPred _ h h1]
  simp only [existsF_eval_canon M trPred _ h1 h2]
  simp only [existsF_eval_canon M trPred _ h2 h3]
  have hz : WellScopedChora (d + 4) 0 (zeroF (var 1)) = true := wf_andF_left h3
  have ht1 : WellScopedChora (d + 4) 0
      (andF (taggedCodeF 0 (var 1) (var 2))
        (andF (constNatF 1 (var 0))
          (lngnTripleMemF (var 2) (var 3) (var 0) (liftTerm 4 S)))) = true :=
    wf_andF_right h3
  have htag : WellScopedChora (d + 4) 0 (taggedCodeF 0 (var 1) (var 2)) = true :=
    wf_andF_left ht1
  have ht2 : WellScopedChora (d + 4) 0
      (andF (constNatF 1 (var 0))
        (lngnTripleMemF (var 2) (var 3) (var 0) (liftTerm 4 S))) = true :=
    wf_andF_right ht1
  have hc : WellScopedChora (d + 4) 0 (constNatF 1 (var 0)) = true := wf_andF_left ht2
  have hm : WellScopedChora (d + 4) 0
      (lngnTripleMemF (var 2) (var 3) (var 0) (liftTerm 4 S)) = true := wf_andF_right ht2
  simp only [andF_eval_canon M trPred _ _ h3 hz ht1]
  simp only [andF_eval_canon M trPred _ _ ht1 htag ht2]
  simp only [andF_eval_canon M trPred _ _ ht2 hc hm]
  simp only [zeroF_eval M trPred (var 1) hz
      (wellScoped_var (d := d + 4) (k := 1) (by omega)),
    taggedCodeF_eval M trPred 0 (var 1) (var 2)
      (wellScoped_var (d := d + 4) (k := 1) (by omega))
      (wellScoped_var (d := d + 4) (k := 2) (by omega)) htag,
    constNatF_eval M trPred 1 (var 0) hc
      (wellScoped_var (d := d + 4) (by omega)),
    lngnTripleMemF_eval M trPred (var 2) (var 3) (var 0) (liftTerm 4 S)
      (wellScoped_var (d := d + 4) (k := 2) (by omega))
      (wellScoped_var (d := d + 4) (k := 3) (by omega))
      (wellScoped_var (d := d + 4) (by omega))
      (wellScoped_liftTerm 4 hS) hm]
  simp only [choraEvalTerm_var_zero, choraEvalTerm_var_succ_auto,
    choraEvalTerm_liftTerm_succ, choraEvalTerm_liftTerm_zero_auto,
    choraEvalTerm_proof_irrel M d S _ hS]
  constructor
  · rintro ⟨y, y1, y2, hy1, ⟨pv, rv, hy1', hyrv, hrvEq⟩, hy2,
      ⟨av, bv, cv, code, hyav, hdv, hy2', hcode, hmem⟩⟩
    have hpv : pv = 0 :=
      M.natEmbed_inj (baseObj_injective M (hy1'.symm.trans hy1))
    have hav : av = rv :=
      M.natEmbed_inj (baseObj_injective M (hyav.symm.trans hyrv))
    have hcv : cv = 1 :=
      M.natEmbed_inj (baseObj_injective M (hy2'.symm.trans hy2))
    refine ⟨bv, hdv, ?_⟩
    have hcode' : code3 (1 + Nat.pair 0 0) bv 1 = code := by
      rw [← hcode, hav, hrvEq, hpv, hcv]
    rw [hcode']
    exact hmem
  · rintro ⟨k, hdv, hmem⟩
    refine ⟨baseObj M (M.natEmbed (1 + Nat.pair 0 0)),
      baseObj M (M.natEmbed 0), baseObj M (M.natEmbed 1), rfl, ?_, rfl, ?_⟩
    · exact ⟨0, 1 + Nat.pair 0 0, rfl, rfl, rfl⟩
    · exact ⟨1 + Nat.pair 0 0, k, 1, code3 (1 + Nat.pair 0 0) k 1,
        rfl, hdv, rfl, rfl, hmem⟩

private theorem lngnTermRuleXF_eval (M : UniverseModel.{u})
    (trPred : HigherObj M.Carrier → HigherObj M.Carrier → Prop) {d : ℕ} (S : ChoraTerm)
    (hS : WellScopedChoraTerm d S = true)
    (h : WellScopedChora d 0 (lngnTermRuleXF S) = true)
    (x : HigherObj M.Carrier) (env : Fin d → HigherObj M.Carrier)
    (cEnv : Fin 0 → MetaClass M.Carrier) :
    ChoraEvalWith M trPred (lngnTermRuleXF S) h x env cEnv ↔
      LngnTermClosedX M (ChoraEvalTerm M S hS x env) := by
  have hExp : WellScopedChora d 0 (lngnTermRuleXF S) = true := h
  unfold lngnTermRuleXF at hExp
  rw [choraEvalWith_proof_irrel M trPred (lngnTermRuleXF S) h hExp x env cEnv]
  unfold lngnTermRuleXF
  have hBody : WellScopedChora (d + 1) 0
      (impF (stdNatF (var 0))
        (existsF (existsF (existsF (andF (zeroF (var 1))
          (andF (taggedCodeF 0 (var 1) (var 2))
            (andF (constNatF 1 (var 0))
              (lngnTripleMemF (var 2) (var 3) (var 0) (liftTerm 4 S))))))))) = true :=
    wf_forallF_body hExp
  rw [forallF_eval_canon M trPred _ hExp hBody x env cEnv]
  have hAnt : WellScopedChora (d + 1) 0 (stdNatF (var 0)) = true := wf_impF_left hBody
  have hCons : WellScopedChora (d + 1) 0
      (existsF (existsF (existsF (andF (zeroF (var 1))
        (andF (taggedCodeF 0 (var 1) (var 2))
          (andF (constNatF 1 (var 0))
            (lngnTripleMemF (var 2) (var 3) (var 0) (liftTerm 4 S)))))))) = true :=
    wf_impF_right hBody
  simp only [impF_eval_canon M trPred _ _ hBody hAnt hCons]
  simp only [stdNatF_eval M trPred (var 0) hAnt
      (wellScoped_var (d := d + 1) (by omega))]
  simp only [choraEvalTerm_var_zero]
  simp only [lngnTermRuleX_step M trPred (d := d) S hS _ x env cEnv hCons]
  constructor
  · intro H k
    rcases H (baseObj M (M.natEmbed k)) ⟨k, rfl⟩ with ⟨j, hj, hmem⟩
    have hjk : j = k := M.natEmbed_inj (baseObj_injective M hj.symm)
    simpa [hjk] using hmem
  · intro H y hy
    rcases hy with ⟨k, rfl⟩
    exact ⟨k, rfl, H k⟩

private theorem lngnTermRuleBF_wellScoped {d : ℕ} {S : ChoraTerm}
    (hS : WellScopedChoraTerm d S = true) :
    WellScopedChora d 0 (lngnTermRuleBF S) = true := by
  unfold lngnTermRuleBF
  apply forallF_wellScoped; apply forallF_wellScoped; apply impF_wellScoped
  · apply andF_wellScoped
    · exact stdNatF_wellScoped (wellScoped_var (d := d + 2) (k := 1) (by omega))
    apply andF_wellScoped
    · exact stdNatF_wellScoped (wellScoped_var (d := d + 2) (by omega))
    · exact natLtF_wellScoped (wellScoped_var (d := d + 2) (k := 1) (by omega))
        (wellScoped_var (d := d + 2) (by omega))
  apply existsF_wellScoped; apply existsF_wellScoped; apply existsF_wellScoped
  apply andF_wellScoped
  · exact taggedCodeF_wellScoped (tag := 1)
      (wellScoped_var (d := d + 5) (k := 4) (by omega))
      (wellScoped_var (d := d + 5) (k := 2) (by omega))
  apply andF_wellScoped
  · exact succF_wellScoped (wellScoped_var (d := d + 5) (k := 4) (by omega))
      (wellScoped_var (d := d + 5) (by omega))
  apply andF_wellScoped
  · exact succF_wellScoped (wellScoped_var (d := d + 5) (by omega))
      (wellScoped_var (d := d + 5) (k := 1) (by omega))
  · exact lngnTripleMemF_wellScoped (wellScoped_var (d := d + 5) (k := 2) (by omega))
      (wellScoped_var (d := d + 5) (k := 3) (by omega))
      (wellScoped_var (d := d + 5) (k := 1) (by omega)) (wellScoped_liftTerm 5 hS)

private theorem lngnTermRuleBF_noTr (S : ChoraTerm) :
    noTr (lngnTermRuleBF S) = true := by
  simp [lngnTermRuleBF, forallF, impF, andF, existsF, noTr, stdNatF_noTr,
    natLtF_noTr, taggedCodeF_noTr, succF_noTr, lngnTripleMemF_noTr]

private theorem lngnTermRuleBF_len_le (S : ChoraTerm) :
    (lngnTermRuleBF S).len ≤ 5000000 * (encodeChoraTerm S).length + 100000000 := by
  have hstd1 := stdNatF_len_le (var 1); have hstd0 := stdNatF_len_le (var 0)
  have hlt := natLtF_len (var 1) (var 0)
  have ht := taggedCodeF_len_le 1 (var 4) (var 2)
  have hs1 := succF_len_le (var 4) (var 0)
  have hs2 := succF_len_le (var 0) (var 1)
  have hm := lngnTripleMemF_len_le (var 2) (var 3) (var 1) (liftTerm 5 S)
  have hS := liftTerm_len_le 5 S
  have h0 := var_len 0; have h1 := var_len 1; have h2 := var_len 2
  have h3 := var_len 3; have h4 := var_len 4
  simp only [lngnTermRuleBF, forallF_len, impF_len, existsF_len, andF_len]
  omega

private theorem lngnTermRuleUF_wellScoped {d : ℕ} {S : ChoraTerm}
    (hS : WellScopedChoraTerm d S = true) :
    WellScopedChora d 0 (lngnTermRuleUF S) = true := by
  unfold lngnTermRuleUF
  apply forallF_wellScoped; apply forallF_wellScoped; apply forallF_wellScoped
  apply impF_wellScoped
  · exact lngnTripleMemF_wellScoped (wellScoped_var (d := d + 3) (k := 2) (by omega))
      (wellScoped_var (d := d + 3) (k := 1) (by omega))
      (wellScoped_var (d := d + 3) (by omega)) (wellScoped_liftTerm 3 hS)
  apply existsF_wellScoped; apply existsF_wellScoped
  apply andF_wellScoped
  · exact taggedCodeF_wellScoped (tag := 2)
      (wellScoped_var (d := d + 5) (k := 4) (by omega))
      (wellScoped_var (d := d + 5) (k := 1) (by omega))
  apply andF_wellScoped
  · exact succF_wellScoped (wellScoped_var (d := d + 5) (k := 2) (by omega))
      (wellScoped_var (d := d + 5) (by omega))
  · exact lngnTripleMemF_wellScoped (wellScoped_var (d := d + 5) (k := 1) (by omega))
      (wellScoped_var (d := d + 5) (k := 3) (by omega))
      (wellScoped_var (d := d + 5) (by omega)) (wellScoped_liftTerm 5 hS)

private theorem lngnTermRuleUF_noTr (S : ChoraTerm) :
    noTr (lngnTermRuleUF S) = true := by
  simp [lngnTermRuleUF, forallF, impF, andF, existsF, noTr,
    taggedCodeF_noTr, succF_noTr, lngnTripleMemF_noTr]

private theorem lngnTermRuleUF_len_le (S : ChoraTerm) :
    (lngnTermRuleUF S).len ≤ 5000000 * (encodeChoraTerm S).length + 300000000 := by
  have hm := lngnTripleMemF_len_le (var 2) (var 1) (var 0) (liftTerm 3 S)
  have ht := taggedCodeF_len_le 2 (var 4) (var 1)
  have hs := succF_len_le (var 2) (var 0)
  have hm2 := lngnTripleMemF_len_le (var 1) (var 3) (var 0) (liftTerm 5 S)
  have hS3 := liftTerm_len_le 3 S
  have hS := liftTerm_len_le 5 S
  have h0 := var_len 0; have h1 := var_len 1; have h2 := var_len 2
  have h3 := var_len 3; have h4 := var_len 4
  simp only [lngnTermRuleUF, forallF_len, impF_len, existsF_len, andF_len]
  omega

private theorem lngnTermRuleHF_wellScoped {d : ℕ} {S : ChoraTerm}
    (hS : WellScopedChoraTerm d S = true) :
    WellScopedChora d 0 (lngnTermRuleHF S) = true := by
  unfold lngnTermRuleHF
  apply forallF_wellScoped; apply forallF_wellScoped; apply forallF_wellScoped
  apply impF_wellScoped
  · exact lngnTripleMemF_wellScoped (wellScoped_var (d := d + 3) (k := 2) (by omega))
      (wellScoped_var (d := d + 3) (k := 1) (by omega))
      (wellScoped_var (d := d + 3) (by omega)) (wellScoped_liftTerm 3 hS)
  apply existsF_wellScoped; apply existsF_wellScoped
  apply andF_wellScoped
  · exact taggedCodeF_wellScoped (tag := 3)
      (wellScoped_var (d := d + 5) (k := 4) (by omega))
      (wellScoped_var (d := d + 5) (k := 1) (by omega))
  apply andF_wellScoped
  · exact succF_wellScoped (wellScoped_var (d := d + 5) (k := 2) (by omega))
      (wellScoped_var (d := d + 5) (by omega))
  · exact lngnTripleMemF_wellScoped (wellScoped_var (d := d + 5) (k := 1) (by omega))
      (wellScoped_var (d := d + 5) (k := 3) (by omega))
      (wellScoped_var (d := d + 5) (by omega)) (wellScoped_liftTerm 5 hS)

private theorem lngnTermRuleHF_noTr (S : ChoraTerm) :
    noTr (lngnTermRuleHF S) = true := by
  simp [lngnTermRuleHF, forallF, impF, andF, existsF, noTr,
    taggedCodeF_noTr, succF_noTr, lngnTripleMemF_noTr]

private theorem lngnTermRuleHF_len_le (S : ChoraTerm) :
    (lngnTermRuleHF S).len ≤ 5000000 * (encodeChoraTerm S).length + 300000000 := by
  have hm := lngnTripleMemF_len_le (var 2) (var 1) (var 0) (liftTerm 3 S)
  have ht := taggedCodeF_len_le 3 (var 4) (var 1)
  have hs := succF_len_le (var 2) (var 0)
  have hm2 := lngnTripleMemF_len_le (var 1) (var 3) (var 0) (liftTerm 5 S)
  have hS3 := liftTerm_len_le 3 S
  have hS := liftTerm_len_le 5 S
  have h0 := var_len 0; have h1 := var_len 1; have h2 := var_len 2
  have h3 := var_len 3; have h4 := var_len 4
  simp only [lngnTermRuleHF, forallF_len, impF_len, existsF_len, andF_len]
  omega

/-- Value-level reading of the bound-variable rule. -/
private def LngnTermStepB (M : UniverseModel.{u}) (S : HigherObj M.Carrier)
    (iv dv : HigherObj M.Carrier) : Prop :=
  ∃ x1 x2 x3 : HigherObj M.Carrier,
    (∃ pv rv : ℕ, iv = baseObj M (M.natEmbed pv) ∧
      x1 = baseObj M (M.natEmbed rv) ∧ rv = 1 + Nat.pair 1 pv) ∧
    (iv.1 = 0 ∧ x3.1 = 0 ∧
      ∀ z : HigherObj M.Carrier,
        higherMem M z x3 ↔ higherMem M z iv ∨ z = iv) ∧
    (x3.1 = 0 ∧ x2.1 = 0 ∧
      ∀ z : HigherObj M.Carrier,
        higherMem M z x2 ↔ higherMem M z x3 ∨ z = x3) ∧
    ∃ av bv cv code : ℕ, x1 = baseObj M (M.natEmbed av) ∧
      dv = baseObj M (M.natEmbed bv) ∧ x2 = baseObj M (M.natEmbed cv) ∧
      code3 av bv cv = code ∧ higherMem M (baseObj M (M.natEmbed code)) S

private theorem lngnTermRuleB_step (M : UniverseModel.{u})
    (trPred : HigherObj M.Carrier → HigherObj M.Carrier → Prop) {d : ℕ}
    (S : ChoraTerm) (hS : WellScopedChoraTerm d S = true)
    (iv dv : HigherObj M.Carrier) (x : HigherObj M.Carrier)
    (env : Fin d → HigherObj M.Carrier) (cEnv : Fin 0 → MetaClass M.Carrier)
    (h : WellScopedChora (d + 2) 0
      (existsF (existsF (existsF (andF (taggedCodeF 1 (var 4) (var 2))
        (andF (succF (var 4) (var 0))
          (andF (succF (var 0) (var 1))
            (lngnTripleMemF (var 2) (var 3) (var 1) (liftTerm 5 S)))))))) = true) :
    ChoraEvalWith M trPred
      (existsF (existsF (existsF (andF (taggedCodeF 1 (var 4) (var 2))
        (andF (succF (var 4) (var 0))
          (andF (succF (var 0) (var 1))
            (lngnTripleMemF (var 2) (var 3) (var 1) (liftTerm 5 S))))))))
      h x (choraPushEnv dv (choraPushEnv iv env)) cEnv ↔
        LngnTermStepB M (ChoraEvalTerm M S hS x env) iv dv := by
  have h1 : WellScopedChora (d + 3) 0
      (existsF (existsF (andF (taggedCodeF 1 (var 4) (var 2))
        (andF (succF (var 4) (var 0))
          (andF (succF (var 0) (var 1))
            (lngnTripleMemF (var 2) (var 3) (var 1) (liftTerm 5 S))))))) = true :=
    wf_existsF_body h
  have h2 : WellScopedChora (d + 4) 0
      (existsF (andF (taggedCodeF 1 (var 4) (var 2))
        (andF (succF (var 4) (var 0))
          (andF (succF (var 0) (var 1))
            (lngnTripleMemF (var 2) (var 3) (var 1) (liftTerm 5 S)))))) = true :=
    wf_existsF_body h1
  have h3 : WellScopedChora (d + 5) 0
      (andF (taggedCodeF 1 (var 4) (var 2))
        (andF (succF (var 4) (var 0))
          (andF (succF (var 0) (var 1))
            (lngnTripleMemF (var 2) (var 3) (var 1) (liftTerm 5 S))))) = true :=
    wf_existsF_body h2
  have ht : WellScopedChora (d + 5) 0 (taggedCodeF 1 (var 4) (var 2)) = true :=
    wf_andF_left h3
  have hbc : WellScopedChora (d + 5) 0
      (andF (succF (var 4) (var 0))
        (andF (succF (var 0) (var 1))
          (lngnTripleMemF (var 2) (var 3) (var 1) (liftTerm 5 S)))) = true :=
    wf_andF_right h3
  have hs1 : WellScopedChora (d + 5) 0 (succF (var 4) (var 0)) = true :=
    wf_andF_left hbc
  have hcd : WellScopedChora (d + 5) 0
      (andF (succF (var 0) (var 1))
        (lngnTripleMemF (var 2) (var 3) (var 1) (liftTerm 5 S))) = true :=
    wf_andF_right hbc
  have hs2 : WellScopedChora (d + 5) 0 (succF (var 0) (var 1)) = true :=
    wf_andF_left hcd
  have hm : WellScopedChora (d + 5) 0
      (lngnTripleMemF (var 2) (var 3) (var 1) (liftTerm 5 S)) = true :=
    wf_andF_right hcd
  simp only [existsF_eval_canon M trPred _ h h1]
  simp only [existsF_eval_canon M trPred _ h1 h2]
  simp only [existsF_eval_canon M trPred _ h2 h3]
  simp only [andF_eval_canon M trPred _ _ h3 ht hbc]
  simp only [andF_eval_canon M trPred _ _ hbc hs1 hcd]
  simp only [andF_eval_canon M trPred _ _ hcd hs2 hm]
  simp only [taggedCodeF_eval M trPred 1 (var 4) (var 2)
      (wellScoped_var (d := d + 5) (k := 4) (by omega))
      (wellScoped_var (d := d + 5) (k := 2) (by omega)) ht,
    succF_eval M trPred (var 4) (var 0) hs1
      (wellScoped_var (d := d + 5) (k := 4) (by omega))
      (wellScoped_var (d := d + 5) (by omega)),
    succF_eval M trPred (var 0) (var 1) hs2
      (wellScoped_var (d := d + 5) (by omega))
      (wellScoped_var (d := d + 5) (k := 1) (by omega)),
    lngnTripleMemF_eval M trPred (var 2) (var 3) (var 1) (liftTerm 5 S)
      (wellScoped_var (d := d + 5) (k := 2) (by omega))
      (wellScoped_var (d := d + 5) (k := 3) (by omega))
      (wellScoped_var (d := d + 5) (k := 1) (by omega))
      (wellScoped_liftTerm 5 hS) hm]
  simp only [choraEvalTerm_var_zero, choraEvalTerm_var_succ_auto,
    choraEvalTerm_liftTerm_succ, choraEvalTerm_liftTerm_zero_auto,
    choraEvalTerm_proof_irrel M d S _ hS]
  rfl

private theorem lngnTermRuleBF_eval (M : UniverseModel.{u})
    (trPred : HigherObj M.Carrier → HigherObj M.Carrier → Prop) {d : ℕ} (S : ChoraTerm)
    (hS : WellScopedChoraTerm d S = true)
    (h : WellScopedChora d 0 (lngnTermRuleBF S) = true)
    (x : HigherObj M.Carrier) (env : Fin d → HigherObj M.Carrier)
    (cEnv : Fin 0 → MetaClass M.Carrier) :
    ChoraEvalWith M trPred (lngnTermRuleBF S) h x env cEnv ↔
      LngnTermClosedB M (ChoraEvalTerm M S hS x env) := by
  have hExp : WellScopedChora d 0 (lngnTermRuleBF S) = true := h
  unfold lngnTermRuleBF at hExp
  rw [choraEvalWith_proof_irrel M trPred (lngnTermRuleBF S) h hExp x env cEnv]
  unfold lngnTermRuleBF
  have hB1 : WellScopedChora (d + 1) 0
      (forallF (impF
        (andF (stdNatF (var 1)) (andF (stdNatF (var 0)) (natLtF (var 1) (var 0))))
        (existsF (existsF (existsF (andF (taggedCodeF 1 (var 4) (var 2))
          (andF (succF (var 4) (var 0))
            (andF (succF (var 0) (var 1))
              (lngnTripleMemF (var 2) (var 3) (var 1) (liftTerm 5 S)))))))))) = true :=
    wf_forallF_body hExp
  have hB2 : WellScopedChora (d + 2) 0
      (impF
        (andF (stdNatF (var 1)) (andF (stdNatF (var 0)) (natLtF (var 1) (var 0))))
        (existsF (existsF (existsF (andF (taggedCodeF 1 (var 4) (var 2))
          (andF (succF (var 4) (var 0))
            (andF (succF (var 0) (var 1))
              (lngnTripleMemF (var 2) (var 3) (var 1) (liftTerm 5 S))))))))) = true :=
    wf_forallF_body hB1
  rw [forallF_eval_canon M trPred _ hExp hB1 x env cEnv]
  simp only [forallF_eval_canon M trPred _ hB1 hB2]
  have hAnt : WellScopedChora (d + 2) 0
      (andF (stdNatF (var 1)) (andF (stdNatF (var 0)) (natLtF (var 1) (var 0)))) = true :=
    wf_impF_left hB2
  have hCons : WellScopedChora (d + 2) 0
      (existsF (existsF (existsF (andF (taggedCodeF 1 (var 4) (var 2))
        (andF (succF (var 4) (var 0))
          (andF (succF (var 0) (var 1))
            (lngnTripleMemF (var 2) (var 3) (var 1) (liftTerm 5 S)))))))) = true :=
    wf_impF_right hB2
  simp only [impF_eval_canon M trPred _ _ hB2 hAnt hCons]
  have hA1 : WellScopedChora (d + 2) 0 (stdNatF (var 1)) = true := wf_andF_left hAnt
  have hA2 : WellScopedChora (d + 2) 0
      (andF (stdNatF (var 0)) (natLtF (var 1) (var 0))) = true := wf_andF_right hAnt
  have hA3 : WellScopedChora (d + 2) 0 (stdNatF (var 0)) = true := wf_andF_left hA2
  have hA4 : WellScopedChora (d + 2) 0 (natLtF (var 1) (var 0)) = true := wf_andF_right hA2
  simp only [andF_eval_canon M trPred _ _ hAnt hA1 hA2]
  simp only [andF_eval_canon M trPred _ _ hA2 hA3 hA4]
  simp only [stdNatF_eval M trPred (var 1) hA1
      (wellScoped_var (d := d + 2) (k := 1) (by omega)),
    stdNatF_eval M trPred (var 0) hA3
      (wellScoped_var (d := d + 2) (by omega)),
    natLtF_eval_auto M trPred (var 1) (var 0) hA4]
  simp only [lngnTermRuleB_step M trPred (d := d) S hS _ _ x env cEnv hCons]
  simp only [choraEvalTerm_var_zero, choraEvalTerm_var_succ_auto,
    choraEvalTerm_liftTerm_succ, choraEvalTerm_liftTerm_zero_auto,
    choraEvalTerm_proof_irrel M d S _ hS]
  constructor
  · intro H i d0 hlt
    have hmem : higherMem M (baseObj M (M.natEmbed i)) (baseObj M (M.natEmbed d0)) := by
      simpa [baseObj, higherMem] using natEmbed_mem_of_lt M hlt
    have hstep := H (baseObj M (M.natEmbed i)) (baseObj M (M.natEmbed d0))
      ⟨⟨i, rfl⟩, ⟨d0, rfl⟩, hmem⟩
    rcases hstep with ⟨x1, x2, x3, ⟨pv, rv, hpvE, hx1rv, hrvEq⟩, hsucc1, hsucc2,
      ⟨av, bv, cv, code, hx1av, hbd, hx2cv, hcode, hmemS⟩⟩
    have hpv : pv = i := (M.natEmbed_inj (baseObj_injective M hpvE)).symm
    have hav : av = rv :=
      M.natEmbed_inj (baseObj_injective M (hx1av.symm.trans hx1rv))
    have hx3 : x3 = baseObj M (M.natEmbed (i + 1)) :=
      succObj_eq_of_base_left M (k := i) rfl hsucc1
    have hx2 : x2 = baseObj M (M.natEmbed (i + 2)) := by
      have hh := succObj_eq_of_base_left M (k := i + 1) hx3 hsucc2
      simpa [Nat.add_assoc] using hh
    have hbv : bv = d0 := M.natEmbed_inj (baseObj_injective M hbd.symm)
    have hcv : cv = i + 2 :=
      M.natEmbed_inj (baseObj_injective M (hx2cv.symm.trans hx2))
    have hcode' : code3 (1 + Nat.pair 1 i) d0 (i + 2) = code := by
      rw [← hcode, hav, hrvEq, hpv, hbv, hcv]
    rw [hcode']
    exact hmemS
  · intro H iv dv htriple
    rcases htriple with ⟨⟨ki, hiv⟩, ⟨kd, hdv⟩, hltmem⟩
    have hmem' : M.mem (M.natEmbed ki) (M.natEmbed kd) := by
      simpa [hiv, hdv, baseObj, higherMem] using hltmem
    have hlt : ki < kd := (natEmbed_mem_iff M ki kd).1 hmem'
    have hclosed := H ki kd hlt
    refine ⟨baseObj M (M.natEmbed (1 + Nat.pair 1 ki)),
      baseObj M (M.natEmbed (ki + 2)), baseObj M (M.natEmbed (ki + 1)), ?_, ?_, ?_, ?_⟩
    · exact ⟨ki, 1 + Nat.pair 1 ki, hiv, rfl, rfl⟩
    · rw [hiv]
      exact succCond_base M ki
    · exact succCond_base M (ki + 1)
    · exact ⟨1 + Nat.pair 1 ki, kd, ki + 2, code3 (1 + Nat.pair 1 ki) kd (ki + 2),
        rfl, hdv, rfl, rfl, hclosed⟩
/-- Value-level reading of the unary constructor rules (tag 2 or 3). -/
private def LngnTermStepTag (tag : ℕ) (M : UniverseModel.{u}) (S : HigherObj M.Carrier)
    (a d0 l : HigherObj M.Carrier) : Prop :=
  ∃ x4 x5 : HigherObj M.Carrier,
    (∃ pv rv : ℕ, a = baseObj M (M.natEmbed pv) ∧
      x4 = baseObj M (M.natEmbed rv) ∧ rv = 1 + Nat.pair tag pv) ∧
    (l.1 = 0 ∧ x5.1 = 0 ∧
      ∀ z : HigherObj M.Carrier,
        higherMem M z x5 ↔ higherMem M z l ∨ z = l) ∧
    ∃ av bv cv code : ℕ, x4 = baseObj M (M.natEmbed av) ∧
      d0 = baseObj M (M.natEmbed bv) ∧ x5 = baseObj M (M.natEmbed cv) ∧
      code3 av bv cv = code ∧ higherMem M (baseObj M (M.natEmbed code)) S

private theorem lngnTermRuleTag_step (tag : ℕ) (M : UniverseModel.{u})
    (trPred : HigherObj M.Carrier → HigherObj M.Carrier → Prop) {d : ℕ}
    (S : ChoraTerm) (hS : WellScopedChoraTerm d S = true)
    (a d0 l : HigherObj M.Carrier) (x : HigherObj M.Carrier)
    (env : Fin d → HigherObj M.Carrier) (cEnv : Fin 0 → MetaClass M.Carrier)
    (h : WellScopedChora (d + 3) 0
      (existsF (existsF (andF (taggedCodeF tag (var 4) (var 1))
        (andF (succF (var 2) (var 0))
          (lngnTripleMemF (var 1) (var 3) (var 0) (liftTerm 5 S)))))) = true) :
    ChoraEvalWith M trPred
      (existsF (existsF (andF (taggedCodeF tag (var 4) (var 1))
        (andF (succF (var 2) (var 0))
          (lngnTripleMemF (var 1) (var 3) (var 0) (liftTerm 5 S))))))
      h x (choraPushEnv l (choraPushEnv d0 (choraPushEnv a env))) cEnv ↔
        LngnTermStepTag tag M (ChoraEvalTerm M S hS x env) a d0 l := by
  have h1 : WellScopedChora (d + 4) 0
      (existsF (andF (taggedCodeF tag (var 4) (var 1))
        (andF (succF (var 2) (var 0))
          (lngnTripleMemF (var 1) (var 3) (var 0) (liftTerm 5 S))))) = true :=
    wf_existsF_body h
  have h2 : WellScopedChora (d + 5) 0
      (andF (taggedCodeF tag (var 4) (var 1))
        (andF (succF (var 2) (var 0))
          (lngnTripleMemF (var 1) (var 3) (var 0) (liftTerm 5 S)))) = true :=
    wf_existsF_body h1
  have hA : WellScopedChora (d + 5) 0 (taggedCodeF tag (var 4) (var 1)) = true :=
    wf_andF_left h2
  have hBC : WellScopedChora (d + 5) 0
      (andF (succF (var 2) (var 0))
        (lngnTripleMemF (var 1) (var 3) (var 0) (liftTerm 5 S))) = true :=
    wf_andF_right h2
  have hB : WellScopedChora (d + 5) 0 (succF (var 2) (var 0)) = true :=
    wf_andF_left hBC
  have hC : WellScopedChora (d + 5) 0
      (lngnTripleMemF (var 1) (var 3) (var 0) (liftTerm 5 S)) = true :=
    wf_andF_right hBC
  simp only [existsF_eval_canon M trPred _ h h1]
  simp only [existsF_eval_canon M trPred _ h1 h2]
  simp only [andF_eval_canon M trPred _ _ h2 hA hBC]
  simp only [andF_eval_canon M trPred _ _ hBC hB hC]
  simp only [taggedCodeF_eval M trPred tag (var 4) (var 1)
      (wellScoped_var (d := d + 5) (k := 4) (by omega))
      (wellScoped_var (d := d + 5) (k := 1) (by omega)) hA,
    succF_eval M trPred (var 2) (var 0) hB
      (wellScoped_var (d := d + 5) (k := 2) (by omega))
      (wellScoped_var (d := d + 5) (by omega)),
    lngnTripleMemF_eval M trPred (var 1) (var 3) (var 0) (liftTerm 5 S)
      (wellScoped_var (d := d + 5) (k := 1) (by omega))
      (wellScoped_var (d := d + 5) (k := 3) (by omega))
      (wellScoped_var (d := d + 5) (by omega))
      (wellScoped_liftTerm 5 hS) hC]
  simp only [choraEvalTerm_var_zero, choraEvalTerm_var_succ_auto,
    choraEvalTerm_liftTerm_succ, choraEvalTerm_liftTerm_zero_auto,
    choraEvalTerm_proof_irrel M d S _ hS]
  rfl

/-- Generic unary-constructor closure predicate. -/
def LngnTermClosedTag (tag : ℕ) (M : UniverseModel.{u})
    (S : HigherObj M.Carrier) : Prop :=
  ∀ c d l : ℕ, higherMem M (baseObj M (M.natEmbed (code3 c d l))) S →
    higherMem M (baseObj M (M.natEmbed (code3 (1 + Nat.pair tag c) d (l + 1)))) S

/-- Generic unary-constructor rule. -/
def lngnTermRuleTagF (tag : ℕ) (S : ChoraTerm) : ChoraFormula :=
  forallF (forallF (forallF (impF
    (lngnTripleMemF (var 2) (var 1) (var 0) (liftTerm 3 S))
    (existsF (existsF (andF (taggedCodeF tag (var 4) (var 1))
      (andF (succF (var 2) (var 0))
        (lngnTripleMemF (var 1) (var 3) (var 0) (liftTerm 5 S)))))))))

theorem lngnTermRuleTagF_eval (tag : ℕ) (M : UniverseModel.{u})
    (trPred : HigherObj M.Carrier → HigherObj M.Carrier → Prop) {d : ℕ} (S : ChoraTerm)
    (hS : WellScopedChoraTerm d S = true)
    (h : WellScopedChora d 0 (lngnTermRuleTagF tag S) = true)
    (x : HigherObj M.Carrier) (env : Fin d → HigherObj M.Carrier)
    (cEnv : Fin 0 → MetaClass M.Carrier) :
    ChoraEvalWith M trPred (lngnTermRuleTagF tag S) h x env cEnv ↔
      LngnTermClosedTag tag M (ChoraEvalTerm M S hS x env) := by
  have hExp : WellScopedChora d 0 (lngnTermRuleTagF tag S) = true := h
  unfold lngnTermRuleTagF at hExp
  rw [choraEvalWith_proof_irrel M trPred (lngnTermRuleTagF tag S) h hExp x env cEnv]
  unfold lngnTermRuleTagF
  have hB1 : WellScopedChora (d + 1) 0
      (forallF (forallF (impF
        (lngnTripleMemF (var 2) (var 1) (var 0) (liftTerm 3 S))
        (existsF (existsF (andF (taggedCodeF tag (var 4) (var 1))
          (andF (succF (var 2) (var 0))
            (lngnTripleMemF (var 1) (var 3) (var 0) (liftTerm 5 S))))))))) = true :=
    wf_forallF_body hExp
  have hB2 : WellScopedChora (d + 2) 0
      (forallF (impF
        (lngnTripleMemF (var 2) (var 1) (var 0) (liftTerm 3 S))
        (existsF (existsF (andF (taggedCodeF tag (var 4) (var 1))
          (andF (succF (var 2) (var 0))
            (lngnTripleMemF (var 1) (var 3) (var 0) (liftTerm 5 S)))))))) = true :=
    wf_forallF_body hB1
  have hB3 : WellScopedChora (d + 3) 0
      (impF
        (lngnTripleMemF (var 2) (var 1) (var 0) (liftTerm 3 S))
        (existsF (existsF (andF (taggedCodeF tag (var 4) (var 1))
          (andF (succF (var 2) (var 0))
            (lngnTripleMemF (var 1) (var 3) (var 0) (liftTerm 5 S))))))) = true :=
    wf_forallF_body hB2
  rw [forallF_eval_canon M trPred _ hExp hB1 x env cEnv]
  simp only [forallF_eval_canon M trPred _ hB1 hB2]
  simp only [forallF_eval_canon M trPred _ hB2 hB3]
  have hAnt : WellScopedChora (d + 3) 0
      (lngnTripleMemF (var 2) (var 1) (var 0) (liftTerm 3 S)) = true :=
    wf_impF_left hB3
  have hCons : WellScopedChora (d + 3) 0
      (existsF (existsF (andF (taggedCodeF tag (var 4) (var 1))
        (andF (succF (var 2) (var 0))
          (lngnTripleMemF (var 1) (var 3) (var 0) (liftTerm 5 S)))))) = true :=
    wf_impF_right hB3
  simp only [impF_eval_canon M trPred _ _ hB3 hAnt hCons]
  simp only [lngnTripleMemF_eval M trPred (var 2) (var 1) (var 0) (liftTerm 3 S)
      (wellScoped_var (d := d + 3) (k := 2) (by omega))
      (wellScoped_var (d := d + 3) (k := 1) (by omega))
      (wellScoped_var (d := d + 3) (by omega))
      (wellScoped_liftTerm 3 hS) hAnt]
  simp only [lngnTermRuleTag_step tag M trPred (d := d) S hS _ _ _ x _ cEnv hCons]
  simp only [choraEvalTerm_var_zero, choraEvalTerm_var_succ_auto,
    choraEvalTerm_liftTerm_succ, choraEvalTerm_liftTerm_zero_auto,
    choraEvalTerm_proof_irrel M d S _ hS]
  constructor
  · intro H c d0 l hmem
    have hstep := H (baseObj M (M.natEmbed c)) (baseObj M (M.natEmbed d0))
      (baseObj M (M.natEmbed l))
      ⟨c, d0, l, code3 c d0 l, rfl, rfl, rfl, rfl, hmem⟩
    rcases hstep with ⟨x4, x5, ⟨pv, rv, hpvE, hx4, hrvEq⟩, hsucc,
      ⟨av, bv, cv, code, hx4av, hbd, hx5cv, hcode, hmemS⟩⟩
    have hpv : pv = c := (M.natEmbed_inj (baseObj_injective M hpvE)).symm
    have hav : av = rv :=
      M.natEmbed_inj (baseObj_injective M (hx4av.symm.trans hx4))
    have hbv : bv = d0 :=
      M.natEmbed_inj (baseObj_injective M hbd.symm)
    have hx5eq : x5 = baseObj M (M.natEmbed (l + 1)) :=
      succObj_eq_of_base_left M (k := l) rfl hsucc
    have hcv : cv = l + 1 :=
      M.natEmbed_inj (baseObj_injective M (hx5cv.symm.trans hx5eq))
    have hcode' : code3 (1 + Nat.pair tag c) d0 (l + 1) = code := by
      rw [← hcode, hav, hrvEq, hpv, hbv, hcv]
    rw [hcode']
    exact hmemS
  · intro H a d0 l htriple
    rcases htriple with ⟨av, bv, cv, code, ha, hd, hl, hcode, hmem⟩
    have hmem' : higherMem M (baseObj M (M.natEmbed (code3 av bv cv)))
        (ChoraEvalTerm M S hS x env) := by
      rw [hcode]
      exact hmem
    have hclosed := H av bv cv hmem'
    refine ⟨baseObj M (M.natEmbed (1 + Nat.pair tag av)),
      baseObj M (M.natEmbed (cv + 1)), ?_, ?_, ?_⟩
    · exact ⟨av, 1 + Nat.pair tag av, ha, rfl, rfl⟩
    · have hsucc := succCond_base M cv
      rw [hl]
      exact hsucc
    · exact ⟨1 + Nat.pair tag av, bv, cv + 1, code3 (1 + Nat.pair tag av) bv (cv + 1),
        rfl, hd, rfl, rfl, hclosed⟩


private theorem lngnTermRuleUF_eval (M : UniverseModel.{u})
    (trPred : HigherObj M.Carrier → HigherObj M.Carrier → Prop) {d : ℕ} (S : ChoraTerm)
    (hS : WellScopedChoraTerm d S = true)
    (h : WellScopedChora d 0 (lngnTermRuleUF S) = true)
    (x : HigherObj M.Carrier) (env : Fin d → HigherObj M.Carrier)
    (cEnv : Fin 0 → MetaClass M.Carrier) :
    ChoraEvalWith M trPred (lngnTermRuleUF S) h x env cEnv ↔
      LngnTermClosedU M (ChoraEvalTerm M S hS x env) := by
  exact lngnTermRuleTagF_eval 2 M trPred S hS h x env cEnv

private theorem lngnTermRuleHF_eval (M : UniverseModel.{u})
    (trPred : HigherObj M.Carrier → HigherObj M.Carrier → Prop) {d : ℕ} (S : ChoraTerm)
    (hS : WellScopedChoraTerm d S = true)
    (h : WellScopedChora d 0 (lngnTermRuleHF S) = true)
    (x : HigherObj M.Carrier) (env : Fin d → HigherObj M.Carrier)
    (cEnv : Fin 0 → MetaClass M.Carrier) :
    ChoraEvalWith M trPred (lngnTermRuleHF S) h x env cEnv ↔
      LngnTermClosedH M (ChoraEvalTerm M S hS x env) := by
  exact lngnTermRuleTagF_eval 3 M trPred S hS h x env cEnv


theorem wLngnTermF_wellScoped {d : ℕ} {c d0 l : ChoraTerm}
    (hc : WellScopedChoraTerm d c = true) (hd : WellScopedChoraTerm d d0 = true)
    (hl : WellScopedChoraTerm d l = true) :
    WellScopedChora d 0 (wLngnTermF c d0 l) = true := by
  unfold wLngnTermF
  apply andF_wellScoped
  · exact stdNatF_wellScoped hc
  apply andF_wellScoped
  · exact stdNatF_wellScoped hd
  apply andF_wellScoped
  · exact stdNatF_wellScoped hl
  apply forallF_wellScoped
  apply impF_wellScoped
  · apply andF_wellScoped
    · exact lngnTermRuleXF_wellScoped (wellScoped_var (d := d + 1) (by omega))
    apply andF_wellScoped
    · exact lngnTermRuleBF_wellScoped (wellScoped_var (d := d + 1) (by omega))
    apply andF_wellScoped
    · exact lngnTermRuleUF_wellScoped (wellScoped_var (d := d + 1) (by omega))
    · exact lngnTermRuleHF_wellScoped (wellScoped_var (d := d + 1) (by omega))
  apply existsF_wellScoped
  apply andF_wellScoped
  · exact code3F_wellScoped (wellScoped_liftTerm 2 hc) (wellScoped_liftTerm 2 hd)
      (wellScoped_liftTerm 2 hl) (wellScoped_var (d := d + 2) (by omega))
  · exact memF_wellScoped (wellScoped_var (d := d + 2) (by omega))
      (wellScoped_var (d := d + 2) (k := 1) (by omega))

theorem wLngnTermF_noTr (c d l : ChoraTerm) : noTr (wLngnTermF c d l) = true := by
  simp [wLngnTermF, andF, forallF, impF, existsF, noTr, stdNatF_noTr,
    lngnTermRuleXF_noTr, lngnTermRuleBF_noTr, lngnTermRuleUF_noTr,
    lngnTermRuleHF_noTr, code3F_noTr]

theorem wLngnTermF_len_le (c d l : ChoraTerm) :
    (wLngnTermF c d l).len ≤ 10000000 *
      ((encodeChoraTerm c).length + (encodeChoraTerm d).length +
        (encodeChoraTerm l).length) + 2000000000 := by
  have hsc := stdNatF_len_le c; have hsd := stdNatF_len_le d; have hsl := stdNatF_len_le l
  have hrx := lngnTermRuleXF_len_le (var 0)
  have hrb := lngnTermRuleBF_len_le (var 0)
  have hru := lngnTermRuleUF_len_le (var 0)
  have hrh := lngnTermRuleHF_len_le (var 0)
  have hcode := code3F_len_le (liftTerm 2 c) (liftTerm 2 d) (liftTerm 2 l) (var 0)
  have hm := memF_len (var 0) (var 1)
  have hlc := liftTerm_len_le 2 c; have hld := liftTerm_len_le 2 d
  have hll := liftTerm_len_le 2 l
  have h0 := var_len 0; have h1 := var_len 1
  simp only [wLngnTermF, andF_len, forallF_len, impF_len, existsF_len]
  omega


private theorem wLngnForall_eval (M : UniverseModel.{u})
    (trPred : HigherObj M.Carrier → HigherObj M.Carrier → Prop) {d : ℕ}
    (c d0 l : ChoraTerm)
    (hc : WellScopedChoraTerm d c = true) (hd : WellScopedChoraTerm d d0 = true)
    (hl : WellScopedChoraTerm d l = true)
    (h : WellScopedChora d 0
      (forallF (impF
        (andF (lngnTermRuleXF (var 0))
          (andF (lngnTermRuleBF (var 0))
            (andF (lngnTermRuleUF (var 0)) (lngnTermRuleHF (var 0)))))
        (existsF (andF (code3F (liftTerm 2 c) (liftTerm 2 d0) (liftTerm 2 l) (var 0))
          (.m (var 0) (var 1)))))) = true)
    (x : HigherObj M.Carrier) (env : Fin d → HigherObj M.Carrier)
    (cEnv : Fin 0 → MetaClass M.Carrier) :
    ChoraEvalWith M trPred
      (forallF (impF
        (andF (lngnTermRuleXF (var 0))
          (andF (lngnTermRuleBF (var 0))
            (andF (lngnTermRuleUF (var 0)) (lngnTermRuleHF (var 0)))))
        (existsF (andF (code3F (liftTerm 2 c) (liftTerm 2 d0) (liftTerm 2 l) (var 0))
          (.m (var 0) (var 1)))))) h x env cEnv ↔
      ∀ S : HigherObj M.Carrier,
        LngnTermClosed M S →
          ∃ av bv cv : ℕ,
            ChoraEvalTerm M c hc x env = baseObj M (M.natEmbed av) ∧
            ChoraEvalTerm M d0 hd x env = baseObj M (M.natEmbed bv) ∧
            ChoraEvalTerm M l hl x env = baseObj M (M.natEmbed cv) ∧
            higherMem M (baseObj M (M.natEmbed (code3 av bv cv))) S := by
  have hBody : WellScopedChora (d + 1) 0
      (impF
        (andF (lngnTermRuleXF (var 0))
          (andF (lngnTermRuleBF (var 0))
            (andF (lngnTermRuleUF (var 0)) (lngnTermRuleHF (var 0)))))
        (existsF (andF (code3F (liftTerm 2 c) (liftTerm 2 d0) (liftTerm 2 l) (var 0))
          (.m (var 0) (var 1))))) = true := h
  have hCon : WellScopedChora (d + 1) 0
      (existsF (andF (code3F (liftTerm 2 c) (liftTerm 2 d0) (liftTerm 2 l) (var 0))
        (.m (var 0) (var 1)))) = true := by
    apply existsF_wellScoped
    apply andF_wellScoped
    · exact code3F_wellScoped (wellScoped_liftTerm 2 hc) (wellScoped_liftTerm 2 hd)
        (wellScoped_liftTerm 2 hl) (wellScoped_var (d := d + 2) (by omega))
    · exact memF_wellScoped (wellScoped_var (d := d + 2) (by omega))
        (wellScoped_var (d := d + 2) (k := 1) (by omega))
  have hAnd : WellScopedChora (d + 2) 0
      (andF (code3F (liftTerm 2 c) (liftTerm 2 d0) (liftTerm 2 l) (var 0))
        (.m (var 0) (var 1))) = true := hCon
  rw [forallF_eval M trPred]
  change (∀ S : HigherObj M.Carrier, ChoraEvalWith M trPred
    (impF
      (andF (lngnTermRuleXF (var 0))
        (andF (lngnTermRuleBF (var 0))
          (andF (lngnTermRuleUF (var 0)) (lngnTermRuleHF (var 0)))))
      (existsF (andF (code3F (liftTerm 2 c) (liftTerm 2 d0) (liftTerm 2 l) (var 0))
        (.m (var 0) (var 1))))) hBody x (choraPushEnv S env) cEnv) ↔ _
  simp only [impF_eval M trPred, andF_eval M trPred, existsF_eval M trPred,
    lngnTermRuleXF_eval M trPred (d := d + 1) (var 0)
      (wellScoped_var (d := d + 1) (by omega)) _,
    lngnTermRuleBF_eval M trPred (d := d + 1) (var 0)
      (wellScoped_var (d := d + 1) (by omega)) _,
    lngnTermRuleUF_eval M trPred (d := d + 1) (var 0)
      (wellScoped_var (d := d + 1) (by omega)) _,
    lngnTermRuleHF_eval M trPred (d := d + 1) (var 0)
      (wellScoped_var (d := d + 1) (by omega)) _,
    code3F_eval M trPred (liftTerm 2 c) (liftTerm 2 d0) (liftTerm 2 l) (var 0)
      (wellScoped_liftTerm 2 hc) (wellScoped_liftTerm 2 hd) (wellScoped_liftTerm 2 hl)
      (wellScoped_var (d := d + 2) (by omega)) _,
    ChoraEvalWith, choraEvalTerm_var_zero, choraEvalTerm_var_succ_auto,
    choraEvalTerm_liftTerm_succ, choraEvalTerm_liftTerm_zero_auto,
    choraEvalTerm_proof_irrel M d c _ hc, choraEvalTerm_proof_irrel M d d0 _ hd,
    choraEvalTerm_proof_irrel M d l _ hl]
  change (∀ S : HigherObj M.Carrier,
    LngnTermClosedX M S ∧ LngnTermClosedB M S ∧ LngnTermClosedU M S ∧ LngnTermClosedH M S →
      ChoraEvalWith M trPred
        (existsF (andF (code3F (liftTerm 2 c) (liftTerm 2 d0) (liftTerm 2 l) (var 0))
          (.m (var 0) (var 1)))) hCon x (choraPushEnv S env) cEnv) ↔ _
  simp only [existsF_eval M trPred, andF_eval M trPred,
    code3F_eval M trPred (liftTerm 2 c) (liftTerm 2 d0) (liftTerm 2 l) (var 0)
      (wellScoped_liftTerm 2 hc) (wellScoped_liftTerm 2 hd) (wellScoped_liftTerm 2 hl)
      (wellScoped_var (d := d + 2) (by omega)) _,
    ChoraEvalWith, choraEvalTerm_var_zero, choraEvalTerm_var_succ_auto,
    choraEvalTerm_liftTerm_succ, choraEvalTerm_liftTerm_zero_auto,
    choraEvalTerm_proof_irrel M d c _ hc, choraEvalTerm_proof_irrel M d d0 _ hd,
    choraEvalTerm_proof_irrel M d l _ hl]
  change (∀ S : HigherObj M.Carrier,
    LngnTermClosedX M S ∧ LngnTermClosedB M S ∧ LngnTermClosedU M S ∧ LngnTermClosedH M S →
      ∃ y : HigherObj M.Carrier,
        ChoraEvalWith M trPred
          (andF (code3F (liftTerm 2 c) (liftTerm 2 d0) (liftTerm 2 l) (var 0))
            (.m (var 0) (var 1))) hAnd x (choraPushEnv y (choraPushEnv S env)) cEnv) ↔ _
  simp only [andF_eval M trPred,
    code3F_eval M trPred (liftTerm 2 c) (liftTerm 2 d0) (liftTerm 2 l) (var 0)
      (wellScoped_liftTerm 2 hc) (wellScoped_liftTerm 2 hd) (wellScoped_liftTerm 2 hl)
      (wellScoped_var (d := d + 2) (by omega)) _,
    ChoraEvalWith, choraEvalTerm_var_zero, choraEvalTerm_var_succ_auto,
    choraEvalTerm_liftTerm_succ, choraEvalTerm_liftTerm_zero_auto,
    choraEvalTerm_proof_irrel M d c _ hc, choraEvalTerm_proof_irrel M d d0 _ hd,
    choraEvalTerm_proof_irrel M d l _ hl]
  constructor
  · intro H S hClosed
    rcases H S hClosed with ⟨y, ⟨av, bv, cv, rv, hc', hd', hl', hy, hcode⟩, hmem⟩
    exact ⟨av, bv, cv, hc', hd', hl', by simpa [hy, hcode] using hmem⟩
  · intro H S hClosed
    rcases H S hClosed with ⟨av, bv, cv, hc', hd', hl', hmem⟩
    refine ⟨baseObj M (M.natEmbed (code3 av bv cv)), ?_, hmem⟩
    exact ⟨av, bv, cv, code3 av bv cv, hc', hd', hl', rfl, rfl⟩

private def goodLngnTermS (M : UniverseModel.{u}) : HigherObj M.Carrier :=
  ⟨1, ⟨0, fun n => ∃ code : ℕ, n = M.natEmbed code ∧
    ∃ (t : LNGNTerm) (dv : ℕ), WellScopedTerm dv t = true ∧
      code = code3 (lngnAstTerm t) dv (encodeTerm t).length⟩⟩

private theorem goodLngnTermS_mem_iff (M : UniverseModel.{u}) (code : ℕ) :
    higherMem M (baseObj M (M.natEmbed code)) (goodLngnTermS M) ↔
      ∃ (t : LNGNTerm) (dv : ℕ), WellScopedTerm dv t = true ∧
        code = code3 (lngnAstTerm t) dv (encodeTerm t).length := by
  unfold goodLngnTermS
  simp only [baseObj]
  rw [higherMem_lift M (m := 0) (x := M.natEmbed code)]
  constructor
  · rintro ⟨c', hc', t, dv, hws, hcode⟩
    have hcc : c' = code := (M.natEmbed_inj hc').symm
    subst hcc
    exact ⟨t, dv, hws, hcode⟩
  · rintro ⟨t, dv, hws, hcode⟩
    exact ⟨code, rfl, t, dv, hws, hcode⟩

private theorem goodLngnTermS_closed (M : UniverseModel.{u}) :
    LngnTermClosed M (goodLngnTermS M) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro d
    rw [goodLngnTermS_mem_iff]
    exact ⟨.x, d, rfl, rfl⟩
  · intro i d hlt
    rw [goodLngnTermS_mem_iff]
    refine ⟨.b (lngnIdxOfNat i), d, ?_, ?_⟩
    · simp [WellScopedTerm, lngnIdxOfNat_toNat, hlt]
    · simp [lngnAstTerm, encodeTerm_len_b, lngnIdxOfNat_toNat]
  · intro c d l hmem
    rw [goodLngnTermS_mem_iff] at hmem ⊢
    rcases hmem with ⟨t, dv, hws, hcode⟩
    rcases code3_injective hcode with ⟨hc, hd, hl⟩
    refine ⟨.u t, dv, ?_, ?_⟩
    · simpa [WellScopedTerm] using hws
    · rw [hc, hd, hl]
      simp [lngnAstTerm, encodeTerm_len_u]
  · intro c d l hmem
    rw [goodLngnTermS_mem_iff] at hmem ⊢
    rcases hmem with ⟨t, dv, hws, hcode⟩
    rcases code3_injective hcode with ⟨hc, hd, hl⟩
    refine ⟨.theta t, dv, ?_, ?_⟩
    · simpa [WellScopedTerm] using hws
    · rw [hc, hd, hl]
      simp [lngnAstTerm, encodeTerm_len_theta]

private theorem lngnTerm_closed_mem (M : UniverseModel.{u})
    (S : HigherObj M.Carrier) (hS : LngnTermClosed M S) :
    ∀ (t : LNGNTerm) (dv : ℕ), WellScopedTerm dv t = true →
      higherMem M (baseObj M (M.natEmbed
        (code3 (lngnAstTerm t) dv (encodeTerm t).length))) S := by
  intro t
  induction t with
  | x =>
      intro dv _
      exact hS.1 dv
  | b i =>
      intro dv hws
      have hlt : i.toNat < dv := by simpa [WellScopedTerm] using hws
      have h := hS.2.1 i.toNat dv hlt
      simpa [lngnAstTerm, encodeTerm_len_b] using h
  | u t ih =>
      intro dv hws
      have h := hS.2.2.1 (lngnAstTerm t) dv (encodeTerm t).length (ih dv hws)
      simpa [lngnAstTerm, encodeTerm_len_u] using h
  | theta t ih =>
      intro dv hws
      have h := hS.2.2.2 (lngnAstTerm t) dv (encodeTerm t).length (ih dv hws)
      simpa [lngnAstTerm, encodeTerm_len_theta] using h

theorem wLngnTermF_eval (M : UniverseModel.{u})
    (trPred : HigherObj M.Carrier → HigherObj M.Carrier → Prop) {d : ℕ}
    (c d0 l : ChoraTerm)
    (hc : WellScopedChoraTerm d c = true) (hd : WellScopedChoraTerm d d0 = true)
    (hl : WellScopedChoraTerm d l = true)
    (h : WellScopedChora d 0 (wLngnTermF c d0 l) = true)
    (x : HigherObj M.Carrier) (env : Fin d → HigherObj M.Carrier)
    (cEnv : Fin 0 → MetaClass M.Carrier) :
    ChoraEvalWith M trPred (wLngnTermF c d0 l) h x env cEnv ↔
      ∃ cv dv lv : ℕ,
        ChoraEvalTerm M c hc x env = baseObj M (M.natEmbed cv) ∧
        ChoraEvalTerm M d0 hd x env = baseObj M (M.natEmbed dv) ∧
        ChoraEvalTerm M l hl x env = baseObj M (M.natEmbed lv) ∧
        ∃ t : LNGNTerm, WellScopedTerm dv t = true ∧
          cv = lngnAstTerm t ∧ lv = (encodeTerm t).length := by
  have hExp : WellScopedChora d 0 (wLngnTermF c d0 l) = true := h
  unfold wLngnTermF at hExp
  rw [choraEvalWith_proof_irrel M trPred (wLngnTermF c d0 l) h hExp x env cEnv]
  unfold wLngnTermF
  simp only [andF_eval M trPred,
    stdNatF_eval M trPred c _ hc, stdNatF_eval M trPred d0 _ hd,
    stdNatF_eval M trPred l _ hl,
    wLngnForall_eval M trPred (d := d) c d0 l hc hd hl _]
  constructor
  · rintro ⟨⟨cv, hc'⟩, ⟨dv, hd'⟩, ⟨lv, hl'⟩, Hall⟩
    rcases Hall (goodLngnTermS M) (goodLngnTermS_closed M) with
      ⟨av, bv, cv', hcav, hdav, hlav, hmem⟩
    have hav : av = cv := M.natEmbed_inj (baseObj_injective M (hcav.symm.trans hc'))
    have hbv : bv = dv := M.natEmbed_inj (baseObj_injective M (hdav.symm.trans hd'))
    have hcv' : cv' = lv := M.natEmbed_inj (baseObj_injective M (hlav.symm.trans hl'))
    rcases (goodLngnTermS_mem_iff M (code3 av bv cv')).1 hmem with
      ⟨t, dv', hws, hcode⟩
    rcases code3_injective hcode with ⟨h1, h2, h3⟩
    refine ⟨cv, dv, lv, hc', hd', hl', t, ?_, ?_, ?_⟩
    · simpa [h2.symm.trans hbv] using hws
    · exact hav.symm.trans h1
    · exact hcv'.symm.trans h3
  · rintro ⟨cv, dv, lv, hc', hd', hl', t, hws, hcv, hlv⟩
    refine ⟨⟨cv, hc'⟩, ⟨dv, hd'⟩, ⟨lv, hl'⟩, ?_⟩
    intro S hSclosed
    have hmem := lngnTerm_closed_mem M S hSclosed t dv hws
    exact ⟨cv, dv, lv, hc', hd', hl', by simpa [hcv, hlv] using hmem⟩
