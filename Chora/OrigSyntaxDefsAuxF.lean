/-
Copyright (c) 2026 Project Chora. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Project Chora
-/
module

public import Chora.LNGNAstCode
public import Chora.OrigSeqConcatHelpersF
public import Chora.OrigMetaCode

/-!
# Auxiliary formulas for the original-syntax closure

The syntax graph stores triples `code3 kind code arity`.  This module provides
the pairing/membership formula, the five-fold token concatenation, generic
singleton-symbol wrappers, child-validity gadgets, and their structural
lemmas.
-/
set_option linter.style.longLine false
set_option linter.unusedSimpArgs false
set_option linter.style.multiGoal false
set_option linter.style.numericProjections false
set_option linter.longDeclaration false
@[expose] public section

/-- Membership of the triple `code3 kind code arity` in the set `G`. -/
noncomputable def origSyntaxMemF (kind code arity G : ChoraTerm) : ChoraFormula :=
  existsF (andF (code3F (liftTerm 1 kind) (liftTerm 1 code) (liftTerm 1 arity) (var 0))
    (.m (var 0) (liftTerm 1 G)))

theorem origSyntaxMemF_wellScoped {d : ℕ} {kind code arity G : ChoraTerm}
    (hk : WellScopedChoraTerm d kind = true)
    (hc : WellScopedChoraTerm d code = true)
    (ha : WellScopedChoraTerm d arity = true)
    (hG : WellScopedChoraTerm d G = true) :
    WellScopedChora d 0 (origSyntaxMemF kind code arity G) = true := by
  unfold origSyntaxMemF
  apply existsF_wellScoped
  apply andF_wellScoped
  · exact code3F_wellScoped (wellScoped_liftTerm 1 hk) (wellScoped_liftTerm 1 hc)
      (wellScoped_liftTerm 1 ha) (wellScoped_var (d := d + 1) (by omega))
  · exact memF_wellScoped (wellScoped_var (d := d + 1) (by omega))
      (wellScoped_liftTerm 1 hG)

theorem origSyntaxMemF_noTr (kind code arity G : ChoraTerm) :
    noTr (origSyntaxMemF kind code arity G) = true := by
  unfold origSyntaxMemF
  simp [existsF, andF, noTr, code3F_noTr]

theorem origSyntaxMemF_len_le (kind code arity G : ChoraTerm) :
    (origSyntaxMemF kind code arity G).len ≤
      100000 * ((encodeChoraTerm kind).length + (encodeChoraTerm code).length +
        (encodeChoraTerm arity).length + (encodeChoraTerm G).length + 10) + 10000000 := by
  have h1 := code3F_len_le (liftTerm 1 kind) (liftTerm 1 code) (liftTerm 1 arity) (var 0)
  have hk := liftTerm_len_le 1 kind
  have hc := liftTerm_len_le 1 code
  have ha := liftTerm_len_le 1 arity
  have hG := liftTerm_len_le 1 G
  have h0 := var_len 0
  rw [h0] at h1
  have hsum : 100000 * ((encodeChoraTerm (liftTerm 1 kind)).length +
        (encodeChoraTerm (liftTerm 1 code)).length +
        (encodeChoraTerm (liftTerm 1 arity)).length + (0 + 2)) ≤
      100000 * ((encodeChoraTerm kind).length + (encodeChoraTerm code).length +
        (encodeChoraTerm arity).length + (encodeChoraTerm G).length + 10) :=
    Nat.mul_le_mul_left _ (by omega)
  unfold origSyntaxMemF
  simp only [existsF_len, andF_len]
  rw [memF_len (var 0) (liftTerm 1 G), h0]
  omega

/-- Five-fold concatenation of token-sequence codes. -/
noncomputable def origSyntaxCat5F.{u} (a b c d e res : ChoraTerm) : ChoraFormula :=
  existsF (andF (stdNatF (var 0))
    (andF (origSeqConcat4F.{u} (liftTerm 1 a) (liftTerm 1 b) (liftTerm 1 c)
        (liftTerm 1 d) (var 0))
      (origSeqConcatF.{u} (var 0) (liftTerm 1 e) (liftTerm 1 res))))

theorem origSyntaxCat5F_wellScoped {d : ℕ} {a b c d' e res : ChoraTerm}
    (ha : WellScopedChoraTerm d a = true) (hb : WellScopedChoraTerm d b = true)
    (hc : WellScopedChoraTerm d c = true) (hd : WellScopedChoraTerm d d' = true)
    (he : WellScopedChoraTerm d e = true) (hr : WellScopedChoraTerm d res = true) :
    WellScopedChora d 0 (origSyntaxCat5F.{u} a b c d' e res) = true := by
  unfold origSyntaxCat5F
  apply existsF_wellScoped
  apply andF_wellScoped
  · exact stdNatF_wellScoped (wellScoped_var (d := d + 1) (by omega))
  apply andF_wellScoped
  · exact origSeqConcat4F_wellScoped (wellScoped_liftTerm 1 ha) (wellScoped_liftTerm 1 hb)
      (wellScoped_liftTerm 1 hc) (wellScoped_liftTerm 1 hd)
      (wellScoped_var (d := d + 1) (by omega))
  · exact origSeqConcatF_wellScoped (wellScoped_var (d := d + 1) (by omega))
      (wellScoped_liftTerm 1 he) (wellScoped_liftTerm 1 hr)

theorem origSyntaxCat5F_noTr (a b c d' e res : ChoraTerm) :
    noTr (origSyntaxCat5F.{u} a b c d' e res) = true := by
  unfold origSyntaxCat5F
  apply existsF_noTr; apply andF_noTr
  · exact stdNatF_noTr (var 0)
  apply andF_noTr
  · exact origSeqConcat4F_noTr _ _ _ _ _
  · exact origSeqConcatF_noTr _ _ _

theorem origSyntaxCat5F_len_le (a b c d' e res : ChoraTerm) :
    (origSyntaxCat5F.{u} a b c d' e res).len ≤
      2 * (origSeqConcat4F.{u} (liftTerm 1 a) (liftTerm 1 b) (liftTerm 1 c)
        (liftTerm 1 d') (var 0)).len +
      2 * (origSeqConcatF.{u} (var 0) (liftTerm 1 e) (liftTerm 1 res)).len + 10000 := by
  have hstd := stdNatF_len_le (var 0)
  have h0 := var_len 0
  simp only [origSyntaxCat5F, existsF_len, andF_len]
  omega

/-- A sequence code which is the singleton of a symbol recognized by `r`. -/
noncomputable def origSyntaxSymAtF.{u} {R : ℕ → Prop} (r : ChoraRel1.{u} R)
    (c : ChoraTerm) : ChoraFormula :=
  existsF (andF (stdNatF (var 0))
    (andF (r.form (var 0)) (origSeq1SymF.{u} (var 0) (liftTerm 1 c))))

theorem origSyntaxSymAtF_wellScoped {d : ℕ} {R : ℕ → Prop} (r : ChoraRel1.{u} R)
    {c : ChoraTerm} (hc : WellScopedChoraTerm d c = true) :
    WellScopedChora d 0 (origSyntaxSymAtF.{u} r c) = true := by
  unfold origSyntaxSymAtF
  apply existsF_wellScoped
  apply andF_wellScoped
  · exact stdNatF_wellScoped (wellScoped_var (d := d + 1) (by omega))
  apply andF_wellScoped
  · exact r.ws (wellScoped_var (d := d + 1) (by omega))
  · exact origSeq1SymF_wellScoped (wellScoped_var (d := d + 1) (by omega))
      (wellScoped_liftTerm 1 hc)

theorem origSyntaxSymAtF_noTr {R : ℕ → Prop} (r : ChoraRel1.{u} R) (c : ChoraTerm) :
    noTr (origSyntaxSymAtF.{u} r c) = true := by
  unfold origSyntaxSymAtF
  apply existsF_noTr
  apply andF_noTr
  · exact stdNatF_noTr (var 0)
  apply andF_noTr
  · exact r.noTr (var 0)
  · exact origSeq1SymF_noTr _ _

theorem origSyntaxSymAtF_len_le {R : ℕ → Prop} (r : ChoraRel1.{u} R) (c : ChoraTerm) :
    (origSyntaxSymAtF.{u} r c).len ≤
      (stdNatF (var 0)).len + r.C * 2 + r.K +
        origSeq1F.{u}.C * ((encodeChoraTerm c).length + 3) +
        origSeq1F.{u}.K + 100 := by
  have hstd := stdNatF_len_le (var 0)
  rw [var_len 0] at hstd
  have hr := r.len (var 0)
  rw [var_len 0] at hr
  have hs := origSeq1SymF_len_le (var 0) (liftTerm 1 c)
  rw [var_len 0] at hs
  have hlift := liftTerm_len_le 1 c
  have hCs : origSeq1F.{u}.C * (0 + 2 + (encodeChoraTerm (liftTerm 1 c)).length) ≤
      origSeq1F.{u}.C * ((encodeChoraTerm c).length + 3) :=
    Nat.mul_le_mul_left _ (by omega)
  unfold origSyntaxSymAtF
  simp only [existsF_len, andF_len]
  omega

/-- A sequence code which is the singleton of an indexed symbol. -/
noncomputable def origSyntaxSymIdxF.{u} {R : ℕ → ℕ → Prop} (r : ChoraRel2.{u} R)
    (i c : ChoraTerm) : ChoraFormula :=
  existsF (andF (stdNatF (liftTerm 1 i)) (andF (stdNatF (var 0))
    (andF (r.form (liftTerm 1 i) (var 0))
      (origSeq1SymF.{u} (var 0) (liftTerm 1 c)))))

theorem origSyntaxSymIdxF_wellScoped {d : ℕ} {R : ℕ → ℕ → Prop} (r : ChoraRel2.{u} R)
    {i c : ChoraTerm} (hi : WellScopedChoraTerm d i = true)
    (hc : WellScopedChoraTerm d c = true) :
    WellScopedChora d 0 (origSyntaxSymIdxF.{u} r i c) = true := by
  unfold origSyntaxSymIdxF
  apply existsF_wellScoped
  apply andF_wellScoped
  · exact stdNatF_wellScoped (wellScoped_liftTerm 1 hi)
  apply andF_wellScoped
  · exact stdNatF_wellScoped (wellScoped_var (d := d + 1) (by omega))
  apply andF_wellScoped
  · exact r.ws (wellScoped_liftTerm 1 hi) (wellScoped_var (d := d + 1) (by omega))
  · exact origSeq1SymF_wellScoped (wellScoped_var (d := d + 1) (by omega))
      (wellScoped_liftTerm 1 hc)

theorem origSyntaxSymIdxF_noTr {R : ℕ → ℕ → Prop} (r : ChoraRel2.{u} R)
    (i c : ChoraTerm) : noTr (origSyntaxSymIdxF.{u} r i c) = true := by
  unfold origSyntaxSymIdxF
  apply existsF_noTr
  apply andF_noTr
  · exact stdNatF_noTr (liftTerm 1 i)
  apply andF_noTr
  · exact stdNatF_noTr (var 0)
  apply andF_noTr
  · exact r.noTr (liftTerm 1 i) (var 0)
  · exact origSeq1SymF_noTr _ _

theorem origSyntaxSymIdxF_len_le {R : ℕ → ℕ → Prop} (r : ChoraRel2.{u} R)
    (i c : ChoraTerm) :
    (origSyntaxSymIdxF.{u} r i c).len ≤
      (stdNatF (liftTerm 1 i)).len + (stdNatF (var 0)).len +
        r.C * ((encodeChoraTerm i).length + 3) + r.K +
        origSeq1F.{u}.C * ((encodeChoraTerm c).length + 3) + origSeq1F.{u}.K + 100 := by
  have hstdI := stdNatF_len_le (liftTerm 1 i)
  have hstdV := stdNatF_len_le (var 0)
  rw [var_len 0] at hstdV
  have hr := r.len (liftTerm 1 i) (var 0)
  rw [var_len 0] at hr
  have hs := origSeq1SymF_len_le (var 0) (liftTerm 1 c)
  rw [var_len 0] at hs
  have hli := liftTerm_len_le 1 i
  have hlc := liftTerm_len_le 1 c
  have hCr : r.C * ((encodeChoraTerm (liftTerm 1 i)).length + (0 + 2)) ≤
      r.C * ((encodeChoraTerm i).length + 3) :=
    Nat.mul_le_mul_left _ (by omega)
  have hCs : origSeq1F.{u}.C * (0 + 2 + (encodeChoraTerm (liftTerm 1 c)).length) ≤
      origSeq1F.{u}.C * ((encodeChoraTerm c).length + 3) :=
    Nat.mul_le_mul_left _ (by omega)
  unfold origSyntaxSymIdxF
  simp only [existsF_len, andF_len]
  omega

/-- A sequence code which is the singleton of a binary indexed symbol. -/
noncomputable def origSyntaxSymIdx2F.{u} {R : ℕ → ℕ → ℕ → Prop} (r : ChoraRel3.{u} R)
    (i a c : ChoraTerm) : ChoraFormula :=
  existsF (andF (stdNatF (liftTerm 1 i)) (andF (stdNatF (liftTerm 1 a))
    (andF (stdNatF (var 0))
      (andF (r.form (liftTerm 1 i) (liftTerm 1 a) (var 0))
        (origSeq1SymF.{u} (var 0) (liftTerm 1 c))))))

theorem origSyntaxSymIdx2F_wellScoped {d : ℕ} {R : ℕ → ℕ → ℕ → Prop} (r : ChoraRel3.{u} R)
    {i a c : ChoraTerm} (hi : WellScopedChoraTerm d i = true)
    (ha : WellScopedChoraTerm d a = true) (hc : WellScopedChoraTerm d c = true) :
    WellScopedChora d 0 (origSyntaxSymIdx2F.{u} r i a c) = true := by
  unfold origSyntaxSymIdx2F
  apply existsF_wellScoped
  apply andF_wellScoped
  · exact stdNatF_wellScoped (wellScoped_liftTerm 1 hi)
  apply andF_wellScoped
  · exact stdNatF_wellScoped (wellScoped_liftTerm 1 ha)
  apply andF_wellScoped
  · exact stdNatF_wellScoped (wellScoped_var (d := d + 1) (by omega))
  apply andF_wellScoped
  · exact r.ws (wellScoped_liftTerm 1 hi) (wellScoped_liftTerm 1 ha)
      (wellScoped_var (d := d + 1) (by omega))
  · exact origSeq1SymF_wellScoped (wellScoped_var (d := d + 1) (by omega))
      (wellScoped_liftTerm 1 hc)

theorem origSyntaxSymIdx2F_noTr {R : ℕ → ℕ → ℕ → Prop} (r : ChoraRel3.{u} R)
    (i a c : ChoraTerm) : noTr (origSyntaxSymIdx2F.{u} r i a c) = true := by
  unfold origSyntaxSymIdx2F
  apply existsF_noTr
  apply andF_noTr
  · exact stdNatF_noTr (liftTerm 1 i)
  apply andF_noTr
  · exact stdNatF_noTr (liftTerm 1 a)
  apply andF_noTr
  · exact stdNatF_noTr (var 0)
  apply andF_noTr
  · exact r.noTr (liftTerm 1 i) (liftTerm 1 a) (var 0)
  · exact origSeq1SymF_noTr _ _

theorem origSyntaxSymIdx2F_len_le {R : ℕ → ℕ → ℕ → Prop} (r : ChoraRel3.{u} R)
    (i a c : ChoraTerm) :
    (origSyntaxSymIdx2F.{u} r i a c).len ≤
      (stdNatF (liftTerm 1 i)).len + (stdNatF (liftTerm 1 a)).len +
        (stdNatF (var 0)).len +
        r.C * ((encodeChoraTerm i).length + (encodeChoraTerm a).length + 7) + r.K +
        origSeq1F.{u}.C * ((encodeChoraTerm c).length + 5) + origSeq1F.{u}.K + 100 := by
  have hstdI := stdNatF_len_le (liftTerm 1 i)
  have hstdA := stdNatF_len_le (liftTerm 1 a)
  have hstdV := stdNatF_len_le (var 0)
  rw [var_len 0] at hstdV
  have hr := r.len (liftTerm 1 i) (liftTerm 1 a) (var 0)
  rw [var_len 0] at hr
  have hs := origSeq1SymF_len_le (var 0) (liftTerm 1 c)
  rw [var_len 0] at hs
  have hli := liftTerm_len_le 1 i
  have hla := liftTerm_len_le 1 a
  have hlc := liftTerm_len_le 1 c
  have hCr : r.C * ((encodeChoraTerm (liftTerm 1 i)).length +
        (encodeChoraTerm (liftTerm 1 a)).length + (0 + 2)) ≤
      r.C * ((encodeChoraTerm i).length + (encodeChoraTerm a).length + 7) :=
    Nat.mul_le_mul_left _ (by omega)
  have hCs : origSeq1F.{u}.C * (0 + 2 + (encodeChoraTerm (liftTerm 1 c)).length) ≤
      origSeq1F.{u}.C * ((encodeChoraTerm c).length + 5) :=
    Nat.mul_le_mul_left _ (by omega)
  unfold origSyntaxSymIdx2F
  simp only [existsF_len, andF_len]
  omega

/-- A closed always-true formula. -/
def origSyntaxTrueF : ChoraFormula := .e .x .x

theorem origSyntaxTrueF_wellScoped (d : ℕ) :
    WellScopedChora d 0 origSyntaxTrueF = true := by
  unfold origSyntaxTrueF
  rfl

theorem origSyntaxTrueF_noTr : noTr origSyntaxTrueF = true := rfl

theorem origSyntaxTrueF_len_le : origSyntaxTrueF.len ≤ 3 := by
  unfold origSyntaxTrueF
  rw [eqF_len]
  have hx : (encodeChoraTerm ChoraTerm.x).length = 1 := by
    simp [encodeChoraTerm]
  omega

/-- A term code belongs to the graph (kind 0, arity 0). -/
noncomputable def origSyntaxTermChildF (c G : ChoraTerm) : ChoraFormula :=
  existsF (andF (constNatF 0 (var 0))
    (origSyntaxMemF (var 0) (liftTerm 1 c) (var 0) (liftTerm 1 G)))

theorem origSyntaxTermChildF_wellScoped {d : ℕ} {c G : ChoraTerm}
    (hc : WellScopedChoraTerm d c = true) (hG : WellScopedChoraTerm d G = true) :
    WellScopedChora d 0 (origSyntaxTermChildF c G) = true := by
  unfold origSyntaxTermChildF
  apply existsF_wellScoped
  apply andF_wellScoped
  · exact constNatF_wellScoped 0 (wellScoped_var (d := d + 1) (by omega))
  · exact origSyntaxMemF_wellScoped (wellScoped_var (d := d + 1) (by omega))
      (wellScoped_liftTerm 1 hc) (wellScoped_var (d := d + 1) (by omega))
      (wellScoped_liftTerm 1 hG)

theorem origSyntaxTermChildF_noTr (c G : ChoraTerm) :
    noTr (origSyntaxTermChildF c G) = true := by
  unfold origSyntaxTermChildF
  simp [existsF, andF, noTr, constNatF_noTr, origSyntaxMemF_noTr]

theorem origSyntaxTermChildF_len_le (c G : ChoraTerm) :
    (origSyntaxTermChildF c G).len ≤
      100000 * ((encodeChoraTerm c).length + (encodeChoraTerm G).length + 20) + 20000000 := by
  have hm := origSyntaxMemF_len_le (var 0) (liftTerm 1 c) (var 0) (liftTerm 1 G)
  have hc := liftTerm_len_le 1 c
  have hG := liftTerm_len_le 1 G
  have h0 := var_len 0
  have hsum : 100000 * ((encodeChoraTerm (var 0)).length +
        (encodeChoraTerm (liftTerm 1 c)).length + (encodeChoraTerm (var 0)).length +
        (encodeChoraTerm (liftTerm 1 G)).length + 10) ≤
      100000 * ((encodeChoraTerm c).length + (encodeChoraTerm G).length + 20) :=
    Nat.mul_le_mul_left _ (by omega)
  have hcn := constNatF_len_le 0 (var 0)
  rw [h0] at hcn
  unfold origSyntaxTermChildF
  simp only [existsF_len, andF_len]
  omega

/-- A formula code belongs to the graph (kind 2, arity 0). -/
noncomputable def origSyntaxFormChildF (c G : ChoraTerm) : ChoraFormula :=
  existsF (existsF (andF (constNatF 2 (var 1)) (andF (constNatF 0 (var 0))
    (origSyntaxMemF (var 1) (liftTerm 2 c) (var 0) (liftTerm 2 G)))))

theorem origSyntaxFormChildF_wellScoped {d : ℕ} {c G : ChoraTerm}
    (hc : WellScopedChoraTerm d c = true) (hG : WellScopedChoraTerm d G = true) :
    WellScopedChora d 0 (origSyntaxFormChildF c G) = true := by
  unfold origSyntaxFormChildF
  apply existsF_wellScoped; apply existsF_wellScoped
  apply andF_wellScoped
  · exact constNatF_wellScoped 2 (wellScoped_var (d := d + 2) (k := 1) (by omega))
  apply andF_wellScoped
  · exact constNatF_wellScoped 0 (wellScoped_var (d := d + 2) (by omega))
  · exact origSyntaxMemF_wellScoped (wellScoped_var (d := d + 2) (k := 1) (by omega))
      (wellScoped_liftTerm 2 hc) (wellScoped_var (d := d + 2) (by omega))
      (wellScoped_liftTerm 2 hG)

theorem origSyntaxFormChildF_noTr (c G : ChoraTerm) :
    noTr (origSyntaxFormChildF c G) = true := by
  unfold origSyntaxFormChildF
  simp [existsF, andF, noTr, constNatF_noTr, origSyntaxMemF_noTr]

theorem origSyntaxFormChildF_len_le (c G : ChoraTerm) :
    (origSyntaxFormChildF c G).len ≤
      100000 * ((encodeChoraTerm c).length + (encodeChoraTerm G).length + 30) + 30000000 := by
  have hm := origSyntaxMemF_len_le (var 1) (liftTerm 2 c) (var 0) (liftTerm 2 G)
  have hc := liftTerm_len_le 2 c
  have hG := liftTerm_len_le 2 G
  have h0 := var_len 0
  have h1 := var_len 1
  have hsum : 100000 * ((encodeChoraTerm (var 1)).length +
        (encodeChoraTerm (liftTerm 2 c)).length + (encodeChoraTerm (var 0)).length +
        (encodeChoraTerm (liftTerm 2 G)).length + 10) ≤
      100000 * ((encodeChoraTerm c).length + (encodeChoraTerm G).length + 30) :=
    Nat.mul_le_mul_left _ (by omega)
  have hc2 := constNatF_len_le 2 (var 1)
  have hc0 := constNatF_len_le 0 (var 0)
  unfold origSyntaxFormChildF
  simp only [existsF_len, andF_len]
  omega

/-- A term-list code of a given length belongs to the graph (kind 1). -/
noncomputable def origSyntaxListChildF (c len G : ChoraTerm) : ChoraFormula :=
  existsF (andF (constNatF 1 (var 0))
    (origSyntaxMemF (var 0) (liftTerm 1 c) (liftTerm 1 len) (liftTerm 1 G)))

theorem origSyntaxListChildF_wellScoped {d : ℕ} {c len G : ChoraTerm}
    (hc : WellScopedChoraTerm d c = true) (hlen : WellScopedChoraTerm d len = true)
    (hG : WellScopedChoraTerm d G = true) :
    WellScopedChora d 0 (origSyntaxListChildF c len G) = true := by
  unfold origSyntaxListChildF
  apply existsF_wellScoped
  apply andF_wellScoped
  · exact constNatF_wellScoped 1 (wellScoped_var (d := d + 1) (by omega))
  · exact origSyntaxMemF_wellScoped (wellScoped_var (d := d + 1) (by omega))
      (wellScoped_liftTerm 1 hc) (wellScoped_liftTerm 1 hlen) (wellScoped_liftTerm 1 hG)

theorem origSyntaxListChildF_noTr (c len G : ChoraTerm) :
    noTr (origSyntaxListChildF c len G) = true := by
  unfold origSyntaxListChildF
  simp [existsF, andF, noTr, constNatF_noTr, origSyntaxMemF_noTr]

theorem origSyntaxListChildF_len_le (c len G : ChoraTerm) :
    (origSyntaxListChildF c len G).len ≤
      100000 * ((encodeChoraTerm c).length + (encodeChoraTerm len).length +
        (encodeChoraTerm G).length + 25) + 20000000 := by
  have hm := origSyntaxMemF_len_le (var 0) (liftTerm 1 c) (liftTerm 1 len) (liftTerm 1 G)
  have hc := liftTerm_len_le 1 c
  have hlen := liftTerm_len_le 1 len
  have hG := liftTerm_len_le 1 G
  have h0 := var_len 0
  have hsum : 100000 * ((encodeChoraTerm (var 0)).length +
        (encodeChoraTerm (liftTerm 1 c)).length + (encodeChoraTerm (liftTerm 1 len)).length +
        (encodeChoraTerm (liftTerm 1 G)).length + 10) ≤
      100000 * ((encodeChoraTerm c).length + (encodeChoraTerm len).length +
        (encodeChoraTerm G).length + 25) :=
    Nat.mul_le_mul_left _ (by omega)
  have hc1 := constNatF_len_le 1 (var 0)
  rw [h0] at hc1
  unfold origSyntaxListChildF
  simp only [existsF_len, andF_len]
  omega

/-- A sequence code which is the singleton of some variable symbol. -/
noncomputable def origSyntaxAnyVarF.{u} (c : ChoraTerm) : ChoraFormula :=
  existsF (andF (stdNatF (var 0))
    (origSyntaxSymIdxF.{u} origSymVarR (var 0) (liftTerm 1 c)))

theorem origSyntaxAnyVarF_wellScoped {d : ℕ} {c : ChoraTerm}
    (hc : WellScopedChoraTerm d c = true) :
    WellScopedChora d 0 (origSyntaxAnyVarF.{u} c) = true := by
  unfold origSyntaxAnyVarF
  apply existsF_wellScoped
  apply andF_wellScoped
  · exact stdNatF_wellScoped (wellScoped_var (d := d + 1) (by omega))
  exact origSyntaxSymIdxF_wellScoped origSymVarR
    (wellScoped_var (d := d + 1) (by omega)) (wellScoped_liftTerm 1 hc)

theorem origSyntaxAnyVarF_noTr (c : ChoraTerm) :
    noTr (origSyntaxAnyVarF.{u} c) = true := by
  unfold origSyntaxAnyVarF
  apply existsF_noTr
  apply andF_noTr
  · exact stdNatF_noTr (var 0)
  exact origSyntaxSymIdxF_noTr origSymVarR _ _

theorem origSyntaxAnyVarF_len_le (c : ChoraTerm) :
    (origSyntaxAnyVarF.{u} c).len ≤
      (stdNatF (liftTerm 1 (var 0))).len + (stdNatF (var 0)).len +
        (stdNatF (var 0)).len +
        origSymVarR.{u}.C * 5 + origSymVarR.{u}.K +
        origSeq1F.{u}.C * ((encodeChoraTerm c).length + 4) + origSeq1F.{u}.K + 1000 := by
  have hs := origSyntaxSymIdxF_len_le origSymVarR (var 0) (liftTerm 1 c)
  rw [var_len 0] at hs
  have hlc := liftTerm_len_le 1 c
  have hCs : origSeq1F.{u}.C * ((encodeChoraTerm (liftTerm 1 c)).length + 3) ≤
      origSeq1F.{u}.C * ((encodeChoraTerm c).length + 4) :=
    Nat.mul_le_mul_left origSeq1F.{u}.C (by omega)
  unfold origSyntaxAnyVarF
  simp only [existsF_len, andF_len]
  omega
