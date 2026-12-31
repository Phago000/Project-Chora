/-
Copyright (c) 2026 Project Chora. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Project Chora
-/
module

public import Chora.OrigFreeInDefsTailF

/-!
# Bodies of the free-variable rules
-/
set_option linter.style.longLine false
set_option linter.unusedSimpArgs false
set_option linter.style.multiGoal false
set_option linter.style.numericProjections false
set_option linter.longDeclaration false
@[expose] public section

/-- Body of the variable free-in rule: `k` is free in `var i` exactly when `k = i`. -/
noncomputable def origFreeInVarBodyF.{u} (kind code k _G : ChoraTerm) : ChoraFormula :=
  andF (constNatF 0 kind) (andF (stdNatF code) (andF (stdNatF k)
    (origSyntaxSymIdxF.{u} origSymVarR k code)))

theorem origFreeInVarBodyF_wellScoped {d : ℕ} {kind code k G : ChoraTerm}
    (hk : WellScopedChoraTerm d kind = true) (hc : WellScopedChoraTerm d code = true)
    (hkey : WellScopedChoraTerm d k = true) :
    WellScopedChora d 0 (origFreeInVarBodyF.{u} kind code k G) = true := by
  unfold origFreeInVarBodyF
  apply andF_wellScoped
  · exact constNatF_wellScoped 0 hk
  apply andF_wellScoped
  · exact stdNatF_wellScoped hc
  apply andF_wellScoped
  · exact stdNatF_wellScoped hkey
  · exact origSyntaxSymIdxF_wellScoped origSymVarR hkey hc

theorem origFreeInVarBodyF_noTr (kind code k G : ChoraTerm) :
    noTr (origFreeInVarBodyF.{u} kind code k G) = true := by
  unfold origFreeInVarBodyF
  simp [andF, noTr, constNatF_noTr, stdNatF_noTr, origSyntaxSymIdxF_noTr]

theorem origFreeInVarBodyF_len_le (kind code k G : ChoraTerm) :
    (origFreeInVarBodyF.{u} kind code k G).len ≤
      (constNatF 0 kind).len + (stdNatF code).len + (stdNatF k).len +
        (origSyntaxSymIdxF.{u} origSymVarR k code).len + 10 := by
  unfold origFreeInVarBodyF
  simp only [andF_len]
  omega

/-- Body of a unary free-in rule (`univ`, `theta`, `neg`). -/
noncomputable def origFreeInUnaryBodyF.{u} {R : ℕ → Prop} (head : ChoraRel1.{u} R)
    (kc : ℕ) (child : ChoraTerm → ChoraTerm → ChoraTerm → ChoraFormula)
    (kind code k G : ChoraTerm) : ChoraFormula :=
  andF (constNatF kc kind) (andF (stdNatF code) (andF (stdNatF k)
    (existsF (existsF (andF (stdNatF (var 1)) (andF (stdNatF (var 0))
      (andF (origSyntaxSymAtF.{u} head (var 1))
        (andF (origSyntaxSymAtF.{u} origSymLpR (var 0))
          (origFreeInUnaryTailF.{u} child (var 1) (var 0) (liftTerm 2 code)
            (liftTerm 2 k) (liftTerm 2 G))))))))))

theorem origFreeInUnaryBodyF_wellScoped {R : ℕ → Prop} (head : ChoraRel1.{u} R)
    {d : ℕ} {kc : ℕ} (child : ChoraTerm → ChoraTerm → ChoraTerm → ChoraFormula)
    {kind code k G : ChoraTerm}
    (hkind : WellScopedChoraTerm d kind = true) (hcode : WellScopedChoraTerm d code = true)
    (hkey : WellScopedChoraTerm d k = true) (hG : WellScopedChoraTerm d G = true)
    (hchild : ∀ {e : ℕ} {t kk gg : ChoraTerm}, WellScopedChoraTerm e t = true →
      WellScopedChoraTerm e kk = true → WellScopedChoraTerm e gg = true →
      WellScopedChora e 0 (child t kk gg) = true) :
    WellScopedChora d 0 (origFreeInUnaryBodyF.{u} head kc child kind code k G) = true := by
  unfold origFreeInUnaryBodyF
  apply andF_wellScoped
  · exact constNatF_wellScoped kc hkind
  apply andF_wellScoped
  · exact stdNatF_wellScoped hcode
  apply andF_wellScoped
  · exact stdNatF_wellScoped hkey
  · apply existsF_wellScoped; apply existsF_wellScoped
    apply andF_wellScoped
    · exact stdNatF_wellScoped (wellScoped_var (d := d + 2) (k := 1) (by omega))
    apply andF_wellScoped
    · exact stdNatF_wellScoped (wellScoped_var (d := d + 2) (by omega))
    apply andF_wellScoped
    · exact origSyntaxSymAtF_wellScoped head (wellScoped_var (d := d + 2) (k := 1) (by omega))
    apply andF_wellScoped
    · exact origSyntaxSymAtF_wellScoped origSymLpR (wellScoped_var (d := d + 2) (by omega))
    · exact origFreeInUnaryTailF_wellScoped child (var 1) (var 0) (liftTerm 2 code)
        (liftTerm 2 k) (liftTerm 2 G)
        (wellScoped_var (d := d + 2) (k := 1) (by omega))
        (wellScoped_var (d := d + 2) (by omega)) (wellScoped_liftTerm 2 hcode)
        (wellScoped_liftTerm 2 hkey) (wellScoped_liftTerm 2 hG) hchild

theorem origFreeInUnaryBodyF_noTr {R : ℕ → Prop} (head : ChoraRel1.{u} R)
    (kc : ℕ) (child : ChoraTerm → ChoraTerm → ChoraTerm → ChoraFormula)
    (kind code k G : ChoraTerm)
    (hchild : ∀ t kk gg : ChoraTerm, noTr (child t kk gg) = true) :
    noTr (origFreeInUnaryBodyF.{u} head kc child kind code k G) = true := by
  unfold origFreeInUnaryBodyF
  simp [andF, existsF, noTr, constNatF_noTr, stdNatF_noTr, origSyntaxSymAtF_noTr,
    origFreeInUnaryTailF_noTr child _ _ _ _ _ hchild]

theorem origFreeInUnaryBodyF_len_le {R : ℕ → Prop} (head : ChoraRel1.{u} R)
    (kc : ℕ) (child : ChoraTerm → ChoraTerm → ChoraTerm → ChoraFormula)
    (kind code k G : ChoraTerm) :
    (origFreeInUnaryBodyF.{u} head kc child kind code k G).len ≤
      (constNatF kc kind).len + (stdNatF code).len + (stdNatF k).len +
        (stdNatF (var 1)).len + (stdNatF (var 0)).len +
        (origSyntaxSymAtF.{u} head (var 1)).len +
        (origSyntaxSymAtF.{u} origSymLpR (var 0)).len +
        (origFreeInUnaryTailF.{u} child (var 1) (var 0) (liftTerm 2 code)
          (liftTerm 2 k) (liftTerm 2 G)).len + 30 := by
  unfold origFreeInUnaryBodyF
  simp only [andF_len, existsF_len]
  omega

/-- Body of the indexed-symbol free-in rules (`func`, `rel`). -/
noncomputable def origFreeInIdx3BodyF.{u} {R : ℕ → ℕ → ℕ → Prop}
    (r : ChoraRel3.{u} R) (kc ck : ℕ) (kind code k G : ChoraTerm) : ChoraFormula :=
  andF (constNatF kc kind) (andF (stdNatF code) (andF (stdNatF k)
    (existsF (existsF (andF (stdNatF (var 1)) (andF (stdNatF (var 0))
      (origFreeInIdx3TailF.{u} r ck (var 1) (var 0) (liftTerm 2 code)
        (liftTerm 2 k) (liftTerm 2 G))))))))

theorem origFreeInIdx3BodyF_wellScoped {R : ℕ → ℕ → ℕ → Prop}
    (r : ChoraRel3.{u} R) {d : ℕ} {kc ck : ℕ} {kind code k G : ChoraTerm}
    (hkind : WellScopedChoraTerm d kind = true) (hcode : WellScopedChoraTerm d code = true)
    (hkey : WellScopedChoraTerm d k = true) (hG : WellScopedChoraTerm d G = true) :
    WellScopedChora d 0 (origFreeInIdx3BodyF.{u} r kc ck kind code k G) = true := by
  unfold origFreeInIdx3BodyF
  apply andF_wellScoped
  · exact constNatF_wellScoped kc hkind
  apply andF_wellScoped
  · exact stdNatF_wellScoped hcode
  apply andF_wellScoped
  · exact stdNatF_wellScoped hkey
  · apply existsF_wellScoped; apply existsF_wellScoped
    apply andF_wellScoped
    · exact stdNatF_wellScoped (wellScoped_var (d := d + 2) (k := 1) (by omega))
    apply andF_wellScoped
    · exact stdNatF_wellScoped (wellScoped_var (d := d + 2) (by omega))
    · exact origFreeInIdx3TailF_wellScoped r (wellScoped_var (d := d + 2) (k := 1) (by omega))
        (wellScoped_var (d := d + 2) (by omega)) (wellScoped_liftTerm 2 hcode)
        (wellScoped_liftTerm 2 hkey) (wellScoped_liftTerm 2 hG)

theorem origFreeInIdx3BodyF_noTr {R : ℕ → ℕ → ℕ → Prop}
    (r : ChoraRel3.{u} R) (kc ck : ℕ) (kind code k G : ChoraTerm) :
    noTr (origFreeInIdx3BodyF.{u} r kc ck kind code k G) = true := by
  unfold origFreeInIdx3BodyF
  simp [andF, existsF, noTr, constNatF_noTr, stdNatF_noTr, origFreeInIdx3TailF_noTr]

theorem origFreeInIdx3BodyF_len_le {R : ℕ → ℕ → ℕ → Prop}
    (r : ChoraRel3.{u} R) (kc ck : ℕ) (kind code k G : ChoraTerm) :
    (origFreeInIdx3BodyF.{u} r kc ck kind code k G).len ≤
      (constNatF kc kind).len + (stdNatF code).len + (stdNatF k).len +
        (stdNatF (var 1)).len + (stdNatF (var 0)).len +
        (origFreeInIdx3TailF.{u} r ck (var 1) (var 0) (liftTerm 2 code)
          (liftTerm 2 k) (liftTerm 2 G)).len + 30 := by
  unfold origFreeInIdx3BodyF
  simp only [andF_len, existsF_len]
  omega

/-- Body of a binary free-in rule (`mem`, `imp`). -/
noncomputable def origFreeInBinBodyF.{u} {R : ℕ → Prop} (mid : ChoraRel1.{u} R)
    (kc : ℕ) (child : ChoraTerm → ChoraTerm → ChoraTerm → ChoraFormula)
    (guard : ChoraTerm → ChoraFormula)
    (kind code k G : ChoraTerm) : ChoraFormula :=
  andF (constNatF kc kind) (andF (stdNatF code) (andF (stdNatF k)
    (existsF (existsF (andF (stdNatF (var 1)) (andF (stdNatF (var 0))
      (andF (origSyntaxSymAtF.{u} origSymLpR (var 1))
        (origFreeInBinTailF.{u} mid child guard (var 1) (var 0) (liftTerm 2 code)
          (liftTerm 2 k) (liftTerm 2 G)))))))))

theorem origFreeInBinBodyF_wellScoped {R : ℕ → Prop} (mid : ChoraRel1.{u} R)
    {d : ℕ} {kc : ℕ} (child : ChoraTerm → ChoraTerm → ChoraTerm → ChoraFormula)
    (guard : ChoraTerm → ChoraFormula) {kind code k G : ChoraTerm}
    (hkind : WellScopedChoraTerm d kind = true) (hcode : WellScopedChoraTerm d code = true)
    (hkey : WellScopedChoraTerm d k = true) (hG : WellScopedChoraTerm d G = true)
    (hchild : ∀ {e : ℕ} {t kk gg : ChoraTerm}, WellScopedChoraTerm e t = true →
      WellScopedChoraTerm e kk = true → WellScopedChoraTerm e gg = true →
      WellScopedChora e 0 (child t kk gg) = true)
    (hguard : ∀ {e : ℕ} {t : ChoraTerm}, WellScopedChoraTerm e t = true →
      WellScopedChora e 0 (guard t) = true) :
    WellScopedChora d 0 (origFreeInBinBodyF.{u} mid kc child guard kind code k G) = true := by
  unfold origFreeInBinBodyF
  apply andF_wellScoped
  · exact constNatF_wellScoped kc hkind
  apply andF_wellScoped
  · exact stdNatF_wellScoped hcode
  apply andF_wellScoped
  · exact stdNatF_wellScoped hkey
  · apply existsF_wellScoped; apply existsF_wellScoped
    apply andF_wellScoped
    · exact stdNatF_wellScoped (wellScoped_var (d := d + 2) (k := 1) (by omega))
    apply andF_wellScoped
    · exact stdNatF_wellScoped (wellScoped_var (d := d + 2) (by omega))
    apply andF_wellScoped
    · exact origSyntaxSymAtF_wellScoped origSymLpR (wellScoped_var (d := d + 2) (k := 1) (by omega))
    · exact origFreeInBinTailF_wellScoped mid child guard (var 1) (var 0)
        (liftTerm 2 code) (liftTerm 2 k) (liftTerm 2 G)
        (wellScoped_var (d := d + 2) (k := 1) (by omega))
        (wellScoped_var (d := d + 2) (by omega)) (wellScoped_liftTerm 2 hcode)
        (wellScoped_liftTerm 2 hkey) (wellScoped_liftTerm 2 hG) hchild hguard

theorem origFreeInBinBodyF_noTr {R : ℕ → Prop} (mid : ChoraRel1.{u} R)
    (kc : ℕ) (child : ChoraTerm → ChoraTerm → ChoraTerm → ChoraFormula)
    (guard : ChoraTerm → ChoraFormula) (kind code k G : ChoraTerm)
    (hchild : ∀ t kk gg : ChoraTerm, noTr (child t kk gg) = true)
    (hguard : ∀ t : ChoraTerm, noTr (guard t) = true) :
    noTr (origFreeInBinBodyF.{u} mid kc child guard kind code k G) = true := by
  unfold origFreeInBinBodyF
  simp [andF, existsF, noTr, constNatF_noTr, stdNatF_noTr, origSyntaxSymAtF_noTr,
    origFreeInBinTailF_noTr mid child guard _ _ _ _ _ hchild hguard]

theorem origFreeInBinBodyF_len_le {R : ℕ → Prop} (mid : ChoraRel1.{u} R)
    (kc : ℕ) (child : ChoraTerm → ChoraTerm → ChoraTerm → ChoraFormula)
    (guard : ChoraTerm → ChoraFormula) (kind code k G : ChoraTerm) :
    (origFreeInBinBodyF.{u} mid kc child guard kind code k G).len ≤
      (constNatF kc kind).len + (stdNatF code).len + (stdNatF k).len +
        (stdNatF (var 1)).len + (stdNatF (var 0)).len +
        (origSyntaxSymAtF.{u} origSymLpR (var 1)).len +
        (origFreeInBinTailF.{u} mid child guard (var 1) (var 0) (liftTerm 2 code)
          (liftTerm 2 k) (liftTerm 2 G)).len + 30 := by
  unfold origFreeInBinBodyF
  simp only [andF_len, existsF_len]
  omega

/-- Body of an unparenthesised infix free-in rule (`mem`). -/
noncomputable def origFreeInInfixBodyF.{u} {R : ℕ → Prop} (mid : ChoraRel1.{u} R)
    (kc : ℕ) (child : ChoraTerm → ChoraTerm → ChoraTerm → ChoraFormula)
    (guard : ChoraTerm → ChoraFormula)
    (kind code k G : ChoraTerm) : ChoraFormula :=
  andF (constNatF kc kind) (andF (stdNatF code) (andF (stdNatF k)
    (existsF (andF (stdNatF (var 0))
      (origFreeInInfixTailF.{u} mid child guard (var 0) (liftTerm 1 code)
        (liftTerm 1 k) (liftTerm 1 G))))))

theorem origFreeInInfixBodyF_wellScoped {R : ℕ → Prop} (mid : ChoraRel1.{u} R)
    {d : ℕ} {kc : ℕ} (child : ChoraTerm → ChoraTerm → ChoraTerm → ChoraFormula)
    (guard : ChoraTerm → ChoraFormula) {kind code k G : ChoraTerm}
    (hkind : WellScopedChoraTerm d kind = true) (hcode : WellScopedChoraTerm d code = true)
    (hkey : WellScopedChoraTerm d k = true) (hG : WellScopedChoraTerm d G = true)
    (hchild : ∀ {e : ℕ} {t kk gg : ChoraTerm}, WellScopedChoraTerm e t = true →
      WellScopedChoraTerm e kk = true → WellScopedChoraTerm e gg = true →
      WellScopedChora e 0 (child t kk gg) = true)
    (hguard : ∀ {e : ℕ} {t : ChoraTerm}, WellScopedChoraTerm e t = true →
      WellScopedChora e 0 (guard t) = true) :
    WellScopedChora d 0 (origFreeInInfixBodyF.{u} mid kc child guard kind code k G) = true := by
  unfold origFreeInInfixBodyF
  apply andF_wellScoped
  · exact constNatF_wellScoped kc hkind
  apply andF_wellScoped
  · exact stdNatF_wellScoped hcode
  apply andF_wellScoped
  · exact stdNatF_wellScoped hkey
  · apply existsF_wellScoped
    apply andF_wellScoped
    · exact stdNatF_wellScoped (wellScoped_var (d := d + 1) (by omega))
    · exact origFreeInInfixTailF_wellScoped mid child guard (var 0)
        (liftTerm 1 code) (liftTerm 1 k) (liftTerm 1 G)
        (wellScoped_var (d := d + 1) (by omega)) (wellScoped_liftTerm 1 hcode)
        (wellScoped_liftTerm 1 hkey) (wellScoped_liftTerm 1 hG) hchild hguard

theorem origFreeInInfixBodyF_noTr {R : ℕ → Prop} (mid : ChoraRel1.{u} R)
    (kc : ℕ) (child : ChoraTerm → ChoraTerm → ChoraTerm → ChoraFormula)
    (guard : ChoraTerm → ChoraFormula) (kind code k G : ChoraTerm)
    (hchild : ∀ t kk gg : ChoraTerm, noTr (child t kk gg) = true)
    (hguard : ∀ t : ChoraTerm, noTr (guard t) = true) :
    noTr (origFreeInInfixBodyF.{u} mid kc child guard kind code k G) = true := by
  unfold origFreeInInfixBodyF
  simp [andF, existsF, noTr, constNatF_noTr, stdNatF_noTr,
    origFreeInInfixTailF_noTr mid child guard _ _ _ _ hchild hguard]

theorem origFreeInInfixBodyF_len_le {R : ℕ → Prop} (mid : ChoraRel1.{u} R)
    (kc : ℕ) (child : ChoraTerm → ChoraTerm → ChoraTerm → ChoraFormula)
    (guard : ChoraTerm → ChoraFormula) (kind code k G : ChoraTerm) :
    (origFreeInInfixBodyF.{u} mid kc child guard kind code k G).len ≤
      (constNatF kc kind).len + (stdNatF code).len + (stdNatF k).len +
        (stdNatF (var 0)).len +
        (origFreeInInfixTailF.{u} mid child guard (var 0) (liftTerm 1 code)
          (liftTerm 1 k) (liftTerm 1 G)).len + 20 := by
  unfold origFreeInInfixBodyF
  simp only [andF_len, existsF_len]
  omega

/-- Body of the existential free-in rule. -/
noncomputable def origFreeInExBodyF.{u} (kind code k G : ChoraTerm) : ChoraFormula :=
  andF (constNatF 2 kind) (andF (stdNatF code) (andF (stdNatF k)
    (existsF (existsF (andF (stdNatF (var 1)) (andF (stdNatF (var 0))
      (andF (origSyntaxSymAtF.{u} origSymExR (var 1))
        (origFreeInExTailF.{u} (var 1) (var 0) (liftTerm 2 code)
          (liftTerm 2 k) (liftTerm 2 G)))))))))

theorem origFreeInExBodyF_wellScoped {d : ℕ} {kind code k G : ChoraTerm}
    (hkind : WellScopedChoraTerm d kind = true) (hcode : WellScopedChoraTerm d code = true)
    (hkey : WellScopedChoraTerm d k = true) (hG : WellScopedChoraTerm d G = true) :
    WellScopedChora d 0 (origFreeInExBodyF.{u} kind code k G) = true := by
  unfold origFreeInExBodyF
  apply andF_wellScoped
  · exact constNatF_wellScoped 2 hkind
  apply andF_wellScoped
  · exact stdNatF_wellScoped hcode
  apply andF_wellScoped
  · exact stdNatF_wellScoped hkey
  · apply existsF_wellScoped; apply existsF_wellScoped
    apply andF_wellScoped
    · exact stdNatF_wellScoped (wellScoped_var (d := d + 2) (k := 1) (by omega))
    apply andF_wellScoped
    · exact stdNatF_wellScoped (wellScoped_var (d := d + 2) (by omega))
    apply andF_wellScoped
    · exact origSyntaxSymAtF_wellScoped origSymExR (wellScoped_var (d := d + 2) (k := 1) (by omega))
    · exact origFreeInExTailF_wellScoped (var 1) (var 0) (liftTerm 2 code)
        (liftTerm 2 k) (liftTerm 2 G)
        (wellScoped_var (d := d + 2) (k := 1) (by omega))
        (wellScoped_var (d := d + 2) (by omega)) (wellScoped_liftTerm 2 hcode)
        (wellScoped_liftTerm 2 hkey) (wellScoped_liftTerm 2 hG)

theorem origFreeInExBodyF_noTr (kind code k G : ChoraTerm) :
    noTr (origFreeInExBodyF.{u} kind code k G) = true := by
  unfold origFreeInExBodyF
  simp [andF, existsF, noTr, constNatF_noTr, stdNatF_noTr, origSyntaxSymAtF_noTr,
    origFreeInExTailF_noTr]

theorem origFreeInExBodyF_len_le (kind code k G : ChoraTerm) :
    (origFreeInExBodyF.{u} kind code k G).len ≤
      (constNatF 2 kind).len + (stdNatF code).len + (stdNatF k).len +
        (stdNatF (var 1)).len + (stdNatF (var 0)).len +
        (origSyntaxSymAtF.{u} origSymExR (var 1)).len +
        (origFreeInExTailF.{u} (var 1) (var 0) (liftTerm 2 code)
          (liftTerm 2 k) (liftTerm 2 G)).len + 30 := by
  unfold origFreeInExBodyF
  simp only [andF_len, existsF_len]
  omega

/-- Body of the cons free-in rule. -/
noncomputable def origFreeInConsBodyF.{u} (kind code k G : ChoraTerm) : ChoraFormula :=
  andF (constNatF 1 kind) (andF (stdNatF code) (andF (stdNatF k)
    (existsF (existsF (andF (stdNatF (var 1)) (andF (stdNatF (var 0))
      (andF (origSyntaxSymAtF.{u} origSymLpR (var 1))
        (origFreeInConsTailF.{u} (var 1) (var 0) (liftTerm 2 code)
          (liftTerm 2 k) (liftTerm 2 G)))))))))

theorem origFreeInConsBodyF_wellScoped {d : ℕ} {kind code k G : ChoraTerm}
    (hkind : WellScopedChoraTerm d kind = true) (hcode : WellScopedChoraTerm d code = true)
    (hkey : WellScopedChoraTerm d k = true) (hG : WellScopedChoraTerm d G = true) :
    WellScopedChora d 0 (origFreeInConsBodyF.{u} kind code k G) = true := by
  unfold origFreeInConsBodyF
  apply andF_wellScoped
  · exact constNatF_wellScoped 1 hkind
  apply andF_wellScoped
  · exact stdNatF_wellScoped hcode
  apply andF_wellScoped
  · exact stdNatF_wellScoped hkey
  · apply existsF_wellScoped; apply existsF_wellScoped
    apply andF_wellScoped
    · exact stdNatF_wellScoped (wellScoped_var (d := d + 2) (k := 1) (by omega))
    apply andF_wellScoped
    · exact stdNatF_wellScoped (wellScoped_var (d := d + 2) (by omega))
    apply andF_wellScoped
    · exact origSyntaxSymAtF_wellScoped origSymLpR (wellScoped_var (d := d + 2) (k := 1) (by omega))
    · exact origFreeInConsTailF_wellScoped (var 1) (var 0) (liftTerm 2 code)
        (liftTerm 2 k) (liftTerm 2 G)
        (wellScoped_var (d := d + 2) (k := 1) (by omega))
        (wellScoped_var (d := d + 2) (by omega)) (wellScoped_liftTerm 2 hcode)
        (wellScoped_liftTerm 2 hkey) (wellScoped_liftTerm 2 hG)

theorem origFreeInConsBodyF_noTr (kind code k G : ChoraTerm) :
    noTr (origFreeInConsBodyF.{u} kind code k G) = true := by
  unfold origFreeInConsBodyF
  simp [andF, existsF, noTr, constNatF_noTr, stdNatF_noTr, origSyntaxSymAtF_noTr,
    origFreeInConsTailF_noTr]

theorem origFreeInConsBodyF_len_le (kind code k G : ChoraTerm) :
    (origFreeInConsBodyF.{u} kind code k G).len ≤
      (constNatF 1 kind).len + (stdNatF code).len + (stdNatF k).len +
        (stdNatF (var 1)).len + (stdNatF (var 0)).len +
        (origSyntaxSymAtF.{u} origSymLpR (var 1)).len +
        (origFreeInConsTailF.{u} (var 1) (var 0) (liftTerm 2 code)
          (liftTerm 2 k) (liftTerm 2 G)).len + 30 := by
  unfold origFreeInConsBodyF
  simp only [andF_len, existsF_len]
  omega
