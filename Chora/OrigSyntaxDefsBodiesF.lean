/-
Copyright (c) 2026 Project Chora. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Project Chora
-/
module

public import Chora.OrigSyntaxDefsTailsF

/-!
# Constructor bodies and the rule builder for the original-syntax closure

Each body is the premise of one of the thirteen constructor rules.  Bodies use
at most two explicit existential quantifiers.  A generic builder turns a body
into the corresponding `forall`-rule.
-/
set_option linter.style.longLine false
set_option linter.unusedSimpArgs false
set_option linter.style.multiGoal false
set_option linter.style.numericProjections false
set_option linter.longDeclaration false
@[expose] public section

/-- Body of a name constructor (`var`, `const`). -/
noncomputable def origSyntaxNameBodyF.{u} {R : ℕ → ℕ → Prop} (r : ChoraRel2.{u} R)
    (kind code arity _G : ChoraTerm) : ChoraFormula :=
  andF (constNatF 0 kind) (andF (constNatF 0 arity)
    (andF (stdNatF code)
      (existsF (andF (stdNatF (var 0))
        (origSyntaxSymIdxF.{u} r (var 0) (liftTerm 1 code))))))

theorem origSyntaxNameBodyF_wellScoped {d : ℕ} {R : ℕ → ℕ → Prop} (r : ChoraRel2.{u} R)
    {kind code arity G : ChoraTerm} (hk : WellScopedChoraTerm d kind = true)
    (hc : WellScopedChoraTerm d code = true) (ha : WellScopedChoraTerm d arity = true) :
    WellScopedChora d 0 (origSyntaxNameBodyF.{u} r kind code arity G) = true := by
  unfold origSyntaxNameBodyF
  apply andF_wellScoped
  · exact constNatF_wellScoped 0 hk
  apply andF_wellScoped
  · exact constNatF_wellScoped 0 ha
  apply andF_wellScoped
  · exact stdNatF_wellScoped hc
  · apply existsF_wellScoped
    apply andF_wellScoped
    · exact stdNatF_wellScoped (wellScoped_var (d := d + 1) (by omega))
    · exact origSyntaxSymIdxF_wellScoped r (wellScoped_var (d := d + 1) (by omega))
        (wellScoped_liftTerm 1 hc)

theorem origSyntaxNameBodyF_noTr {R : ℕ → ℕ → Prop} (r : ChoraRel2.{u} R)
    (kind code arity G : ChoraTerm) :
    noTr (origSyntaxNameBodyF.{u} r kind code arity G) = true := by
  unfold origSyntaxNameBodyF
  simp [andF, existsF, noTr, constNatF_noTr, stdNatF_noTr, origSyntaxSymIdxF_noTr]

theorem origSyntaxNameBodyF_len_le {R : ℕ → ℕ → Prop} (r : ChoraRel2.{u} R)
    (kind code arity G : ChoraTerm) :
    (origSyntaxNameBodyF.{u} r kind code arity G).len ≤
      (constNatF 0 kind).len + (constNatF 0 arity).len +
        (stdNatF code).len +
        (stdNatF (var 0)).len +
        (origSyntaxSymIdxF.{u} r (var 0) (liftTerm 1 code)).len + 20 := by
  unfold origSyntaxNameBodyF
  simp only [existsF_len, andF_len]
  omega

/-- Body of a wrapping constructor (`univ`, `theta`, `neg`). -/
noncomputable def origSyntaxWrapBodyF.{u} {R : ℕ → Prop} (head : ChoraRel1.{u} R) (kc : ℕ)
    (child : ChoraTerm → ChoraTerm → ChoraFormula) (kind code arity G : ChoraTerm) :
    ChoraFormula :=
  andF (constNatF kc kind) (andF (constNatF 0 arity)
    (andF (stdNatF code)
      (existsF (existsF (andF (stdNatF (var 1)) (andF (stdNatF (var 0))
        (andF (origSyntaxSymAtF.{u} head (var 1))
          (andF (origSyntaxSymAtF.{u} origSymLpR (var 0))
            (origSyntaxWrapTailF.{u} child (var 1) (var 0) (liftTerm 2 code)
              (liftTerm 2 G))))))))))

theorem origSyntaxWrapBodyF_wellScoped {d : ℕ} {R : ℕ → Prop} (head : ChoraRel1.{u} R)
    (kc : ℕ) (child : ChoraTerm → ChoraTerm → ChoraFormula) {kind code arity G : ChoraTerm}
    (hk : WellScopedChoraTerm d kind = true) (hc : WellScopedChoraTerm d code = true)
    (ha : WellScopedChoraTerm d arity = true) (hG : WellScopedChoraTerm d G = true)
    (hchild : ∀ {e : ℕ} {t g : ChoraTerm}, WellScopedChoraTerm e t = true →
      WellScopedChoraTerm e g = true → WellScopedChora e 0 (child t g) = true) :
    WellScopedChora d 0 (origSyntaxWrapBodyF.{u} head kc child kind code arity G) = true := by
  unfold origSyntaxWrapBodyF
  apply andF_wellScoped
  · exact constNatF_wellScoped kc hk
  apply andF_wellScoped
  · exact constNatF_wellScoped 0 ha
  apply andF_wellScoped
  · exact stdNatF_wellScoped hc
  · apply existsF_wellScoped; apply existsF_wellScoped
    apply andF_wellScoped
    · exact stdNatF_wellScoped (wellScoped_var (d := d + 2) (k := 1) (by omega))
    apply andF_wellScoped
    · exact stdNatF_wellScoped (wellScoped_var (d := d + 2) (by omega))
    apply andF_wellScoped
    · exact origSyntaxSymAtF_wellScoped head
        (wellScoped_var (d := d + 2) (k := 1) (by omega))
    apply andF_wellScoped
    · exact origSyntaxSymAtF_wellScoped origSymLpR
        (wellScoped_var (d := d + 2) (by omega))
    · exact origSyntaxWrapTailF_wellScoped child
        (wellScoped_var (d := d + 2) (k := 1) (by omega))
        (wellScoped_var (d := d + 2) (by omega))
        (wellScoped_liftTerm 2 hc) (wellScoped_liftTerm 2 hG) hchild

theorem origSyntaxWrapBodyF_noTr {R : ℕ → Prop} (head : ChoraRel1.{u} R) (kc : ℕ)
    (child : ChoraTerm → ChoraTerm → ChoraFormula) (kind code arity G : ChoraTerm)
    (hchild : ∀ t g : ChoraTerm, noTr (child t g) = true) :
    noTr (origSyntaxWrapBodyF.{u} head kc child kind code arity G) = true := by
  unfold origSyntaxWrapBodyF
  simp [andF, existsF, noTr, constNatF_noTr, stdNatF_noTr, origSyntaxSymAtF_noTr,
    origSyntaxWrapTailF_noTr child _ _ _ _ hchild]

theorem origSyntaxWrapBodyF_len_le {R : ℕ → Prop} (head : ChoraRel1.{u} R) (kc : ℕ)
    (child : ChoraTerm → ChoraTerm → ChoraFormula) (kind code arity G : ChoraTerm) :
    (origSyntaxWrapBodyF.{u} head kc child kind code arity G).len ≤
      (constNatF kc kind).len + (constNatF 0 arity).len +
      (stdNatF code).len +
      (stdNatF (var 1)).len + (stdNatF (var 0)).len +
      (origSyntaxSymAtF.{u} head (var 1)).len +
      (origSyntaxSymAtF.{u} origSymLpR (var 0)).len +
      (origSyntaxWrapTailF.{u} child (var 1) (var 0) (liftTerm 2 code) (liftTerm 2 G)).len + 20 := by
  unfold origSyntaxWrapBodyF
  simp only [existsF_len, andF_len]
  omega

/-- Body of an indexed-symbol constructor (`func`, `rel`). -/
noncomputable def origSyntaxIdx3BodyF.{u} {R : ℕ → ℕ → ℕ → Prop} (r : ChoraRel3.{u} R)
    (kc : ℕ) (kind code arity G : ChoraTerm) : ChoraFormula :=
  andF (constNatF kc kind) (andF (constNatF 0 arity)
    (andF (stdNatF code)
      (existsF (existsF (andF (stdNatF (var 1)) (andF (stdNatF (var 0))
        (origSyntaxIdx3TailF.{u} r (var 1) (var 0)
          (liftTerm 2 code) (liftTerm 2 G))))))))

theorem origSyntaxIdx3BodyF_wellScoped {d : ℕ} {R : ℕ → ℕ → ℕ → Prop} (r : ChoraRel3.{u} R)
    (kc : ℕ) {kind code arity G : ChoraTerm} (hk : WellScopedChoraTerm d kind = true)
    (hc : WellScopedChoraTerm d code = true) (ha : WellScopedChoraTerm d arity = true)
    (hG : WellScopedChoraTerm d G = true) :
    WellScopedChora d 0 (origSyntaxIdx3BodyF.{u} r kc kind code arity G) = true := by
  unfold origSyntaxIdx3BodyF
  apply andF_wellScoped
  · exact constNatF_wellScoped kc hk
  apply andF_wellScoped
  · exact constNatF_wellScoped 0 ha
  apply andF_wellScoped
  · exact stdNatF_wellScoped hc
  · apply existsF_wellScoped; apply existsF_wellScoped
    apply andF_wellScoped
    · exact stdNatF_wellScoped (wellScoped_var (d := d + 2) (k := 1) (by omega))
    apply andF_wellScoped
    · exact stdNatF_wellScoped (wellScoped_var (d := d + 2) (by omega))
    · exact origSyntaxIdx3TailF_wellScoped r
        (wellScoped_var (d := d + 2) (k := 1) (by omega))
        (wellScoped_var (d := d + 2) (by omega))
        (wellScoped_liftTerm 2 hc) (wellScoped_liftTerm 2 hG)

theorem origSyntaxIdx3BodyF_noTr {R : ℕ → ℕ → ℕ → Prop} (r : ChoraRel3.{u} R) (kc : ℕ)
    (kind code arity G : ChoraTerm) :
    noTr (origSyntaxIdx3BodyF.{u} r kc kind code arity G) = true := by
  unfold origSyntaxIdx3BodyF
  simp [andF, existsF, noTr, constNatF_noTr, stdNatF_noTr, origSyntaxIdx3TailF_noTr]

theorem origSyntaxIdx3BodyF_len_le {R : ℕ → ℕ → ℕ → Prop} (r : ChoraRel3.{u} R) (kc : ℕ)
    (kind code arity G : ChoraTerm) :
    (origSyntaxIdx3BodyF.{u} r kc kind code arity G).len ≤
      (constNatF kc kind).len + (constNatF 0 arity).len +
        (stdNatF code).len +
        (stdNatF (var 1)).len + (stdNatF (var 0)).len +
        (origSyntaxIdx3TailF.{u} r (var 1) (var 0) (liftTerm 2 code) (liftTerm 2 G)).len + 20 := by
  unfold origSyntaxIdx3BodyF
  simp only [existsF_len, andF_len]
  omega

/-- Body of the empty term-list constructor. -/
noncomputable def origSyntaxNilBodyF (kind code arity _G : ChoraTerm) : ChoraFormula :=
  andF (constNatF 1 kind) (andF (constNatF 0 arity) (constNatF 0 code))

theorem origSyntaxNilBodyF_wellScoped {d : ℕ} {kind code arity G : ChoraTerm}
    (hk : WellScopedChoraTerm d kind = true) (hc : WellScopedChoraTerm d code = true)
    (ha : WellScopedChoraTerm d arity = true) :
    WellScopedChora d 0 (origSyntaxNilBodyF kind code arity G) = true := by
  unfold origSyntaxNilBodyF
  apply andF_wellScoped
  · exact constNatF_wellScoped 1 hk
  apply andF_wellScoped
  · exact constNatF_wellScoped 0 ha
  · exact constNatF_wellScoped 0 hc

theorem origSyntaxNilBodyF_noTr (kind code arity G : ChoraTerm) :
    noTr (origSyntaxNilBodyF kind code arity G) = true := by
  unfold origSyntaxNilBodyF
  simp [andF, noTr, constNatF_noTr]

theorem origSyntaxNilBodyF_len_le (kind code arity G : ChoraTerm) :
    (origSyntaxNilBodyF kind code arity G).len ≤
      (constNatF 1 kind).len + (constNatF 0 arity).len + (constNatF 0 code).len + 10 := by
  unfold origSyntaxNilBodyF
  simp only [andF_len]
  omega

/-- Body of the cons term-list constructor. -/
noncomputable def origSyntaxConsBodyF.{u} (kind code arity G : ChoraTerm) : ChoraFormula :=
  andF (constNatF 1 kind)
    (andF (stdNatF code)
      (andF (stdNatF arity)
        (existsF (existsF (andF (stdNatF (var 1)) (andF (stdNatF (var 0))
          (andF (origSyntaxSymAtF.{u} origSymLpR (var 1))
            (andF (origSyntaxTermChildF (var 0) (liftTerm 2 G))
              (origSyntaxConsTailF.{u} (var 1) (var 0) (liftTerm 2 code)
                (liftTerm 2 arity) (liftTerm 2 G))))))))))

theorem origSyntaxConsBodyF_wellScoped {d : ℕ} {kind code arity G : ChoraTerm}
    (hk : WellScopedChoraTerm d kind = true) (hc : WellScopedChoraTerm d code = true)
    (ha : WellScopedChoraTerm d arity = true) (hG : WellScopedChoraTerm d G = true) :
    WellScopedChora d 0 (origSyntaxConsBodyF.{u} kind code arity G) = true := by
  unfold origSyntaxConsBodyF
  apply andF_wellScoped
  · exact constNatF_wellScoped 1 hk
  apply andF_wellScoped
  · exact stdNatF_wellScoped hc
  apply andF_wellScoped
  · exact stdNatF_wellScoped ha
  · apply existsF_wellScoped; apply existsF_wellScoped
    apply andF_wellScoped
    · exact stdNatF_wellScoped (wellScoped_var (d := d + 2) (k := 1) (by omega))
    apply andF_wellScoped
    · exact stdNatF_wellScoped (wellScoped_var (d := d + 2) (by omega))
    apply andF_wellScoped
    · exact origSyntaxSymAtF_wellScoped origSymLpR
        (wellScoped_var (d := d + 2) (k := 1) (by omega))
    apply andF_wellScoped
    · exact origSyntaxTermChildF_wellScoped (wellScoped_var (d := d + 2) (by omega))
        (wellScoped_liftTerm 2 hG)
    · exact origSyntaxConsTailF_wellScoped
        (wellScoped_var (d := d + 2) (k := 1) (by omega))
        (wellScoped_var (d := d + 2) (by omega))
        (wellScoped_liftTerm 2 hc) (wellScoped_liftTerm 2 ha) (wellScoped_liftTerm 2 hG)

theorem origSyntaxConsBodyF_noTr (kind code arity G : ChoraTerm) :
    noTr (origSyntaxConsBodyF.{u} kind code arity G) = true := by
  unfold origSyntaxConsBodyF
  simp [andF, existsF, noTr, constNatF_noTr, stdNatF_noTr, origSyntaxSymAtF_noTr,
    origSyntaxTermChildF_noTr, origSyntaxConsTailF_noTr]

theorem origSyntaxConsBodyF_len_le (kind code arity G : ChoraTerm) :
    (origSyntaxConsBodyF.{u} kind code arity G).len ≤
      (constNatF 1 kind).len + (stdNatF (var 1)).len + (stdNatF (var 0)).len +
      (stdNatF code).len + (stdNatF arity).len +
      (origSyntaxSymAtF.{u} origSymLpR (var 1)).len +
      (origSyntaxTermChildF (var 0) (liftTerm 2 G)).len +
      (origSyntaxConsTailF.{u} (var 1) (var 0) (liftTerm 2 code)
        (liftTerm 2 arity) (liftTerm 2 G)).len + 20 := by
  unfold origSyntaxConsBodyF
  simp only [existsF_len, andF_len]
  omega

/-- Body of the falsum constructor. -/
noncomputable def origSyntaxBotBodyF.{u} (kind code arity _G : ChoraTerm) : ChoraFormula :=
  andF (constNatF 2 kind) (andF (constNatF 0 arity)
    (andF (stdNatF code) (origSyntaxSymAtF.{u} origSymBotR code)))

theorem origSyntaxBotBodyF_wellScoped {d : ℕ} {kind code arity G : ChoraTerm}
    (hk : WellScopedChoraTerm d kind = true) (hc : WellScopedChoraTerm d code = true)
    (ha : WellScopedChoraTerm d arity = true) :
    WellScopedChora d 0 (origSyntaxBotBodyF.{u} kind code arity G) = true := by
  unfold origSyntaxBotBodyF
  apply andF_wellScoped
  · exact constNatF_wellScoped 2 hk
  apply andF_wellScoped
  · exact constNatF_wellScoped 0 ha
  apply andF_wellScoped
  · exact stdNatF_wellScoped hc
  · exact origSyntaxSymAtF_wellScoped origSymBotR hc

theorem origSyntaxBotBodyF_noTr (kind code arity G : ChoraTerm) :
    noTr (origSyntaxBotBodyF.{u} kind code arity G) = true := by
  unfold origSyntaxBotBodyF
  simp [andF, noTr, constNatF_noTr, stdNatF_noTr, origSyntaxSymAtF_noTr]

theorem origSyntaxBotBodyF_len_le (kind code arity G : ChoraTerm) :
    (origSyntaxBotBodyF.{u} kind code arity G).len ≤
      (constNatF 2 kind).len + (constNatF 0 arity).len +
        (stdNatF code).len + (origSyntaxSymAtF.{u} origSymBotR code).len + 10 := by
  unfold origSyntaxBotBodyF
  simp only [andF_len]
  omega

/-- Body of a binary formula constructor (`mem`, `imp`). -/
noncomputable def origSyntaxBinBodyF.{u} {R : ℕ → Prop} (mid : ChoraRel1.{u} R)
    (child : ChoraTerm → ChoraTerm → ChoraFormula) (kind code arity G : ChoraTerm) :
    ChoraFormula :=
  andF (constNatF 2 kind) (andF (constNatF 0 arity)
    (andF (stdNatF code)
      (existsF (existsF (andF (stdNatF (var 1)) (andF (stdNatF (var 0))
        (andF (origSyntaxSymAtF.{u} origSymLpR (var 1))
          (andF (child (var 0) (liftTerm 2 G))
            (origSyntaxBinTailF.{u} mid child (var 1) (var 0) (liftTerm 2 code)
              (liftTerm 2 G))))))))))

theorem origSyntaxBinBodyF_wellScoped {d : ℕ} {R : ℕ → Prop} (mid : ChoraRel1.{u} R)
    (child : ChoraTerm → ChoraTerm → ChoraFormula) {kind code arity G : ChoraTerm}
    (hk : WellScopedChoraTerm d kind = true) (hc : WellScopedChoraTerm d code = true)
    (ha : WellScopedChoraTerm d arity = true) (hG : WellScopedChoraTerm d G = true)
    (hchild : ∀ {e : ℕ} {t g : ChoraTerm}, WellScopedChoraTerm e t = true →
      WellScopedChoraTerm e g = true → WellScopedChora e 0 (child t g) = true) :
    WellScopedChora d 0 (origSyntaxBinBodyF.{u} mid child kind code arity G) = true := by
  unfold origSyntaxBinBodyF
  apply andF_wellScoped
  · exact constNatF_wellScoped 2 hk
  apply andF_wellScoped
  · exact constNatF_wellScoped 0 ha
  apply andF_wellScoped
  · exact stdNatF_wellScoped hc
  · apply existsF_wellScoped; apply existsF_wellScoped
    apply andF_wellScoped
    · exact stdNatF_wellScoped (wellScoped_var (d := d + 2) (k := 1) (by omega))
    apply andF_wellScoped
    · exact stdNatF_wellScoped (wellScoped_var (d := d + 2) (by omega))
    apply andF_wellScoped
    · exact origSyntaxSymAtF_wellScoped origSymLpR
        (wellScoped_var (d := d + 2) (k := 1) (by omega))
    apply andF_wellScoped
    · exact hchild (wellScoped_var (d := d + 2) (by omega)) (wellScoped_liftTerm 2 hG)
    · exact origSyntaxBinTailF_wellScoped mid child
        (wellScoped_var (d := d + 2) (k := 1) (by omega))
        (wellScoped_var (d := d + 2) (by omega))
        (wellScoped_liftTerm 2 hc) (wellScoped_liftTerm 2 hG) hchild

theorem origSyntaxBinBodyF_noTr {R : ℕ → Prop} (mid : ChoraRel1.{u} R)
    (child : ChoraTerm → ChoraTerm → ChoraFormula) (kind code arity G : ChoraTerm)
    (hchild : ∀ t g : ChoraTerm, noTr (child t g) = true) :
    noTr (origSyntaxBinBodyF.{u} mid child kind code arity G) = true := by
  unfold origSyntaxBinBodyF
  simp [andF, existsF, noTr, constNatF_noTr, stdNatF_noTr, origSyntaxSymAtF_noTr, hchild,
    origSyntaxBinTailF_noTr mid child _ _ _ _ hchild]

theorem origSyntaxBinBodyF_len_le {R : ℕ → Prop} (mid : ChoraRel1.{u} R)
    (child : ChoraTerm → ChoraTerm → ChoraFormula) (kind code arity G : ChoraTerm) :
    (origSyntaxBinBodyF.{u} mid child kind code arity G).len ≤
      (constNatF 2 kind).len + (constNatF 0 arity).len +
      (stdNatF code).len + (stdNatF (var 1)).len + (stdNatF (var 0)).len +
      (origSyntaxSymAtF.{u} origSymLpR (var 1)).len +
      (child (var 0) (liftTerm 2 G)).len +
      (origSyntaxBinTailF.{u} mid child (var 1) (var 0) (liftTerm 2 code)
        (liftTerm 2 G)).len + 20 := by
  unfold origSyntaxBinBodyF
  simp only [existsF_len, andF_len]
  omega

/-- Body of an unparenthesised infix formula constructor (`mem`). -/
noncomputable def origSyntaxInfixBodyF.{u} {R : ℕ → Prop} (mid : ChoraRel1.{u} R)
    (child : ChoraTerm → ChoraTerm → ChoraFormula) (kind code arity G : ChoraTerm) :
    ChoraFormula :=
  andF (constNatF 2 kind) (andF (constNatF 0 arity)
    (andF (stdNatF code)
      (existsF (andF (stdNatF (var 0))
        (andF (child (var 0) (liftTerm 1 G))
          (origSyntaxInfixTailF.{u} mid child (var 0) (liftTerm 1 code)
            (liftTerm 1 G)))))))

theorem origSyntaxInfixBodyF_wellScoped {d : ℕ} {R : ℕ → Prop} (mid : ChoraRel1.{u} R)
    (child : ChoraTerm → ChoraTerm → ChoraFormula) {kind code arity G : ChoraTerm}
    (hk : WellScopedChoraTerm d kind = true) (hc : WellScopedChoraTerm d code = true)
    (ha : WellScopedChoraTerm d arity = true) (hG : WellScopedChoraTerm d G = true)
    (hchild : ∀ {e : ℕ} {t g : ChoraTerm}, WellScopedChoraTerm e t = true →
      WellScopedChoraTerm e g = true → WellScopedChora e 0 (child t g) = true) :
    WellScopedChora d 0 (origSyntaxInfixBodyF.{u} mid child kind code arity G) = true := by
  unfold origSyntaxInfixBodyF
  apply andF_wellScoped
  · exact constNatF_wellScoped 2 hk
  apply andF_wellScoped
  · exact constNatF_wellScoped 0 ha
  apply andF_wellScoped
  · exact stdNatF_wellScoped hc
  · apply existsF_wellScoped
    apply andF_wellScoped
    · exact stdNatF_wellScoped (wellScoped_var (d := d + 1) (by omega))
    apply andF_wellScoped
    · exact hchild (wellScoped_var (d := d + 1) (by omega)) (wellScoped_liftTerm 1 hG)
    · exact origSyntaxInfixTailF_wellScoped mid child
        (wellScoped_var (d := d + 1) (by omega))
        (wellScoped_liftTerm 1 hc) (wellScoped_liftTerm 1 hG) hchild

theorem origSyntaxInfixBodyF_noTr {R : ℕ → Prop} (mid : ChoraRel1.{u} R)
    (child : ChoraTerm → ChoraTerm → ChoraFormula) (kind code arity G : ChoraTerm)
    (hchild : ∀ t g : ChoraTerm, noTr (child t g) = true) :
    noTr (origSyntaxInfixBodyF.{u} mid child kind code arity G) = true := by
  unfold origSyntaxInfixBodyF
  simp [andF, existsF, noTr, constNatF_noTr, stdNatF_noTr, hchild,
    origSyntaxInfixTailF_noTr mid child _ _ _ hchild]

theorem origSyntaxInfixBodyF_len_le {R : ℕ → Prop} (mid : ChoraRel1.{u} R)
    (child : ChoraTerm → ChoraTerm → ChoraFormula) (kind code arity G : ChoraTerm) :
    (origSyntaxInfixBodyF.{u} mid child kind code arity G).len ≤
      (constNatF 2 kind).len + (constNatF 0 arity).len +
      (stdNatF code).len + (stdNatF (var 0)).len +
      (child (var 0) (liftTerm 1 G)).len +
      (origSyntaxInfixTailF.{u} mid child (var 0) (liftTerm 1 code)
        (liftTerm 1 G)).len + 20 := by
  unfold origSyntaxInfixBodyF
  simp only [existsF_len, andF_len]
  omega

/-- Body of the existential-formula constructor. -/
noncomputable def origSyntaxExBodyF.{u} (kind code arity G : ChoraTerm) : ChoraFormula :=
  andF (constNatF 2 kind) (andF (constNatF 0 arity)
    (andF (stdNatF code)
      (existsF (existsF (andF (stdNatF (var 1)) (andF (stdNatF (var 0))
        (andF (origSyntaxSymAtF.{u} origSymExR (var 1))
          (andF (origSyntaxAnyVarF.{u} (var 0))
            (origSyntaxExTailF.{u} (var 1) (var 0) (liftTerm 2 code)
              (liftTerm 2 G))))))))))

theorem origSyntaxExBodyF_wellScoped {d : ℕ} {kind code arity G : ChoraTerm}
    (hk : WellScopedChoraTerm d kind = true) (hc : WellScopedChoraTerm d code = true)
    (ha : WellScopedChoraTerm d arity = true) (hG : WellScopedChoraTerm d G = true) :
    WellScopedChora d 0 (origSyntaxExBodyF.{u} kind code arity G) = true := by
  unfold origSyntaxExBodyF
  apply andF_wellScoped
  · exact constNatF_wellScoped 2 hk
  apply andF_wellScoped
  · exact constNatF_wellScoped 0 ha
  apply andF_wellScoped
  · exact stdNatF_wellScoped hc
  · apply existsF_wellScoped; apply existsF_wellScoped
    apply andF_wellScoped
    · exact stdNatF_wellScoped (wellScoped_var (d := d + 2) (k := 1) (by omega))
    apply andF_wellScoped
    · exact stdNatF_wellScoped (wellScoped_var (d := d + 2) (by omega))
    apply andF_wellScoped
    · exact origSyntaxSymAtF_wellScoped origSymExR
        (wellScoped_var (d := d + 2) (k := 1) (by omega))
    apply andF_wellScoped
    · exact origSyntaxAnyVarF_wellScoped (wellScoped_var (d := d + 2) (by omega))
    · exact origSyntaxExTailF_wellScoped
        (wellScoped_var (d := d + 2) (k := 1) (by omega))
        (wellScoped_var (d := d + 2) (by omega))
        (wellScoped_liftTerm 2 hc) (wellScoped_liftTerm 2 hG)

theorem origSyntaxExBodyF_noTr (kind code arity G : ChoraTerm) :
    noTr (origSyntaxExBodyF.{u} kind code arity G) = true := by
  unfold origSyntaxExBodyF
  simp [andF, existsF, noTr, constNatF_noTr, stdNatF_noTr, origSyntaxSymAtF_noTr,
    origSyntaxAnyVarF_noTr, origSyntaxExTailF_noTr]

theorem origSyntaxExBodyF_len_le (kind code arity G : ChoraTerm) :
    (origSyntaxExBodyF.{u} kind code arity G).len ≤
      (constNatF 2 kind).len + (constNatF 0 arity).len +
      (stdNatF code).len + (stdNatF (var 1)).len + (stdNatF (var 0)).len +
      (origSyntaxSymAtF.{u} origSymExR (var 1)).len +
      (origSyntaxAnyVarF.{u} (var 0)).len +
      (origSyntaxExTailF.{u} (var 1) (var 0) (liftTerm 2 code)
        (liftTerm 2 G)).len + 20 := by
  unfold origSyntaxExBodyF
  simp only [existsF_len, andF_len]
  omega

/-- Inner quantifier block of a constructor rule. -/
noncomputable def origSyntaxRuleCKF
    (B : ChoraTerm → ChoraTerm → ChoraTerm → ChoraTerm → ChoraFormula)
    (kind G : ChoraTerm) : ChoraFormula :=
  forallF (forallF (impF (B (liftTerm 2 kind) (var 1) (var 0) (liftTerm 2 G))
    (origSyntaxMemF (liftTerm 2 kind) (var 1) (var 0) (liftTerm 2 G))))

theorem origSyntaxRuleCKF_wellScoped {d : ℕ}
    (B : ChoraTerm → ChoraTerm → ChoraTerm → ChoraTerm → ChoraFormula)
    {kind G : ChoraTerm} (hk : WellScopedChoraTerm d kind = true)
    (hG : WellScopedChoraTerm d G = true)
    (hB : ∀ {e : ℕ} {k c a g : ChoraTerm}, WellScopedChoraTerm e k = true →
      WellScopedChoraTerm e c = true → WellScopedChoraTerm e a = true →
      WellScopedChoraTerm e g = true → WellScopedChora e 0 (B k c a g) = true) :
    WellScopedChora d 0 (origSyntaxRuleCKF B kind G) = true := by
  unfold origSyntaxRuleCKF
  apply forallF_wellScoped; apply forallF_wellScoped; apply impF_wellScoped
  · exact hB (wellScoped_liftTerm 2 hk) (wellScoped_var (d := d + 2) (k := 1) (by omega))
      (wellScoped_var (d := d + 2) (by omega)) (wellScoped_liftTerm 2 hG)
  · exact origSyntaxMemF_wellScoped (wellScoped_liftTerm 2 hk)
      (wellScoped_var (d := d + 2) (k := 1) (by omega))
      (wellScoped_var (d := d + 2) (by omega)) (wellScoped_liftTerm 2 hG)

theorem origSyntaxRuleCKF_noTr
    (B : ChoraTerm → ChoraTerm → ChoraTerm → ChoraTerm → ChoraFormula)
    (kind G : ChoraTerm)
    (hB : ∀ k c a g : ChoraTerm, noTr (B k c a g) = true) :
    noTr (origSyntaxRuleCKF B kind G) = true := by
  unfold origSyntaxRuleCKF
  simp [forallF, impF, noTr, origSyntaxMemF_noTr, hB]

theorem origSyntaxRuleCKF_len_le
    (B : ChoraTerm → ChoraTerm → ChoraTerm → ChoraTerm → ChoraFormula)
    (kind G : ChoraTerm) :
    (origSyntaxRuleCKF B kind G).len ≤
      (B (liftTerm 2 kind) (var 1) (var 0) (liftTerm 2 G)).len +
      (origSyntaxMemF (liftTerm 2 kind) (var 1) (var 0) (liftTerm 2 G)).len + 20 := by
  unfold origSyntaxRuleCKF
  simp only [forallF_len, impF_len]
  omega

/-- A constructor rule: universally quantified kind, code and arity. -/
noncomputable def origSyntaxRuleF
    (B : ChoraTerm → ChoraTerm → ChoraTerm → ChoraTerm → ChoraFormula)
    (G : ChoraTerm) : ChoraFormula :=
  forallF (origSyntaxRuleCKF B (var 0) (liftTerm 1 G))

theorem origSyntaxRuleF_wellScoped {d : ℕ}
    (B : ChoraTerm → ChoraTerm → ChoraTerm → ChoraTerm → ChoraFormula)
    {G : ChoraTerm} (hG : WellScopedChoraTerm d G = true)
    (hB : ∀ {e : ℕ} {k c a g : ChoraTerm}, WellScopedChoraTerm e k = true →
      WellScopedChoraTerm e c = true → WellScopedChoraTerm e a = true →
      WellScopedChoraTerm e g = true → WellScopedChora e 0 (B k c a g) = true) :
    WellScopedChora d 0 (origSyntaxRuleF B G) = true := by
  unfold origSyntaxRuleF
  apply forallF_wellScoped
  exact origSyntaxRuleCKF_wellScoped B (wellScoped_var (d := d + 1) (by omega))
    (wellScoped_liftTerm 1 hG) hB

theorem origSyntaxRuleF_noTr
    (B : ChoraTerm → ChoraTerm → ChoraTerm → ChoraTerm → ChoraFormula)
    (G : ChoraTerm)
    (hB : ∀ k c a g : ChoraTerm, noTr (B k c a g) = true) :
    noTr (origSyntaxRuleF B G) = true := by
  unfold origSyntaxRuleF
  apply forallF_noTr
  exact origSyntaxRuleCKF_noTr B _ _ hB

theorem origSyntaxRuleF_len_le
    (B : ChoraTerm → ChoraTerm → ChoraTerm → ChoraTerm → ChoraFormula)
    (G : ChoraTerm) :
    (origSyntaxRuleF B G).len ≤
      (origSyntaxRuleCKF B (var 0) (liftTerm 1 G)).len + 10 := by
  unfold origSyntaxRuleF
  simp only [forallF_len]
  omega
