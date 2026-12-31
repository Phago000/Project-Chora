/-
Copyright (c) 2026 Project Chora. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Project Chora
-/
module

public import Chora.OrigSyntaxDefsAuxF

/-!
# Existential tails of the original-syntax closure rules

These formulas introduce the remaining code witnesses of a constructor rule
after its leading symbol codes have been fixed.  Each definition has at most
two `existsF` constructors.
-/
set_option linter.style.longLine false
set_option linter.unusedSimpArgs false
set_option linter.style.multiGoal false
set_option linter.style.numericProjections false
set_option linter.longDeclaration false
@[expose] public section

/-- Tail of a `univ` / `theta` / `neg` token pattern. -/
noncomputable def origSyntaxWrapTailF.{u}
    (child : ChoraTerm → ChoraTerm → ChoraFormula) (u l c G : ChoraTerm) : ChoraFormula :=
  existsF (existsF (andF (stdNatF (var 1)) (andF (stdNatF (var 0))
    (andF (child (var 1) (liftTerm 2 G))
      (andF (origSyntaxSymAtF.{u} origSymRpR (var 0))
        (origSeqConcat4F.{u} (liftTerm 2 u) (liftTerm 2 l) (var 1) (var 0)
          (liftTerm 2 c)))))))

theorem origSyntaxWrapTailF_wellScoped {d : ℕ}
    (child : ChoraTerm → ChoraTerm → ChoraFormula) {u l c G : ChoraTerm}
    (hu : WellScopedChoraTerm d u = true) (hl : WellScopedChoraTerm d l = true)
    (hc : WellScopedChoraTerm d c = true) (hG : WellScopedChoraTerm d G = true)
    (hchild : ∀ {e : ℕ} {t g : ChoraTerm}, WellScopedChoraTerm e t = true →
      WellScopedChoraTerm e g = true → WellScopedChora e 0 (child t g) = true) :
    WellScopedChora d 0 (origSyntaxWrapTailF.{u} child u l c G) = true := by
  unfold origSyntaxWrapTailF
  apply existsF_wellScoped; apply existsF_wellScoped
  apply andF_wellScoped
  · exact stdNatF_wellScoped (wellScoped_var (d := d + 2) (k := 1) (by omega))
  apply andF_wellScoped
  · exact stdNatF_wellScoped (wellScoped_var (d := d + 2) (by omega))
  apply andF_wellScoped
  · exact hchild (wellScoped_var (d := d + 2) (k := 1) (by omega))
      (wellScoped_liftTerm 2 hG)
  apply andF_wellScoped
  · exact origSyntaxSymAtF_wellScoped origSymRpR
      (wellScoped_var (d := d + 2) (by omega))
  · exact origSeqConcat4F_wellScoped (wellScoped_liftTerm 2 hu) (wellScoped_liftTerm 2 hl)
      (wellScoped_var (d := d + 2) (k := 1) (by omega))
      (wellScoped_var (d := d + 2) (by omega)) (wellScoped_liftTerm 2 hc)

theorem origSyntaxWrapTailF_noTr (child : ChoraTerm → ChoraTerm → ChoraFormula)
    (u l c G : ChoraTerm)
    (hchild : ∀ t g : ChoraTerm, noTr (child t g) = true) :
    noTr (origSyntaxWrapTailF.{u} child u l c G) = true := by
  unfold origSyntaxWrapTailF
  apply existsF_noTr; apply existsF_noTr
  apply andF_noTr
  · exact stdNatF_noTr (var 1)
  apply andF_noTr
  · exact stdNatF_noTr (var 0)
  apply andF_noTr
  · exact hchild _ _
  apply andF_noTr
  · exact origSyntaxSymAtF_noTr origSymRpR _
  · exact origSeqConcat4F_noTr _ _ _ _ _

theorem origSyntaxWrapTailF_len_le (child : ChoraTerm → ChoraTerm → ChoraFormula)
    (u l c G : ChoraTerm) :
    (origSyntaxWrapTailF.{u} child u l c G).len ≤
      (stdNatF (var 1)).len + (stdNatF (var 0)).len +
      (child (var 1) (liftTerm 2 G)).len +
      (origSyntaxSymAtF.{u} origSymRpR (var 0)).len +
      (origSeqConcat4F.{u} (liftTerm 2 u) (liftTerm 2 l) (var 1) (var 0)
        (liftTerm 2 c)).len + 20 := by
  unfold origSyntaxWrapTailF
  simp only [existsF_len, andF_len]
  omega

/-- Tail of an indexed-symbol rule (`func`, `rel`). -/
noncomputable def origSyntaxIdx3TailF.{u} {R : ℕ → ℕ → ℕ → Prop}
    (r : ChoraRel3.{u} R) (i ℓ code G : ChoraTerm) : ChoraFormula :=
  existsF (existsF (andF (stdNatF (var 1)) (andF (stdNatF (var 0))
    (andF (origSyntaxSymIdx2F.{u} r (liftTerm 2 i) (liftTerm 2 ℓ) (var 1))
      (andF (origSyntaxListChildF (var 0) (liftTerm 2 ℓ) (liftTerm 2 G))
        (origSeqConcatF.{u} (var 1) (var 0) (liftTerm 2 code)))))))

theorem origSyntaxIdx3TailF_wellScoped {d : ℕ} {R : ℕ → ℕ → ℕ → Prop}
    (r : ChoraRel3.{u} R) {i ℓ code G : ChoraTerm}
    (hi : WellScopedChoraTerm d i = true) (hl : WellScopedChoraTerm d ℓ = true)
    (hc : WellScopedChoraTerm d code = true) (hG : WellScopedChoraTerm d G = true) :
    WellScopedChora d 0 (origSyntaxIdx3TailF.{u} r i ℓ code G) = true := by
  unfold origSyntaxIdx3TailF
  apply existsF_wellScoped; apply existsF_wellScoped
  apply andF_wellScoped
  · exact stdNatF_wellScoped (wellScoped_var (d := d + 2) (k := 1) (by omega))
  apply andF_wellScoped
  · exact stdNatF_wellScoped (wellScoped_var (d := d + 2) (by omega))
  apply andF_wellScoped
  · exact origSyntaxSymIdx2F_wellScoped r (wellScoped_liftTerm 2 hi)
      (wellScoped_liftTerm 2 hl) (wellScoped_var (d := d + 2) (k := 1) (by omega))
  apply andF_wellScoped
  · exact origSyntaxListChildF_wellScoped (wellScoped_var (d := d + 2) (by omega))
      (wellScoped_liftTerm 2 hl) (wellScoped_liftTerm 2 hG)
  · exact origSeqConcatF_wellScoped (wellScoped_var (d := d + 2) (k := 1) (by omega))
      (wellScoped_var (d := d + 2) (by omega)) (wellScoped_liftTerm 2 hc)

theorem origSyntaxIdx3TailF_noTr {R : ℕ → ℕ → ℕ → Prop} (r : ChoraRel3.{u} R)
    (i ℓ code G : ChoraTerm) :
    noTr (origSyntaxIdx3TailF.{u} r i ℓ code G) = true := by
  unfold origSyntaxIdx3TailF
  apply existsF_noTr; apply existsF_noTr
  apply andF_noTr
  · exact stdNatF_noTr (var 1)
  apply andF_noTr
  · exact stdNatF_noTr (var 0)
  apply andF_noTr
  · exact origSyntaxSymIdx2F_noTr r _ _ _
  apply andF_noTr
  · exact origSyntaxListChildF_noTr _ _ _
  · exact origSeqConcatF_noTr _ _ _

theorem origSyntaxIdx3TailF_len_le {R : ℕ → ℕ → ℕ → Prop} (r : ChoraRel3.{u} R)
    (i ℓ code G : ChoraTerm) :
    (origSyntaxIdx3TailF.{u} r i ℓ code G).len ≤
      (stdNatF (var 1)).len + (stdNatF (var 0)).len +
      (origSyntaxSymIdx2F.{u} r (liftTerm 2 i) (liftTerm 2 ℓ) (var 1)).len +
      (origSyntaxListChildF (var 0) (liftTerm 2 ℓ) (liftTerm 2 G)).len +
      (origSeqConcatF.{u} (var 1) (var 0) (liftTerm 2 code)).len + 20 := by
  unfold origSyntaxIdx3TailF
  simp only [existsF_len, andF_len]
  omega

/-- Tail of a binary formula rule (`mem`, `imp`), inner part. -/
noncomputable def origSyntaxBinTail2F.{u} (l t1 m t2 code : ChoraTerm) : ChoraFormula :=
  existsF (andF (stdNatF (var 0))
    (andF (origSyntaxSymAtF.{u} origSymRpR (var 0))
      (origSyntaxCat5F.{u} (liftTerm 1 l) (liftTerm 1 t1) (liftTerm 1 m)
        (liftTerm 1 t2) (var 0) (liftTerm 1 code))))

theorem origSyntaxBinTail2F_wellScoped {d : ℕ} {l t1 m t2 code : ChoraTerm}
    (hl : WellScopedChoraTerm d l = true) (ht1 : WellScopedChoraTerm d t1 = true)
    (hm : WellScopedChoraTerm d m = true) (ht2 : WellScopedChoraTerm d t2 = true)
    (hc : WellScopedChoraTerm d code = true) :
    WellScopedChora d 0 (origSyntaxBinTail2F.{u} l t1 m t2 code) = true := by
  unfold origSyntaxBinTail2F
  apply existsF_wellScoped
  apply andF_wellScoped
  · exact stdNatF_wellScoped (wellScoped_var (d := d + 1) (by omega))
  apply andF_wellScoped
  · exact origSyntaxSymAtF_wellScoped origSymRpR (wellScoped_var (d := d + 1) (by omega))
  · exact origSyntaxCat5F_wellScoped (wellScoped_liftTerm 1 hl) (wellScoped_liftTerm 1 ht1)
      (wellScoped_liftTerm 1 hm) (wellScoped_liftTerm 1 ht2)
      (wellScoped_var (d := d + 1) (by omega)) (wellScoped_liftTerm 1 hc)

theorem origSyntaxBinTail2F_noTr (l t1 m t2 code : ChoraTerm) :
    noTr (origSyntaxBinTail2F.{u} l t1 m t2 code) = true := by
  unfold origSyntaxBinTail2F
  apply existsF_noTr; apply andF_noTr
  · exact stdNatF_noTr (var 0)
  apply andF_noTr
  · exact origSyntaxSymAtF_noTr origSymRpR _
  · exact origSyntaxCat5F_noTr _ _ _ _ _ _

theorem origSyntaxBinTail2F_len_le (l t1 m t2 code : ChoraTerm) :
    (origSyntaxBinTail2F.{u} l t1 m t2 code).len ≤
      (stdNatF (var 0)).len + (origSyntaxSymAtF.{u} origSymRpR (var 0)).len +
      (origSyntaxCat5F.{u} (liftTerm 1 l) (liftTerm 1 t1) (liftTerm 1 m)
        (liftTerm 1 t2) (var 0) (liftTerm 1 code)).len + 10 := by
  unfold origSyntaxBinTail2F
  simp only [existsF_len, andF_len]
  omega

/-- Tail of a binary formula rule, after the middle symbol and second child. -/
noncomputable def origSyntaxBinTailF.{u} {R : ℕ → Prop} (mid : ChoraRel1.{u} R)
    (child : ChoraTerm → ChoraTerm → ChoraFormula) (l t1 code G : ChoraTerm) : ChoraFormula :=
  existsF (existsF (andF (stdNatF (var 1)) (andF (stdNatF (var 0))
    (andF (origSyntaxSymAtF.{u} mid (var 1))
      (andF (child (var 0) (liftTerm 2 G))
        (origSyntaxBinTail2F.{u} (liftTerm 2 l) (liftTerm 2 t1) (var 1) (var 0)
          (liftTerm 2 code)))))))

theorem origSyntaxBinTailF_wellScoped {d : ℕ} {R : ℕ → Prop} (mid : ChoraRel1.{u} R)
    (child : ChoraTerm → ChoraTerm → ChoraFormula) {l t1 code G : ChoraTerm}
    (hl : WellScopedChoraTerm d l = true) (ht1 : WellScopedChoraTerm d t1 = true)
    (hc : WellScopedChoraTerm d code = true) (hG : WellScopedChoraTerm d G = true)
    (hchild : ∀ {e : ℕ} {t g : ChoraTerm}, WellScopedChoraTerm e t = true →
      WellScopedChoraTerm e g = true → WellScopedChora e 0 (child t g) = true) :
    WellScopedChora d 0 (origSyntaxBinTailF.{u} mid child l t1 code G) = true := by
  unfold origSyntaxBinTailF
  apply existsF_wellScoped; apply existsF_wellScoped
  apply andF_wellScoped
  · exact stdNatF_wellScoped (wellScoped_var (d := d + 2) (k := 1) (by omega))
  apply andF_wellScoped
  · exact stdNatF_wellScoped (wellScoped_var (d := d + 2) (by omega))
  apply andF_wellScoped
  · exact origSyntaxSymAtF_wellScoped mid (wellScoped_var (d := d + 2) (k := 1) (by omega))
  apply andF_wellScoped
  · exact hchild (wellScoped_var (d := d + 2) (by omega)) (wellScoped_liftTerm 2 hG)
  · exact origSyntaxBinTail2F_wellScoped (wellScoped_liftTerm 2 hl) (wellScoped_liftTerm 2 ht1)
      (wellScoped_var (d := d + 2) (k := 1) (by omega))
      (wellScoped_var (d := d + 2) (by omega)) (wellScoped_liftTerm 2 hc)

theorem origSyntaxBinTailF_noTr {R : ℕ → Prop} (mid : ChoraRel1.{u} R)
    (child : ChoraTerm → ChoraTerm → ChoraFormula) (l t1 code G : ChoraTerm)
    (hchild : ∀ t g : ChoraTerm, noTr (child t g) = true) :
    noTr (origSyntaxBinTailF.{u} mid child l t1 code G) = true := by
  unfold origSyntaxBinTailF
  apply existsF_noTr; apply existsF_noTr
  apply andF_noTr
  · exact stdNatF_noTr (var 1)
  apply andF_noTr
  · exact stdNatF_noTr (var 0)
  apply andF_noTr
  · exact origSyntaxSymAtF_noTr mid _
  apply andF_noTr
  · exact hchild _ _
  · exact origSyntaxBinTail2F_noTr _ _ _ _ _

theorem origSyntaxBinTailF_len_le {R : ℕ → Prop} (mid : ChoraRel1.{u} R)
    (child : ChoraTerm → ChoraTerm → ChoraFormula) (l t1 code G : ChoraTerm) :
    (origSyntaxBinTailF.{u} mid child l t1 code G).len ≤
      (stdNatF (var 1)).len + (stdNatF (var 0)).len +
      (origSyntaxSymAtF.{u} mid (var 1)).len +
      (child (var 0) (liftTerm 2 G)).len +
      (origSyntaxBinTail2F.{u} (liftTerm 2 l) (liftTerm 2 t1) (var 1) (var 0)
        (liftTerm 2 code)).len + 20 := by
  unfold origSyntaxBinTailF
  simp only [existsF_len, andF_len]
  omega

/-- Tail of an unparenthesised infix formula rule (`mem`), after the first child. -/
noncomputable def origSyntaxInfixTailF.{u} {R : ℕ → Prop} (mid : ChoraRel1.{u} R)
    (child : ChoraTerm → ChoraTerm → ChoraFormula) (t1 code G : ChoraTerm) : ChoraFormula :=
  existsF (existsF (andF (stdNatF (var 1)) (andF (stdNatF (var 0))
    (andF (origSyntaxSymAtF.{u} mid (var 1))
      (andF (child (var 0) (liftTerm 2 G))
        (origSeqConcat3F.{u} (liftTerm 2 t1) (var 1) (var 0)
          (liftTerm 2 code)))))))

theorem origSyntaxInfixTailF_wellScoped {d : ℕ} {R : ℕ → Prop} (mid : ChoraRel1.{u} R)
    (child : ChoraTerm → ChoraTerm → ChoraFormula) {t1 code G : ChoraTerm}
    (ht1 : WellScopedChoraTerm d t1 = true)
    (hc : WellScopedChoraTerm d code = true) (hG : WellScopedChoraTerm d G = true)
    (hchild : ∀ {e : ℕ} {t g : ChoraTerm}, WellScopedChoraTerm e t = true →
      WellScopedChoraTerm e g = true → WellScopedChora e 0 (child t g) = true) :
    WellScopedChora d 0 (origSyntaxInfixTailF.{u} mid child t1 code G) = true := by
  unfold origSyntaxInfixTailF
  apply existsF_wellScoped; apply existsF_wellScoped
  apply andF_wellScoped
  · exact stdNatF_wellScoped (wellScoped_var (d := d + 2) (k := 1) (by omega))
  apply andF_wellScoped
  · exact stdNatF_wellScoped (wellScoped_var (d := d + 2) (by omega))
  apply andF_wellScoped
  · exact origSyntaxSymAtF_wellScoped mid (wellScoped_var (d := d + 2) (k := 1) (by omega))
  apply andF_wellScoped
  · exact hchild (wellScoped_var (d := d + 2) (by omega)) (wellScoped_liftTerm 2 hG)
  · exact origSeqConcat3F_wellScoped (wellScoped_liftTerm 2 ht1)
      (wellScoped_var (d := d + 2) (k := 1) (by omega))
      (wellScoped_var (d := d + 2) (by omega)) (wellScoped_liftTerm 2 hc)

theorem origSyntaxInfixTailF_noTr {R : ℕ → Prop} (mid : ChoraRel1.{u} R)
    (child : ChoraTerm → ChoraTerm → ChoraFormula) (t1 code G : ChoraTerm)
    (hchild : ∀ t g : ChoraTerm, noTr (child t g) = true) :
    noTr (origSyntaxInfixTailF.{u} mid child t1 code G) = true := by
  unfold origSyntaxInfixTailF
  apply existsF_noTr; apply existsF_noTr
  apply andF_noTr
  · exact stdNatF_noTr (var 1)
  apply andF_noTr
  · exact stdNatF_noTr (var 0)
  apply andF_noTr
  · exact origSyntaxSymAtF_noTr mid _
  apply andF_noTr
  · exact hchild _ _
  · exact origSeqConcat3F_noTr _ _ _ _

theorem origSyntaxInfixTailF_len_le {R : ℕ → Prop} (mid : ChoraRel1.{u} R)
    (child : ChoraTerm → ChoraTerm → ChoraFormula) (t1 code G : ChoraTerm) :
    (origSyntaxInfixTailF.{u} mid child t1 code G).len ≤
      (stdNatF (var 1)).len + (stdNatF (var 0)).len +
      (origSyntaxSymAtF.{u} mid (var 1)).len +
      (child (var 0) (liftTerm 2 G)).len +
      (origSeqConcat3F.{u} (liftTerm 2 t1) (var 1) (var 0)
        (liftTerm 2 code)).len + 20 := by
  unfold origSyntaxInfixTailF
  simp only [existsF_len, andF_len]
  omega

/-- Tail of the term-list cons rule, predecessor-length part. -/
noncomputable def origSyntaxConsPreF (ts arity G : ChoraTerm) : ChoraFormula :=
  existsF (andF (stdNatF (var 0))
    (andF (origSyntaxListChildF (liftTerm 1 ts) (var 0) (liftTerm 1 G))
      (succF (var 0) (liftTerm 1 arity))))

theorem origSyntaxConsPreF_wellScoped {d : ℕ} {ts arity G : ChoraTerm}
    (hts : WellScopedChoraTerm d ts = true) (ha : WellScopedChoraTerm d arity = true)
    (hG : WellScopedChoraTerm d G = true) :
    WellScopedChora d 0 (origSyntaxConsPreF ts arity G) = true := by
  unfold origSyntaxConsPreF
  apply existsF_wellScoped
  apply andF_wellScoped
  · exact stdNatF_wellScoped (wellScoped_var (d := d + 1) (by omega))
  apply andF_wellScoped
  · exact origSyntaxListChildF_wellScoped (wellScoped_liftTerm 1 hts)
      (wellScoped_var (d := d + 1) (by omega)) (wellScoped_liftTerm 1 hG)
  · exact succF_wellScoped (wellScoped_var (d := d + 1) (by omega))
      (wellScoped_liftTerm 1 ha)

theorem origSyntaxConsPreF_noTr (ts arity G : ChoraTerm) :
    noTr (origSyntaxConsPreF ts arity G) = true := by
  unfold origSyntaxConsPreF
  apply existsF_noTr
  apply andF_noTr
  · exact stdNatF_noTr (var 0)
  apply andF_noTr
  · exact origSyntaxListChildF_noTr _ _ _
  · exact succF_noTr _ _

theorem origSyntaxConsPreF_len_le (ts arity G : ChoraTerm) :
    (origSyntaxConsPreF ts arity G).len ≤
      (stdNatF (var 0)).len +
      (origSyntaxListChildF (liftTerm 1 ts) (var 0) (liftTerm 1 G)).len +
      (succF (var 0) (liftTerm 1 arity)).len + 10 := by
  unfold origSyntaxConsPreF
  simp only [existsF_len, andF_len]
  omega

/-- Tail of the term-list cons rule. -/
noncomputable def origSyntaxConsTailF.{u} (l t code arity G : ChoraTerm) : ChoraFormula :=
  existsF (existsF (andF (stdNatF (var 1)) (andF (stdNatF (var 0))
    (andF (origSyntaxSymAtF.{u} origSymRpR (var 1))
      (andF (origSeqConcat4F.{u} (liftTerm 2 l) (liftTerm 2 t) (var 1) (var 0) (liftTerm 2 code))
        (origSyntaxConsPreF (var 0) (liftTerm 2 arity) (liftTerm 2 G)))))))

theorem origSyntaxConsTailF_wellScoped {d : ℕ} {l t code arity G : ChoraTerm}
    (hl : WellScopedChoraTerm d l = true) (ht : WellScopedChoraTerm d t = true)
    (hc : WellScopedChoraTerm d code = true) (ha : WellScopedChoraTerm d arity = true)
    (hG : WellScopedChoraTerm d G = true) :
    WellScopedChora d 0 (origSyntaxConsTailF.{u} l t code arity G) = true := by
  unfold origSyntaxConsTailF
  apply existsF_wellScoped; apply existsF_wellScoped
  apply andF_wellScoped
  · exact stdNatF_wellScoped (wellScoped_var (d := d + 2) (k := 1) (by omega))
  apply andF_wellScoped
  · exact stdNatF_wellScoped (wellScoped_var (d := d + 2) (by omega))
  apply andF_wellScoped
  · exact origSyntaxSymAtF_wellScoped origSymRpR
      (wellScoped_var (d := d + 2) (k := 1) (by omega))
  apply andF_wellScoped
  · exact origSeqConcat4F_wellScoped (wellScoped_liftTerm 2 hl) (wellScoped_liftTerm 2 ht)
      (wellScoped_var (d := d + 2) (k := 1) (by omega))
      (wellScoped_var (d := d + 2) (by omega)) (wellScoped_liftTerm 2 hc)
  · exact origSyntaxConsPreF_wellScoped (wellScoped_var (d := d + 2) (by omega))
      (wellScoped_liftTerm 2 ha) (wellScoped_liftTerm 2 hG)

theorem origSyntaxConsTailF_noTr (l t code arity G : ChoraTerm) :
    noTr (origSyntaxConsTailF.{u} l t code arity G) = true := by
  unfold origSyntaxConsTailF
  apply existsF_noTr; apply existsF_noTr
  apply andF_noTr
  · exact stdNatF_noTr (var 1)
  apply andF_noTr
  · exact stdNatF_noTr (var 0)
  apply andF_noTr
  · exact origSyntaxSymAtF_noTr origSymRpR _
  apply andF_noTr
  · exact origSeqConcat4F_noTr _ _ _ _ _
  · exact origSyntaxConsPreF_noTr _ _ _

theorem origSyntaxConsTailF_len_le (l t code arity G : ChoraTerm) :
    (origSyntaxConsTailF.{u} l t code arity G).len ≤
      (stdNatF (var 1)).len + (stdNatF (var 0)).len +
      (origSyntaxSymAtF.{u} origSymRpR (var 1)).len +
      (origSeqConcat4F.{u} (liftTerm 2 l) (liftTerm 2 t) (var 1) (var 0)
        (liftTerm 2 code)).len +
      (origSyntaxConsPreF (var 0) (liftTerm 2 arity) (liftTerm 2 G)).len + 20 := by
  unfold origSyntaxConsTailF
  simp only [existsF_len, andF_len]
  omega

/-- Tail of the existential-formula rule, inner part. -/
noncomputable def origSyntaxExTail2F.{u}
    (exC varC lpC P code : ChoraTerm) : ChoraFormula :=
  existsF (andF (stdNatF (var 0))
    (andF (origSyntaxSymAtF.{u} origSymRpR (var 0))
      (origSyntaxCat5F.{u} (liftTerm 1 exC) (liftTerm 1 varC) (liftTerm 1 lpC)
        (liftTerm 1 P) (var 0) (liftTerm 1 code))))

theorem origSyntaxExTail2F_wellScoped {d : ℕ} {exC varC lpC P code : ChoraTerm}
    (hex : WellScopedChoraTerm d exC = true) (hvar : WellScopedChoraTerm d varC = true)
    (hlp : WellScopedChoraTerm d lpC = true) (hP : WellScopedChoraTerm d P = true)
    (hc : WellScopedChoraTerm d code = true) :
    WellScopedChora d 0 (origSyntaxExTail2F.{u} exC varC lpC P code) = true := by
  unfold origSyntaxExTail2F
  apply existsF_wellScoped
  apply andF_wellScoped
  · exact stdNatF_wellScoped (wellScoped_var (d := d + 1) (by omega))
  apply andF_wellScoped
  · exact origSyntaxSymAtF_wellScoped origSymRpR (wellScoped_var (d := d + 1) (by omega))
  · exact origSyntaxCat5F_wellScoped (wellScoped_liftTerm 1 hex) (wellScoped_liftTerm 1 hvar)
      (wellScoped_liftTerm 1 hlp) (wellScoped_liftTerm 1 hP)
      (wellScoped_var (d := d + 1) (by omega)) (wellScoped_liftTerm 1 hc)

theorem origSyntaxExTail2F_noTr (exC varC lpC P code : ChoraTerm) :
    noTr (origSyntaxExTail2F.{u} exC varC lpC P code) = true := by
  unfold origSyntaxExTail2F
  apply existsF_noTr; apply andF_noTr
  · exact stdNatF_noTr (var 0)
  apply andF_noTr
  · exact origSyntaxSymAtF_noTr origSymRpR _
  · exact origSyntaxCat5F_noTr _ _ _ _ _ _

theorem origSyntaxExTail2F_len_le (exC varC lpC P code : ChoraTerm) :
    (origSyntaxExTail2F.{u} exC varC lpC P code).len ≤
      (stdNatF (var 0)).len + (origSyntaxSymAtF.{u} origSymRpR (var 0)).len +
      (origSyntaxCat5F.{u} (liftTerm 1 exC) (liftTerm 1 varC) (liftTerm 1 lpC)
        (liftTerm 1 P) (var 0) (liftTerm 1 code)).len + 10 := by
  unfold origSyntaxExTail2F
  simp only [existsF_len, andF_len]
  omega

/-- Tail of the existential-formula rule, after the opening symbols. -/
noncomputable def origSyntaxExTailF.{u} (exC varC code G : ChoraTerm) : ChoraFormula :=
  existsF (existsF (andF (stdNatF (var 1)) (andF (stdNatF (var 0))
    (andF (origSyntaxSymAtF.{u} origSymLpR (var 1))
      (andF (origSyntaxFormChildF (var 0) (liftTerm 2 G))
        (origSyntaxExTail2F.{u} (liftTerm 2 exC) (liftTerm 2 varC) (var 1) (var 0)
          (liftTerm 2 code)))))))

theorem origSyntaxExTailF_wellScoped {d : ℕ} {exC varC code G : ChoraTerm}
    (hex : WellScopedChoraTerm d exC = true) (hvar : WellScopedChoraTerm d varC = true)
    (hc : WellScopedChoraTerm d code = true) (hG : WellScopedChoraTerm d G = true) :
    WellScopedChora d 0 (origSyntaxExTailF.{u} exC varC code G) = true := by
  unfold origSyntaxExTailF
  apply existsF_wellScoped; apply existsF_wellScoped
  apply andF_wellScoped
  · exact stdNatF_wellScoped (wellScoped_var (d := d + 2) (k := 1) (by omega))
  apply andF_wellScoped
  · exact stdNatF_wellScoped (wellScoped_var (d := d + 2) (by omega))
  apply andF_wellScoped
  · exact origSyntaxSymAtF_wellScoped origSymLpR
      (wellScoped_var (d := d + 2) (k := 1) (by omega))
  apply andF_wellScoped
  · exact origSyntaxFormChildF_wellScoped (wellScoped_var (d := d + 2) (by omega))
      (wellScoped_liftTerm 2 hG)
  · exact origSyntaxExTail2F_wellScoped (wellScoped_liftTerm 2 hex)
      (wellScoped_liftTerm 2 hvar) (wellScoped_var (d := d + 2) (k := 1) (by omega))
      (wellScoped_var (d := d + 2) (by omega)) (wellScoped_liftTerm 2 hc)

theorem origSyntaxExTailF_noTr (exC varC code G : ChoraTerm) :
    noTr (origSyntaxExTailF.{u} exC varC code G) = true := by
  unfold origSyntaxExTailF
  apply existsF_noTr; apply existsF_noTr
  apply andF_noTr
  · exact stdNatF_noTr (var 1)
  apply andF_noTr
  · exact stdNatF_noTr (var 0)
  apply andF_noTr
  · exact origSyntaxSymAtF_noTr origSymLpR _
  apply andF_noTr
  · exact origSyntaxFormChildF_noTr _ _
  · exact origSyntaxExTail2F_noTr _ _ _ _ _

theorem origSyntaxExTailF_len_le (exC varC code G : ChoraTerm) :
    (origSyntaxExTailF.{u} exC varC code G).len ≤
      (stdNatF (var 1)).len + (stdNatF (var 0)).len +
      (origSyntaxSymAtF.{u} origSymLpR (var 1)).len +
      (origSyntaxFormChildF (var 0) (liftTerm 2 G)).len +
      (origSyntaxExTail2F.{u} (liftTerm 2 exC) (liftTerm 2 varC) (var 1) (var 0)
        (liftTerm 2 code)).len + 20 := by
  unfold origSyntaxExTailF
  simp only [existsF_len, andF_len]
  omega
