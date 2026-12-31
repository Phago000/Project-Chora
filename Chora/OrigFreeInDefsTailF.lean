/-
Copyright (c) 2026 Project Chora. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Project Chora
-/
module

public import Chora.OrigFreeInDefsAuxF

/-!
# Tails of the free-variable rules

All tails construct exact parent token codes with `origSeqConcat*` and
`origSyntaxSymAtF`/`origSyntaxSymIdx2F`, and propagate free occurrence through
membership of the child triple in the same graph `G`.
-/
set_option linter.style.longLine false
set_option linter.unusedSimpArgs false
set_option linter.style.multiGoal false
set_option linter.style.numericProjections false
set_option linter.longDeclaration false
@[expose] public section

/-- Tail of a unary free-in constructor (`univ`, `theta`, `neg`). -/
noncomputable def origFreeInUnaryTailF.{u}
    (child : ChoraTerm → ChoraTerm → ChoraTerm → ChoraFormula)
    (u l code k G : ChoraTerm) : ChoraFormula :=
  existsF (existsF (andF (stdNatF (var 1)) (andF (stdNatF (var 0))
    (andF (child (var 1) (liftTerm 2 k) (liftTerm 2 G))
      (andF (origSyntaxSymAtF.{u} origSymRpR (var 0))
        (origSeqConcat4F.{u} (liftTerm 2 u) (liftTerm 2 l) (var 1) (var 0)
          (liftTerm 2 code)))))))

theorem origFreeInUnaryTailF_wellScoped {d : ℕ}
    (child : ChoraTerm → ChoraTerm → ChoraTerm → ChoraFormula)
    (u l code k G : ChoraTerm)
    (hu : WellScopedChoraTerm d u = true) (hl : WellScopedChoraTerm d l = true)
    (hc : WellScopedChoraTerm d code = true) (hk : WellScopedChoraTerm d k = true)
    (hG : WellScopedChoraTerm d G = true)
    (hchild : ∀ {e : ℕ} {t kk gg : ChoraTerm}, WellScopedChoraTerm e t = true →
      WellScopedChoraTerm e kk = true → WellScopedChoraTerm e gg = true →
      WellScopedChora e 0 (child t kk gg) = true) :
    WellScopedChora d 0 (origFreeInUnaryTailF.{u} child u l code k G) = true := by
  unfold origFreeInUnaryTailF
  apply existsF_wellScoped; apply existsF_wellScoped
  apply andF_wellScoped
  · exact stdNatF_wellScoped (wellScoped_var (d := d + 2) (k := 1) (by omega))
  apply andF_wellScoped
  · exact stdNatF_wellScoped (wellScoped_var (d := d + 2) (by omega))
  apply andF_wellScoped
  · exact hchild (wellScoped_var (d := d + 2) (k := 1) (by omega))
      (wellScoped_liftTerm 2 hk) (wellScoped_liftTerm 2 hG)
  apply andF_wellScoped
  · exact origSyntaxSymAtF_wellScoped origSymRpR
      (wellScoped_var (d := d + 2) (by omega))
  · exact origSeqConcat4F_wellScoped (wellScoped_liftTerm 2 hu) (wellScoped_liftTerm 2 hl)
      (wellScoped_var (d := d + 2) (k := 1) (by omega))
      (wellScoped_var (d := d + 2) (by omega)) (wellScoped_liftTerm 2 hc)

theorem origFreeInUnaryTailF_noTr
    (child : ChoraTerm → ChoraTerm → ChoraTerm → ChoraFormula)
    (u l code k G : ChoraTerm)
    (hchild : ∀ t kk gg : ChoraTerm, noTr (child t kk gg) = true) :
    noTr (origFreeInUnaryTailF.{u} child u l code k G) = true := by
  unfold origFreeInUnaryTailF
  simp [existsF, andF, noTr, stdNatF_noTr, origSyntaxSymAtF_noTr,
    origSeqConcat4F_noTr, hchild]

theorem origFreeInUnaryTailF_len_le
    (child : ChoraTerm → ChoraTerm → ChoraTerm → ChoraFormula)
    (u l code k G : ChoraTerm) :
    (origFreeInUnaryTailF.{u} child u l code k G).len ≤
      (stdNatF (var 1)).len + (stdNatF (var 0)).len +
        (child (var 1) (liftTerm 2 k) (liftTerm 2 G)).len +
        (origSyntaxSymAtF.{u} origSymRpR (var 0)).len +
        (origSeqConcat4F.{u} (liftTerm 2 u) (liftTerm 2 l) (var 1) (var 0)
          (liftTerm 2 code)).len + 20 := by
  unfold origFreeInUnaryTailF
  simp only [existsF_len, andF_len]
  omega

/-- Tail of the indexed-symbol free-in rules (`func`, `rel`). -/
noncomputable def origFreeInIdx3TailF.{u} {R : ℕ → ℕ → ℕ → Prop}
    (r : ChoraRel3.{u} R) (ck : ℕ) (i arity code k G : ChoraTerm) : ChoraFormula :=
  existsF (existsF (andF (stdNatF (var 1)) (andF (stdNatF (var 0))
    (andF (origSyntaxSymIdx2F.{u} r (liftTerm 2 i) (liftTerm 2 arity) (var 1))
      (andF (origSyntaxListGuardF.{u} (var 0) (liftTerm 2 arity))
        (andF (origFreeInMemNatF ck (var 0) (liftTerm 2 k) (liftTerm 2 G))
          (origSeqConcatF.{u} (var 1) (var 0) (liftTerm 2 code))))))))

theorem origFreeInIdx3TailF_wellScoped {R : ℕ → ℕ → ℕ → Prop}
    (r : ChoraRel3.{u} R) {d : ℕ} {ck : ℕ} {i arity code k G : ChoraTerm}
    (hi : WellScopedChoraTerm d i = true) (ha : WellScopedChoraTerm d arity = true)
    (hc : WellScopedChoraTerm d code = true) (hk : WellScopedChoraTerm d k = true)
    (hG : WellScopedChoraTerm d G = true) :
    WellScopedChora d 0 (origFreeInIdx3TailF.{u} r ck i arity code k G) = true := by
  unfold origFreeInIdx3TailF
  apply existsF_wellScoped; apply existsF_wellScoped
  apply andF_wellScoped
  · exact stdNatF_wellScoped (wellScoped_var (d := d + 2) (k := 1) (by omega))
  apply andF_wellScoped
  · exact stdNatF_wellScoped (wellScoped_var (d := d + 2) (by omega))
  apply andF_wellScoped
  · exact origSyntaxSymIdx2F_wellScoped r (wellScoped_liftTerm 2 hi)
      (wellScoped_liftTerm 2 ha) (wellScoped_var (d := d + 2) (k := 1) (by omega))
  apply andF_wellScoped
  · exact origSyntaxListGuardF_wellScoped (wellScoped_var (d := d + 2) (by omega))
      (wellScoped_liftTerm 2 ha)
  apply andF_wellScoped
  · exact origFreeInMemNatF_wellScoped (wellScoped_var (d := d + 2) (by omega))
      (wellScoped_liftTerm 2 hk) (wellScoped_liftTerm 2 hG)
  · exact origSeqConcatF_wellScoped (wellScoped_var (d := d + 2) (k := 1) (by omega))
      (wellScoped_var (d := d + 2) (by omega)) (wellScoped_liftTerm 2 hc)

theorem origFreeInIdx3TailF_noTr {R : ℕ → ℕ → ℕ → Prop}
    (r : ChoraRel3.{u} R) (ck : ℕ) (i arity code k G : ChoraTerm) :
    noTr (origFreeInIdx3TailF.{u} r ck i arity code k G) = true := by
  unfold origFreeInIdx3TailF
  simp [existsF, andF, noTr, stdNatF_noTr, origSyntaxSymIdx2F_noTr,
    origSyntaxListGuardF_noTr, origFreeInMemNatF_noTr, origSeqConcatF_noTr]

theorem origFreeInIdx3TailF_len_le {R : ℕ → ℕ → ℕ → Prop}
    (r : ChoraRel3.{u} R) (ck : ℕ) (i arity code k G : ChoraTerm) :
    (origFreeInIdx3TailF.{u} r ck i arity code k G).len ≤
      (stdNatF (var 1)).len + (stdNatF (var 0)).len +
        (origSyntaxSymIdx2F.{u} r (liftTerm 2 i) (liftTerm 2 arity) (var 1)).len +
        (origSyntaxListGuardF.{u} (var 0) (liftTerm 2 arity)).len +
        (origFreeInMemNatF ck (var 0) (liftTerm 2 k) (liftTerm 2 G)).len +
        (origSeqConcatF.{u} (var 1) (var 0) (liftTerm 2 code)).len + 20 := by
  unfold origFreeInIdx3TailF
  simp only [existsF_len, andF_len]
  omega

/-- Last tail of a binary free-in rule (`mem`, `imp`). -/
noncomputable def origFreeInBinTail2F.{u}
    (child : ChoraTerm → ChoraTerm → ChoraTerm → ChoraFormula)
    (guard : ChoraTerm → ChoraFormula)
    (l t1 m t2 code k G : ChoraTerm) : ChoraFormula :=
  existsF (andF (stdNatF (var 0))
    (andF (origSyntaxSymAtF.{u} origSymRpR (var 0))
      (andF (orF
          (andF (child (liftTerm 1 t1) (liftTerm 1 k) (liftTerm 1 G))
            (guard (liftTerm 1 t2)))
          (andF (child (liftTerm 1 t2) (liftTerm 1 k) (liftTerm 1 G))
            (guard (liftTerm 1 t1))))
        (origSyntaxCat5F.{u} (liftTerm 1 l) (liftTerm 1 t1) (liftTerm 1 m)
          (liftTerm 1 t2) (var 0) (liftTerm 1 code)))))

theorem origFreeInBinTail2F_wellScoped.{u}
    (child : ChoraTerm → ChoraTerm → ChoraTerm → ChoraFormula)
    (guard : ChoraTerm → ChoraFormula) {d : ℕ}
    (l t1 m t2 code k G : ChoraTerm) (hl : WellScopedChoraTerm d l = true)
    (ht1 : WellScopedChoraTerm d t1 = true) (hm : WellScopedChoraTerm d m = true)
    (ht2 : WellScopedChoraTerm d t2 = true) (hc : WellScopedChoraTerm d code = true)
    (hk : WellScopedChoraTerm d k = true) (hG : WellScopedChoraTerm d G = true)
    (hchild : ∀ {e : ℕ} {t kk gg : ChoraTerm}, WellScopedChoraTerm e t = true →
      WellScopedChoraTerm e kk = true → WellScopedChoraTerm e gg = true →
      WellScopedChora e 0 (child t kk gg) = true)
    (hguard : ∀ {e : ℕ} {t : ChoraTerm}, WellScopedChoraTerm e t = true →
      WellScopedChora e 0 (guard t) = true) :
    WellScopedChora d 0 (origFreeInBinTail2F.{u} child guard l t1 m t2 code k G) = true := by
  unfold origFreeInBinTail2F
  apply existsF_wellScoped
  apply andF_wellScoped
  · exact stdNatF_wellScoped (wellScoped_var (d := d + 1) (by omega))
  apply andF_wellScoped
  · exact origSyntaxSymAtF_wellScoped origSymRpR (wellScoped_var (d := d + 1) (by omega))
  apply andF_wellScoped
  · apply orF_wellScoped
    · apply andF_wellScoped
      · exact hchild (wellScoped_liftTerm 1 ht1) (wellScoped_liftTerm 1 hk)
          (wellScoped_liftTerm 1 hG)
      · exact hguard (wellScoped_liftTerm 1 ht2)
    · apply andF_wellScoped
      · exact hchild (wellScoped_liftTerm 1 ht2) (wellScoped_liftTerm 1 hk)
          (wellScoped_liftTerm 1 hG)
      · exact hguard (wellScoped_liftTerm 1 ht1)
  · exact origSyntaxCat5F_wellScoped (wellScoped_liftTerm 1 hl) (wellScoped_liftTerm 1 ht1)
      (wellScoped_liftTerm 1 hm) (wellScoped_liftTerm 1 ht2)
      (wellScoped_var (d := d + 1) (by omega)) (wellScoped_liftTerm 1 hc)

theorem origFreeInBinTail2F_noTr.{u}
    (child : ChoraTerm → ChoraTerm → ChoraTerm → ChoraFormula)
    (guard : ChoraTerm → ChoraFormula) (l t1 m t2 code k G : ChoraTerm)
    (hchild : ∀ t kk gg : ChoraTerm, noTr (child t kk gg) = true)
    (hguard : ∀ t : ChoraTerm, noTr (guard t) = true) :
    noTr (origFreeInBinTail2F.{u} child guard l t1 m t2 code k G) = true := by
  unfold origFreeInBinTail2F
  simp [existsF, andF, orF, noTr, stdNatF_noTr, origSyntaxSymAtF_noTr,
    origSyntaxCat5F_noTr, hchild, hguard]

theorem origFreeInBinTail2F_len_le.{u}
    (child : ChoraTerm → ChoraTerm → ChoraTerm → ChoraFormula)
    (guard : ChoraTerm → ChoraFormula) (l t1 m t2 code k G : ChoraTerm) :
    (origFreeInBinTail2F.{u} child guard l t1 m t2 code k G).len ≤
      (stdNatF (var 0)).len + (origSyntaxSymAtF.{u} origSymRpR (var 0)).len +
        (orF
          (andF (child (liftTerm 1 t1) (liftTerm 1 k) (liftTerm 1 G))
            (guard (liftTerm 1 t2)))
          (andF (child (liftTerm 1 t2) (liftTerm 1 k) (liftTerm 1 G))
            (guard (liftTerm 1 t1)))).len +
        (origSyntaxCat5F.{u} (liftTerm 1 l) (liftTerm 1 t1) (liftTerm 1 m)
          (liftTerm 1 t2) (var 0) (liftTerm 1 code)).len + 20 := by
  unfold origFreeInBinTail2F
  simp only [existsF_len, andF_len]
  omega

/-- Tail of a binary free-in rule before the middle symbol and second child. -/
noncomputable def origFreeInBinTailF.{u} {R : ℕ → Prop} (mid : ChoraRel1.{u} R)
    (child : ChoraTerm → ChoraTerm → ChoraTerm → ChoraFormula)
    (guard : ChoraTerm → ChoraFormula)
    (l t1 code k G : ChoraTerm) : ChoraFormula :=
  existsF (existsF (andF (stdNatF (var 1)) (andF (stdNatF (var 0))
    (andF (origSyntaxSymAtF.{u} mid (var 1))
      (origFreeInBinTail2F.{u} child guard (liftTerm 2 l) (liftTerm 2 t1) (var 1) (var 0)
        (liftTerm 2 code) (liftTerm 2 k) (liftTerm 2 G))))))

theorem origFreeInBinTailF_wellScoped {R : ℕ → Prop} (mid : ChoraRel1.{u} R)
    (child : ChoraTerm → ChoraTerm → ChoraTerm → ChoraFormula)
    (guard : ChoraTerm → ChoraFormula) {d : ℕ}
    (l t1 code k G : ChoraTerm) (hl : WellScopedChoraTerm d l = true)
    (ht1 : WellScopedChoraTerm d t1 = true) (hc : WellScopedChoraTerm d code = true)
    (hk : WellScopedChoraTerm d k = true) (hG : WellScopedChoraTerm d G = true)
    (hchild : ∀ {e : ℕ} {t kk gg : ChoraTerm}, WellScopedChoraTerm e t = true →
      WellScopedChoraTerm e kk = true → WellScopedChoraTerm e gg = true →
      WellScopedChora e 0 (child t kk gg) = true)
    (hguard : ∀ {e : ℕ} {t : ChoraTerm}, WellScopedChoraTerm e t = true →
      WellScopedChora e 0 (guard t) = true) :
    WellScopedChora d 0 (origFreeInBinTailF.{u} mid child guard l t1 code k G) = true := by
  unfold origFreeInBinTailF
  apply existsF_wellScoped; apply existsF_wellScoped
  apply andF_wellScoped
  · exact stdNatF_wellScoped (wellScoped_var (d := d + 2) (k := 1) (by omega))
  apply andF_wellScoped
  · exact stdNatF_wellScoped (wellScoped_var (d := d + 2) (by omega))
  apply andF_wellScoped
  · exact origSyntaxSymAtF_wellScoped mid (wellScoped_var (d := d + 2) (k := 1) (by omega))
  · exact origFreeInBinTail2F_wellScoped child guard (liftTerm 2 l) (liftTerm 2 t1)
      (var 1) (var 0) (liftTerm 2 code) (liftTerm 2 k) (liftTerm 2 G)
      (wellScoped_liftTerm 2 hl) (wellScoped_liftTerm 2 ht1)
      (wellScoped_var (d := d + 2) (k := 1) (by omega))
      (wellScoped_var (d := d + 2) (by omega)) (wellScoped_liftTerm 2 hc)
      (wellScoped_liftTerm 2 hk) (wellScoped_liftTerm 2 hG) hchild hguard

theorem origFreeInBinTailF_noTr {R : ℕ → Prop} (mid : ChoraRel1.{u} R)
    (child : ChoraTerm → ChoraTerm → ChoraTerm → ChoraFormula)
    (guard : ChoraTerm → ChoraFormula) (l t1 code k G : ChoraTerm)
    (hchild : ∀ t kk gg : ChoraTerm, noTr (child t kk gg) = true)
    (hguard : ∀ t : ChoraTerm, noTr (guard t) = true) :
    noTr (origFreeInBinTailF.{u} mid child guard l t1 code k G) = true := by
  unfold origFreeInBinTailF
  simp [existsF, andF, noTr, stdNatF_noTr, origSyntaxSymAtF_noTr,
    origFreeInBinTail2F_noTr child guard _ _ _ _ _ _ _ hchild hguard]

theorem origFreeInBinTailF_len_le {R : ℕ → Prop} (mid : ChoraRel1.{u} R)
    (child : ChoraTerm → ChoraTerm → ChoraTerm → ChoraFormula)
    (guard : ChoraTerm → ChoraFormula) (l t1 code k G : ChoraTerm) :
    (origFreeInBinTailF.{u} mid child guard l t1 code k G).len ≤
      (stdNatF (var 1)).len + (stdNatF (var 0)).len +
        (origSyntaxSymAtF.{u} mid (var 1)).len +
        (origFreeInBinTail2F.{u} child guard (liftTerm 2 l) (liftTerm 2 t1) (var 1) (var 0)
          (liftTerm 2 code) (liftTerm 2 k) (liftTerm 2 G)).len + 20 := by
  unfold origFreeInBinTailF
  simp only [existsF_len, andF_len]
  omega

/-- Tail of an unparenthesised infix free-in rule (`mem`), after the first child. -/
noncomputable def origFreeInInfixTailF.{u} {R : ℕ → Prop} (mid : ChoraRel1.{u} R)
    (child : ChoraTerm → ChoraTerm → ChoraTerm → ChoraFormula)
    (guard : ChoraTerm → ChoraFormula)
    (t1 code k G : ChoraTerm) : ChoraFormula :=
  existsF (existsF (andF (stdNatF (var 1)) (andF (stdNatF (var 0))
    (andF (origSyntaxSymAtF.{u} mid (var 1))
      (andF (orF
          (andF (child (liftTerm 2 t1) (liftTerm 2 k) (liftTerm 2 G))
            (guard (var 0)))
          (andF (child (var 0) (liftTerm 2 k) (liftTerm 2 G))
            (guard (liftTerm 2 t1))))
        (origSeqConcat3F.{u} (liftTerm 2 t1) (var 1) (var 0)
          (liftTerm 2 code)))))))

theorem origFreeInInfixTailF_wellScoped {R : ℕ → Prop} (mid : ChoraRel1.{u} R)
    (child : ChoraTerm → ChoraTerm → ChoraTerm → ChoraFormula)
    (guard : ChoraTerm → ChoraFormula) {d : ℕ}
    (t1 code k G : ChoraTerm)
    (ht1 : WellScopedChoraTerm d t1 = true) (hc : WellScopedChoraTerm d code = true)
    (hk : WellScopedChoraTerm d k = true) (hG : WellScopedChoraTerm d G = true)
    (hchild : ∀ {e : ℕ} {t kk gg : ChoraTerm}, WellScopedChoraTerm e t = true →
      WellScopedChoraTerm e kk = true → WellScopedChoraTerm e gg = true →
      WellScopedChora e 0 (child t kk gg) = true)
    (hguard : ∀ {e : ℕ} {t : ChoraTerm}, WellScopedChoraTerm e t = true →
      WellScopedChora e 0 (guard t) = true) :
    WellScopedChora d 0 (origFreeInInfixTailF.{u} mid child guard t1 code k G) = true := by
  unfold origFreeInInfixTailF
  apply existsF_wellScoped; apply existsF_wellScoped
  apply andF_wellScoped
  · exact stdNatF_wellScoped (wellScoped_var (d := d + 2) (k := 1) (by omega))
  apply andF_wellScoped
  · exact stdNatF_wellScoped (wellScoped_var (d := d + 2) (by omega))
  apply andF_wellScoped
  · exact origSyntaxSymAtF_wellScoped mid (wellScoped_var (d := d + 2) (k := 1) (by omega))
  apply andF_wellScoped
  · apply orF_wellScoped
    · apply andF_wellScoped
      · exact hchild (wellScoped_liftTerm 2 ht1) (wellScoped_liftTerm 2 hk)
          (wellScoped_liftTerm 2 hG)
      · exact hguard (wellScoped_var (d := d + 2) (by omega))
    · apply andF_wellScoped
      · exact hchild (wellScoped_var (d := d + 2) (by omega)) (wellScoped_liftTerm 2 hk)
          (wellScoped_liftTerm 2 hG)
      · exact hguard (wellScoped_liftTerm 2 ht1)
  · exact origSeqConcat3F_wellScoped (wellScoped_liftTerm 2 ht1)
      (wellScoped_var (d := d + 2) (k := 1) (by omega))
      (wellScoped_var (d := d + 2) (by omega)) (wellScoped_liftTerm 2 hc)

theorem origFreeInInfixTailF_noTr {R : ℕ → Prop} (mid : ChoraRel1.{u} R)
    (child : ChoraTerm → ChoraTerm → ChoraTerm → ChoraFormula)
    (guard : ChoraTerm → ChoraFormula) (t1 code k G : ChoraTerm)
    (hchild : ∀ t kk gg : ChoraTerm, noTr (child t kk gg) = true)
    (hguard : ∀ t : ChoraTerm, noTr (guard t) = true) :
    noTr (origFreeInInfixTailF.{u} mid child guard t1 code k G) = true := by
  unfold origFreeInInfixTailF
  simp [existsF, andF, orF, noTr, stdNatF_noTr, origSyntaxSymAtF_noTr,
    origSeqConcat3F_noTr, hchild, hguard]

theorem origFreeInInfixTailF_len_le {R : ℕ → Prop} (mid : ChoraRel1.{u} R)
    (child : ChoraTerm → ChoraTerm → ChoraTerm → ChoraFormula)
    (guard : ChoraTerm → ChoraFormula) (t1 code k G : ChoraTerm) :
    (origFreeInInfixTailF.{u} mid child guard t1 code k G).len ≤
      (stdNatF (var 1)).len + (stdNatF (var 0)).len +
        (origSyntaxSymAtF.{u} mid (var 1)).len +
        (orF
          (andF (child (liftTerm 2 t1) (liftTerm 2 k) (liftTerm 2 G))
            (guard (var 0)))
          (andF (child (var 0) (liftTerm 2 k) (liftTerm 2 G))
            (guard (liftTerm 2 t1)))).len +
        (origSeqConcat3F.{u} (liftTerm 2 t1) (var 1) (var 0)
          (liftTerm 2 code)).len + 20 := by
  unfold origFreeInInfixTailF
  simp only [existsF_len, andF_len]
  omega

/-- Last tail of the existential free-in rule. -/
noncomputable def origFreeInExTail2F.{u}
    (exSeq varSeq lpSeq i code k G : ChoraTerm) : ChoraFormula :=
  existsF (existsF (andF (stdNatF (var 1)) (andF (stdNatF (var 0))
    (andF (origSyntaxSymAtF.{u} origSymRpR (var 0))
      (andF (origFreeInMemNatF 2 (var 1) (liftTerm 2 k) (liftTerm 2 G))
        (andF (notF (.e (liftTerm 2 k) (liftTerm 2 i)))
          (origSyntaxCat5F.{u} (liftTerm 2 exSeq) (liftTerm 2 varSeq)
            (liftTerm 2 lpSeq) (var 1) (var 0) (liftTerm 2 code))))))))

theorem origFreeInExTail2F_wellScoped {d : ℕ}
    (exSeq varSeq lpSeq i code k G : ChoraTerm)
    (hex : WellScopedChoraTerm d exSeq = true) (hvar : WellScopedChoraTerm d varSeq = true)
    (hlp : WellScopedChoraTerm d lpSeq = true) (hi : WellScopedChoraTerm d i = true)
    (hc : WellScopedChoraTerm d code = true) (hk : WellScopedChoraTerm d k = true)
    (hG : WellScopedChoraTerm d G = true) :
    WellScopedChora d 0 (origFreeInExTail2F.{u} exSeq varSeq lpSeq i code k G) = true := by
  unfold origFreeInExTail2F
  apply existsF_wellScoped; apply existsF_wellScoped
  apply andF_wellScoped
  · exact stdNatF_wellScoped (wellScoped_var (d := d + 2) (k := 1) (by omega))
  apply andF_wellScoped
  · exact stdNatF_wellScoped (wellScoped_var (d := d + 2) (by omega))
  apply andF_wellScoped
  · exact origSyntaxSymAtF_wellScoped origSymRpR (wellScoped_var (d := d + 2) (by omega))
  apply andF_wellScoped
  · exact origFreeInMemNatF_wellScoped (wellScoped_var (d := d + 2) (k := 1) (by omega))
      (wellScoped_liftTerm 2 hk) (wellScoped_liftTerm 2 hG)
  apply andF_wellScoped
  · exact notF_wellScoped (eqF_wellScoped (wellScoped_liftTerm 2 hk)
      (wellScoped_liftTerm 2 hi))
  · exact origSyntaxCat5F_wellScoped (wellScoped_liftTerm 2 hex)
      (wellScoped_liftTerm 2 hvar) (wellScoped_liftTerm 2 hlp)
      (wellScoped_var (d := d + 2) (k := 1) (by omega))
      (wellScoped_var (d := d + 2) (by omega)) (wellScoped_liftTerm 2 hc)

theorem origFreeInExTail2F_noTr (exSeq varSeq lpSeq i code k G : ChoraTerm) :
    noTr (origFreeInExTail2F.{u} exSeq varSeq lpSeq i code k G) = true := by
  unfold origFreeInExTail2F
  simp [existsF, andF, noTr, stdNatF_noTr, origSyntaxSymAtF_noTr,
    origFreeInMemNatF_noTr,
    notF_noTr (φ := .e (liftTerm 2 k) (liftTerm 2 i)) (by unfold noTr; rfl),
    origSyntaxCat5F_noTr]

theorem origFreeInExTail2F_len_le (exSeq varSeq lpSeq i code k G : ChoraTerm) :
    (origFreeInExTail2F.{u} exSeq varSeq lpSeq i code k G).len ≤
      (stdNatF (var 1)).len + (stdNatF (var 0)).len +
        (origSyntaxSymAtF.{u} origSymRpR (var 0)).len +
        (origFreeInMemNatF 2 (var 1) (liftTerm 2 k) (liftTerm 2 G)).len +
        (notF (.e (liftTerm 2 k) (liftTerm 2 i))).len +
        (origSyntaxCat5F.{u} (liftTerm 2 exSeq) (liftTerm 2 varSeq)
          (liftTerm 2 lpSeq) (var 1) (var 0) (liftTerm 2 code)).len + 20 := by
  unfold origFreeInExTail2F
  simp only [existsF_len, andF_len]
  omega

/-- Tail of the existential free-in rule after the opening symbols. -/
noncomputable def origFreeInExTailF.{u}
    (exSeq i code k G : ChoraTerm) : ChoraFormula :=
  existsF (existsF (andF (stdNatF (var 1)) (andF (stdNatF (var 0))
    (andF (origSyntaxSymIdxF.{u} origSymVarR (liftTerm 2 i) (var 1))
      (andF (origSyntaxSymAtF.{u} origSymLpR (var 0))
        (origFreeInExTail2F.{u} (liftTerm 2 exSeq) (var 1) (var 0) (liftTerm 2 i)
          (liftTerm 2 code) (liftTerm 2 k) (liftTerm 2 G)))))))

theorem origFreeInExTailF_wellScoped.{u} {d : ℕ}
    (exSeq i code k G : ChoraTerm)
    (hex : WellScopedChoraTerm d exSeq = true) (hi : WellScopedChoraTerm d i = true)
    (hc : WellScopedChoraTerm d code = true) (hk : WellScopedChoraTerm d k = true)
    (hG : WellScopedChoraTerm d G = true) :
    WellScopedChora d 0 (origFreeInExTailF.{u} exSeq i code k G) = true := by
  unfold origFreeInExTailF
  apply existsF_wellScoped; apply existsF_wellScoped
  apply andF_wellScoped
  · exact stdNatF_wellScoped (wellScoped_var (d := d + 2) (k := 1) (by omega))
  apply andF_wellScoped
  · exact stdNatF_wellScoped (wellScoped_var (d := d + 2) (by omega))
  apply andF_wellScoped
  · exact origSyntaxSymIdxF_wellScoped origSymVarR (wellScoped_liftTerm 2 hi)
      (wellScoped_var (d := d + 2) (k := 1) (by omega))
  apply andF_wellScoped
  · exact origSyntaxSymAtF_wellScoped origSymLpR (wellScoped_var (d := d + 2) (by omega))
  · exact origFreeInExTail2F_wellScoped (liftTerm 2 exSeq) (var 1) (var 0)
      (liftTerm 2 i) (liftTerm 2 code) (liftTerm 2 k) (liftTerm 2 G)
      (wellScoped_liftTerm 2 hex) (wellScoped_var (d := d + 2) (k := 1) (by omega))
      (wellScoped_var (d := d + 2) (by omega)) (wellScoped_liftTerm 2 hi)
      (wellScoped_liftTerm 2 hc) (wellScoped_liftTerm 2 hk) (wellScoped_liftTerm 2 hG)

theorem origFreeInExTailF_noTr.{u} (exSeq i code k G : ChoraTerm) :
    noTr (origFreeInExTailF.{u} exSeq i code k G) = true := by
  unfold origFreeInExTailF
  simp [existsF, andF, noTr, stdNatF_noTr, origSyntaxSymIdxF_noTr,
    origSyntaxSymAtF_noTr, origFreeInExTail2F_noTr]

theorem origFreeInExTailF_len_le.{u} (exSeq i code k G : ChoraTerm) :
    (origFreeInExTailF.{u} exSeq i code k G).len ≤
      (stdNatF (var 1)).len + (stdNatF (var 0)).len +
        (origSyntaxSymIdxF.{u} origSymVarR (liftTerm 2 i) (var 1)).len +
        (origSyntaxSymAtF.{u} origSymLpR (var 0)).len +
        (origFreeInExTail2F.{u} (liftTerm 2 exSeq) (var 1) (var 0) (liftTerm 2 i)
          (liftTerm 2 code) (liftTerm 2 k) (liftTerm 2 G)).len + 20 := by
  unfold origFreeInExTailF
  simp only [existsF_len, andF_len]
  omega

/-- Last tail of the cons free-in rule. -/
noncomputable def origFreeInConsTail2F.{u}
    (lpSeq tCode _tsArity tsCode code _k _G : ChoraTerm) : ChoraFormula :=
  existsF (andF (stdNatF (var 0))
    (andF (origSyntaxSymAtF.{u} origSymRpR (var 0))
      (origSeqConcat4F.{u} (liftTerm 1 lpSeq) (liftTerm 1 tCode) (var 0)
        (liftTerm 1 tsCode) (liftTerm 1 code))))

theorem origFreeInConsTail2F_wellScoped {d : ℕ}
    (lpSeq tCode tsArity tsCode code k G : ChoraTerm)
    (hlp : WellScopedChoraTerm d lpSeq = true) (ht : WellScopedChoraTerm d tCode = true)
    (_hla : WellScopedChoraTerm d tsArity = true) (hts : WellScopedChoraTerm d tsCode = true)
    (hc : WellScopedChoraTerm d code = true) (_hk : WellScopedChoraTerm d k = true)
    (_hG : WellScopedChoraTerm d G = true) :
    WellScopedChora d 0
      (origFreeInConsTail2F.{u} lpSeq tCode tsArity tsCode code k G) = true := by
  unfold origFreeInConsTail2F
  apply existsF_wellScoped
  apply andF_wellScoped
  · exact stdNatF_wellScoped (wellScoped_var (d := d + 1) (by omega))
  apply andF_wellScoped
  · exact origSyntaxSymAtF_wellScoped origSymRpR (wellScoped_var (d := d + 1) (by omega))
  · exact origSeqConcat4F_wellScoped (wellScoped_liftTerm 1 hlp)
      (wellScoped_liftTerm 1 ht) (wellScoped_var (d := d + 1) (by omega))
      (wellScoped_liftTerm 1 hts) (wellScoped_liftTerm 1 hc)

theorem origFreeInConsTail2F_noTr (lpSeq tCode tsArity tsCode code k G : ChoraTerm) :
    noTr (origFreeInConsTail2F.{u} lpSeq tCode tsArity tsCode code k G) = true := by
  unfold origFreeInConsTail2F
  simp [existsF, andF, noTr, stdNatF_noTr, origSyntaxSymAtF_noTr, origSeqConcat4F_noTr]

theorem origFreeInConsTail2F_len_le (lpSeq tCode tsArity tsCode code k G : ChoraTerm) :
    (origFreeInConsTail2F.{u} lpSeq tCode tsArity tsCode code k G).len ≤
      (stdNatF (var 0)).len + (origSyntaxSymAtF.{u} origSymRpR (var 0)).len +
        (origSeqConcat4F.{u} (liftTerm 1 lpSeq) (liftTerm 1 tCode) (var 0)
          (liftTerm 1 tsCode) (liftTerm 1 code)).len + 20 := by
  unfold origFreeInConsTail2F
  simp only [existsF_len, andF_len]
  omega

/-- Tail of the cons free-in rule: free in head or free in tail. -/
noncomputable def origFreeInConsTailF.{u}
    (lpSeq tCode code k G : ChoraTerm) : ChoraFormula :=
  existsF (existsF (andF (stdNatF (var 1)) (andF (stdNatF (var 0))
    (andF (orF
        (andF (origFreeInMemNatF 0 (liftTerm 2 tCode) (liftTerm 2 k) (liftTerm 2 G))
          (origSyntaxListGuardF.{u} (var 0) (var 1)))
        (andF (origFreeInMemNatF 1 (var 0) (liftTerm 2 k) (liftTerm 2 G))
          (origSyntaxGuardZeroF.{u} 0 (liftTerm 2 tCode))))
      (origFreeInConsTail2F.{u} (liftTerm 2 lpSeq) (liftTerm 2 tCode) (var 1) (var 0)
        (liftTerm 2 code) (liftTerm 2 k) (liftTerm 2 G))))))

theorem origFreeInConsTailF_wellScoped.{u} {d : ℕ}
    (lpSeq tCode code k G : ChoraTerm)
    (hlp : WellScopedChoraTerm d lpSeq = true) (ht : WellScopedChoraTerm d tCode = true)
    (hc : WellScopedChoraTerm d code = true) (hk : WellScopedChoraTerm d k = true)
    (hG : WellScopedChoraTerm d G = true) :
    WellScopedChora d 0 (origFreeInConsTailF.{u} lpSeq tCode code k G) = true := by
  unfold origFreeInConsTailF
  apply existsF_wellScoped; apply existsF_wellScoped
  apply andF_wellScoped
  · exact stdNatF_wellScoped (wellScoped_var (d := d + 2) (k := 1) (by omega))
  apply andF_wellScoped
  · exact stdNatF_wellScoped (wellScoped_var (d := d + 2) (by omega))
  apply andF_wellScoped
  · apply orF_wellScoped
    · apply andF_wellScoped
      · exact origFreeInMemNatF_wellScoped (wellScoped_liftTerm 2 ht)
          (wellScoped_liftTerm 2 hk) (wellScoped_liftTerm 2 hG)
      · exact origSyntaxListGuardF_wellScoped (wellScoped_var (d := d + 2) (by omega))
          (wellScoped_var (d := d + 2) (k := 1) (by omega))
    · apply andF_wellScoped
      · exact origFreeInMemNatF_wellScoped (wellScoped_var (d := d + 2) (by omega))
          (wellScoped_liftTerm 2 hk) (wellScoped_liftTerm 2 hG)
      · exact origSyntaxGuardZeroF_wellScoped (wellScoped_liftTerm 2 ht)
  · exact origFreeInConsTail2F_wellScoped (liftTerm 2 lpSeq) (liftTerm 2 tCode)
      (var 1) (var 0) (liftTerm 2 code) (liftTerm 2 k) (liftTerm 2 G)
      (wellScoped_liftTerm 2 hlp) (wellScoped_liftTerm 2 ht)
      (wellScoped_var (d := d + 2) (k := 1) (by omega))
      (wellScoped_var (d := d + 2) (by omega)) (wellScoped_liftTerm 2 hc)
      (wellScoped_liftTerm 2 hk) (wellScoped_liftTerm 2 hG)

theorem origFreeInConsTailF_noTr.{u} (lpSeq tCode code k G : ChoraTerm) :
    noTr (origFreeInConsTailF.{u} lpSeq tCode code k G) = true := by
  unfold origFreeInConsTailF
  simp [existsF, andF, orF, noTr, stdNatF_noTr, origFreeInMemNatF_noTr,
    origSyntaxListGuardF_noTr, origSyntaxGuardZeroF_noTr, origFreeInConsTail2F_noTr]

theorem origFreeInConsTailF_len_le.{u} (lpSeq tCode code k G : ChoraTerm) :
    (origFreeInConsTailF.{u} lpSeq tCode code k G).len ≤
      (stdNatF (var 1)).len + (stdNatF (var 0)).len +
        (orF
          (andF (origFreeInMemNatF 0 (liftTerm 2 tCode) (liftTerm 2 k) (liftTerm 2 G))
            (origSyntaxListGuardF.{u} (var 0) (var 1)))
          (andF (origFreeInMemNatF 1 (var 0) (liftTerm 2 k) (liftTerm 2 G))
            (origSyntaxGuardZeroF.{u} 0 (liftTerm 2 tCode)))).len +
        (origFreeInConsTail2F.{u} (liftTerm 2 lpSeq) (liftTerm 2 tCode) (var 1) (var 0)
          (liftTerm 2 code) (liftTerm 2 k) (liftTerm 2 G)).len + 20 := by
  unfold origFreeInConsTailF
  simp only [existsF_len, andF_len]
  omega
