/-
Copyright (c) 2026 Project Chora. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Project Chora
-/
module
public import Chora.OrigSatTermDefs
public import Chora.OrigSatFormCodeF
/-!
# The original formula Tarski clauses as five-layer formulas

The formula clauses share the generic layers of the term clauses, with the
record atom replaced by `origFormSatAtF`.  The six values are the CNF code,
the universe carrier, the environment, two constructor payloads and the
formula code.  The clauses cover `⊥`, membership, relation application,
negation, implication and existential quantification.
-/
set_option linter.style.longLine false
set_option linter.unusedSimpArgs false
set_option linter.style.multiGoal false
set_option linter.style.numericProjections false
set_option linter.longDeclaration false
set_option linter.unusedVariables false
@[expose] public section

/-! ## Generic layers for formula clauses -/

/-- Zero-quantifier `iff` leaf for formula satisfaction. -/
noncomputable def origSatFormIffF (cIdx : ChoraIndex)
    (rhs : ChoraTerm → ChoraTerm → ChoraTerm → ChoraTerm → ChoraTerm → ChoraTerm →
      ChoraFormula)
    (a b c d e f : ChoraTerm) : ChoraFormula :=
  iffF (origFormSatAtF cIdx a f c) (rhs a b c d e f)

/-- Zero-quantifier implication from the domain guard and clause antecedent. -/
noncomputable def origSatFormBodyF.{u} (cIdx : ChoraIndex)
    (extra rhs : ChoraTerm → ChoraTerm → ChoraTerm → ChoraTerm → ChoraTerm →
      ChoraTerm → ChoraFormula)
    (a b c d e f : ChoraTerm) : ChoraFormula :=
  impF (andF (origSatDomGuardOrigF.{u} a b c) (extra a b c d e f))
    (origSatFormIffF cIdx rhs a b c d e f)

/-- Two quantifiers: the second payload `e` and the code `f`. -/
noncomputable def origSatFormInnerF.{u} (cIdx : ChoraIndex)
    (extra rhs : ChoraTerm → ChoraTerm → ChoraTerm → ChoraTerm → ChoraTerm →
      ChoraTerm → ChoraFormula)
    (a b c d : ChoraTerm) : ChoraFormula :=
  forallF (forallF (origSatFormBodyF.{u} cIdx extra rhs
    (liftTerm 2 a) (liftTerm 2 b) (liftTerm 2 c) (liftTerm 2 d) (var 1) (var 0)))

/-- Two quantifiers: the environment `c` and the first payload `d`. -/
noncomputable def origSatFormMidF.{u} (cIdx : ChoraIndex)
    (extra rhs : ChoraTerm → ChoraTerm → ChoraTerm → ChoraTerm → ChoraTerm →
      ChoraTerm → ChoraFormula)
    (a b : ChoraTerm) : ChoraFormula :=
  forallF (forallF (origSatFormInnerF.{u} cIdx extra rhs
    (liftTerm 2 a) (liftTerm 2 b) (var 1) (var 0)))

/-- Two quantifiers: the CNF code `a` and the universe carrier `b`. -/
noncomputable def origSatFormRuleF.{u} (cIdx : ChoraIndex)
    (extra rhs : ChoraTerm → ChoraTerm → ChoraTerm → ChoraTerm → ChoraTerm →
      ChoraTerm → ChoraFormula) : ChoraFormula :=
  forallF (forallF (origSatFormMidF.{u} cIdx extra rhs (var 1) (var 0)))

/-! ## The false-formula clause -/

/-- Antecedent extension for the false-formula clause. -/
noncomputable def origSatFormBotExtraF.{u} (a b c d e f : ChoraTerm) : ChoraFormula :=
  origCodeBotF.{u} f

/-- Right-hand side of the false-formula clause. -/
noncomputable def origSatFormBotRhsF (a b c d e f : ChoraTerm) : ChoraFormula :=
  notF (.e b b)

/-! ## Membership clause -/

/-- Antecedent extension for the membership clause. -/
noncomputable def origSatFormMemExtraF.{u} (useTheta : Bool)
    (a b c d e f : ChoraTerm) : ChoraFormula :=
  andF (origSyntaxChildF.{u} 0 useTheta d)
    (andF (origSyntaxChildF.{u} 0 useTheta e) (origCodeMemF.{u} d e f))

/-- Right-hand side of the membership clause. -/
noncomputable def origSatFormMemRhsF (cIdx : ChoraIndex)
    (a b c d e f : ChoraTerm) : ChoraFormula :=
  existsF (existsF (andF (baseF (var 1)) (andF (baseF (var 0))
    (andF (origTermSatAtF cIdx (liftTerm 2 a) (liftTerm 2 d) (var 1) (liftTerm 2 c))
      (andF (origTermSatAtF cIdx (liftTerm 2 a) (liftTerm 2 e) (var 0) (liftTerm 2 c))
        (.m (var 1) (var 0)))))))

/-! ## Relation-application clause -/

/-- Antecedent extension for the relation clause. -/
noncomputable def origSatFormRelExtraF.{u} (useTheta : Bool)
    (a b c d e f : ChoraTerm) : ChoraFormula :=
  origCodeRelShapeF.{u} useTheta d f

/-- Right-hand side of the relation clause. -/
noncomputable def origSatFormRelRhsF (a b c d e f : ChoraTerm) : ChoraFormula :=
  notF (.e b b)

/-! ## Negation clause -/

/-- Antecedent extension for the negation clause. -/
noncomputable def origSatFormNegExtraF.{u} (useTheta : Bool)
    (a b c d e f : ChoraTerm) : ChoraFormula :=
  andF (origSyntaxChildF.{u} 2 useTheta d) (origCodeNegF.{u} d f)

/-- Right-hand side of the negation clause. -/
noncomputable def origSatFormNegRhsF (cIdx : ChoraIndex)
    (a b c d e f : ChoraTerm) : ChoraFormula :=
  notF (origFormSatAtF cIdx a d c)

/-! ## Implication clause -/

/-- Antecedent extension for the implication clause. -/
noncomputable def origSatFormImpExtraF.{u} (useTheta : Bool)
    (a b c d e f : ChoraTerm) : ChoraFormula :=
  andF (origSyntaxChildF.{u} 2 useTheta d)
    (andF (origSyntaxChildF.{u} 2 useTheta e) (origCodeImpF.{u} d e f))

/-- Right-hand side of the implication clause. -/
noncomputable def origSatFormImpRhsF (cIdx : ChoraIndex)
    (a b c d e f : ChoraTerm) : ChoraFormula :=
  impF (origFormSatAtF cIdx a d c) (origFormSatAtF cIdx a e c)

/-! ## Existential-quantifier clause -/

/-- Antecedent extension for the existential clause. -/
noncomputable def origSatFormExExtraF.{u} (useTheta : Bool)
    (a b c d e f : ChoraTerm) : ChoraFormula :=
  andF (stdNatF d) (andF (origSyntaxChildF.{u} 2 useTheta e) (origCodeExF.{u} d e f))

/-- Right-hand side of the existential clause. -/
noncomputable def origSatFormExRhsF (cIdx : ChoraIndex)
    (a b c d e f : ChoraTerm) : ChoraFormula :=
  existsF (existsF (andF (baseF (var 1)) (andF (.m (var 1) (liftTerm 2 b))
    (andF (isBlock1F (var 0)) (andF (isLayer12LikeF (var 0))
      (andF (envUpdateF (liftTerm 2 c) (liftTerm 2 d) (var 1) (var 0))
        (origFormSatAtF cIdx (liftTerm 2 a) (liftTerm 2 e) (var 0))))))))

/-! ## Well-scopedness and truth-freeness of the extensions -/

theorem origSatFormBotExtraF_wellScoped.{u} {d cd : ℕ} {a b c d' e f : ChoraTerm}
    (ha : WellScopedChoraTerm d a = true) (hb : WellScopedChoraTerm d b = true)
    (hc : WellScopedChoraTerm d c = true) (hd : WellScopedChoraTerm d d' = true)
    (he : WellScopedChoraTerm d e = true) (hf : WellScopedChoraTerm d f = true) :
    WellScopedChora d cd (origSatFormBotExtraF.{u} a b c d' e f) = true :=
  wellScopedChora_mono_cd (Nat.zero_le cd) (origCodeBotF_wellScoped.{u} hf)

theorem origSatFormBotExtraF_noTr.{u} (a b c d e f : ChoraTerm) :
    noTr (origSatFormBotExtraF.{u} a b c d e f) = true :=
  origCodeBotF_noTr.{u} f

theorem origSatFormMemExtraF_wellScoped.{u} {d cd : ℕ} {useTheta : Bool}
    {a b c d' e f : ChoraTerm}
    (ha : WellScopedChoraTerm d a = true) (hb : WellScopedChoraTerm d b = true)
    (hc : WellScopedChoraTerm d c = true) (hd : WellScopedChoraTerm d d' = true)
    (he : WellScopedChoraTerm d e = true) (hf : WellScopedChoraTerm d f = true) :
    WellScopedChora d cd (origSatFormMemExtraF.{u} useTheta a b c d' e f) = true := by
  unfold origSatFormMemExtraF
  apply andF_wellScoped
  · exact wellScopedChora_mono_cd (Nat.zero_le cd)
      (origSyntaxChildF_wellScoped (useTheta := useTheta) hd)
  apply andF_wellScoped
  · exact wellScopedChora_mono_cd (Nat.zero_le cd)
      (origSyntaxChildF_wellScoped (useTheta := useTheta) he)
  · exact wellScopedChora_mono_cd (Nat.zero_le cd) (origCodeMemF_wellScoped hd he hf)

theorem origSatFormMemExtraF_noTr.{u} (useTheta : Bool) (a b c d e f : ChoraTerm) :
    noTr (origSatFormMemExtraF.{u} useTheta a b c d e f) = true := by
  unfold origSatFormMemExtraF
  simp [andF, noTr, origSyntaxChildF_noTr, origCodeMemF_noTr]

theorem origSatFormRelExtraF_wellScoped.{u} {d cd : ℕ} {useTheta : Bool}
    {a b c d' e f : ChoraTerm}
    (ha : WellScopedChoraTerm d a = true) (hb : WellScopedChoraTerm d b = true)
    (hc : WellScopedChoraTerm d c = true) (hd : WellScopedChoraTerm d d' = true)
    (he : WellScopedChoraTerm d e = true) (hf : WellScopedChoraTerm d f = true) :
    WellScopedChora d cd (origSatFormRelExtraF.{u} useTheta a b c d' e f) = true :=
  wellScopedChora_mono_cd (Nat.zero_le cd) (origCodeRelShapeF_wellScoped hd hf)

theorem origSatFormRelExtraF_noTr.{u} (useTheta : Bool) (a b c d e f : ChoraTerm) :
    noTr (origSatFormRelExtraF.{u} useTheta a b c d e f) = true :=
  origCodeRelShapeF_noTr useTheta d f

theorem origSatFormNegExtraF_wellScoped.{u} {d cd : ℕ} {useTheta : Bool}
    {a b c d' e f : ChoraTerm}
    (ha : WellScopedChoraTerm d a = true) (hb : WellScopedChoraTerm d b = true)
    (hc : WellScopedChoraTerm d c = true) (hd : WellScopedChoraTerm d d' = true)
    (he : WellScopedChoraTerm d e = true) (hf : WellScopedChoraTerm d f = true) :
    WellScopedChora d cd (origSatFormNegExtraF.{u} useTheta a b c d' e f) = true := by
  unfold origSatFormNegExtraF
  apply andF_wellScoped
  · exact wellScopedChora_mono_cd (Nat.zero_le cd)
      (origSyntaxChildF_wellScoped (useTheta := useTheta) hd)
  · exact wellScopedChora_mono_cd (Nat.zero_le cd) (origCodeNegF_wellScoped hd hf)

theorem origSatFormNegExtraF_noTr.{u} (useTheta : Bool) (a b c d e f : ChoraTerm) :
    noTr (origSatFormNegExtraF.{u} useTheta a b c d e f) = true := by
  unfold origSatFormNegExtraF
  simp [andF, noTr, origSyntaxChildF_noTr, origCodeNegF_noTr]

theorem origSatFormImpExtraF_wellScoped.{u} {d cd : ℕ} {useTheta : Bool}
    {a b c d' e f : ChoraTerm}
    (ha : WellScopedChoraTerm d a = true) (hb : WellScopedChoraTerm d b = true)
    (hc : WellScopedChoraTerm d c = true) (hd : WellScopedChoraTerm d d' = true)
    (he : WellScopedChoraTerm d e = true) (hf : WellScopedChoraTerm d f = true) :
    WellScopedChora d cd (origSatFormImpExtraF.{u} useTheta a b c d' e f) = true := by
  unfold origSatFormImpExtraF
  apply andF_wellScoped
  · exact wellScopedChora_mono_cd (Nat.zero_le cd)
      (origSyntaxChildF_wellScoped (useTheta := useTheta) hd)
  apply andF_wellScoped
  · exact wellScopedChora_mono_cd (Nat.zero_le cd)
      (origSyntaxChildF_wellScoped (useTheta := useTheta) he)
  · exact wellScopedChora_mono_cd (Nat.zero_le cd) (origCodeImpF_wellScoped hd he hf)

theorem origSatFormImpExtraF_noTr.{u} (useTheta : Bool) (a b c d e f : ChoraTerm) :
    noTr (origSatFormImpExtraF.{u} useTheta a b c d e f) = true := by
  unfold origSatFormImpExtraF
  simp [andF, noTr, origSyntaxChildF_noTr, origCodeImpF_noTr]

theorem origSatFormExExtraF_wellScoped.{u} {d cd : ℕ} {useTheta : Bool}
    {a b c d' e f : ChoraTerm}
    (ha : WellScopedChoraTerm d a = true) (hb : WellScopedChoraTerm d b = true)
    (hc : WellScopedChoraTerm d c = true) (hd : WellScopedChoraTerm d d' = true)
    (he : WellScopedChoraTerm d e = true) (hf : WellScopedChoraTerm d f = true) :
    WellScopedChora d cd (origSatFormExExtraF.{u} useTheta a b c d' e f) = true := by
  unfold origSatFormExExtraF
  apply andF_wellScoped
  · exact wellScopedChora_mono_cd (Nat.zero_le cd) (stdNatF_wellScoped hd)
  apply andF_wellScoped
  · exact wellScopedChora_mono_cd (Nat.zero_le cd)
      (origSyntaxChildF_wellScoped (useTheta := useTheta) he)
  · exact wellScopedChora_mono_cd (Nat.zero_le cd) (origCodeExF_wellScoped hd he hf)

theorem origSatFormExExtraF_noTr.{u} (useTheta : Bool) (a b c d e f : ChoraTerm) :
    noTr (origSatFormExExtraF.{u} useTheta a b c d e f) = true := by
  unfold origSatFormExExtraF
  simp [andF, noTr, stdNatF_noTr, origSyntaxChildF_noTr, origCodeExF_noTr]

/-! ## Well-scopedness and truth-freeness of the clause right-hand sides -/

theorem origSatFormBotRhsF_wellScoped {d cd : ℕ} {a b c d' e f : ChoraTerm}
    (ha : WellScopedChoraTerm d a = true) (hb : WellScopedChoraTerm d b = true)
    (hc : WellScopedChoraTerm d c = true) (hd : WellScopedChoraTerm d d' = true)
    (he : WellScopedChoraTerm d e = true) (hf : WellScopedChoraTerm d f = true) :
    WellScopedChora d cd (origSatFormBotRhsF a b c d' e f) = true :=
  notF_wellScoped (eqF_wellScoped hb hb)

theorem origSatFormBotRhsF_noTr (a b c d e f : ChoraTerm) :
    noTr (origSatFormBotRhsF a b c d e f) = true := by
  unfold origSatFormBotRhsF
  simp [notF, noTr]

theorem origSatFormMemRhsF_wellScoped {d cd : ℕ} {cIdx : ChoraIndex}
    (hcd : cIdx.toNat < cd) {a b c d' e f : ChoraTerm}
    (ha : WellScopedChoraTerm d a = true) (hb : WellScopedChoraTerm d b = true)
    (hc : WellScopedChoraTerm d c = true) (hd : WellScopedChoraTerm d d' = true)
    (he : WellScopedChoraTerm d e = true) (hf : WellScopedChoraTerm d f = true) :
    WellScopedChora d cd (origSatFormMemRhsF cIdx a b c d' e f) = true := by
  unfold origSatFormMemRhsF
  apply existsF_wellScoped; apply existsF_wellScoped
  apply andF_wellScoped
  · exact baseF_wellScoped (wellScoped_var (d := d + 2) (k := 1) (by omega))
  apply andF_wellScoped
  · exact baseF_wellScoped (wellScoped_var (d := d + 2) (by omega))
  apply andF_wellScoped
  · exact origTermSatAtF_wellScoped (d := d + 2) (cd := cd) (cIdx := cIdx) hcd
      (wellScoped_liftTerm 2 ha) (wellScoped_liftTerm 2 hd)
      (wellScoped_var (d := d + 2) (k := 1) (by omega)) (wellScoped_liftTerm 2 hc)
  apply andF_wellScoped
  · exact origTermSatAtF_wellScoped (d := d + 2) (cd := cd) (cIdx := cIdx) hcd
      (wellScoped_liftTerm 2 ha) (wellScoped_liftTerm 2 he)
      (wellScoped_var (d := d + 2) (by omega)) (wellScoped_liftTerm 2 hc)
  · exact memF_wellScoped (wellScoped_var (d := d + 2) (k := 1) (by omega))
      (wellScoped_var (d := d + 2) (by omega))

theorem origSatFormMemRhsF_noTr (cIdx : ChoraIndex) (a b c d e f : ChoraTerm) :
    noTr (origSatFormMemRhsF cIdx a b c d e f) = true := by
  unfold origSatFormMemRhsF
  simp [existsF, andF, noTr, baseF_noTr, origTermSatAtF_noTr]

theorem origSatFormRelRhsF_wellScoped {d cd : ℕ} {a b c d' e f : ChoraTerm}
    (ha : WellScopedChoraTerm d a = true) (hb : WellScopedChoraTerm d b = true)
    (hc : WellScopedChoraTerm d c = true) (hd : WellScopedChoraTerm d d' = true)
    (he : WellScopedChoraTerm d e = true) (hf : WellScopedChoraTerm d f = true) :
    WellScopedChora d cd (origSatFormRelRhsF a b c d' e f) = true :=
  notF_wellScoped (eqF_wellScoped hb hb)

theorem origSatFormRelRhsF_noTr (a b c d e f : ChoraTerm) :
    noTr (origSatFormRelRhsF a b c d e f) = true := by
  unfold origSatFormRelRhsF
  simp [notF, noTr]

theorem origSatFormNegRhsF_wellScoped {d cd : ℕ} {cIdx : ChoraIndex}
    (hcd : cIdx.toNat < cd) {a b c d' e f : ChoraTerm}
    (ha : WellScopedChoraTerm d a = true) (hb : WellScopedChoraTerm d b = true)
    (hc : WellScopedChoraTerm d c = true) (hd : WellScopedChoraTerm d d' = true)
    (he : WellScopedChoraTerm d e = true) (hf : WellScopedChoraTerm d f = true) :
    WellScopedChora d cd (origSatFormNegRhsF cIdx a b c d' e f) = true :=
  notF_wellScoped (origFormSatAtF_wellScoped (d := d) (cd := cd) (cIdx := cIdx) hcd
    ha hd hc)

theorem origSatFormNegRhsF_noTr (cIdx : ChoraIndex) (a b c d e f : ChoraTerm) :
    noTr (origSatFormNegRhsF cIdx a b c d e f) = true :=
  origFormSatAtF_noTr cIdx a d c

theorem origSatFormImpRhsF_wellScoped {d cd : ℕ} {cIdx : ChoraIndex}
    (hcd : cIdx.toNat < cd) {a b c d' e f : ChoraTerm}
    (ha : WellScopedChoraTerm d a = true) (hb : WellScopedChoraTerm d b = true)
    (hc : WellScopedChoraTerm d c = true) (hd : WellScopedChoraTerm d d' = true)
    (he : WellScopedChoraTerm d e = true) (hf : WellScopedChoraTerm d f = true) :
    WellScopedChora d cd (origSatFormImpRhsF cIdx a b c d' e f) = true :=
  impF_wellScoped
    (origFormSatAtF_wellScoped (d := d) (cd := cd) (cIdx := cIdx) hcd ha hd hc)
    (origFormSatAtF_wellScoped (d := d) (cd := cd) (cIdx := cIdx) hcd ha he hc)

theorem origSatFormImpRhsF_noTr (cIdx : ChoraIndex) (a b c d e f : ChoraTerm) :
    noTr (origSatFormImpRhsF cIdx a b c d e f) = true := by
  unfold origSatFormImpRhsF
  simp [impF, noTr, origFormSatAtF_noTr]

theorem origSatFormExRhsF_wellScoped {d cd : ℕ} {cIdx : ChoraIndex}
    (hcd : cIdx.toNat < cd) {a b c d' e f : ChoraTerm}
    (ha : WellScopedChoraTerm d a = true) (hb : WellScopedChoraTerm d b = true)
    (hc : WellScopedChoraTerm d c = true) (hd : WellScopedChoraTerm d d' = true)
    (he : WellScopedChoraTerm d e = true) (hf : WellScopedChoraTerm d f = true) :
    WellScopedChora d cd (origSatFormExRhsF cIdx a b c d' e f) = true := by
  unfold origSatFormExRhsF
  apply existsF_wellScoped; apply existsF_wellScoped
  apply andF_wellScoped
  · exact baseF_wellScoped (wellScoped_var (d := d + 2) (k := 1) (by omega))
  apply andF_wellScoped
  · exact memF_wellScoped (wellScoped_var (d := d + 2) (k := 1) (by omega))
      (wellScoped_liftTerm 2 hb)
  apply andF_wellScoped
  · exact wellScopedChora_mono_cd (Nat.zero_le cd)
      (isBlock1F_wellScoped (wellScoped_var (d := d + 2) (by omega)))
  apply andF_wellScoped
  · exact wellScopedChora_mono_cd (Nat.zero_le cd)
      (isLayer12LikeF_wellScoped (wellScoped_var (d := d + 2) (by omega)))
  apply andF_wellScoped
  · exact wellScopedChora_mono_cd (Nat.zero_le cd)
      (envUpdateF_wellScoped (wellScoped_liftTerm 2 hc) (wellScoped_liftTerm 2 hd)
        (wellScoped_var (d := d + 2) (k := 1) (by omega))
        (wellScoped_var (d := d + 2) (by omega)))
  · exact origFormSatAtF_wellScoped (d := d + 2) (cd := cd) (cIdx := cIdx) hcd
      (wellScoped_liftTerm 2 ha) (wellScoped_liftTerm 2 he)
      (wellScoped_var (d := d + 2) (by omega))

theorem origSatFormExRhsF_noTr (cIdx : ChoraIndex) (a b c d e f : ChoraTerm) :
    noTr (origSatFormExRhsF cIdx a b c d e f) = true := by
  unfold origSatFormExRhsF
  simp [existsF, andF, noTr, baseF_noTr, isBlock1F_noTr, isLayer12LikeF_noTr,
    envUpdateF_noTr, origFormSatAtF_noTr]

/-! ## Guarded clause extensions

The payload and code arguments of a formula clause are standard natural
numbers.  The unguarded extensions only compare them through the code-shape
relations; a nonstandard base object could satisfy those relations.  The
following guarded extensions add the numeric `stdNatF` guards used by the
clause rules, exactly as on the term side. -/

/-- Guarded extension for the false-formula clause. -/
noncomputable def origSatFormBotExtraGF.{u} (a b c d e f : ChoraTerm) : ChoraFormula :=
  andF (stdNatF f) (origSatFormBotExtraF.{u} a b c d e f)

/-- Guarded extension for the membership clause. -/
noncomputable def origSatFormMemExtraGF.{u} (useTheta : Bool) (a b c d e f : ChoraTerm) :
    ChoraFormula :=
  andF (stdNatF d) (andF (stdNatF e) (andF (stdNatF f)
    (origSatFormMemExtraF.{u} useTheta a b c d e f)))

/-- Guarded extension for the relation-application clause. -/
noncomputable def origSatFormRelExtraGF.{u} (useTheta : Bool) (a b c d e f : ChoraTerm) :
    ChoraFormula :=
  andF (stdNatF d) (andF (stdNatF f)
    (origSatFormRelExtraF.{u} useTheta a b c d e f))

/-- Guarded extension for the negation clause. -/
noncomputable def origSatFormNegExtraGF.{u} (useTheta : Bool) (a b c d e f : ChoraTerm) :
    ChoraFormula :=
  andF (stdNatF d) (andF (stdNatF f)
    (origSatFormNegExtraF.{u} useTheta a b c d e f))

/-- Guarded extension for the implication clause. -/
noncomputable def origSatFormImpExtraGF.{u} (useTheta : Bool) (a b c d e f : ChoraTerm) :
    ChoraFormula :=
  andF (stdNatF d) (andF (stdNatF e) (andF (stdNatF f)
    (origSatFormImpExtraF.{u} useTheta a b c d e f)))

/-- Guarded extension for the existential-quantifier clause. -/
noncomputable def origSatFormExExtraGF.{u} (useTheta : Bool) (a b c d e f : ChoraTerm) :
    ChoraFormula :=
  andF (stdNatF e) (andF (stdNatF f)
    (origSatFormExExtraF.{u} useTheta a b c d e f))

theorem origSatFormBotExtraGF_wellScoped.{u} {d cd : ℕ} {a b c d' e f : ChoraTerm}
    (ha : WellScopedChoraTerm d a = true) (hb : WellScopedChoraTerm d b = true)
    (hc : WellScopedChoraTerm d c = true) (hd : WellScopedChoraTerm d d' = true)
    (he : WellScopedChoraTerm d e = true) (hf : WellScopedChoraTerm d f = true) :
    WellScopedChora d cd (origSatFormBotExtraGF.{u} a b c d' e f) = true := by
  unfold origSatFormBotExtraGF
  apply andF_wellScoped
  · exact wellScopedChora_mono_cd (Nat.zero_le cd) (stdNatF_wellScoped hf)
  · exact origSatFormBotExtraF_wellScoped ha hb hc hd he hf

theorem origSatFormBotExtraGF_noTr.{u} (a b c d e f : ChoraTerm) :
    noTr (origSatFormBotExtraGF.{u} a b c d e f) = true := by
  unfold origSatFormBotExtraGF
  exact andF_noTr (stdNatF_noTr f) (origSatFormBotExtraF_noTr a b c d e f)

theorem origSatFormMemExtraGF_wellScoped.{u} {d cd : ℕ} {useTheta : Bool}
    {a b c d' e f : ChoraTerm}
    (ha : WellScopedChoraTerm d a = true) (hb : WellScopedChoraTerm d b = true)
    (hc : WellScopedChoraTerm d c = true) (hd : WellScopedChoraTerm d d' = true)
    (he : WellScopedChoraTerm d e = true) (hf : WellScopedChoraTerm d f = true) :
    WellScopedChora d cd (origSatFormMemExtraGF.{u} useTheta a b c d' e f) = true := by
  unfold origSatFormMemExtraGF
  apply andF_wellScoped
  · exact wellScopedChora_mono_cd (Nat.zero_le cd) (stdNatF_wellScoped hd)
  apply andF_wellScoped
  · exact wellScopedChora_mono_cd (Nat.zero_le cd) (stdNatF_wellScoped he)
  apply andF_wellScoped
  · exact wellScopedChora_mono_cd (Nat.zero_le cd) (stdNatF_wellScoped hf)
  · exact origSatFormMemExtraF_wellScoped ha hb hc hd he hf

theorem origSatFormMemExtraGF_noTr.{u} (useTheta : Bool) (a b c d e f : ChoraTerm) :
    noTr (origSatFormMemExtraGF.{u} useTheta a b c d e f) = true := by
  unfold origSatFormMemExtraGF
  exact andF_noTr (stdNatF_noTr d) (andF_noTr (stdNatF_noTr e)
    (andF_noTr (stdNatF_noTr f) (origSatFormMemExtraF_noTr useTheta a b c d e f)))

theorem origSatFormRelExtraGF_wellScoped.{u} {d cd : ℕ} {useTheta : Bool}
    {a b c d' e f : ChoraTerm}
    (ha : WellScopedChoraTerm d a = true) (hb : WellScopedChoraTerm d b = true)
    (hc : WellScopedChoraTerm d c = true) (hd : WellScopedChoraTerm d d' = true)
    (he : WellScopedChoraTerm d e = true) (hf : WellScopedChoraTerm d f = true) :
    WellScopedChora d cd (origSatFormRelExtraGF.{u} useTheta a b c d' e f) = true := by
  unfold origSatFormRelExtraGF
  apply andF_wellScoped
  · exact wellScopedChora_mono_cd (Nat.zero_le cd) (stdNatF_wellScoped hd)
  apply andF_wellScoped
  · exact wellScopedChora_mono_cd (Nat.zero_le cd) (stdNatF_wellScoped hf)
  · exact origSatFormRelExtraF_wellScoped ha hb hc hd he hf

theorem origSatFormRelExtraGF_noTr.{u} (useTheta : Bool) (a b c d e f : ChoraTerm) :
    noTr (origSatFormRelExtraGF.{u} useTheta a b c d e f) = true := by
  unfold origSatFormRelExtraGF
  exact andF_noTr (stdNatF_noTr d) (andF_noTr (stdNatF_noTr f)
    (origSatFormRelExtraF_noTr useTheta a b c d e f))

theorem origSatFormNegExtraGF_wellScoped.{u} {d cd : ℕ} {useTheta : Bool}
    {a b c d' e f : ChoraTerm}
    (ha : WellScopedChoraTerm d a = true) (hb : WellScopedChoraTerm d b = true)
    (hc : WellScopedChoraTerm d c = true) (hd : WellScopedChoraTerm d d' = true)
    (he : WellScopedChoraTerm d e = true) (hf : WellScopedChoraTerm d f = true) :
    WellScopedChora d cd (origSatFormNegExtraGF.{u} useTheta a b c d' e f) = true := by
  unfold origSatFormNegExtraGF
  apply andF_wellScoped
  · exact wellScopedChora_mono_cd (Nat.zero_le cd) (stdNatF_wellScoped hd)
  apply andF_wellScoped
  · exact wellScopedChora_mono_cd (Nat.zero_le cd) (stdNatF_wellScoped hf)
  · exact origSatFormNegExtraF_wellScoped ha hb hc hd he hf

theorem origSatFormNegExtraGF_noTr.{u} (useTheta : Bool) (a b c d e f : ChoraTerm) :
    noTr (origSatFormNegExtraGF.{u} useTheta a b c d e f) = true := by
  unfold origSatFormNegExtraGF
  exact andF_noTr (stdNatF_noTr d) (andF_noTr (stdNatF_noTr f)
    (origSatFormNegExtraF_noTr useTheta a b c d e f))

theorem origSatFormImpExtraGF_wellScoped.{u} {d cd : ℕ} {useTheta : Bool}
    {a b c d' e f : ChoraTerm}
    (ha : WellScopedChoraTerm d a = true) (hb : WellScopedChoraTerm d b = true)
    (hc : WellScopedChoraTerm d c = true) (hd : WellScopedChoraTerm d d' = true)
    (he : WellScopedChoraTerm d e = true) (hf : WellScopedChoraTerm d f = true) :
    WellScopedChora d cd (origSatFormImpExtraGF.{u} useTheta a b c d' e f) = true := by
  unfold origSatFormImpExtraGF
  apply andF_wellScoped
  · exact wellScopedChora_mono_cd (Nat.zero_le cd) (stdNatF_wellScoped hd)
  apply andF_wellScoped
  · exact wellScopedChora_mono_cd (Nat.zero_le cd) (stdNatF_wellScoped he)
  apply andF_wellScoped
  · exact wellScopedChora_mono_cd (Nat.zero_le cd) (stdNatF_wellScoped hf)
  · exact origSatFormImpExtraF_wellScoped ha hb hc hd he hf

theorem origSatFormImpExtraGF_noTr.{u} (useTheta : Bool) (a b c d e f : ChoraTerm) :
    noTr (origSatFormImpExtraGF.{u} useTheta a b c d e f) = true := by
  unfold origSatFormImpExtraGF
  exact andF_noTr (stdNatF_noTr d) (andF_noTr (stdNatF_noTr e)
    (andF_noTr (stdNatF_noTr f) (origSatFormImpExtraF_noTr useTheta a b c d e f)))

theorem origSatFormExExtraGF_wellScoped.{u} {d cd : ℕ} {useTheta : Bool}
    {a b c d' e f : ChoraTerm}
    (ha : WellScopedChoraTerm d a = true) (hb : WellScopedChoraTerm d b = true)
    (hc : WellScopedChoraTerm d c = true) (hd : WellScopedChoraTerm d d' = true)
    (he : WellScopedChoraTerm d e = true) (hf : WellScopedChoraTerm d f = true) :
    WellScopedChora d cd (origSatFormExExtraGF.{u} useTheta a b c d' e f) = true := by
  unfold origSatFormExExtraGF
  apply andF_wellScoped
  · exact wellScopedChora_mono_cd (Nat.zero_le cd) (stdNatF_wellScoped he)
  apply andF_wellScoped
  · exact wellScopedChora_mono_cd (Nat.zero_le cd) (stdNatF_wellScoped hf)
  · exact origSatFormExExtraF_wellScoped ha hb hc hd he hf

theorem origSatFormExExtraGF_noTr.{u} (useTheta : Bool) (a b c d e f : ChoraTerm) :
    noTr (origSatFormExExtraGF.{u} useTheta a b c d e f) = true := by
  unfold origSatFormExExtraGF
  exact andF_noTr (stdNatF_noTr e) (andF_noTr (stdNatF_noTr f)
    (origSatFormExExtraF_noTr useTheta a b c d e f))
