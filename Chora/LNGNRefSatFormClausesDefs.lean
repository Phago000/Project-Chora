/-
Copyright (c) 2026 Project Chora. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Project Chora
-/
module

public import Chora.LNGNRefSatTermClauses

/-!
# Object-language relative formula Tarski clauses

The four formula clauses (equality/membership, negation, conjunction,
quantification) share the guarded universe segment chosen by `iv`.  The
well-scopedness side conditions are pushed into the object language through
the quantifier-lightened wrappers `wLngnTermAtF`, `wLngnFormAtF` and
`wLngnFormSuccAtF`, so the outer quantifier prefix stays small.

This file currently contains the object-language clauses together with
their structural well-scopedness, truth-atom-freeness and length bounds.
-/

set_option linter.style.longLine false
set_option linter.unusedSimpArgs false
set_option linter.style.multiGoal false
set_option linter.longDeclaration false
@[expose] public section

universe u

/-! ## Shared formula guard -/

/-- Object-language guard shared by the relative formula clauses. -/
def refFormGuardF (i u E depth a : ChoraTerm) : ChoraFormula :=
  andF (univCarrierAtF i u)
    (andF (isEnvOfDepthInUF E depth u) (andF (baseF a) (.m a u)))

theorem refFormGuardF_wellScoped {d : ℕ} {i u E depth a : ChoraTerm}
    (hi : WellScopedChoraTerm d i = true)
    (hu : WellScopedChoraTerm d u = true)
    (hE : WellScopedChoraTerm d E = true)
    (hd : WellScopedChoraTerm d depth = true)
    (ha : WellScopedChoraTerm d a = true) :
    WellScopedChora d 0 (refFormGuardF i u E depth a) = true := by
  unfold refFormGuardF
  apply andF_wellScoped
  · exact univCarrierAtF_wellScoped hi hu
  apply andF_wellScoped
  · exact isEnvOfDepthInUF_wellScoped hE hd hu
  apply andF_wellScoped
  · exact baseF_wellScoped ha
  · exact memF_wellScoped ha hu

theorem refFormGuardF_noTr (i u E depth a : ChoraTerm) :
    noTr (refFormGuardF i u E depth a) = true := by
  simp [refFormGuardF, andF, noTr, univCarrierAtF_noTr,
    isEnvOfDepthInUF_noTr, baseF_noTr]

theorem refFormGuardF_len_le (i u E depth a : ChoraTerm) :
    (refFormGuardF i u E depth a).len ≤ 1000000000000 *
      ((encodeChoraTerm i).length + (encodeChoraTerm u).length +
        (encodeChoraTerm E).length + (encodeChoraTerm depth).length +
        (encodeChoraTerm a).length) + 100000000000000 := by
  have huc := univCarrierAtF_len_le i u
  have henv := isEnvOfDepthInUF_len_le E depth u
  have hba := baseF_len_le a
  have hm := memF_len a u
  simp only [refFormGuardF, andF_len]
  omega

/-! ## Right-hand sides of the formula clauses -/

/-- Right-hand side of the two atomic formula clauses. -/
def refFormAtomRHSF (isMem : Bool) (i t₁ t₂ a E : ChoraTerm) : ChoraFormula :=
  existsF (existsF (andF (baseF (var 1))
    (andF (baseF (var 0))
      (andF (refTermSatF (liftTerm 2 i) (liftTerm 2 t₁) (liftTerm 2 a)
          (var 1) (liftTerm 2 E))
        (andF (refTermSatF (liftTerm 2 i) (liftTerm 2 t₂) (liftTerm 2 a)
            (var 0) (liftTerm 2 E))
          (if isMem then .m (var 1) (var 0) else .e (var 1) (var 0)))))))

/-- Right-hand side of the universal-quantifier formula clause. -/
def refFormQRHSF (i u E a fc : ChoraTerm) : ChoraFormula :=
  existsF (existsF (andF (baseF (var 1))
    (andF (.m (var 1) (liftTerm 2 u))
      (andF (isBlock1F (var 0))
        (andF (isLayer12LikeF (var 0))
          (andF (envPushF (liftTerm 2 E) (var 1) (var 0))
            (refFormSatF (liftTerm 2 i) (liftTerm 2 fc) (liftTerm 2 a)
              (var 0))))))))

private theorem refFormAtomRHSF_wellScoped {d : ℕ} {isMem : Bool}
    {i t₁ t₂ a E : ChoraTerm}
    (hi : WellScopedChoraTerm d i = true)
    (ht₁ : WellScopedChoraTerm d t₁ = true)
    (ht₂ : WellScopedChoraTerm d t₂ = true)
    (ha : WellScopedChoraTerm d a = true)
    (hE : WellScopedChoraTerm d E = true) :
    WellScopedChora d 1 (refFormAtomRHSF isMem i t₁ t₂ a E) = true := by
  unfold refFormAtomRHSF
  apply existsF_wellScoped
  apply existsF_wellScoped
  apply andF_wellScoped
  · exact wellScopedChora_mono_cd (Nat.zero_le 1)
      (baseF_wellScoped (wellScoped_var (d := d + 2) (k := 1) (by omega)))
  apply andF_wellScoped
  · exact wellScopedChora_mono_cd (Nat.zero_le 1)
      (baseF_wellScoped (wellScoped_var (d := d + 2) (by omega)))
  apply andF_wellScoped
  · exact refTermSatF_wellScoped
      (wellScoped_liftTerm 2 hi) (wellScoped_liftTerm 2 ht₁)
      (wellScoped_liftTerm 2 ha)
      (wellScoped_var (d := d + 2) (k := 1) (by omega))
      (wellScoped_liftTerm 2 hE)
  apply andF_wellScoped
  · exact refTermSatF_wellScoped
      (wellScoped_liftTerm 2 hi) (wellScoped_liftTerm 2 ht₂)
      (wellScoped_liftTerm 2 ha)
      (wellScoped_var (d := d + 2) (by omega))
      (wellScoped_liftTerm 2 hE)
  · cases isMem with
    | false =>
        exact wellScopedChora_mono_cd (Nat.zero_le 1)
          (eqF_wellScoped (wellScoped_var (d := d + 2) (k := 1) (by omega))
            (wellScoped_var (d := d + 2) (by omega)))
    | true =>
        exact wellScopedChora_mono_cd (Nat.zero_le 1)
          (memF_wellScoped (wellScoped_var (d := d + 2) (k := 1) (by omega))
            (wellScoped_var (d := d + 2) (by omega)))

private theorem refFormAtomRHSF_noTr (isMem : Bool) (i t₁ t₂ a E : ChoraTerm) :
    noTr (refFormAtomRHSF isMem i t₁ t₂ a E) = true := by
  cases isMem <;>
    simp [refFormAtomRHSF, existsF, andF, noTr, baseF_noTr, refTermSatF_noTr]

private theorem refFormAtomRHSF_len_le (isMem : Bool)
    (i t₁ t₂ a E : ChoraTerm) :
    (refFormAtomRHSF isMem i t₁ t₂ a E).len ≤ 10000000000000 *
      ((encodeChoraTerm i).length + (encodeChoraTerm t₁).length +
        (encodeChoraTerm t₂).length + (encodeChoraTerm a).length +
        (encodeChoraTerm E).length) + 100000000000000 := by
  have h1 := refTermSatF_len_le (liftTerm 2 i) (liftTerm 2 t₁) (liftTerm 2 a)
    (var 1) (liftTerm 2 E)
  have h2 := refTermSatF_len_le (liftTerm 2 i) (liftTerm 2 t₂) (liftTerm 2 a)
    (var 0) (liftTerm 2 E)
  have hi := liftTerm_len_le 2 i
  have ht₁ := liftTerm_len_le 2 t₁
  have ht₂ := liftTerm_len_le 2 t₂
  have ha := liftTerm_len_le 2 a
  have hE := liftTerm_len_le 2 E
  have hb1 := baseF_len_le (var 1)
  have hb0 := baseF_len_le (var 0)
  have hv0 := var_len 0
  have hv1 := var_len 1
  have hrel : (if isMem then ChoraFormula.m (var 1) (var 0)
      else ChoraFormula.e (var 1) (var 0)).len ≤
      (encodeChoraTerm (var 1)).length + (encodeChoraTerm (var 0)).length + 3 := by
    cases isMem <;> simp [memF_len, eqF_len]
  simp only [refFormAtomRHSF, existsF_len, andF_len]
  omega

private theorem refFormQRHSF_wellScoped {d : ℕ} {i u E a fc : ChoraTerm}
    (hi : WellScopedChoraTerm d i = true)
    (hu : WellScopedChoraTerm d u = true)
    (hE : WellScopedChoraTerm d E = true)
    (ha : WellScopedChoraTerm d a = true)
    (hfc : WellScopedChoraTerm d fc = true) :
    WellScopedChora d 1 (refFormQRHSF i u E a fc) = true := by
  unfold refFormQRHSF
  apply existsF_wellScoped
  apply existsF_wellScoped
  apply andF_wellScoped
  · exact wellScopedChora_mono_cd (Nat.zero_le 1)
      (baseF_wellScoped (wellScoped_var (d := d + 2) (k := 1) (by omega)))
  apply andF_wellScoped
  · exact wellScopedChora_mono_cd (Nat.zero_le 1)
      (memF_wellScoped (wellScoped_var (d := d + 2) (k := 1) (by omega))
        (wellScoped_liftTerm 2 hu))
  apply andF_wellScoped
  · exact wellScopedChora_mono_cd (Nat.zero_le 1)
      (isBlock1F_wellScoped (wellScoped_var (d := d + 2) (by omega)))
  apply andF_wellScoped
  · exact wellScopedChora_mono_cd (Nat.zero_le 1)
      (isLayer12LikeF_wellScoped (wellScoped_var (d := d + 2) (by omega)))
  apply andF_wellScoped
  · exact wellScopedChora_mono_cd (Nat.zero_le 1)
      (envPushF_wellScoped (wellScoped_liftTerm 2 hE)
        (wellScoped_var (d := d + 2) (k := 1) (by omega))
        (wellScoped_var (d := d + 2) (by omega)))
  · exact refFormSatF_wellScoped
      (wellScoped_liftTerm 2 hi) (wellScoped_liftTerm 2 hfc)
      (wellScoped_liftTerm 2 ha)
      (wellScoped_var (d := d + 2) (by omega))

private theorem refFormQRHSF_noTr (i u E a fc : ChoraTerm) :
    noTr (refFormQRHSF i u E a fc) = true := by
  simp [refFormQRHSF, existsF, andF, noTr, baseF_noTr, isBlock1F_noTr,
    isLayer12LikeF_noTr, envPushF_noTr, refFormSatF_noTr]

private theorem refFormQRHSF_len_le (i u E a fc : ChoraTerm) :
    (refFormQRHSF i u E a fc).len ≤ 10000000000000 *
      ((encodeChoraTerm i).length + (encodeChoraTerm u).length +
        (encodeChoraTerm E).length + (encodeChoraTerm a).length +
        (encodeChoraTerm fc).length) + 100000000000000 := by
  have hf := refFormSatF_len_le (liftTerm 2 i) (liftTerm 2 fc)
    (liftTerm 2 a) (var 0)
  have hi := liftTerm_len_le 2 i
  have hu := liftTerm_len_le 2 u
  have hE := liftTerm_len_le 2 E
  have ha := liftTerm_len_le 2 a
  have hfc := liftTerm_len_le 2 fc
  have hb1 := baseF_len_le (var 1)
  have hm := memF_len (var 1) (liftTerm 2 u)
  have hblk := isBlock1F_len_le (var 0)
  have hlay := isLayer12LikeF_len_le (var 0)
  have hpush := envPushF_len_le (liftTerm 2 E) (var 1) (var 0)
  have hv0 := var_len 0
  have hv1 := var_len 1
  simp only [refFormQRHSF, existsF_len, andF_len]
  omega

/-! ## The four formula clauses -/

/-- Relative Tarski clause shared by equality and membership formulas. -/
def refSatFormAtomClauseF (isMem : Bool) : ChoraFormula :=
  forallF (forallF (forallF (forallF (forallF (forallF (forallF (forallF
    (impF (andF
        (refFormGuardF (var 7) (var 6) (var 5) (var 4) (var 3))
        (andF (wLngnTermAtF (var 2) (var 4))
          (andF (wLngnTermAtF (var 1) (var 4))
            (lngnTagPairF (if isMem then 1 else 0) (var 2) (var 1) (var 0)))))
      (iffF (refFormSatF (var 7) (var 0) (var 3) (var 5))
        (refFormAtomRHSF isMem (var 7) (var 2) (var 1) (var 3) (var 5)))))))))))

/-- Relative Tarski clause for negation. -/
def refSatFormNClauseF : ChoraFormula :=
  forallF (forallF (forallF (forallF (forallF (forallF (forallF
    (impF (andF
        (refFormGuardF (var 6) (var 5) (var 4) (var 3) (var 2))
        (andF (wLngnFormAtF (var 1) (var 3))
          (taggedCodeF 2 (var 1) (var 0))))
      (iffF (refFormSatF (var 6) (var 0) (var 2) (var 4))
        (notF (refFormSatF (var 6) (var 1) (var 2) (var 4)))))))))))

/-- Relative Tarski clause for conjunction. -/
def refSatFormCClauseF : ChoraFormula :=
  forallF (forallF (forallF (forallF (forallF (forallF (forallF (forallF
    (impF (andF
        (refFormGuardF (var 7) (var 6) (var 5) (var 4) (var 3))
        (andF (wLngnFormAtF (var 2) (var 4))
          (andF (wLngnFormAtF (var 1) (var 4))
            (lngnTagPairF 3 (var 2) (var 1) (var 0)))))
      (iffF (refFormSatF (var 7) (var 0) (var 3) (var 5))
        (andF (refFormSatF (var 7) (var 2) (var 3) (var 5))
          (refFormSatF (var 7) (var 1) (var 3) (var 5))))))))))))

/-- Relative Tarski clause for universal quantification. -/
def refSatFormQClauseF : ChoraFormula :=
  forallF (forallF (forallF (forallF (forallF (forallF (forallF
    (impF (andF
        (refFormGuardF (var 6) (var 5) (var 4) (var 3) (var 2))
        (andF (wLngnFormSuccAtF (var 1) (var 3))
          (taggedCodeF 4 (var 1) (var 0))))
      (iffF (refFormSatF (var 6) (var 0) (var 2) (var 4))
        (refFormQRHSF (var 6) (var 5) (var 4) (var 2) (var 1))))))))))

private theorem refSatFormAtomClauseF_wellScoped (isMem : Bool) :
    WellScopedChora 0 1 (refSatFormAtomClauseF isMem) = true := by
  unfold refSatFormAtomClauseF
  apply forallF_wellScoped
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
        (refFormGuardF_wellScoped
          (wellScoped_var (d := 8) (k := 7) (by omega))
          (wellScoped_var (d := 8) (k := 6) (by omega))
          (wellScoped_var (d := 8) (k := 5) (by omega))
          (wellScoped_var (d := 8) (k := 4) (by omega))
          (wellScoped_var (d := 8) (k := 3) (by omega)))
    apply andF_wellScoped
    · exact wellScopedChora_mono_cd (Nat.zero_le 1)
        (wLngnTermAtF_wellScoped (wellScoped_var (d := 8) (k := 2) (by omega))
          (wellScoped_var (d := 8) (k := 4) (by omega)))
    apply andF_wellScoped
    · exact wellScopedChora_mono_cd (Nat.zero_le 1)
        (wLngnTermAtF_wellScoped (wellScoped_var (d := 8) (k := 1) (by omega))
          (wellScoped_var (d := 8) (k := 4) (by omega)))
    · exact wellScopedChora_mono_cd (Nat.zero_le 1)
        (lngnTagPairF_wellScoped (tag := if isMem then 1 else 0)
          (wellScoped_var (d := 8) (k := 2) (by omega))
          (wellScoped_var (d := 8) (k := 1) (by omega))
          (wellScoped_var (d := 8) (by omega)))
  · apply iffF_wellScoped
    · exact refFormSatF_wellScoped
        (wellScoped_var (d := 8) (k := 7) (by omega))
        (wellScoped_var (d := 8) (by omega))
        (wellScoped_var (d := 8) (k := 3) (by omega))
        (wellScoped_var (d := 8) (k := 5) (by omega))
    · exact refFormAtomRHSF_wellScoped
        (wellScoped_var (d := 8) (k := 7) (by omega))
        (wellScoped_var (d := 8) (k := 2) (by omega))
        (wellScoped_var (d := 8) (k := 1) (by omega))
        (wellScoped_var (d := 8) (k := 3) (by omega))
        (wellScoped_var (d := 8) (k := 5) (by omega))

private theorem refSatFormNClauseF_wellScoped :
    WellScopedChora 0 1 refSatFormNClauseF = true := by
  unfold refSatFormNClauseF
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
        (refFormGuardF_wellScoped
          (wellScoped_var (d := 7) (k := 6) (by omega))
          (wellScoped_var (d := 7) (k := 5) (by omega))
          (wellScoped_var (d := 7) (k := 4) (by omega))
          (wellScoped_var (d := 7) (k := 3) (by omega))
          (wellScoped_var (d := 7) (k := 2) (by omega)))
    apply andF_wellScoped
    · exact wellScopedChora_mono_cd (Nat.zero_le 1)
        (wLngnFormAtF_wellScoped (wellScoped_var (d := 7) (k := 1) (by omega))
          (wellScoped_var (d := 7) (k := 3) (by omega)))
    · exact wellScopedChora_mono_cd (Nat.zero_le 1)
        (taggedCodeF_wellScoped (wellScoped_var (d := 7) (k := 1) (by omega))
          (wellScoped_var (d := 7) (by omega)))
  · apply iffF_wellScoped
    · exact refFormSatF_wellScoped
        (wellScoped_var (d := 7) (k := 6) (by omega))
        (wellScoped_var (d := 7) (by omega))
        (wellScoped_var (d := 7) (k := 2) (by omega))
        (wellScoped_var (d := 7) (k := 4) (by omega))
    · exact notF_wellScoped
        (refFormSatF_wellScoped
          (wellScoped_var (d := 7) (k := 6) (by omega))
          (wellScoped_var (d := 7) (k := 1) (by omega))
          (wellScoped_var (d := 7) (k := 2) (by omega))
          (wellScoped_var (d := 7) (k := 4) (by omega)))

private theorem refSatFormCClauseF_wellScoped :
    WellScopedChora 0 1 refSatFormCClauseF = true := by
  unfold refSatFormCClauseF
  apply forallF_wellScoped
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
        (refFormGuardF_wellScoped
          (wellScoped_var (d := 8) (k := 7) (by omega))
          (wellScoped_var (d := 8) (k := 6) (by omega))
          (wellScoped_var (d := 8) (k := 5) (by omega))
          (wellScoped_var (d := 8) (k := 4) (by omega))
          (wellScoped_var (d := 8) (k := 3) (by omega)))
    apply andF_wellScoped
    · exact wellScopedChora_mono_cd (Nat.zero_le 1)
        (wLngnFormAtF_wellScoped (wellScoped_var (d := 8) (k := 2) (by omega))
          (wellScoped_var (d := 8) (k := 4) (by omega)))
    apply andF_wellScoped
    · exact wellScopedChora_mono_cd (Nat.zero_le 1)
        (wLngnFormAtF_wellScoped (wellScoped_var (d := 8) (k := 1) (by omega))
          (wellScoped_var (d := 8) (k := 4) (by omega)))
    · exact wellScopedChora_mono_cd (Nat.zero_le 1)
        (lngnTagPairF_wellScoped (tag := 3)
          (wellScoped_var (d := 8) (k := 2) (by omega))
          (wellScoped_var (d := 8) (k := 1) (by omega))
          (wellScoped_var (d := 8) (by omega)))
  · apply iffF_wellScoped
    · exact refFormSatF_wellScoped
        (wellScoped_var (d := 8) (k := 7) (by omega))
        (wellScoped_var (d := 8) (by omega))
        (wellScoped_var (d := 8) (k := 3) (by omega))
        (wellScoped_var (d := 8) (k := 5) (by omega))
    · apply andF_wellScoped
      · exact refFormSatF_wellScoped
          (wellScoped_var (d := 8) (k := 7) (by omega))
          (wellScoped_var (d := 8) (k := 2) (by omega))
          (wellScoped_var (d := 8) (k := 3) (by omega))
          (wellScoped_var (d := 8) (k := 5) (by omega))
      · exact refFormSatF_wellScoped
          (wellScoped_var (d := 8) (k := 7) (by omega))
          (wellScoped_var (d := 8) (k := 1) (by omega))
          (wellScoped_var (d := 8) (k := 3) (by omega))
          (wellScoped_var (d := 8) (k := 5) (by omega))

private theorem refSatFormQClauseF_wellScoped :
    WellScopedChora 0 1 refSatFormQClauseF = true := by
  unfold refSatFormQClauseF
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
        (refFormGuardF_wellScoped
          (wellScoped_var (d := 7) (k := 6) (by omega))
          (wellScoped_var (d := 7) (k := 5) (by omega))
          (wellScoped_var (d := 7) (k := 4) (by omega))
          (wellScoped_var (d := 7) (k := 3) (by omega))
          (wellScoped_var (d := 7) (k := 2) (by omega)))
    apply andF_wellScoped
    · exact wellScopedChora_mono_cd (Nat.zero_le 1)
        (wLngnFormSuccAtF_wellScoped
          (wellScoped_var (d := 7) (k := 1) (by omega))
          (wellScoped_var (d := 7) (k := 3) (by omega)))
    · exact wellScopedChora_mono_cd (Nat.zero_le 1)
        (taggedCodeF_wellScoped (wellScoped_var (d := 7) (k := 1) (by omega))
          (wellScoped_var (d := 7) (by omega)))
  · apply iffF_wellScoped
    · exact refFormSatF_wellScoped
        (wellScoped_var (d := 7) (k := 6) (by omega))
        (wellScoped_var (d := 7) (by omega))
        (wellScoped_var (d := 7) (k := 2) (by omega))
        (wellScoped_var (d := 7) (k := 4) (by omega))
    · exact refFormQRHSF_wellScoped
        (wellScoped_var (d := 7) (k := 6) (by omega))
        (wellScoped_var (d := 7) (k := 5) (by omega))
        (wellScoped_var (d := 7) (k := 4) (by omega))
        (wellScoped_var (d := 7) (k := 2) (by omega))
        (wellScoped_var (d := 7) (k := 1) (by omega))

def refSatFormClosedF : ChoraFormula :=
  andF (refSatFormAtomClauseF false)
    (andF (refSatFormAtomClauseF true)
      (andF refSatFormNClauseF
        (andF refSatFormCClauseF refSatFormQClauseF)))

private theorem refSatFormClosedF_wellScoped :
    WellScopedChora 0 1 refSatFormClosedF = true := by
  unfold refSatFormClosedF
  apply andF_wellScoped
  · exact refSatFormAtomClauseF_wellScoped false
  apply andF_wellScoped
  · exact refSatFormAtomClauseF_wellScoped true
  apply andF_wellScoped
  · exact refSatFormNClauseF_wellScoped
  apply andF_wellScoped
  · exact refSatFormCClauseF_wellScoped
  · exact refSatFormQClauseF_wellScoped

/-! ## The combined closure formula -/

/-- The conjunction of the relative term clauses and the four formula clauses. -/
def refSatClosedF : ChoraFormula :=
  andF refSatTermClosedF refSatFormClosedF

private theorem refSatFormAtomClauseF_noTr (isMem : Bool) :
    noTr (refSatFormAtomClauseF isMem) = true := by
  unfold refSatFormAtomClauseF
  simp [forallF, impF, iffF, andF, noTr, refFormGuardF_noTr,
    wLngnTermAtF_noTr, lngnTagPairF_noTr, refFormSatF_noTr,
    refFormAtomRHSF_noTr]

private theorem refSatFormNClauseF_noTr :
    noTr refSatFormNClauseF = true := by
  unfold refSatFormNClauseF
  simp [forallF, impF, iffF, andF, notF, noTr, refFormGuardF_noTr,
    wLngnFormAtF_noTr, taggedCodeF_noTr, refFormSatF_noTr]

private theorem refSatFormCClauseF_noTr :
    noTr refSatFormCClauseF = true := by
  unfold refSatFormCClauseF
  simp [forallF, impF, iffF, andF, noTr, refFormGuardF_noTr,
    wLngnFormAtF_noTr, lngnTagPairF_noTr, refFormSatF_noTr]

private theorem refSatFormQClauseF_noTr :
    noTr refSatFormQClauseF = true := by
  unfold refSatFormQClauseF
  simp [forallF, impF, iffF, andF, noTr, refFormGuardF_noTr,
    wLngnFormSuccAtF_noTr, taggedCodeF_noTr, refFormSatF_noTr,
    refFormQRHSF_noTr]

private theorem refSatFormClosedF_noTr :
    noTr refSatFormClosedF = true := by
  unfold refSatFormClosedF
  simp [andF, noTr, refSatFormAtomClauseF_noTr, refSatFormNClauseF_noTr,
    refSatFormCClauseF_noTr, refSatFormQClauseF_noTr]

/-- The combined relative closure formula has no external truth atoms. -/
theorem refSatClosedF_noTr : noTr refSatClosedF = true := by
  unfold refSatClosedF
  simp [andF, noTr, refSatTermClosedF_noTr, refSatFormClosedF_noTr]

private theorem refSatFormAtomClauseF_len_le (isMem : Bool) :
    (refSatFormAtomClauseF isMem).len ≤ 1000000000000000000 := by
  have htag : (if isMem then 1 else 0) ≤ 1 := by cases isMem <;> simp
  have hg := refFormGuardF_len_le (var 7) (var 6) (var 5) (var 4) (var 3)
  have hw1 := wLngnTermAtF_len_le (var 2) (var 4)
  have hw2 := wLngnTermAtF_len_le (var 1) (var 4)
  have hp := lngnTagPairF_len_le (if isMem then 1 else 0) (var 2) (var 1) (var 0)
  have htl := refFormSatF_len_le (var 7) (var 0) (var 3) (var 5)
  have htr := refFormAtomRHSF_len_le isMem (var 7) (var 2) (var 1) (var 3) (var 5)
  have hv0 := var_len 0
  have hv1 := var_len 1
  have hv2 := var_len 2
  have hv3 := var_len 3
  have hv4 := var_len 4
  have hv5 := var_len 5
  have hv6 := var_len 6
  have hv7 := var_len 7
  simp only [refSatFormAtomClauseF, forallF_len, impF_len, andF_len, iffF_len]
  omega

private theorem refSatFormNClauseF_len_le :
    refSatFormNClauseF.len ≤ 1000000000000000000 := by
  have hg := refFormGuardF_len_le (var 6) (var 5) (var 4) (var 3) (var 2)
  have hw := wLngnFormAtF_len_le (var 1) (var 3)
  have ht := taggedCodeF_len_le 2 (var 1) (var 0)
  have htl := refFormSatF_len_le (var 6) (var 0) (var 2) (var 4)
  have htr := refFormSatF_len_le (var 6) (var 1) (var 2) (var 4)
  have hv0 := var_len 0
  have hv1 := var_len 1
  have hv2 := var_len 2
  have hv3 := var_len 3
  have hv4 := var_len 4
  have hv5 := var_len 5
  have hv6 := var_len 6
  simp only [refSatFormNClauseF, forallF_len, impF_len, andF_len, iffF_len,
    notF_len]
  omega

private theorem refSatFormCClauseF_len_le :
    refSatFormCClauseF.len ≤ 1000000000000000000 := by
  have hg := refFormGuardF_len_le (var 7) (var 6) (var 5) (var 4) (var 3)
  have hw1 := wLngnFormAtF_len_le (var 2) (var 4)
  have hw2 := wLngnFormAtF_len_le (var 1) (var 4)
  have hp := lngnTagPairF_len_le 3 (var 2) (var 1) (var 0)
  have htl := refFormSatF_len_le (var 7) (var 0) (var 3) (var 5)
  have ht1 := refFormSatF_len_le (var 7) (var 2) (var 3) (var 5)
  have ht2 := refFormSatF_len_le (var 7) (var 1) (var 3) (var 5)
  have hv0 := var_len 0
  have hv1 := var_len 1
  have hv2 := var_len 2
  have hv3 := var_len 3
  have hv4 := var_len 4
  have hv5 := var_len 5
  have hv6 := var_len 6
  have hv7 := var_len 7
  simp only [refSatFormCClauseF, forallF_len, impF_len, andF_len, iffF_len]
  omega

private theorem refSatFormQClauseF_len_le :
    refSatFormQClauseF.len ≤ 1000000000000000000 := by
  have hg := refFormGuardF_len_le (var 6) (var 5) (var 4) (var 3) (var 2)
  have hw := wLngnFormSuccAtF_len_le (var 1) (var 3)
  have ht := taggedCodeF_len_le 4 (var 1) (var 0)
  have htl := refFormSatF_len_le (var 6) (var 0) (var 2) (var 4)
  have htr := refFormQRHSF_len_le (var 6) (var 5) (var 4) (var 2) (var 1)
  have hv0 := var_len 0
  have hv1 := var_len 1
  have hv2 := var_len 2
  have hv3 := var_len 3
  have hv4 := var_len 4
  have hv5 := var_len 5
  have hv6 := var_len 6
  simp only [refSatFormQClauseF, forallF_len, impF_len, andF_len, iffF_len]
  omega

private theorem refSatFormClosedF_len_le :
    refSatFormClosedF.len ≤ 10000000000000000000 := by
  have ha := refSatFormAtomClauseF_len_le false
  have hm := refSatFormAtomClauseF_len_le true
  have hn := refSatFormNClauseF_len_le
  have hc := refSatFormCClauseF_len_le
  have hq := refSatFormQClauseF_len_le
  simp only [refSatFormClosedF, andF_len]
  omega

/-- The combined relative closure formula has length far below a googol. -/
theorem refSatClosedF_len_le : refSatClosedF.len ≤ 10 ^ 20 := by
  have ht := refSatTermClosedF_len_le
  have hf := refSatFormClosedF_len_le
  have hpow : (10 : ℕ) ^ 20 = 100000000000000000000 := by norm_num
  rw [hpow]
  simp only [refSatClosedF, andF_len]
  omega

/-- The combined relative closure formula is well-scoped. -/
theorem refSatClosedF_wellScoped :
    WellScopedChora 0 1 refSatClosedF = true := by
  unfold refSatClosedF
  apply andF_wellScoped
  · exact refSatTermClosedF_wellScoped
  · exact refSatFormClosedF_wellScoped

end
