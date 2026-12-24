/-
Copyright (c) 2026 Project Chora. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Project Chora
-/
module

public import Chora.LNGNRefEnv

/-!
# Relative five-slot satisfaction records

The unused second record field stores the CNF index.  This split keeps the
record evaluation proofs below the per-module compilation limit.
-/

set_option linter.style.longLine false
set_option linter.unusedSimpArgs false
set_option linter.style.multiGoal false
@[expose] public section

universe u

/-- Semantic term satisfaction through a five-slot record with index field `iv`. -/
def RefTermSatSem (M : UniverseModel.{u}) (S : MetaClass M.Carrier) (iv tc : ℕ)
    (a val : M.Carrier) (E : HigherObj M.Carrier) : Prop :=
  ∃ r : HigherObj M.Carrier,
    Rec5Sem M r (M.natEmbed 0) (M.natEmbed iv) (M.natEmbed tc) a val E ∧ S r

/-- Semantic formula satisfaction through a five-slot record with index field `iv`. -/
def RefFormSatSem (M : UniverseModel.{u}) (S : MetaClass M.Carrier) (iv fc : ℕ)
    (a : M.Carrier) (E : HigherObj M.Carrier) : Prop :=
  ∃ r : HigherObj M.Carrier,
    Rec5Sem M r (M.natEmbed 1) (M.natEmbed iv) (M.natEmbed fc) a (M.natEmbed 0) E ∧ S r

/-- Object-language term satisfaction record using the unused `f1` slot for `iv`. -/
def refTermSatF (i tc a val E : ChoraTerm) : ChoraFormula :=
  existsF (existsF (andF (zeroF (var 0))
    (andF (rec5F (var 1) (var 0) (liftTerm 2 i) (liftTerm 2 tc) (liftTerm 2 a)
        (liftTerm 2 val) (liftTerm 2 E))
      (cMemF .z (var 1)))))

/-- Object-language formula satisfaction record using the unused `f1` slot for `iv`. -/
def refFormSatF (i fc a E : ChoraTerm) : ChoraFormula :=
  existsF (existsF (existsF (andF (zeroF (var 1))
    (andF (constNatF 1 (var 0))
      (andF (rec5F (var 2) (var 0) (liftTerm 3 i) (liftTerm 3 fc) (liftTerm 3 a)
          (var 1) (liftTerm 3 E))
        (cMemF .z (var 2)))))))

private theorem cMem_z_len_le_local (t : ChoraTerm) :
    (ChoraFormula.cMem ChoraIndex.z t).len ≤ (encodeChoraTerm t).length + 4 := by
  unfold ChoraFormula.len ChoraFormula.encode
  simp only [List.length_cons, List.length_append, encodeChoraIdx_len, ChoraIndex.toNat]
  omega

theorem refTermSatF_wellScoped {d : ℕ} {i tc a val E : ChoraTerm}
    (hi : WellScopedChoraTerm d i = true)
    (htc : WellScopedChoraTerm d tc = true) (ha : WellScopedChoraTerm d a = true)
    (hval : WellScopedChoraTerm d val = true) (hE : WellScopedChoraTerm d E = true) :
    WellScopedChora d 1 (refTermSatF i tc a val E) = true := by
  unfold refTermSatF
  apply existsF_wellScoped
  apply existsF_wellScoped
  apply andF_wellScoped
  · exact zeroF_wellScoped (wellScoped_var (d := d + 2) (by omega))
  apply andF_wellScoped
  · exact rec5F_wellScoped (wellScoped_var (d := d + 2) (k := 1) (by omega))
      (wellScoped_var (d := d + 2) (by omega))
      (wellScoped_liftTerm 2 hi)
      (wellScoped_liftTerm 2 htc) (wellScoped_liftTerm 2 ha)
      (wellScoped_liftTerm 2 hval) (wellScoped_liftTerm 2 hE)
  · change WellScopedChora (d + 2) 1 (.cMem ChoraIndex.z (var 1)) = true
    simp [WellScopedChora, wellScoped_var (d := d + 2) (k := 1) (by omega)]
    rfl

theorem refFormSatF_wellScoped {d : ℕ} {i fc a E : ChoraTerm}
    (hi : WellScopedChoraTerm d i = true)
    (hfc : WellScopedChoraTerm d fc = true) (ha : WellScopedChoraTerm d a = true)
    (hE : WellScopedChoraTerm d E = true) :
    WellScopedChora d 1 (refFormSatF i fc a E) = true := by
  unfold refFormSatF
  apply existsF_wellScoped
  apply existsF_wellScoped
  apply existsF_wellScoped
  apply andF_wellScoped
  · exact zeroF_wellScoped (wellScoped_var (d := d + 3) (k := 1) (by omega))
  apply andF_wellScoped
  · exact constNatF_wellScoped 1 (wellScoped_var (d := d + 3) (by omega))
  apply andF_wellScoped
  · exact rec5F_wellScoped (wellScoped_var (d := d + 3) (k := 2) (by omega))
      (wellScoped_var (d := d + 3) (by omega))
      (wellScoped_liftTerm 3 hi) (wellScoped_liftTerm 3 hfc)
      (wellScoped_liftTerm 3 ha) (wellScoped_var (d := d + 3) (k := 1) (by omega))
      (wellScoped_liftTerm 3 hE)
  · change WellScopedChora (d + 3) 1 (.cMem ChoraIndex.z (var 2)) = true
    simp [WellScopedChora, wellScoped_var (d := d + 3) (k := 2) (by omega)]
    rfl

theorem refTermSatF_noTr (i tc a val E : ChoraTerm) :
    noTr (refTermSatF i tc a val E) = true := by
  simp [refTermSatF, existsF, andF, noTr, zeroF_noTr, rec5F_noTr, cMemF]

theorem refFormSatF_noTr (i fc a E : ChoraTerm) :
    noTr (refFormSatF i fc a E) = true := by
  simp [refFormSatF, existsF, andF, noTr, zeroF_noTr, constNatF_noTr,
    rec5F_noTr, cMemF]

theorem refTermSatF_len_le (i tc a val E : ChoraTerm) :
    (refTermSatF i tc a val E).len ≤ 1000000000000 *
      ((encodeChoraTerm i).length + (encodeChoraTerm tc).length +
        (encodeChoraTerm a).length + (encodeChoraTerm val).length +
          (encodeChoraTerm E).length) + 10000000000000 := by
  have hrec := rec5F_len_le (var 1) (var 0) (liftTerm 2 i) (liftTerm 2 tc)
    (liftTerm 2 a) (liftTerm 2 val) (liftTerm 2 E)
  have hi := liftTerm_len_le 2 i
  have htc := liftTerm_len_le 2 tc
  have ha := liftTerm_len_le 2 a
  have hval := liftTerm_len_le 2 val
  have hE := liftTerm_len_le 2 E
  have hz := zeroF_len_le (var 0)
  have h0 := var_len 0
  have h1 := var_len 1
  have hc := cMem_z_len_le_local (var 1)
  simp only [refTermSatF, existsF_len, andF_len, cMemF]
  omega

theorem refFormSatF_len_le (i fc a E : ChoraTerm) :
    (refFormSatF i fc a E).len ≤ 1000000000000 *
      ((encodeChoraTerm i).length + (encodeChoraTerm fc).length +
        (encodeChoraTerm a).length + (encodeChoraTerm E).length) + 10000000000000 := by
  have hrec := rec5F_len_le (var 2) (var 0) (liftTerm 3 i)
    (liftTerm 3 fc) (liftTerm 3 a) (var 1) (liftTerm 3 E)
  have hi := liftTerm_len_le 3 i
  have hfc := liftTerm_len_le 3 fc
  have ha := liftTerm_len_le 3 a
  have hE := liftTerm_len_le 3 E
  have hz := zeroF_len_le (var 1)
  have hc1 := constNatF_len_le 1 (var 0)
  have h0 := var_len 0
  have h1 := var_len 1
  have h2 := var_len 2
  have hcc := cMem_z_len_le_local (var 2)
  simp only [refFormSatF, existsF_len, andF_len, cMemF]
  omega

end
