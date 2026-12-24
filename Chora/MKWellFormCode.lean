/-
Copyright (c) 2026 Project Chora. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Project Chora
-/
module

public import Chora.SeventhDayTarget
public import Chora.ChoraAstCode

/-!
# Natural-number codes for the mirrored MK syntax

The eight MK constructors are transported to the Chora AST through an
injective, length-preserving and scope-preserving translation.  This lets the
Stage 3C canonical grammar rules be reused while the public interface keeps
the two-sorted MK syntax visible.

The resulting tag order is the Chora AST order
`e = 0`, `m = 1`, `mc = 4`, `n = 6`, `c = 7`, `q = 8`, `qc = 9`,
`tr = 5`.  These are just natural-number codes; the Kuratowski syntax-tree
mapping in `MKAstZFDef` uses the independent `sdMkAstZF` tag order of
`SeventhDayTarget`.
-/

set_option linter.style.longLine false
set_option linter.unusedSimpArgs false
set_option linter.style.multiGoal false
@[expose] public section

universe u

/-- Natural-number code of a mirrored MK variable. -/
def sdVarNat : SDVar → ℕ
  | .x => 0
  | .b i => i.toNat + 1

theorem sdVarNat_le_iff (d : ℕ) (v : SDVar) :
    sdVarNat v ≤ d ↔ sdWellScopedVar d v = true := by
  cases v with
  | x =>
      constructor
      · intro _
        rfl
      · intro _
        exact Nat.zero_le d
  | b i =>
      simp only [sdVarNat, sdWellScopedVar, decide_eq_true_eq]
      omega

theorem choraTermLen_sdVarNat (v : SDVar) :
    choraTermLen (sdVarNat v) = (sdEncodeVar v).length := by
  cases v with
  | x => rfl
  | b i =>
      have hne : i.toNat + 1 ≠ 0 := by omega
      simp only [sdVarNat, choraTermLen_eq, hne, ↓reduceIte, sdEncodeVar,
        List.length_cons, sdEncodeIdx_length]

/-- Transport a unary MK index to the Chora index type. -/
def sdChoraIdx : SDIdx → ChoraIndex
  | .z => .z
  | .s i => .s (sdChoraIdx i)

@[simp] theorem sdChoraIdx_toNat (i : SDIdx) :
    (sdChoraIdx i).toNat = i.toNat := by
  induction i with
  | z => rfl
  | s i ih => simp only [sdChoraIdx, ChoraIndex.toNat, SDIdx.toNat, ih]

theorem sdChoraIdx_injective : Function.Injective sdChoraIdx := by
  intro i j h
  have hn := congrArg ChoraIndex.toNat h
  exact SDIdx.toNat_injective (by simpa using hn)

/-- Transport an MK variable to a Chora term. -/
def sdChoraVar : SDVar → ChoraTerm
  | .x => .x
  | .b i => .b (sdChoraIdx i)

theorem sdChoraVar_injective : Function.Injective sdChoraVar := by
  intro u v h
  cases u with
  | x =>
      cases v with
      | x => rfl
      | b j => simp [sdChoraVar] at h
  | b i =>
      cases v with
      | x => simp [sdChoraVar] at h
      | b j =>
          simp only [sdChoraVar, ChoraTerm.b.injEq] at h
          exact congrArg SDVar.b (sdChoraIdx_injective h)

@[simp] theorem sdChoraVar_astNat (v : SDVar) :
    astNatTerm (sdChoraVar v) = sdVarNat v := by
  cases v with
  | x => rfl
  | b i => simp only [sdChoraVar, astNatTerm, sdVarNat, sdChoraIdx_toNat]

@[simp] theorem sdChoraVar_encode_len (v : SDVar) :
    (encodeChoraTerm (sdChoraVar v)).length = (sdEncodeVar v).length := by
  cases v with
  | x => rfl
  | b i =>
      simp only [sdChoraVar, encodeChoraTerm, sdEncodeVar, List.length_cons,
        encodeChoraIdx_len, sdChoraIdx_toNat, sdEncodeIdx_length]

theorem sdChoraVar_wellScoped_iff (d : ℕ) (v : SDVar) :
    WellScopedChoraTerm d (sdChoraVar v) = true ↔
      sdWellScopedVar d v = true := by
  cases v with
  | x => simp [sdChoraVar, sdWellScopedVar, WellScopedChoraTerm]
  | b i =>
      simp only [sdChoraVar, sdWellScopedVar, WellScopedChoraTerm,
        decide_eq_true_eq, sdChoraIdx_toNat]

/-- Transport the eight MK constructors into Chora formulas. -/
def sdMkToChora : SDMKFormula → ChoraFormula
  | .e u v => .e (sdChoraVar u) (sdChoraVar v)
  | .m u v => .m (sdChoraVar u) (sdChoraVar v)
  | .mc u c => .cMem (sdChoraIdx c) (sdChoraVar u)
  | .n φ => .n (sdMkToChora φ)
  | .c φ ψ => .c (sdMkToChora φ) (sdMkToChora ψ)
  | .q φ => .q (sdMkToChora φ)
  | .qc φ => .qClass (sdMkToChora φ)
  | .tr u v => .tr (sdChoraVar u) (sdChoraVar v)

theorem sdMkToChora_injective : Function.Injective sdMkToChora := by
  intro φ
  induction φ with
  | e u v =>
      intro ψ h
      cases ψ with
      | e u' v' =>
          simp only [sdMkToChora] at h
          injection h with hu hv
          exact congrArg₂ SDMKFormula.e (sdChoraVar_injective hu)
            (sdChoraVar_injective hv)
      | m u' v' => simp [sdMkToChora] at h
      | mc u' c' => simp [sdMkToChora] at h
      | n φ' => simp [sdMkToChora] at h
      | c φ' ψ' => simp [sdMkToChora] at h
      | q φ' => simp [sdMkToChora] at h
      | qc φ' => simp [sdMkToChora] at h
      | tr u' v' => simp [sdMkToChora] at h
  | m u v =>
      intro ψ h
      cases ψ with
      | e u' v' => simp [sdMkToChora] at h
      | m u' v' =>
          simp only [sdMkToChora] at h
          injection h with hu hv
          exact congrArg₂ SDMKFormula.m (sdChoraVar_injective hu)
            (sdChoraVar_injective hv)
      | mc u' c' => simp [sdMkToChora] at h
      | n φ' => simp [sdMkToChora] at h
      | c φ' ψ' => simp [sdMkToChora] at h
      | q φ' => simp [sdMkToChora] at h
      | qc φ' => simp [sdMkToChora] at h
      | tr u' v' => simp [sdMkToChora] at h
  | mc u c =>
      intro ψ h
      cases ψ with
      | e u' v' => simp [sdMkToChora] at h
      | m u' v' => simp [sdMkToChora] at h
      | mc u' c' =>
          simp only [sdMkToChora] at h
          injection h with hc hu
          exact congrArg₂ SDMKFormula.mc (sdChoraVar_injective hu)
            (sdChoraIdx_injective hc)
      | n φ' => simp [sdMkToChora] at h
      | c φ' ψ' => simp [sdMkToChora] at h
      | q φ' => simp [sdMkToChora] at h
      | qc φ' => simp [sdMkToChora] at h
      | tr u' v' => simp [sdMkToChora] at h
  | n φ ih =>
      intro ψ h
      cases ψ with
      | e u' v' => simp [sdMkToChora] at h
      | m u' v' => simp [sdMkToChora] at h
      | mc u' c' => simp [sdMkToChora] at h
      | n φ' =>
          simp only [sdMkToChora] at h
          injection h with hφ
          exact congrArg SDMKFormula.n (ih hφ)
      | c φ' ψ' => simp [sdMkToChora] at h
      | q φ' => simp [sdMkToChora] at h
      | qc φ' => simp [sdMkToChora] at h
      | tr u' v' => simp [sdMkToChora] at h
  | c φ ψ ihφ ihψ =>
      intro χ h
      cases χ with
      | e u' v' => simp [sdMkToChora] at h
      | m u' v' => simp [sdMkToChora] at h
      | mc u' c' => simp [sdMkToChora] at h
      | n φ' => simp [sdMkToChora] at h
      | c φ' ψ' =>
          simp only [sdMkToChora] at h
          injection h with hφ hψ
          exact congrArg₂ SDMKFormula.c (ihφ hφ) (ihψ hψ)
      | q φ' => simp [sdMkToChora] at h
      | qc φ' => simp [sdMkToChora] at h
      | tr u' v' => simp [sdMkToChora] at h
  | q φ ih =>
      intro ψ h
      cases ψ with
      | e u' v' => simp [sdMkToChora] at h
      | m u' v' => simp [sdMkToChora] at h
      | mc u' c' => simp [sdMkToChora] at h
      | n φ' => simp [sdMkToChora] at h
      | c φ' ψ' => simp [sdMkToChora] at h
      | q φ' =>
          simp only [sdMkToChora] at h
          injection h with hφ
          exact congrArg SDMKFormula.q (ih hφ)
      | qc φ' => simp [sdMkToChora] at h
      | tr u' v' => simp [sdMkToChora] at h
  | qc φ ih =>
      intro ψ h
      cases ψ with
      | e u' v' => simp [sdMkToChora] at h
      | m u' v' => simp [sdMkToChora] at h
      | mc u' c' => simp [sdMkToChora] at h
      | n φ' => simp [sdMkToChora] at h
      | c φ' ψ' => simp [sdMkToChora] at h
      | q φ' => simp [sdMkToChora] at h
      | qc φ' =>
          simp only [sdMkToChora] at h
          injection h with hφ
          exact congrArg SDMKFormula.qc (ih hφ)
      | tr u' v' => simp [sdMkToChora] at h
  | tr u v =>
      intro ψ h
      cases ψ with
      | e u' v' => simp [sdMkToChora] at h
      | m u' v' => simp [sdMkToChora] at h
      | mc u' c' => simp [sdMkToChora] at h
      | n φ' => simp [sdMkToChora] at h
      | c φ' ψ' => simp [sdMkToChora] at h
      | q φ' => simp [sdMkToChora] at h
      | qc φ' => simp [sdMkToChora] at h
      | tr u' v' =>
          simp only [sdMkToChora] at h
          injection h with hu hv
          exact congrArg₂ SDMKFormula.tr (sdChoraVar_injective hu)
            (sdChoraVar_injective hv)

/-- The transported Chora formula has exactly the MK encoded length. -/
theorem sdMkToChora_len (φ : SDMKFormula) :
    (sdMkToChora φ).len = φ.len := by
  induction φ with
  | e u v =>
      rw [show (sdMkToChora (.e u v)).len =
          (encodeChoraTerm (sdChoraVar u)).length +
            (encodeChoraTerm (sdChoraVar v)).length + 1 by
        simpa only [sdMkToChora] using choraLen_e (sdChoraVar u) (sdChoraVar v)]
      simp only [SDMKFormula.len, SDMKFormula.encode, List.length_cons,
        List.length_append, sdChoraVar_encode_len]
      omega
  | m u v =>
      rw [show (sdMkToChora (.m u v)).len =
          (encodeChoraTerm (sdChoraVar u)).length +
            (encodeChoraTerm (sdChoraVar v)).length + 1 by
        simpa only [sdMkToChora] using choraLen_m (sdChoraVar u) (sdChoraVar v)]
      simp only [SDMKFormula.len, SDMKFormula.encode, List.length_cons,
        List.length_append, sdChoraVar_encode_len]
      omega
  | mc u c =>
      rw [show (sdMkToChora (.mc u c)).len =
          (sdChoraIdx c).toNat + 1 + (encodeChoraTerm (sdChoraVar u)).length + 1 by
        simpa only [sdMkToChora] using choraLen_cMem (sdChoraIdx c) (sdChoraVar u)]
      simp only [SDMKFormula.len, SDMKFormula.encode, List.length_cons,
        List.length_append, sdEncodeVar_length_pos, sdChoraVar_encode_len,
        sdChoraIdx_toNat, sdEncodeIdx_length]
      omega
  | n φ ih =>
      rw [show (sdMkToChora (.n φ)).len = (sdMkToChora φ).len + 1 by
        simpa only [sdMkToChora] using choraLen_n (sdMkToChora φ)]
      simp only [SDMKFormula.len, SDMKFormula.encode, List.length_cons, ih]
  | c φ ψ ihφ ihψ =>
      rw [show (sdMkToChora (.c φ ψ)).len =
          (sdMkToChora φ).len + (sdMkToChora ψ).len + 1 by
        simpa only [sdMkToChora] using
          choraLen_c (sdMkToChora φ) (sdMkToChora ψ)]
      simp only [SDMKFormula.len, SDMKFormula.encode, List.length_cons,
        List.length_append, ihφ, ihψ]
      omega
  | q φ ih =>
      rw [show (sdMkToChora (.q φ)).len = (sdMkToChora φ).len + 1 by
        simpa only [sdMkToChora] using choraLen_q (sdMkToChora φ)]
      simp only [SDMKFormula.len, SDMKFormula.encode, List.length_cons, ih]
  | qc φ ih =>
      rw [show (sdMkToChora (.qc φ)).len = (sdMkToChora φ).len + 1 by
        simpa only [sdMkToChora] using choraLen_qClass (sdMkToChora φ)]
      simp only [SDMKFormula.len, SDMKFormula.encode, List.length_cons, ih]
  | tr u v =>
      rw [show (sdMkToChora (.tr u v)).len =
          (encodeChoraTerm (sdChoraVar u)).length +
            (encodeChoraTerm (sdChoraVar v)).length + 1 by
        simpa only [sdMkToChora] using choraLen_tr (sdChoraVar u) (sdChoraVar v)]
      simp only [SDMKFormula.len, SDMKFormula.encode, List.length_cons,
        List.length_append, sdChoraVar_encode_len]
      omega

theorem sdMkToChora_wellScoped_iff (d cd : ℕ) (φ : SDMKFormula) :
    WellScopedChora d cd (sdMkToChora φ) = true ↔
      SDMKFormula.WellScoped d cd φ = true := by
  induction φ generalizing d cd with
  | e u v =>
      simp only [sdMkToChora, WellScopedChora, SDMKFormula.WellScoped,
        Bool.and_eq_true, sdChoraVar_wellScoped_iff]
  | m u v =>
      simp only [sdMkToChora, WellScopedChora, SDMKFormula.WellScoped,
        Bool.and_eq_true, sdChoraVar_wellScoped_iff]
  | mc u c =>
      simp only [sdMkToChora, WellScopedChora, SDMKFormula.WellScoped,
        Bool.and_eq_true, decide_eq_true_eq, sdChoraIdx_toNat,
        sdChoraVar_wellScoped_iff]
      exact and_comm
  | n φ ih =>
      simpa only [sdMkToChora, WellScopedChora, SDMKFormula.WellScoped] using ih d cd
  | c φ ψ ihφ ihψ =>
      simp only [sdMkToChora, WellScopedChora, SDMKFormula.WellScoped,
        Bool.and_eq_true]
      rw [ihφ d cd, ihψ d cd]
  | q φ ih =>
      simpa only [sdMkToChora, WellScopedChora, SDMKFormula.WellScoped] using
        ih (d + 1) cd
  | qc φ ih =>
      simpa only [sdMkToChora, WellScopedChora, SDMKFormula.WellScoped] using
        ih d (cd + 1)
  | tr u v =>
      simp only [sdMkToChora, WellScopedChora, SDMKFormula.WellScoped,
        Bool.and_eq_true, sdChoraVar_wellScoped_iff]

theorem sdMkToChora_noTr (φ : SDMKFormula) :
    noTr (sdMkToChora φ) = φ.noTr := by
  induction φ with
  | e u v => rfl
  | m u v => rfl
  | mc u c => rfl
  | n φ ih => simpa only [sdMkToChora, SDMKFormula.noTr, noTr] using ih
  | c φ ψ ihφ ihψ =>
      simp only [sdMkToChora, SDMKFormula.noTr, noTr, ihφ, ihψ]
  | q φ ih => simpa only [sdMkToChora, SDMKFormula.noTr, noTr] using ih
  | qc φ ih => simpa only [sdMkToChora, SDMKFormula.noTr, noTr] using ih
  | tr u v => rfl

/-- Strictly decreasing natural-number code of a mirrored MK formula. -/
def sdMkAstNat (φ : SDMKFormula) : ℕ := astNat (sdMkToChora φ)

@[simp] theorem sdMkAstNat_e (u v : SDVar) :
    sdMkAstNat (.e u v) =
      1 + Nat.pair 0 (Nat.pair (sdVarNat u) (sdVarNat v)) := by
  simp [sdMkAstNat, sdMkToChora, astNat, sdChoraVar_astNat]

@[simp] theorem sdMkAstNat_m (u v : SDVar) :
    sdMkAstNat (.m u v) =
      1 + Nat.pair 1 (Nat.pair (sdVarNat u) (sdVarNat v)) := by
  simp [sdMkAstNat, sdMkToChora, astNat, sdChoraVar_astNat]

@[simp] theorem sdMkAstNat_mc (u : SDVar) (c : SDIdx) :
    sdMkAstNat (.mc u c) =
      1 + Nat.pair 4 (Nat.pair c.toNat (sdVarNat u)) := by
  simp [sdMkAstNat, sdMkToChora, astNat, sdChoraIdx_toNat, sdChoraVar_astNat]

@[simp] theorem sdMkAstNat_n (φ : SDMKFormula) :
    sdMkAstNat (.n φ) = 1 + Nat.pair 6 (sdMkAstNat φ) := rfl

@[simp] theorem sdMkAstNat_c (φ ψ : SDMKFormula) :
    sdMkAstNat (.c φ ψ) =
      1 + Nat.pair 7 (Nat.pair (sdMkAstNat φ) (sdMkAstNat ψ)) := rfl

@[simp] theorem sdMkAstNat_q (φ : SDMKFormula) :
    sdMkAstNat (.q φ) = 1 + Nat.pair 8 (sdMkAstNat φ) := rfl

@[simp] theorem sdMkAstNat_qc (φ : SDMKFormula) :
    sdMkAstNat (.qc φ) = 1 + Nat.pair 9 (sdMkAstNat φ) := rfl

@[simp] theorem sdMkAstNat_tr (u v : SDVar) :
    sdMkAstNat (.tr u v) =
      1 + Nat.pair 5 (Nat.pair (sdVarNat u) (sdVarNat v)) := by
  simp [sdMkAstNat, sdMkToChora, astNat, sdChoraVar_astNat]

theorem sdMkAstNat_injective : Function.Injective sdMkAstNat :=
  astNat_injective.comp sdMkToChora_injective

theorem one_le_sdMkAstNat (φ : SDMKFormula) : 1 ≤ sdMkAstNat φ :=
  one_le_astNat (sdMkToChora φ)

/-- Exact length recursion for the eight MK constructors. -/
theorem sdMkLen_e (u v : SDVar) :
    SDMKFormula.len (.e u v) =
      1 + (sdEncodeVar u).length + (sdEncodeVar v).length := by
  simp only [SDMKFormula.len, SDMKFormula.encode, List.length_cons,
    List.length_append]
  omega

theorem sdMkLen_m (u v : SDVar) :
    SDMKFormula.len (.m u v) =
      1 + (sdEncodeVar u).length + (sdEncodeVar v).length := by
  simp only [SDMKFormula.len, SDMKFormula.encode, List.length_cons,
    List.length_append]
  omega

theorem sdMkLen_mc (u : SDVar) (c : SDIdx) :
    SDMKFormula.len (.mc u c) =
      1 + (sdEncodeVar u).length + (c.toNat + 1) := by
  simp only [SDMKFormula.len, SDMKFormula.encode, List.length_cons,
    List.length_append, sdEncodeIdx_length]
  omega

theorem sdMkLen_n (φ : SDMKFormula) :
    SDMKFormula.len (.n φ) = 1 + SDMKFormula.len φ := by
  simp only [SDMKFormula.len, SDMKFormula.encode, List.length_cons]
  omega

theorem sdMkLen_c (φ ψ : SDMKFormula) :
    SDMKFormula.len (.c φ ψ) = SDMKFormula.len φ + SDMKFormula.len ψ + 1 := by
  simp only [SDMKFormula.len, SDMKFormula.encode, List.length_cons,
    List.length_append]
  omega

theorem sdMkLen_q (φ : SDMKFormula) :
    SDMKFormula.len (.q φ) = 1 + SDMKFormula.len φ := by
  simp only [SDMKFormula.len, SDMKFormula.encode, List.length_cons]
  omega

theorem sdMkLen_qc (φ : SDMKFormula) :
    SDMKFormula.len (.qc φ) = 1 + SDMKFormula.len φ := by
  simp only [SDMKFormula.len, SDMKFormula.encode, List.length_cons]
  omega

theorem sdMkLen_tr (u v : SDVar) :
    SDMKFormula.len (.tr u v) =
      1 + (sdEncodeVar u).length + (sdEncodeVar v).length := by
  simp only [SDMKFormula.len, SDMKFormula.encode, List.length_cons,
    List.length_append]
  omega

theorem sdMkAstNat_lt_n (φ : SDMKFormula) :
    sdMkAstNat φ < sdMkAstNat (.n φ) :=
  astNat_lt_n (sdMkToChora φ)

theorem sdMkAstNat_lt_c_left (φ ψ : SDMKFormula) :
    sdMkAstNat φ < sdMkAstNat (.c φ ψ) :=
  astNat_lt_c_left (sdMkToChora φ) (sdMkToChora ψ)

theorem sdMkAstNat_lt_c_right (φ ψ : SDMKFormula) :
    sdMkAstNat ψ < sdMkAstNat (.c φ ψ) :=
  astNat_lt_c_right (sdMkToChora φ) (sdMkToChora ψ)

theorem sdMkAstNat_lt_q (φ : SDMKFormula) :
    sdMkAstNat φ < sdMkAstNat (.q φ) :=
  astNat_lt_q (sdMkToChora φ)

theorem sdMkAstNat_lt_qc (φ : SDMKFormula) :
    sdMkAstNat φ < sdMkAstNat (.qc φ) :=
  astNat_lt_qClass (sdMkToChora φ)
