/-
Copyright (c) 2026 Project Chora. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Project Chora
-/
module
public import Chora.OrigSatClosedCore
public import Chora.OrigSatTermBodyEval
public import Chora.OrigSatTermBodyEval2
public import Chora.OrigSatTermBodyEval3
public import Chora.OrigSatFormClosedEvalF
public import Chora.OrigSatFormBodyEval
/-!
# Shared forward evaluation helpers for the original term closure

Evaluation of the six rule variables in `origRuleEnv`, the generic semantic
reading of the term satisfaction atom (at depth six and in the one-deep lifted
environment), and evaluation of the domain guard from a contained total
environment.  These helpers are shared by the forward extraction modules.
-/ 
set_option linter.style.longLine false
set_option linter.unusedSimpArgs false
set_option linter.style.multiGoal false
set_option linter.style.numericProjections false
set_option linter.longDeclaration false
set_option linter.unusedVariables false
@[expose] public section

universe u
/-! ## Evaluations of the six variables in the rule environment -/ 

theorem termVar0 (M : UniverseModel.{u}) (A B C D E F : HigherObj M.Carrier)
    (x : HigherObj M.Carrier) (h : WellScopedChoraTerm 6 (var 0) = true) :
    ChoraEvalTerm M (var 0) h x (origRuleEnv A B C D E F Fin.elim0) = F := by
  simp only [origRuleEnv]
  exact choraEvalTerm_var_zero M F x _ h

theorem termVar1 (M : UniverseModel.{u}) (A B C D E F : HigherObj M.Carrier)
    (x : HigherObj M.Carrier) (h : WellScopedChoraTerm 6 (var 1) = true) :
    ChoraEvalTerm M (var 1) h x (origRuleEnv A B C D E F Fin.elim0) = E := by
  simp only [origRuleEnv]
  rw [choraEvalTerm_var_succ_auto M F x _ h]
  exact choraEvalTerm_var_zero M E x _ _

theorem termVar2 (M : UniverseModel.{u}) (A B C D E F : HigherObj M.Carrier)
    (x : HigherObj M.Carrier) (h : WellScopedChoraTerm 6 (var 2) = true) :
    ChoraEvalTerm M (var 2) h x (origRuleEnv A B C D E F Fin.elim0) = D := by
  simp only [origRuleEnv]
  rw [choraEvalTerm_var_succ_auto M F x _ h, choraEvalTerm_var_succ_auto M E x _ _]
  exact choraEvalTerm_var_zero M D x _ _

theorem termVar3 (M : UniverseModel.{u}) (A B C D E F : HigherObj M.Carrier)
    (x : HigherObj M.Carrier) (h : WellScopedChoraTerm 6 (var 3) = true) :
    ChoraEvalTerm M (var 3) h x (origRuleEnv A B C D E F Fin.elim0) = C := by
  simp only [origRuleEnv]
  rw [choraEvalTerm_var_succ_auto M F x _ h, choraEvalTerm_var_succ_auto M E x _ _,
    choraEvalTerm_var_succ_auto M D x _ _]
  exact choraEvalTerm_var_zero M C x _ _

theorem termVar4 (M : UniverseModel.{u}) (A B C D E F : HigherObj M.Carrier)
    (x : HigherObj M.Carrier) (h : WellScopedChoraTerm 6 (var 4) = true) :
    ChoraEvalTerm M (var 4) h x (origRuleEnv A B C D E F Fin.elim0) = B := by
  simp only [origRuleEnv]
  rw [choraEvalTerm_var_succ_auto M F x _ h, choraEvalTerm_var_succ_auto M E x _ _,
    choraEvalTerm_var_succ_auto M D x _ _, choraEvalTerm_var_succ_auto M C x _ _]
  exact choraEvalTerm_var_zero M B x _ _

theorem termVar5 (M : UniverseModel.{u}) (A B C D E F : HigherObj M.Carrier)
    (x : HigherObj M.Carrier) (h : WellScopedChoraTerm 6 (var 5) = true) :
    ChoraEvalTerm M (var 5) h x (origRuleEnv A B C D E F Fin.elim0) = A := by
  simp only [origRuleEnv]
  rw [choraEvalTerm_var_succ_auto M F x _ h, choraEvalTerm_var_succ_auto M E x _ _,
    choraEvalTerm_var_succ_auto M D x _ _, choraEvalTerm_var_succ_auto M C x _ _,
    choraEvalTerm_var_succ_auto M B x _ _]
  exact choraEvalTerm_var_zero M A x _ _

/-! ## Generic semantic reading of the term satisfaction atom -/ 

/-- The satisfaction atom at a six-variable rule environment is exactly the
metalevel semantic predicate for an arbitrary class. -/ 
theorem termSatAt_vars_iff_sem {M : UniverseModel.{u}}
    (trPred : HigherObj M.Carrier → HigherObj M.Carrier → Prop) {cd : ℕ}
    (cIdx : ChoraIndex) (hcd : cIdx.toNat < cd)
    (x : HigherObj M.Carrier) (cEnv : Fin cd → MetaClass M.Carrier)
    (A B C D E F : HigherObj M.Carrier) (k : ℕ) (t : OrigTerm) (val : M.Carrier)
    (hA : A = baseObj M (M.natEmbed k))
    (hF : F = baseObj M (M.natEmbed (origTermCode t)))
    (hD : D = baseObj M val)
    (hS : WellScopedChora 6 cd
      (origTermSatAtF cIdx (var 5) (var 0) (var 2) (var 3)) = true) :
    ChoraEvalWith M trPred
        (origTermSatAtF cIdx (var 5) (var 0) (var 2) (var 3)) hS x
        (origRuleEnv A B C D E F Fin.elim0) cEnv ↔
      OrigTermSatSem M (cEnv ⟨cIdx.toNat, hcd⟩) k t val C := by
  have v5 : WellScopedChoraTerm 6 (var 5) = true :=
    wellScoped_var (d := 6) (k := 5) (by omega)
  have v0 : WellScopedChoraTerm 6 (var 0) = true :=
    wellScoped_var (d := 6) (k := 0) (by omega)
  have v2 : WellScopedChoraTerm 6 (var 2) = true :=
    wellScoped_var (d := 6) (k := 2) (by omega)
  have v3 : WellScopedChoraTerm 6 (var 3) = true :=
    wellScoped_var (d := 6) (k := 3) (by omega)
  rw [origTermSatAtF_eval M trPred cIdx (var 5) (var 0) (var 2) (var 3)
    v5 v0 v2 v3 hcd hS x (origRuleEnv A B C D E F Fin.elim0) cEnv]
  rw [termVar5 M A B C D E F x v5, termVar0 M A B C D E F x v0,
    termVar2 M A B C D E F x v2, termVar3 M A B C D E F x v3]
  rw [hA, hF, hD]
  unfold OrigTermSatSem
  constructor
  · rintro ⟨cf, tcv, vv, h1, h2, h3, r, hrec, hmem⟩
    have h1' : M.natEmbed k = cf := baseObj_injective M h1
    have h2' : M.natEmbed (origTermCode t) = tcv := baseObj_injective M h2
    have h3' : val = vv := baseObj_injective M h3
    subst cf
    subst tcv
    subst vv
    exact ⟨r, hrec, hmem⟩
  · rintro ⟨r, hrec, hmem⟩
    exact ⟨M.natEmbed k, M.natEmbed (origTermCode t), val, rfl, rfl, rfl, r, hrec, hmem⟩

/-- The same satisfaction atom in a one-deep lifted environment. -/ 
theorem termSatAt_lift1_vars_iff_sem {M : UniverseModel.{u}}
    (trPred : HigherObj M.Carrier → HigherObj M.Carrier → Prop) {cd : ℕ}
    (cIdx : ChoraIndex) (hcd : cIdx.toNat < cd)
    (x : HigherObj M.Carrier) (cEnv : Fin cd → MetaClass M.Carrier)
    (A B C D E F y : HigherObj M.Carrier) (k sv : ℕ) (s : OrigTerm) (w : M.Carrier)
    (hA : A = baseObj M (M.natEmbed k))
    (hE : E = baseObj M (M.natEmbed sv))
    (hsv : sv = origTermCode s)
    (hy : y = baseObj M w)
    (hS : WellScopedChora 7 cd
      (origTermSatAtF cIdx (liftTerm 1 (var 5)) (liftTerm 1 (var 1)) (var 0)
        (liftTerm 1 (var 3))) = true) :
    ChoraEvalWith M trPred
        (origTermSatAtF cIdx (liftTerm 1 (var 5)) (liftTerm 1 (var 1)) (var 0)
          (liftTerm 1 (var 3))) hS x
        (choraPushEnv y (origRuleEnv A B C D E F Fin.elim0)) cEnv ↔
      OrigTermSatSem M (cEnv ⟨cIdx.toNat, hcd⟩) k s w C := by
  have v5 : WellScopedChoraTerm 6 (var 5) = true :=
    wellScoped_var (d := 6) (k := 5) (by omega)
  have v1 : WellScopedChoraTerm 6 (var 1) = true :=
    wellScoped_var (d := 6) (k := 1) (by omega)
  have v3 : WellScopedChoraTerm 6 (var 3) = true :=
    wellScoped_var (d := 6) (k := 3) (by omega)
  have hla : WellScopedChoraTerm 7 (liftTerm 1 (var 5)) = true :=
    wellScoped_liftTerm 1 v5
  have hle : WellScopedChoraTerm 7 (liftTerm 1 (var 1)) = true :=
    wellScoped_liftTerm 1 v1
  have hlc : WellScopedChoraTerm 7 (liftTerm 1 (var 3)) = true :=
    wellScoped_liftTerm 1 v3
  have hv0 : WellScopedChoraTerm 7 (var 0) = true :=
    wellScoped_var (d := 7) (k := 0) (by omega)
  let env6 : Fin 6 → HigherObj M.Carrier := origRuleEnv A B C D E F Fin.elim0
  let env7 : Fin 7 → HigherObj M.Carrier := choraPushEnv y env6
  have he5 : ChoraEvalTerm M (liftTerm 1 (var 5)) hla x env7 = A := by
    dsimp only [env7, env6]; rw [eval_lift1 M (var 5) hla y x env6 v5]
    exact termVar5 M A B C D E F x v5
  have he1 : ChoraEvalTerm M (liftTerm 1 (var 1)) hle x env7 = E := by
    dsimp only [env7, env6]; rw [eval_lift1 M (var 1) hle y x env6 v1]
    exact termVar1 M A B C D E F x v1
  have he0 : ChoraEvalTerm M (var 0) hv0 x env7 = y := by
    dsimp only [env7, env6]; exact choraEvalTerm_var_zero M y x env6 hv0
  have he3 : ChoraEvalTerm M (liftTerm 1 (var 3)) hlc x env7 = C := by
    dsimp only [env7, env6]; rw [eval_lift1 M (var 3) hlc y x env6 v3]
    exact termVar3 M A B C D E F x v3
  rw [origTermSatAtF_eval M trPred cIdx (liftTerm 1 (var 5)) (liftTerm 1 (var 1))
    (var 0) (liftTerm 1 (var 3)) hla hle hv0 hlc hcd hS x env7 cEnv]
  rw [he5, he1, he0, he3, hA, hE, hsv, hy]
  unfold OrigTermSatSem
  constructor
  · rintro ⟨cf, tcv, vv, h1, h2, h3, r, hrec, hmem⟩
    have h1' : M.natEmbed k = cf := baseObj_injective M h1
    have h2' : M.natEmbed (origTermCode s) = tcv := baseObj_injective M h2
    have h3' : w = vv := baseObj_injective M h3
    subst cf
    subst tcv
    subst vv
    exact ⟨r, hrec, hmem⟩
  · rintro ⟨r, hrec, hmem⟩
    exact ⟨M.natEmbed k, M.natEmbed (origTermCode s), w, rfl, rfl, rfl, r, hrec, hmem⟩

/-- The domain guard of a rule evaluates whenever the total environment is
contained in the root universe. -/ 
theorem origSatDomGuard_vars_eval_of {h : ∃ κ : Ordinal.{0}, TI κ}
    {M : LNGNAdmissibleModel.{1}} (hDom : OrigDomModel h M)
    (trPred : HigherObj M.Carrier → HigherObj M.Carrier → Prop) {cd : ℕ}
    (cIdx : ChoraIndex) (hcd : cIdx.toNat < cd)
    (x : HigherObj M.Carrier) (cEnv : Fin cd → MetaClass M.Carrier)
    (A B C D E F : HigherObj M.Carrier) (k : ℕ) (env : ℕ → M.Carrier)
    (hA : A = baseObj M.toUniverseModel (M.natEmbed k))
    (hB : B = baseObj M.toUniverseModel (univCarrier M (origCnf k)))
    (hTE : TotalEnvMatches M.toUniverseModel C env)
    (hInU : ∀ j : ℕ, M.mem (env j) (univCarrier M (origCnf k)))
    (hG : WellScopedChora 6 cd
      (origSatDomGuardOrigF (var 5) (var 4) (var 3)) = true) :
    ChoraEvalWith M.toUniverseModel trPred
        (origSatDomGuardOrigF (var 5) (var 4) (var 3)) hG x
        (origRuleEnv A B C D E F Fin.elim0) cEnv := by
  have v5 : WellScopedChoraTerm 6 (var 5) = true :=
    wellScoped_var (d := 6) (k := 5) (by omega)
  have v4 : WellScopedChoraTerm 6 (var 4) = true :=
    wellScoped_var (d := 6) (k := 4) (by omega)
  have v3 : WellScopedChoraTerm 6 (var 3) = true :=
    wellScoped_var (d := 6) (k := 3) (by omega)
  have hG0 : WellScopedChora 6 0
      (origSatDomGuardOrigF (var 5) (var 4) (var 3)) = true :=
    origSatDomGuardOrigF_wellScoped v5 v4 v3
  rw [choraEvalWith_cd_drop M.toUniverseModel trPred _ hG0 hG x
    (origRuleEnv A B C D E F Fin.elim0) cEnv]
  exact (origSatDomGuardOrigF_eval M (OrigDomModel.coherent hDom) trPred
    (var 5) (var 4) (var 3) v5 v4 v3 hG0 x
    (origRuleEnv A B C D E F Fin.elim0) Fin.elim0).2
    ⟨k, by rw [termVar5 M.toUniverseModel A B C D E F x v5]; exact hA,
      by rw [termVar4 M.toUniverseModel A B C D E F x v4]; exact hB,
      hTE.1, hTE.2.1, env, hTE, hInU⟩


/-! ## The carrier-membership strengthened term closure -/ 

/-- The five term clauses with explicit carrier membership in the universe and
theta witnesses.  This is what the rule evaluations produce directly. -/ 
def OrigSatTermClosedInUStrong {h : ∃ κ : Ordinal.{0}, TI κ}
    {M : LNGNAdmissibleModel.{1}} (hDom : OrigDomModel h M) (useTheta : Bool)
    (S : MetaClass M.Carrier) : Prop :=
  (∀ (k : ℕ) (E : HigherObj M.Carrier) (env : ℕ → M.Carrier),
    TotalEnvMatches M.toUniverseModel E env →
    (∀ j : ℕ, M.mem (env j) (univCarrier M (origCnf k))) →
      ∀ (i : ℕ) (val : M.Carrier),
        OrigTermSatSem M.toUniverseModel S k (.var i) val E ↔ val = env i) ∧
  (∀ k E env, TotalEnvMatches M.toUniverseModel E env →
    (∀ j : ℕ, M.mem (env j) (univCarrier M (origCnf k))) →
      ∀ (i : ℕ) (val : M.Carrier),
        OrigTermSatSem M.toUniverseModel S k (.const i) val E ↔ val = M.natEmbed 0) ∧
  (∀ k E env, TotalEnvMatches M.toUniverseModel E env →
    (∀ j : ℕ, M.mem (env j) (univCarrier M (origCnf k))) →
      ∀ (s : OrigTerm) (val : M.Carrier),
        (useTheta = false → hasThetaTerm s = false) →
        (OrigTermSatSem M.toUniverseModel S k (.univ s) val E ↔
          ∃ v : M.Carrier, M.mem v (univCarrier M (origCnf k)) ∧
            OrigTermSatSem M.toUniverseModel S k s v E ∧
            val = origUnivM hDom k v)) ∧
  (∀ k E env, TotalEnvMatches M.toUniverseModel E env →
    (∀ j : ℕ, M.mem (env j) (univCarrier M (origCnf k))) →
      ∀ (s : OrigTerm) (val : M.Carrier),
        (useTheta = false → hasThetaTerm (.theta s) = false) →
        (OrigTermSatSem M.toUniverseModel S k (.theta s) val E ↔
          ∃ v : M.Carrier, M.mem v (univCarrier M (origCnf k)) ∧
            OrigTermSatSem M.toUniverseModel S k s v E ∧
            val = origThetaM hDom k v)) ∧
  (∀ k E env, TotalEnvMatches M.toUniverseModel E env →
    (∀ j : ℕ, M.mem (env j) (univCarrier M (origCnf k))) →
      ∀ (i : ℕ) (args : OrigTermList) (val : M.Carrier),
        (useTheta = false → hasThetaTerm (.func i args) = false) →
        (OrigTermSatSem M.toUniverseModel S k (.func i args) val E ↔ val = M.natEmbed 0))

private theorem origUnivM_mem_carrier {h : ∃ κ : Ordinal.{0}, TI κ}
    {M : LNGNAdmissibleModel.{1}} (hDom : OrigDomModel h M) (k : ℕ) (u : M.Carrier) :
    M.mem (origUnivM hDom k u) (univCarrier M (origCnf k)) := by
  rw [hDom.val_mem_iff, hDom.univCarrier_val, val_origUnivM]
  have hαlt : origLevel k < leastTI h :=
    lt_trans (lt_trans (cnf_toOrdinal_lt_eps0 (origCnf k)) (eps0_lt_kappaEps0 h))
      (kappaEps0_lt_leastTI h)
  have h0 : (∅ : ZFSet.{0}) ∈ origU h (origLevel k) :=
    Grothendieck.empty_mem (inaccOrd_card_isInaccessible_all h (origLevel k) hαlt)
  unfold origUFnAt
  by_cases hc : univFnFull h (hDom.val u) ∈ origU h (origLevel k)
  · rw [ite_eq_left hc]; exact hc
  · rw [ite_eq_right hc]; exact h0

private theorem origThetaM_mem_carrier {h : ∃ κ : Ordinal.{0}, TI κ}
    {M : LNGNAdmissibleModel.{1}} (hDom : OrigDomModel h M) (k : ℕ) (u : M.Carrier) :
    M.mem (origThetaM hDom k u) (univCarrier M (origCnf k)) := by
  rw [hDom.val_mem_iff, hDom.univCarrier_val, val_origThetaM]
  have hαlt : origLevel k < leastTI h :=
    lt_trans (lt_trans (cnf_toOrdinal_lt_eps0 (origCnf k)) (eps0_lt_kappaEps0 h))
      (kappaEps0_lt_leastTI h)
  have hmem := origHenkinAt_mem_univ h hαlt (hDom.val u)
  simpa only [origLevel] using hmem

/-- Every term satisfied by a strongly closed class has carrier value. -/ 
theorem origSatTermSatSem_mem_of_strong {h : ∃ κ : Ordinal.{0}, TI κ}
    {M : LNGNAdmissibleModel.{1}} (hDom : OrigDomModel h M)
    {useTheta : Bool} {S : MetaClass M.Carrier}
    (hS : OrigSatTermClosedInUStrong hDom useTheta S) :
    ∀ (t : OrigTerm) (k : ℕ) (E : HigherObj M.Carrier) (env : ℕ → M.Carrier)
      (v : M.Carrier), TotalEnvMatches M.toUniverseModel E env →
      (∀ j : ℕ, M.mem (env j) (univCarrier M (origCnf k))) →
      (useTheta = false → hasThetaTerm t = false) →
      OrigTermSatSem M.toUniverseModel S k t v E →
      M.mem v (univCarrier M (origCnf k)) := by
  intro t
  induction t using OrigTerm.rec (motive_2 := fun _ => True) with
  | var i =>
      intro k E env v hTE hInU _ hsem
      have hv : v = env i := (hS.1 k E env hTE hInU i v).1 hsem
      simpa [hv] using hInU i
  | const i =>
      intro k E env v hTE hInU _ hsem
      have hv : v = M.natEmbed 0 := (hS.2.1 k E env hTE hInU i v).1 hsem
      rw [hv]
      simpa [univCarrier] using M.univ_contains_nat (origCnf k) 0
  | univ s ih =>
      intro k E env v hTE hInU hpre hsem
      have hmore : useTheta = false → hasThetaTerm s = false := fun hb => by
        have hp := hpre hb
        simpa [hasThetaTerm] using hp
      rcases (hS.2.2.1 k E env hTE hInU s v hmore).1 hsem with ⟨u, _hmem, hsu, hv⟩
      rw [hv]
      exact origUnivM_mem_carrier hDom k u
  | theta s ih =>
      intro k E env v hTE hInU hpre hsem
      cases useTheta with
      | false =>
          have hp := hpre rfl
          simp [hasThetaTerm] at hp
      | true =>
          rcases (hS.2.2.2.1 k E env hTE hInU s v (fun hb => by simp at hb)).1 hsem with
            ⟨u, _hmem, hsu, hv⟩
          rw [hv]
          exact origThetaM_mem_carrier hDom k u
  | func i ts _ =>
      intro k E env v hTE hInU hpre hsem
      have hv : v = M.natEmbed 0 := (hS.2.2.2.2 k E env hTE hInU i ts v hpre).1 hsem
      rw [hv]
      simpa [univCarrier] using M.univ_contains_nat (origCnf k) 0
  | nil => trivial
  | cons t ts _ _ => trivial

/-- Strengthening the univ/theta right-hand sides by carrier membership does
not change the term closure predicate. -/ 
theorem origSatTermClosedInU_of_strong {h : ∃ κ : Ordinal.{0}, TI κ}
    {M : LNGNAdmissibleModel.{1}} (hDom : OrigDomModel h M)
    {useTheta : Bool} {S : MetaClass M.Carrier}
    (hS : OrigSatTermClosedInUStrong hDom useTheta S) :
    OrigSatTermClosedInU hDom useTheta S := by
  refine ⟨hS.1, hS.2.1, ?_, ?_, hS.2.2.2.2⟩
  · intro k E env hTE hInU s val hpre
    constructor
    · intro hsem
      rcases (hS.2.2.1 k E env hTE hInU s val hpre).1 hsem with ⟨v, _hmem, hsem', hval⟩
      exact ⟨v, hsem', hval⟩
    · rintro ⟨v, hsem, hval⟩
      exact (hS.2.2.1 k E env hTE hInU s val hpre).2
        ⟨v, origSatTermSatSem_mem_of_strong hDom hS s k E env v hTE hInU hpre hsem,
          hsem, hval⟩
  · intro k E env hTE hInU s val hpre
    constructor
    · intro hsem
      rcases (hS.2.2.2.1 k E env hTE hInU s val hpre).1 hsem with ⟨v, _hmem, hsem', hval⟩
      exact ⟨v, hsem', hval⟩
    · rintro ⟨v, hsem, hval⟩
      exact (hS.2.2.2.1 k E env hTE hInU s val hpre).2
        ⟨v, origSatTermSatSem_mem_of_strong hDom hS s k E env v hTE hInU
            (fun hb => by have hp := hpre hb; simp [hasThetaTerm] at hp) hsem,
          hsem, hval⟩

/-- A term satisfaction atom is the semantic term predicate as soon as its three
code/value terms evaluate to the corresponding natural numbers and carrier
value.  This holds in any environment depth. -/ 
theorem termSatAt_eval_iff_sem {M : UniverseModel.{u}}
    (trPred : HigherObj M.Carrier → HigherObj M.Carrier → Prop) {d cd : ℕ}
    (cIdx : ChoraIndex) (hcd : cIdx.toNat < cd)
    (x : HigherObj M.Carrier) (cEnv : Fin cd → MetaClass M.Carrier)
    (cnfCode tc valTerm Eterm : ChoraTerm)
    (hcnf : WellScopedChoraTerm d cnfCode = true)
    (htc : WellScopedChoraTerm d tc = true) (hval : WellScopedChoraTerm d valTerm = true)
    (hE : WellScopedChoraTerm d Eterm = true)
    (h : WellScopedChora d cd (origTermSatAtF cIdx cnfCode tc valTerm Eterm) = true)
    (env : Fin d → HigherObj M.Carrier) (k : ℕ) (t : OrigTerm) (val : M.Carrier)
    (C : HigherObj M.Carrier)
    (hcnfV : ChoraEvalTerm M cnfCode hcnf x env = baseObj M (M.natEmbed k))
    (htcV : ChoraEvalTerm M tc htc x env = baseObj M (M.natEmbed (origTermCode t)))
    (hvalV : ChoraEvalTerm M valTerm hval x env = baseObj M val)
    (hEeq : ChoraEvalTerm M Eterm hE x env = C) :
    ChoraEvalWith M trPred (origTermSatAtF cIdx cnfCode tc valTerm Eterm) h x env cEnv ↔
      OrigTermSatSem M (cEnv ⟨cIdx.toNat, hcd⟩) k t val C := by
  rw [origTermSatAtF_eval M trPred cIdx cnfCode tc valTerm Eterm hcnf htc hval hE hcd h x env cEnv]
  rw [hcnfV, htcV, hvalV, hEeq]
  unfold OrigTermSatSem
  constructor
  · rintro ⟨cf, tcv, vv, h1, h2, h3, r, hrec, hmem⟩
    have h1' : M.natEmbed k = cf := baseObj_injective M h1
    have h2' : M.natEmbed (origTermCode t) = tcv := baseObj_injective M h2
    have h3' : val = vv := baseObj_injective M h3
    subst cf
    subst tcv
    subst vv
    exact ⟨r, hrec, hmem⟩
  · rintro ⟨r, hrec, hmem⟩
    exact ⟨M.natEmbed k, M.natEmbed (origTermCode t), val, rfl, rfl, rfl, r, hrec, hmem⟩

/-- A formula satisfaction atom is the semantic formula predicate as soon as
the CNF code and the formula code evaluate to their natural numbers and the
environment term evaluates to `C`. -/ 
theorem formSatAt_eval_iff_sem {M : UniverseModel.{u}}
    (trPred : HigherObj M.Carrier → HigherObj M.Carrier → Prop) {d cd : ℕ}
    (cIdx : ChoraIndex) (hcd : cIdx.toNat < cd)
    (x : HigherObj M.Carrier) (cEnv : Fin cd → MetaClass M.Carrier)
    (cnfCode fc Eterm : ChoraTerm)
    (hcnf : WellScopedChoraTerm d cnfCode = true)
    (hfc : WellScopedChoraTerm d fc = true) (hE : WellScopedChoraTerm d Eterm = true)
    (h : WellScopedChora d cd (origFormSatAtF cIdx cnfCode fc Eterm) = true)
    (env : Fin d → HigherObj M.Carrier) (k : ℕ) (P : OrigFormula)
    (C : HigherObj M.Carrier)
    (hcnfV : ChoraEvalTerm M cnfCode hcnf x env = baseObj M (M.natEmbed k))
    (hfcV : ChoraEvalTerm M fc hfc x env = baseObj M (M.natEmbed (origMetaCode P)))
    (hEeq : ChoraEvalTerm M Eterm hE x env = C) :
    ChoraEvalWith M trPred (origFormSatAtF cIdx cnfCode fc Eterm) h x env cEnv ↔
      OrigFormSatSem M (cEnv ⟨cIdx.toNat, hcd⟩) k P C := by
  rw [origFormSatAtF_eval M trPred cIdx cnfCode fc Eterm hcnf hfc hE hcd h x env cEnv]
  rw [hcnfV, hfcV, hEeq]
  unfold OrigFormSatSem
  constructor
  · rintro ⟨cf, fcv, h1, h2, r, hrec, hmem⟩
    have h1' : M.natEmbed k = cf := baseObj_injective M h1
    have h2' : M.natEmbed (origMetaCode P) = fcv := baseObj_injective M h2
    subst cf
    subst fcv
    exact ⟨r, hrec, hmem⟩
  · rintro ⟨r, hrec, hmem⟩
    exact ⟨M.natEmbed k, M.natEmbed (origMetaCode P), rfl, rfl, r, hrec, hmem⟩
