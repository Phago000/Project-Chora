/-
Copyright (c) 2026 Project Chora. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Project Chora
-/
module

public import Chora.MKSatBase

/-!
# The canonical MK satisfaction metaclass and its semantic clauses

The satisfaction predicate is packaged in a five-slot Block-2 record.  Its
arguments are a level, a syntax code, a value, the two zero fields, and an
arbitrary exact joint environment.
-/

set_option linter.style.longLine false
set_option linter.unusedSimpArgs false
set_option linter.style.multiGoal false
set_option linter.longDeclaration false
@[expose] public section

universe u

/-- The proof-guarded MK semantics is insensitive to extra class variables. -/
theorem sdMkEvalWith_cenv_agree
    (trPred : ZFSet.{u} → ZFSet.{u} → Prop) :
    ∀ (φ : SDMKFormula) {ds dc₁ dc₂ : ℕ}
      (h₁ : SDMKFormula.WellScoped ds dc₁ φ = true)
      (h₂ : SDMKFormula.WellScoped ds dc₂ φ = true),
      ∀ (hle : dc₁ ≤ dc₂) (a : ZFSet.{u}) (senv : Fin ds → ZFSet.{u})
      (cenv₁ : Fin dc₁ → (ZFSet.{u} → Prop))
      (cenv₂ : Fin dc₂ → (ZFSet.{u} → Prop)),
      (∀ j : Fin dc₁, cenv₂ ⟨j.val, lt_of_lt_of_le j.isLt hle⟩ = cenv₁ j) →
      (SDMKEvalWith trPred φ h₁ a senv cenv₁ ↔
        SDMKEvalWith trPred φ h₂ a senv cenv₂) := by
  intro φ
  induction φ with
  | e u v | m u v =>
      intro ds dc₁ dc₂ h₁ h₂ hle a senv cenv₁ cenv₂ hagree
      simp only [SDMKEvalWith]
  | mc u idx =>
      intro ds dc₁ dc₂ h₁ h₂ hle a senv cenv₁ cenv₂ hagree
      have hh₁ := (Bool.and_eq_true _ _).mp h₁
      have hh₂ := (Bool.and_eq_true _ _).mp h₂
      simp only [SDMKEvalWith]
      let i₁ : Fin dc₁ := ⟨idx.toNat, of_decide_eq_true hh₁.2⟩
      let i₂ : Fin dc₂ := ⟨idx.toNat, of_decide_eq_true hh₂.2⟩
      have hi : i₂ = ⟨i₁.val, lt_of_lt_of_le i₁.isLt hle⟩ := by
        apply Fin.ext
        rfl
      rw [← hagree i₁]
  | n φ ih =>
      intro ds dc₁ dc₂ h₁ h₂ hle a senv cenv₁ cenv₂ hagree
      simp only [SDMKEvalWith]
      exact not_congr (ih h₁ h₂ hle a senv cenv₁ cenv₂ hagree)
  | c φ ψ ihφ ihψ =>
      intro ds dc₁ dc₂ h₁ h₂ hle a senv cenv₁ cenv₂ hagree
      have hh₁ := (Bool.and_eq_true _ _).mp h₁
      have hh₂ := (Bool.and_eq_true _ _).mp h₂
      simp only [SDMKEvalWith]
      exact and_congr
        (ihφ hh₁.1 hh₂.1 hle a senv cenv₁ cenv₂ hagree)
        (ihψ hh₁.2 hh₂.2 hle a senv cenv₁ cenv₂ hagree)
  | q φ ih =>
      intro ds dc₁ dc₂ h₁ h₂ hle a senv cenv₁ cenv₂ hagree
      simp only [SDMKEvalWith]
      exact exists_congr (fun y =>
        ih h₁ h₂ hle a (sdPushEnv y senv) cenv₁ cenv₂ hagree)
  | qc φ ih =>
      intro ds dc₁ dc₂ h₁ h₂ hle a senv cenv₁ cenv₂ hagree
      simp only [SDMKEvalWith]
      refine exists_congr (fun X => ?_)
      have hpush : ∀ i : Fin (dc₁ + 1),
          sdPushClassEnv X cenv₂ ⟨i.val, lt_of_lt_of_le i.isLt (Nat.succ_le_succ hle)⟩ =
            sdPushClassEnv X cenv₁ i := by
        intro i
        refine Fin.cases ?_ ?_ i
        · rfl
        · intro j
          exact hagree j
      exact ih h₁ h₂ (Nat.succ_le_succ hle) a senv
        (sdPushClassEnv X cenv₁) (sdPushClassEnv X cenv₂) hpush
  | tr u v =>
      intro ds dc₁ dc₂ h₁ h₂ hle a senv cenv₁ cenv₂ hagree
      simp only [SDMKEvalWith]

/-- The proof-guarded MK semantics is insensitive to extra class variables. -/
theorem sdMkEval_cenv_agree (lvl : ℕ) {ds dc₁ dc₂ : ℕ}
    (φ : SDMKFormula)
    (h₁ : SDMKFormula.WellScoped ds dc₁ φ = true)
    (h₂ : SDMKFormula.WellScoped ds dc₂ φ = true)
    (hle : dc₁ ≤ dc₂) (a : ZFSet.{0}) (senv : Fin ds → ZFSet.{0})
    (cenv₁ : Fin dc₁ → (ZFSet.{0} → Prop))
    (cenv₂ : Fin dc₂ → (ZFSet.{0} → Prop))
    (hagree : ∀ j : Fin dc₁, cenv₂ ⟨j.val, lt_of_lt_of_le j.isLt hle⟩ = cenv₁ j) :
    SDMKEval lvl φ h₁ a senv cenv₁ ↔ SDMKEval lvl φ h₂ a senv cenv₂ := by
  cases lvl with
  | zero =>
      exact sdMkEvalWith_cenv_agree (fun _ _ : ZFSet.{0} => False)
        φ h₁ h₂ hle a senv cenv₁ cenv₂ hagree
  | succ m =>
      exact sdMkEvalWith_cenv_agree
        (fun a v : ZFSet.{0} =>
          ∃ ψ : SDMKFormula, ∃ hvalid : sdMkValidAtLevel m ψ = true,
            a = sdMkAstZF.{0} ψ ∧
            SDMKEval m ψ (sdMkValidAtLevel_wellScoped hvalid)
              v Fin.elim0 Fin.elim0)
        φ h₁ h₂ hle a senv cenv₁ cenv₂ hagree

/-- Two class environments matching the same joint environment give equal
satisfaction for every code. -/
theorem sdMkEval_cenv_agree_any (lvl : ℕ) {ds dc₁ dc₂ : ℕ}
    (φ : SDMKFormula)
    (h₁ : SDMKFormula.WellScoped ds dc₁ φ = true)
    (h₂ : SDMKFormula.WellScoped ds dc₂ φ = true)
    (a : ZFSet.{0}) (senv : Fin ds → ZFSet.{0})
    (cenv₁ : Fin dc₁ → (ZFSet.{0} → Prop))
    (cenv₂ : Fin dc₂ → (ZFSet.{0} → Prop))
    (hagree : ∀ (j : ℕ) (hj₁ : j < dc₁) (hj₂ : j < dc₂),
      cenv₁ ⟨j, hj₁⟩ = cenv₂ ⟨j, hj₂⟩) :
    SDMKEval lvl φ h₁ a senv cenv₁ ↔ SDMKEval lvl φ h₂ a senv cenv₂ := by
  rcases le_total dc₁ dc₂ with hle | hle
  · exact sdMkEval_cenv_agree lvl φ h₁ h₂ hle a senv cenv₁ cenv₂
      (fun j => (hagree j.val j.isLt (lt_of_lt_of_le j.isLt hle)).symm)
  · exact (sdMkEval_cenv_agree lvl φ h₂ h₁ hle a senv cenv₂ cenv₁
      (fun j => hagree j.val (lt_of_lt_of_le j.isLt hle) j.isLt)).symm

/-- Truth of the five record fields and an exact joint environment. -/
noncomputable def sdMkSatFieldTruth
    (f0 f1 f2 f3 f4 : ZFSetModel.Carrier)
    (E : HigherObj ZFSetModel.Carrier) : Prop :=
  ∃ (lvl fc ds dc : ℕ) (φ : SDMKFormula)
    (hws : SDMKFormula.WellScoped ds dc φ = true)
    (senv : Fin ds → ZFSetModel.Carrier)
    (cenv : Fin dc → (ZFSetModel.Carrier → Prop)),
    f0 = vnNat.{0} lvl ∧ f1 = vnNat.{0} fc ∧
    f3 = vnNat.{0} 0 ∧ f4 = vnNat.{0} 0 ∧
    fc = sdMkAstNat φ ∧ E.1 = 1 ∧
    IsLayer12Like ZFSetModel E ∧
    JointObjMatchesExact ZFSetModel E senv ∧
    JointClsMatchesExact ZFSetModel E cenv ∧
    SDMKEval lvl φ hws f2 senv cenv

/-- The canonical satisfaction metaclass, uniformly over all exact environments. -/
noncomputable def sdMkSatMetaClass : MetaClass ZFSetModel.Carrier :=
  mkSatMetaClass ZFSetModel sdMkSatFieldTruth

/-- The canonical metaclass satisfies an exact formula code precisely when the
proof-guarded formula semantics holds in the matching environment. -/
theorem mkFormSatSem_sdMkSatMetaClass_iff {ds dc : ℕ}
    (lvl : ℕ) (φ : SDMKFormula)
    (hws : SDMKFormula.WellScoped ds dc φ = true)
    (a : ZFSet.{0}) (senv : Fin ds → ZFSet.{0})
    (cenv : Fin dc → (ZFSet.{0} → Prop))
    (E : HigherObj ZFSetModel.Carrier)
    (hE : E.1 = 1) (hL : IsLayer12Like ZFSetModel E)
    (hObj : JointObjMatchesExact ZFSetModel E senv)
    (hCls : JointClsMatchesExact ZFSetModel E cenv) :
    MKFormSatSem ZFSetModel sdMkSatMetaClass lvl (sdMkAstNat φ) a E ↔
      SDMKEval lvl φ hws a senv cenv := by
  unfold MKFormSatSem sdMkSatMetaClass
  rw [exists_rec5_mkSatMetaClass_iff ZFSetModel sdMkSatFieldTruth
    (ZFSetModel.natEmbed lvl) (ZFSetModel.natEmbed (sdMkAstNat φ))
    a (ZFSetModel.natEmbed 0) (ZFSetModel.natEmbed 0) E hE hL]
  unfold sdMkSatFieldTruth
  constructor
  · rintro ⟨lvl', fc', ds', dc', φ', hws', senv', cenv',
      hf0, hf1, hf3, hf4, hfc, hE', hL', hObj', hCls', heval⟩
    simp only [zfSetModel_natEmbed] at hf0 hf1 hf3 hf4
    have hlvl : lvl' = lvl := (vnNat_injective hf0).symm
    have hfc' : fc' = sdMkAstNat φ :=
      (vnNat_injective hf1).symm
    have hφ : φ' = φ := sdMkAstNat_injective (hfc.symm.trans hfc')
    cases hlvl
    cases hφ
    have hds : ds' = ds :=
      jointObjMatchesExact_unique_depth ZFSetModel hObj' hObj
    cases hds
    have hsenv : senv' = senv :=
      jointObjMatchesExact_unique_env ZFSetModel hObj' hObj
    cases hsenv
    have hceq := sdMkEval_cenv_agree_any lvl φ hws' hws a senv cenv' cenv
      (fun j hj' hj => funext (fun z => propext ⟨
        fun hz => (hCls ⟨j, hj⟩ z).1 ((hCls' ⟨j, hj'⟩ z).2 hz),
        fun hz => (hCls' ⟨j, hj'⟩ z).1 ((hCls ⟨j, hj⟩ z).2 hz)⟩))
    exact hceq.1 heval
  · intro heval
    refine ⟨lvl, sdMkAstNat φ, ds, dc, φ, hws, senv, cenv,
      rfl, rfl, rfl, rfl, rfl, hE, hL, hObj, hCls, ?_⟩
    simpa only [zfSetModel_natEmbed] using heval

/-- Shared semantic clause for the two binary variable atoms. -/
def SDMKClauseBin (S : MetaClass ZFSetModel.Carrier)
    (φf : ℕ → ℕ → SDMKFormula) (rel : ZFSet.{0} → ZFSet.{0} → Prop) : Prop :=
  ∀ (lvl ds dc u v : ℕ) (a : ZFSet.{0})
    (senv : Fin ds → ZFSet.{0})
    (cenv : Fin dc → (ZFSet.{0} → Prop))
    (E : HigherObj ZFSetModel.Carrier),
    u ≤ ds → v ≤ ds → E.1 = 1 → IsLayer12Like ZFSetModel E →
    JointObjMatchesExact ZFSetModel E senv →
    JointClsMatchesExact ZFSetModel E cenv →
    (MKFormSatSem ZFSetModel S lvl
        (sdMkAstNat (φf u v)) a E ↔
      ∃ (v₁ v₂ : ZFSet.{0}),
        MkVarEvalSem ZFSetModel u a E v₁ ∧
        MkVarEvalSem ZFSetModel v a E v₂ ∧ rel v₁ v₂)

/-- Tarski clause for equality of set variables. -/
def SDMKClauseE (S : MetaClass ZFSetModel.Carrier) : Prop :=
  SDMKClauseBin S
    (fun u v => .e (sdVarOfNat u) (sdVarOfNat v))
    (fun x y => x = y)

/-- Tarski clause for membership of set variables. -/
def SDMKClauseM (S : MetaClass ZFSetModel.Carrier) : Prop :=
  SDMKClauseBin S
    (fun u v => .m (sdVarOfNat u) (sdVarOfNat v))
    (fun x y => x ∈ y)

/-- Tarski clause for a class-membership atom. -/
def SDMKClauseMC (S : MetaClass ZFSetModel.Carrier) : Prop :=
  ∀ (lvl ds dc cIdx u : ℕ) (a : ZFSet.{0})
    (senv : Fin ds → ZFSet.{0})
    (cenv : Fin dc → (ZFSet.{0} → Prop))
    (E : HigherObj ZFSetModel.Carrier),
    u ≤ ds → cIdx < dc → E.1 = 1 → IsLayer12Like ZFSetModel E →
    JointObjMatchesExact ZFSetModel E senv →
    JointClsMatchesExact ZFSetModel E cenv →
    (MKFormSatSem ZFSetModel S lvl
        (sdMkAstNat (.mc (sdVarOfNat u) (SDIdx.ofNat cIdx))) a E ↔
      ∃ val : ZFSet.{0},
        MkVarEvalSem ZFSetModel u a E val ∧
        ClsLookupSem ZFSetModel E cIdx val)

/-- Tarski clause for negation. -/
def SDMKClauseN (S : MetaClass ZFSetModel.Carrier) : Prop :=
  ∀ (lvl ds dc : ℕ) (φ : SDMKFormula)
    (_hws : SDMKFormula.WellScoped ds dc φ = true)
    (a : ZFSet.{0}) (senv : Fin ds → ZFSet.{0})
    (cenv : Fin dc → (ZFSet.{0} → Prop))
    (E : HigherObj ZFSetModel.Carrier),
    E.1 = 1 → IsLayer12Like ZFSetModel E →
    JointObjMatchesExact ZFSetModel E senv →
    JointClsMatchesExact ZFSetModel E cenv →
    (MKFormSatSem ZFSetModel S lvl (sdMkAstNat (.n φ)) a E ↔
      ¬ MKFormSatSem ZFSetModel S lvl (sdMkAstNat φ) a E)

/-- Tarski clause for conjunction. -/
def SDMKClauseC (S : MetaClass ZFSetModel.Carrier) : Prop :=
  ∀ (lvl ds dc : ℕ) (φ ψ : SDMKFormula)
    (_hwsφ : SDMKFormula.WellScoped ds dc φ = true)
    (_hwsψ : SDMKFormula.WellScoped ds dc ψ = true)
    (a : ZFSet.{0}) (senv : Fin ds → ZFSet.{0})
    (cenv : Fin dc → (ZFSet.{0} → Prop))
    (E : HigherObj ZFSetModel.Carrier),
    E.1 = 1 → IsLayer12Like ZFSetModel E →
    JointObjMatchesExact ZFSetModel E senv →
    JointClsMatchesExact ZFSetModel E cenv →
    (MKFormSatSem ZFSetModel S lvl (sdMkAstNat (.c φ ψ)) a E ↔
      MKFormSatSem ZFSetModel S lvl (sdMkAstNat φ) a E ∧
      MKFormSatSem ZFSetModel S lvl (sdMkAstNat ψ) a E)

/-- Tarski clause for existential set quantification. -/
def SDMKClauseQ (S : MetaClass ZFSetModel.Carrier) : Prop :=
  ∀ (lvl ds dc : ℕ) (φ : SDMKFormula)
    (_hws : SDMKFormula.WellScoped (ds + 1) dc φ = true)
    (a : ZFSet.{0}) (senv : Fin ds → ZFSet.{0})
    (cenv : Fin dc → (ZFSet.{0} → Prop))
    (E : HigherObj ZFSetModel.Carrier),
    E.1 = 1 → IsLayer12Like ZFSetModel E →
    JointObjMatchesExact ZFSetModel E senv →
    JointClsMatchesExact ZFSetModel E cenv →
    (MKFormSatSem ZFSetModel S lvl (sdMkAstNat (.q φ)) a E ↔
      ∃ (y : ZFSet.{0}) (E' : HigherObj ZFSetModel.Carrier),
        E'.1 = 1 ∧ IsLayer12Like ZFSetModel E' ∧
        JointPushObjSem ZFSetModel E y E' ∧
        MKFormSatSem ZFSetModel S lvl (sdMkAstNat φ) a E')

/-- Tarski clause for existential class quantification. -/
def SDMKClauseQC (S : MetaClass ZFSetModel.Carrier) : Prop :=
  ∀ (lvl ds dc : ℕ) (φ : SDMKFormula)
    (_hws : SDMKFormula.WellScoped ds (dc + 1) φ = true)
    (a : ZFSet.{0}) (senv : Fin ds → ZFSet.{0})
    (cenv : Fin dc → (ZFSet.{0} → Prop))
    (E : HigherObj ZFSetModel.Carrier),
    E.1 = 1 → IsLayer12Like ZFSetModel E →
    JointObjMatchesExact ZFSetModel E senv →
    JointClsMatchesExact ZFSetModel E cenv →
    (MKFormSatSem ZFSetModel S lvl (sdMkAstNat (.qc φ)) a E ↔
      ∃ (X : ZFSet.{0} → Prop) (E' : HigherObj ZFSetModel.Carrier),
        E'.1 = 1 ∧ IsLayer12Like ZFSetModel E' ∧
        JointPushClsSem ZFSetModel E (mkClassObj ZFSetModel X) E' ∧
        MKFormSatSem ZFSetModel S lvl (sdMkAstNat φ) a E')

/-- Tarski clause: the truth atom is false at level zero. -/
def SDMKClauseTrZero (S : MetaClass ZFSetModel.Carrier) : Prop :=
  ∀ (lvl ds dc u v : ℕ) (a : ZFSet.{0})
    (senv : Fin ds → ZFSet.{0})
    (cenv : Fin dc → (ZFSet.{0} → Prop))
    (E : HigherObj ZFSetModel.Carrier),
    lvl = 0 → u ≤ ds → v ≤ ds → E.1 = 1 →
    IsLayer12Like ZFSetModel E →
    JointObjMatchesExact ZFSetModel E senv →
    JointClsMatchesExact ZFSetModel E cenv →
    ¬ MKFormSatSem ZFSetModel S lvl
      (sdMkAstNat (.tr (sdVarOfNat u) (sdVarOfNat v))) a E

/-- Tarski clause: at a positive level the truth atom calls a closed code. -/
def SDMKClauseTrSucc (S : MetaClass ZFSetModel.Carrier) : Prop :=
  ∀ (lvl ds dc u v : ℕ) (a : ZFSet.{0})
    (senv : Fin ds → ZFSet.{0})
    (cenv : Fin dc → (ZFSet.{0} → Prop))
    (E : HigherObj ZFSetModel.Carrier),
    lvl ≠ 0 → u ≤ ds → v ≤ ds → E.1 = 1 →
    IsLayer12Like ZFSetModel E →
    JointObjMatchesExact ZFSetModel E senv →
    JointClsMatchesExact ZFSetModel E cenv →
    (MKFormSatSem ZFSetModel S lvl
        (sdMkAstNat (.tr (sdVarOfNat u) (sdVarOfNat v))) a E ↔
      ∃ (uVal vVal : ZFSet.{0}),
        MkVarEvalSem ZFSetModel u a E uVal ∧
        MkVarEvalSem ZFSetModel v a E vVal ∧
        ∃ (ψ : SDMKFormula) (_hvalid : sdMkValidAtLevel (lvl - 1) ψ = true)
          (E0 : HigherObj ZFSetModel.Carrier),
          E0.1 = 1 ∧ IsLayer12Like ZFSetModel E0 ∧
          JointEnvEmptySem ZFSetModel E0 ∧
          uVal = sdMkAstZF ψ ∧
          MKFormSatSem ZFSetModel S (lvl - 1) (sdMkAstNat ψ) vVal E0)

/-- The nine Tarski closure clauses for an MK satisfaction metaclass. -/
def SDMKClosed (S : MetaClass ZFSetModel.Carrier) : Prop :=
  SDMKClauseE S ∧ SDMKClauseM S ∧ SDMKClauseMC S ∧
  SDMKClauseTrZero S ∧ SDMKClauseTrSucc S ∧ SDMKClauseN S ∧
  SDMKClauseC S ∧ SDMKClauseQ S ∧ SDMKClauseQC S

/-- Two universal quantifiers packaged as one reusable outer layer. -/
def wrap2F (φ : ChoraFormula) : ChoraFormula := forallF (forallF φ)

theorem wrap2F_wellScoped {d cd : ℕ} {φ : ChoraFormula}
    (h : WellScopedChora (d + 2) cd φ = true) :
    WellScopedChora d cd (wrap2F φ) = true :=
  forallF_wellScoped (forallF_wellScoped h)

theorem wrap2F_eval (M : UniverseModel.{u})
    (trPred : HigherObj M.Carrier → HigherObj M.Carrier → Prop) {d cd : ℕ}
    (φ : ChoraFormula)
    (h : WellScopedChora d cd (wrap2F φ) = true)
    (hφ : WellScopedChora (d + 2) cd φ = true)
    (x : HigherObj M.Carrier) (env : Fin d → HigherObj M.Carrier)
    (cEnv : Fin cd → MetaClass M.Carrier) :
    ChoraEvalWith M trPred (wrap2F φ) h x env cEnv ↔
      ∀ (y₁ y₂ : HigherObj M.Carrier),
        ChoraEvalWith M trPred φ hφ x
          (choraPushEnv y₂ (choraPushEnv y₁ env)) cEnv := by
  unfold wrap2F
  have hFor := wf_forallF_body (φ := forallF φ) h
  rw [forallF_eval_canon M trPred (forallF φ) h hFor x env cEnv]
  simp only [forallF_eval_canon M trPred φ hFor hφ]

theorem wrap2F4_wellScoped {d cd : ℕ} {φ : ChoraFormula}
    (h : WellScopedChora (d + 8) cd φ = true) :
    WellScopedChora d cd
      (wrap2F (wrap2F (wrap2F (wrap2F φ)))) = true :=
  wrap2F_wellScoped (wrap2F_wellScoped
    (wrap2F_wellScoped (wrap2F_wellScoped h)))

theorem wrap2F4_eval (M : UniverseModel.{u})
    (trPred : HigherObj M.Carrier → HigherObj M.Carrier → Prop) {d cd : ℕ}
    (φ : ChoraFormula)
    (h : WellScopedChora d cd
      (wrap2F (wrap2F (wrap2F (wrap2F φ)))) = true)
    (hφ : WellScopedChora (d + 8) cd φ = true)
    (x : HigherObj M.Carrier) (env : Fin d → HigherObj M.Carrier)
    (cEnv : Fin cd → MetaClass M.Carrier) :
    ChoraEvalWith M trPred (wrap2F (wrap2F (wrap2F (wrap2F φ))))
        h x env cEnv ↔
      ∀ (y₁ y₂ y₃ y₄ y₅ y₆ y₇ y₈ : HigherObj M.Carrier),
        ChoraEvalWith M trPred φ hφ x
          (choraPushEnv y₈ (choraPushEnv y₇ (choraPushEnv y₆
            (choraPushEnv y₅ (choraPushEnv y₄ (choraPushEnv y₃
              (choraPushEnv y₂ (choraPushEnv y₁ env)))))))) cEnv := by
  have hA : WellScopedChora (d + 2) cd
      (wrap2F (wrap2F (wrap2F φ))) = true :=
    wf_forallF_body (wf_forallF_body h)
  have hB : WellScopedChora (d + 4) cd (wrap2F (wrap2F φ)) = true :=
    wf_forallF_body (wf_forallF_body hA)
  have hC : WellScopedChora (d + 6) cd (wrap2F φ) = true :=
    wf_forallF_body (wf_forallF_body hB)
  rw [wrap2F_eval M trPred (wrap2F (wrap2F (wrap2F φ))) h hA
    x env cEnv]
  simp only [wrap2F_eval M trPred (wrap2F (wrap2F φ)) hA hB]
  simp only [wrap2F_eval M trPred (wrap2F φ) hB hC]
  simp only [wrap2F_eval M trPred φ hC hφ]
