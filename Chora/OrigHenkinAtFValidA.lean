/-
Copyright (c) 2026 Project Chora. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Project Chora
-/
module
public import Chora.OrigHenkinAtFFinal
public import Chora.OrigSatClosedInU
/-!
# Helper lemmas for the valid-branch evaluation

These evaluated wrappers, the restricted-closure witness-set membership
lemma and the witness-set value lemma are used by the main valid-branch
evaluation theorem in `OrigHenkinAtFValidB`.
-/
set_option linter.style.longLine false
set_option linter.unusedSimpArgs false
set_option linter.style.multiGoal false
set_option linter.style.numericProjections false
set_option linter.longDeclaration false
set_option linter.constructorNameAsVariable false
set_option linter.unusedVariables false
@[expose] public section

theorem wf_existsF_body' {d cd : ℕ} {φ : ChoraFormula}
    (h : WellScopedChora d cd (existsF φ) = true) :
    WellScopedChora (d + 1) cd φ = true := h

theorem stdNatF_eval_cd.{u} (M : UniverseModel.{u})
    (trPred : HigherObj M.Carrier → HigherObj M.Carrier → Prop) {d cd : ℕ}
    (t : ChoraTerm) (ht : WellScopedChoraTerm d t = true)
    (h : WellScopedChora d cd (stdNatF t) = true)
    (a : HigherObj M.Carrier) (env : Fin d → HigherObj M.Carrier)
    (cEnv : Fin cd → MetaClass M.Carrier) :
    ChoraEvalWith M trPred (stdNatF t) h a env cEnv ↔
      ∃ k : ℕ, ChoraEvalTerm M t ht a env = baseObj M (M.natEmbed k) := by
  have h0 : WellScopedChora d 0 (stdNatF t) = true := stdNatF_wellScoped ht
  rw [choraEvalWith_cd_drop M trPred (stdNatF t) h0 h a env cEnv]
  exact stdNatF_eval M trPred t h0 ht a env Fin.elim0

theorem baseF_eval_cd.{u} (M : UniverseModel.{u})
    (trPred : HigherObj M.Carrier → HigherObj M.Carrier → Prop) {d cd : ℕ}
    (t : ChoraTerm) (ht : WellScopedChoraTerm d t = true)
    (h : WellScopedChora d cd (baseF t) = true)
    (a : HigherObj M.Carrier) (env : Fin d → HigherObj M.Carrier)
    (cEnv : Fin cd → MetaClass M.Carrier) :
    ChoraEvalWith M trPred (baseF t) h a env cEnv ↔
      (ChoraEvalTerm M t ht a env).1 = 0 := by
  have h0 : WellScopedChora d 0 (baseF t) = true := baseF_wellScoped ht
  rw [choraEvalWith_cd_drop M trPred (baseF t) h0 h a env cEnv]
  exact baseF_eval M trPred t h0 ht a env Fin.elim0

theorem unary_eval_at {M : LNGNAdmissibleModel.{1}}
    (trPred : HigherObj M.Carrier → HigherObj M.Carrier → Prop) {d cd : ℕ}
    (c i : ChoraTerm) (hc : WellScopedChoraTerm d c = true)
    (hi : WellScopedChoraTerm d i = true)
    (h : WellScopedChora d cd (origUnaryNoThetaF.{1} c i) = true)
    (a : HigherObj M.Carrier) (env : Fin d → HigherObj M.Carrier)
    (cEnv : Fin cd → MetaClass M.Carrier) (nc ni : ℕ)
    (hce : ChoraEvalTerm M.toUniverseModel c hc a env =
      baseObj M.toUniverseModel (M.toUniverseModel.natEmbed nc))
    (hie : ChoraEvalTerm M.toUniverseModel i hi a env =
      baseObj M.toUniverseModel (M.toUniverseModel.natEmbed ni)) :
    ChoraEvalWith M.toUniverseModel trPred (origUnaryNoThetaF.{1} c i) h a env cEnv ↔
      ∃ φ : OrigFormula, hasTheta φ = false ∧ nc = origMetaCode φ ∧
        ∀ k : ℕ, k ∈ freeVars φ ↔ k = ni := by
  have h0 : WellScopedChora d 0 (origUnaryNoThetaF.{1} c i) = true :=
    origUnaryNoThetaF_wellScoped hc hi
  rw [choraEvalWith_cd_drop M.toUniverseModel trPred (origUnaryNoThetaF.{1} c i)
    h0 h a env cEnv]
  exact origUnaryNoThetaF_eval.{1} M.toUniverseModel trPred c i hc hi h0 a env Fin.elim0 nc ni hce hie

theorem mem_witnessSet_iff_inU {h : ∃ κ : Ordinal.{0}, TI κ} {M : LNGNAdmissibleModel.{1}}
    (hDom : OrigDomModel h M) {S : MetaClass M.Carrier}
    (hSm : OrigSatClosedInU hDom false S S) {kv : ℕ} {φ : OrigFormula} {i : ℕ}
    (hθ : hasTheta φ = false) (hfv : freeVars φ = {i}) (xv : M.Carrier) :
    hDom.val xv ∈ witnessSet h (origLevel kv) φ i ↔
      M.mem xv (univCarrier M (origCnf kv)) ∧
        ∃ E : HigherObj M.Carrier,
          HenkinAtEnvSem M.toUniverseModel (univCarrier M (origCnf kv)) xv E ∧
            OrigFormSatSem M.toUniverseModel S kv φ E := by
  have hUV : hDom.val (univCarrier M (origCnf kv)) = origU h (origLevel kv) := by
    simpa [origLevel] using hDom.univCarrier_val (origCnf kv)
  constructor
  · intro hx
    rcases ZFSet.mem_sep.mp hx with ⟨hxU, hxE⟩
    have hmemU : M.mem xv (univCarrier M (origCnf kv)) := by
      rw [hDom.val_mem_iff, hUV]
      exact hxU
    refine ⟨hmemU, totalEnvObj M.toUniverseModel (fun _ => xv),
      henkinAtEnvSem_totalEnvObj M.toUniverseModel hmemU, ?_⟩
    have hTE := totalEnvMatches_totalEnvObj M.toUniverseModel (fun _ : ℕ => xv)
    have hCan : OrigFormSatSem M.toUniverseModel (origSatMetaClass hDom false) kv φ
        (totalEnvObj M.toUniverseModel (fun _ => xv)) :=
      (origFormSatSem_metaClass_eq hDom false kv φ _ (fun _ => xv) hTE).2
        ⟨fun _ => hθ, by simpa [origThetaFn] using hxE⟩
    exact ((origSat_unique_of_closed_inU_metaClass hDom false hSm).2 φ kv _
      (fun _ => xv) hTE (fun _ => hmemU) (fun _ => hθ)).2 hCan
  · rintro ⟨hmemU, E, hEnv, hSat⟩
    have hxU : hDom.val xv ∈ origU h (origLevel kv) := by
      rw [← hUV, ← hDom.val_mem_iff]
      exact hmemU
    have hTE := henkinAtEnvSem_totalEnvMatches hEnv
    have hCan : OrigFormSatSem M.toUniverseModel (origSatMetaClass hDom false) kv φ E :=
      ((origSat_unique_of_closed_inU_metaClass hDom false hSm).2 φ kv E
        (fun _ => xv) hTE (fun _ => hmemU) (fun _ => hθ)).1 hSat
    have hEv := (origFormSatSem_metaClass_eq hDom false kv φ E (fun _ => xv) hTE).1 hCan
    refine ZFSet.mem_sep.mpr ⟨hxU, ?_⟩
    simpa [origThetaFn] using hEv.2

theorem val_eq_witnessSet_of_witnessF {h : ∃ κ : Ordinal.{0}, TI κ}
    {M : LNGNAdmissibleModel.{1}} (hDom : OrigDomModel h M) {S : MetaClass M.Carrier}
    (hSm : OrigSatClosedInU hDom false S S) {kv i : ℕ} {φ : OrigFormula}
    (hθ : hasTheta φ = false) (hfv : freeVars φ = {i}) {Wv : M.Carrier}
    (hW : ∀ xv : M.Carrier, M.mem xv Wv ↔
      M.mem xv (univCarrier M (origCnf kv)) ∧
        ∃ E : HigherObj M.Carrier,
          HenkinAtEnvSem M.toUniverseModel (univCarrier M (origCnf kv)) xv E ∧
            OrigFormSatSem M.toUniverseModel S kv φ E) :
    hDom.val Wv = witnessSet h (origLevel kv) φ i := by
  apply ZFSet.ext
  intro x
  constructor
  · intro hx
    have hxV : x ∈ ZFSet.vonNeumann (hDom.gamma) := by
      have hvalW : hDom.val Wv ∈ ZFSet.vonNeumann (hDom.gamma) :=
        (hDom.val_mem_range (hDom.val Wv)).1 ⟨Wv, rfl⟩
      exact (ZFSet.isTransitive_vonNeumann (hDom.gamma)).subset_of_mem hvalW hx
    rcases (hDom.val_mem_range x).2 hxV with ⟨xv, hxv⟩
    have hmemW : M.mem xv Wv := by
      rw [hDom.val_mem_iff, hxv]; exact hx
    have hmemW' := (hW xv).1 hmemW
    have hmemSet : hDom.val xv ∈ witnessSet h (origLevel kv) φ i :=
      (mem_witnessSet_iff_inU hDom hSm hθ hfv xv).2 hmemW'
    rwa [hxv] at hmemSet
  · intro hx
    have hxU : x ∈ origU h (origLevel kv) := witnessSet_subset_origU h (origLevel kv) φ i hx
    have hxV : x ∈ ZFSet.vonNeumann (hDom.gamma) := origU_subset_gamma hDom kv x hxU
    rcases (hDom.val_mem_range x).2 hxV with ⟨xv, hxv⟩
    have hx' : hDom.val xv ∈ witnessSet h (origLevel kv) φ i := by rw [hxv]; exact hx
    have hpart := (mem_witnessSet_iff_inU hDom hSm hθ hfv xv).1 hx'
    have hmemW := (hW xv).2 hpart
    rw [hDom.val_mem_iff, hxv] at hmemW
    exact hmemW
