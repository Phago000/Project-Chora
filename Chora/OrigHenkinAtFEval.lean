/-
Copyright (c) 2026 Project Chora. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Project Chora
-/
module
public import Chora.OrigHenkinAtF
public import Chora.OrigSatClosedInU
public import Chora.OrigEnvFuncFEval
/-!
# Evaluation of the object-language Henkin value formula
-/
set_option linter.style.longLine false
set_option linter.unusedSimpArgs false
set_option linter.style.multiGoal false
set_option linter.style.numericProjections false
set_option linter.longDeclaration false
set_option linter.constructorNameAsVariable false
set_option linter.unusedVariables false
@[expose] public section

theorem origEnvAllF_eval.{u} (M : UniverseModel.{u})
    (trPred : HigherObj M.Carrier → HigherObj M.Carrier → Prop) {d : ℕ}
    (E x : ChoraTerm) (hE : WellScopedChoraTerm d E = true)
    (hx : WellScopedChoraTerm d x = true)
    (h : WellScopedChora d 0 (origEnvAllF E x) = true)
    (a : HigherObj M.Carrier) (env : Fin d → HigherObj M.Carrier)
    (cEnv : Fin 0 → MetaClass M.Carrier) (xv : M.Carrier)
    (hxe : ChoraEvalTerm M x hx a env = baseObj M xv) :
    ChoraEvalWith M trPred (origEnvAllF E x) h a env cEnv ↔
      ∀ k : ℕ, EnvLookupSem M (ChoraEvalTerm M E hE a env) k xv := by
  unfold origEnvAllF at h ⊢
  have hbody := wf_forallF_body h
  have hImp := wf_impF_left hbody
  have hLook := wf_impF_right hbody
  have hv0 : WellScopedChoraTerm (d + 1) (var 0) = true :=
    wellScoped_var (d := d + 1) (by omega)
  have hstd : WellScopedChora (d + 1) 0 (stdNatF (var 0)) = true :=
    stdNatF_wellScoped hv0
  have hlc : WellScopedChora (d + 1) 0
      (envLookupF (liftTerm 1 E) (var 0) (liftTerm 1 x)) = true :=
    envLookupF_wellScoped (wellScoped_liftTerm 1 hE) hv0 (wellScoped_liftTerm 1 hx)
  rw [forallF_eval_canon M trPred _ h hbody a env cEnv]
  simp only [impF_eval_canon M trPred _ _ hbody hImp hLook,
    stdNatF_eval M trPred (var 0) hImp hv0 a _ cEnv,
    envLookupF_eval M trPred (liftTerm 1 E) (var 0) (liftTerm 1 x)
      (wellScoped_liftTerm 1 hE) hv0 (wellScoped_liftTerm 1 hx) hLook a _ cEnv,
    choraEvalTerm_var_zero, choraEvalTerm_liftTerm_succ,
    choraEvalTerm_liftTerm_zero_auto,
    choraEvalTerm_proof_irrel M d E _ hE,
    choraEvalTerm_proof_irrel M d x _ hx]
  constructor
  · intro H k
    have h := H (baseObj M (M.natEmbed k)) ⟨k, rfl⟩
    rcases h with ⟨kv, yv, hkv, hyv, hsem⟩
    have hkv' : kv = k := by
      exact M.natEmbed_inj (baseObj_injective M hkv.symm)
    have hyv' : yv = xv := by
      exact baseObj_injective M (hyv.symm.trans hxe)
    simpa [hkv', hyv'] using hsem
  · intro H y
    rintro ⟨k, hk⟩
    refine ⟨k, xv, hk, ?_, H k⟩
    rw [hxe]

theorem origEnvUniqueF_eval.{u} (M : UniverseModel.{u})
    (trPred : HigherObj M.Carrier → HigherObj M.Carrier → Prop) {d : ℕ}
    (E x : ChoraTerm) (hE : WellScopedChoraTerm d E = true)
    (hx : WellScopedChoraTerm d x = true)
    (h : WellScopedChora d 0 (origEnvUniqueF E x) = true)
    (a : HigherObj M.Carrier) (env : Fin d → HigherObj M.Carrier)
    (cEnv : Fin 0 → MetaClass M.Carrier) (xv : M.Carrier)
    (hxe : ChoraEvalTerm M x hx a env = baseObj M xv) :
    ChoraEvalWith M trPred (origEnvUniqueF E x) h a env cEnv ↔
      ∀ (k : ℕ) (y : M.Carrier),
        EnvLookupSem M (ChoraEvalTerm M E hE a env) k y → y = xv := by
  unfold origEnvUniqueF at h ⊢
  have hfor1 := wf_forallF_body h
  have hfor2 := wf_forallF_body hfor1
  have hImp := wf_impF_left hfor2
  have hEq := wf_impF_right hfor2
  have hv1 : WellScopedChoraTerm (d + 2) (var 1) = true :=
    wellScoped_var (d := d + 2) (k := 1) (by omega)
  have hv0 : WellScopedChoraTerm (d + 2) (var 0) = true :=
    wellScoped_var (d := d + 2) (k := 0) (by omega)
  have hLook : WellScopedChora (d + 2) 0
      (envLookupF (liftTerm 2 E) (var 1) (var 0)) = true :=
    envLookupF_wellScoped (wellScoped_liftTerm 2 hE) hv1 hv0
  have hEqW : WellScopedChora (d + 2) 0 (.e (var 0) (liftTerm 2 x)) = true := by
    simp [WellScopedChora, hv0, wellScoped_liftTerm 2 hx]
  rw [forallF_eval_canon M trPred _ h hfor1 a env cEnv]
  simp only [forallF_eval_canon M trPred _ hfor1 hfor2,
    impF_eval_canon M trPred _ _ hfor2 hImp hEqW,
    envLookupF_eval M trPred (liftTerm 2 E) (var 1) (var 0)
      (wellScoped_liftTerm 2 hE) hv1 hv0 hLook a _ cEnv,
    choraEvalTerm_var_zero, choraEvalTerm_var_succ_auto,
    choraEvalTerm_liftTerm_succ, choraEvalTerm_liftTerm_zero_auto,
    choraEvalTerm_proof_irrel M d E _ hE,
    choraEvalTerm_proof_irrel M d x _ hx]
  constructor
  · intro H k y hlook
    have h := H (baseObj M (M.natEmbed k)) (baseObj M y) ⟨k, y, rfl, rfl, hlook⟩
    change ChoraEvalTerm M (var 0) hv0 a
        (choraPushEnv (baseObj M y) (choraPushEnv (baseObj M (M.natEmbed k)) env)) =
      ChoraEvalTerm M (liftTerm 2 x) (wellScoped_liftTerm 2 hx) a
        (choraPushEnv (baseObj M y) (choraPushEnv (baseObj M (M.natEmbed k)) env)) at h
    rw [choraEvalTerm_var_zero M (baseObj M y) a _ hv0,
      eval_lift2 M x (wellScoped_liftTerm 2 hx) (baseObj M y)
        (baseObj M (M.natEmbed k)) a env hx, hxe] at h
    exact baseObj_injective M h
  · intro H y1 y2
    rintro ⟨kv, yv, hkv, hyv, hsem⟩
    have hkv' : y1 = baseObj M (M.natEmbed kv) := by
      rw [← choraEvalTerm_var_zero M y1 a env (wellScoped_var (d := d + 1) (by omega))]
      exact hkv
    have hyv' : y2 = baseObj M yv := by
      rw [← choraEvalTerm_var_zero M y2 a (choraPushEnv y1 env) hv0]
      exact hyv
    have hxv := H kv yv hsem
    rw [hkv', hyv', hxv]
    change ChoraEvalTerm M (var 0) hv0 a
        (choraPushEnv (baseObj M xv) (choraPushEnv (baseObj M (M.natEmbed kv)) env)) =
      ChoraEvalTerm M (liftTerm 2 x) (wellScoped_liftTerm 2 hx) a
        (choraPushEnv (baseObj M xv) (choraPushEnv (baseObj M (M.natEmbed kv)) env))
    rw [choraEvalTerm_var_zero M (baseObj M xv) a _ hv0,
      eval_lift2 M x (wellScoped_liftTerm 2 hx) (baseObj M xv)
        (baseObj M (M.natEmbed kv)) a env hx, hxe]

/-- Semantic content of the constant total environment for the witness set. -/
def HenkinAtEnvSem.{u} (M : UniverseModel.{u}) (u x : M.Carrier) (E : HigherObj M.Carrier) : Prop :=
  IsTotalEnvInUSem M E u ∧ (∀ k : ℕ, EnvLookupSem M E k x) ∧
    ∀ (k : ℕ) (y : M.Carrier), EnvLookupSem M E k y → y = x

theorem origHenkinAtEnvF_eval.{u} (M : UniverseModel.{u})
    (trPred : HigherObj M.Carrier → HigherObj M.Carrier → Prop) {d : ℕ}
    (u E x : ChoraTerm) (hu : WellScopedChoraTerm d u = true)
    (hE : WellScopedChoraTerm d E = true) (hx : WellScopedChoraTerm d x = true)
    (h : WellScopedChora d 0 (origHenkinAtEnvF u E x) = true)
    (a : HigherObj M.Carrier) (env : Fin d → HigherObj M.Carrier)
    (cEnv : Fin 0 → MetaClass M.Carrier) (xv : M.Carrier)
    (hxe : ChoraEvalTerm M x hx a env = baseObj M xv) :
    ChoraEvalWith M trPred (origHenkinAtEnvF u E x) h a env cEnv ↔
      ∃ uv : M.Carrier, ChoraEvalTerm M u hu a env = baseObj M uv ∧
        HenkinAtEnvSem M uv xv (ChoraEvalTerm M E hE a env) := by
  unfold origHenkinAtEnvF at h ⊢
  have h1 := wf_andF_left h
  have hr1 := wf_andF_right h
  have h2 := wf_andF_left hr1
  have h3 := wf_andF_right hr1
  rw [andF_eval_canon M trPred _ _ h h1 hr1 a env cEnv]
  rw [andF_eval_canon M trPred _ _ hr1 h2 h3 a env cEnv]
  rw [isTotalFuncEnvInUF_eval M trPred u E hu hE h1 a env cEnv]
  rw [origEnvAllF_eval M trPred E x hE hx h2 a env cEnv xv hxe]
  rw [origEnvUniqueF_eval M trPred E x hE hx h3 a env cEnv xv hxe]
  constructor
  · rintro ⟨⟨uv, huv, hsem⟩, hall, huniq⟩
    exact ⟨uv, huv, hsem.1, hall, huniq⟩
  · rintro ⟨uv, huv, hsem, hall, huniq⟩
    exact ⟨⟨uv, huv, ⟨hsem, fun k y1 y2 h1 h2 => (huniq k y1 h1).trans (huniq k y2 h2).symm⟩⟩,
      hall, huniq⟩

private theorem s_z_lt_two : (ChoraIndex.s ChoraIndex.z).toNat < 2 := by
  decide

private theorem origHenkinAtEnvF_eval_cd.{u} (M : UniverseModel.{u})
    (trPred : HigherObj M.Carrier → HigherObj M.Carrier → Prop) {d cd : ℕ}
    (u E x : ChoraTerm) (hu : WellScopedChoraTerm d u = true)
    (hE : WellScopedChoraTerm d E = true) (hx : WellScopedChoraTerm d x = true)
    (h : WellScopedChora d cd (origHenkinAtEnvF u E x) = true)
    (a : HigherObj M.Carrier) (env : Fin d → HigherObj M.Carrier)
    (cEnv : Fin cd → MetaClass M.Carrier) (xv : M.Carrier)
    (hxe : ChoraEvalTerm M x hx a env = baseObj M xv) :
    ChoraEvalWith M trPred (origHenkinAtEnvF u E x) h a env cEnv ↔
      ∃ uv : M.Carrier, ChoraEvalTerm M u hu a env = baseObj M uv ∧
        HenkinAtEnvSem M uv xv (ChoraEvalTerm M E hE a env) := by
  have h0 : WellScopedChora d 0 (origHenkinAtEnvF u E x) = true :=
    origHenkinAtEnvF_wellScoped hu hE hx
  rw [choraEvalWith_cd_drop M trPred (origHenkinAtEnvF u E x) h0 h a env cEnv]
  exact origHenkinAtEnvF_eval M trPred u E x hu hE hx h0 a env Fin.elim0 xv hxe

private theorem iffF_eval_canon (M : UniverseModel.{u})
    (trPred : HigherObj M.Carrier → HigherObj M.Carrier → Prop) {d cd : ℕ}
    (φ ψ : ChoraFormula) (h : WellScopedChora d cd (iffF φ ψ) = true)
    (hφ : WellScopedChora d cd φ = true) (hψ : WellScopedChora d cd ψ = true)
    (a : HigherObj M.Carrier) (env : Fin d → HigherObj M.Carrier)
    (cEnv : Fin cd → MetaClass M.Carrier) :
    ChoraEvalWith M trPred (iffF φ ψ) h a env cEnv ↔
      (ChoraEvalWith M trPred φ hφ a env cEnv ↔
        ChoraEvalWith M trPred ψ hψ a env cEnv) := by
  rw [iffF_eval M trPred]

private theorem wf_iffF_left {d cd : ℕ} {φ ψ : ChoraFormula}
    (h : WellScopedChora d cd (iffF φ ψ) = true) :
    WellScopedChora d cd φ = true := by
  have hh := h
  simp only [iffF, andF, impF, WellScopedChora, Bool.and_eq_true] at hh
  exact hh.1.1

private theorem wf_impF_left' {d cd : ℕ} {φ ψ : ChoraFormula}
    (h : WellScopedChora d cd (impF φ ψ) = true) :
    WellScopedChora d cd φ = true :=
  ((Bool.and_eq_true _ _).mp h).1

private theorem wf_impF_right' {d cd : ℕ} {φ ψ : ChoraFormula}
    (h : WellScopedChora d cd (impF φ ψ) = true) :
    WellScopedChora d cd ψ = true :=
  ((Bool.and_eq_true _ _).mp h).2

private theorem wf_forallF_body' {d cd : ℕ} {φ : ChoraFormula}
    (h : WellScopedChora d cd (forallF φ) = true) :
    WellScopedChora (d + 1) cd φ = true := h

private theorem wf_existsF_body' {d cd : ℕ} {φ : ChoraFormula}
    (h : WellScopedChora d cd (existsF φ) = true) :
    WellScopedChora (d + 1) cd φ = true := h

private theorem wf_andF_left' {d cd : ℕ} {φ ψ : ChoraFormula}
    (h : WellScopedChora d cd (andF φ ψ) = true) :
    WellScopedChora d cd φ = true :=
  ((Bool.and_eq_true _ _).mp h).1

private theorem wf_andF_right' {d cd : ℕ} {φ ψ : ChoraFormula}
    (h : WellScopedChora d cd (andF φ ψ) = true) :
    WellScopedChora d cd ψ = true :=
  ((Bool.and_eq_true _ _).mp h).2

private theorem wf_iffF_right {d cd : ℕ} {φ ψ : ChoraFormula}
    (h : WellScopedChora d cd (iffF φ ψ) = true) :
    WellScopedChora d cd ψ = true := by
  have hh := h
  simp only [iffF, andF, impF, WellScopedChora, Bool.and_eq_true] at hh
  exact hh.1.2

private theorem memF_eval_canon (M : UniverseModel.{u})
    (trPred : HigherObj M.Carrier → HigherObj M.Carrier → Prop) {d cd : ℕ}
    (u v : ChoraTerm) (hu : WellScopedChoraTerm d u = true)
    (hv : WellScopedChoraTerm d v = true)
    (h : WellScopedChora d cd (.m u v) = true)
    (a : HigherObj M.Carrier) (env : Fin d → HigherObj M.Carrier)
    (cEnv : Fin cd → MetaClass M.Carrier) :
    ChoraEvalWith M trPred (.m u v) h a env cEnv ↔
      higherMem M (ChoraEvalTerm M u hu a env) (ChoraEvalTerm M v hv a env) := by
  change higherMem M (ChoraEvalTerm M u ((Bool.and_eq_true _ _).mp h).1 a env)
    (ChoraEvalTerm M v ((Bool.and_eq_true _ _).mp h).2 a env) ↔ _
  rw [choraEvalTerm_proof_irrel M d u _ hu,
    choraEvalTerm_proof_irrel M d v _ hv]

/-- Semantic content of a formula satisfaction atom at an explicit code value. -/
def OrigFormSatAtSem.{u} (M : UniverseModel.{u}) (S : MetaClass M.Carrier) (k : ℕ)
    (code : M.Carrier) (E : HigherObj M.Carrier) : Prop :=
  ∃ r : HigherObj M.Carrier,
    Rec5Sem M r (M.natEmbed 1) (M.natEmbed k) code (M.natEmbed 0) (M.natEmbed 0) E ∧ S r

theorem origFormSatAtSem_iff_formSatSem.{u} (M : UniverseModel.{u}) (S : MetaClass M.Carrier)
    (k : ℕ) (P : OrigFormula) (code : M.Carrier) (hcode : code = M.natEmbed (origMetaCode P))
    (E : HigherObj M.Carrier) :
    OrigFormSatAtSem M S k code E ↔ OrigFormSatSem M S k P E := by
  unfold OrigFormSatAtSem OrigFormSatSem
  rw [hcode]

theorem henkinAtEnvSem_totalEnvMatches.{u} {M : UniverseModel.{u}} {u x : M.Carrier}
    {E : HigherObj M.Carrier} (h : HenkinAtEnvSem M u x E) :
    TotalEnvMatches M E (fun _ => x) := by
  rcases h with ⟨hU, hall, huniq⟩
  refine ⟨hU.1, hU.2.1, ?_⟩
  intro k y
  constructor
  · intro hlook
    exact huniq k y hlook
  · intro hy
    subst hy
    exact hall k

theorem henkinAtEnvSem_totalEnvObj.{u} (M : UniverseModel.{u}) {u x : M.Carrier}
    (hx : M.mem x u) : HenkinAtEnvSem M u x (totalEnvObj M (fun _ => x)) := by
  have hTE := totalEnvMatches_totalEnvObj M (fun _ : ℕ => x)
  refine ⟨?_, ?_, ?_⟩
  · exact totalEnvMatches_isTotalEnvInUSem hTE (fun _ => hx)
  · intro k
    exact (hTE.2.2 k x).2 rfl
  · intro k y hlook
    exact (hTE.2.2 k y).1 hlook

theorem mem_witnessSet_iff {h : ∃ κ : Ordinal.{0}, TI κ} {M : LNGNAdmissibleModel.{1}}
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

theorem origHenkinAtWitnessF_eval.{u} (M : UniverseModel.{u})
    (trPred : HigherObj M.Carrier → HigherObj M.Carrier → Prop) {d : ℕ}
    (kArg u fc W : ChoraTerm) (hk : WellScopedChoraTerm d kArg = true)
    (hu : WellScopedChoraTerm d u = true) (hfc : WellScopedChoraTerm d fc = true)
    (hW : WellScopedChoraTerm d W = true)
    (h : WellScopedChora d 2 (origHenkinAtWitnessF kArg u fc W) = true)
    (a : HigherObj M.Carrier) (env : Fin d → HigherObj M.Carrier)
    (cEnv : Fin 2 → MetaClass M.Carrier) (kv fcv : ℕ) (uv Wv : M.Carrier)
    (hkv : ChoraEvalTerm M kArg hk a env = baseObj M (M.natEmbed kv))
    (huv : ChoraEvalTerm M u hu a env = baseObj M uv)
    (hfcv : ChoraEvalTerm M fc hfc a env = baseObj M (M.natEmbed fcv))
    (hWv : ChoraEvalTerm M W hW a env = baseObj M Wv) :
    ChoraEvalWith M trPred (origHenkinAtWitnessF kArg u fc W) h a env cEnv ↔
      ∀ xv : M.Carrier, M.mem xv Wv ↔
        M.mem xv uv ∧ ∃ E : HigherObj M.Carrier,
          HenkinAtEnvSem M uv xv E ∧
            OrigFormSatAtSem M (cEnv 1) kv (M.natEmbed fcv) E := by
  unfold origHenkinAtWitnessF at h ⊢
  have hbody := wf_forallF_body' h
  have hbodyC : (WellScopedChora (d + 1) 2 (baseF (var 0)) &&
      WellScopedChora (d + 1) 2 (iffF (.m (var 0) (liftTerm 1 W))
        (andF (.m (var 0) (liftTerm 1 u))
          (existsF (andF (origHenkinAtEnvF (liftTerm 2 u) (var 0) (var 1))
            (origFormSatAtF (.s .z) (liftTerm 2 kArg) (liftTerm 2 fc) (var 0))))))) = true :=
    hbody
  have hBaseW : WellScopedChora (d + 1) 2 (baseF (var 0)) = true :=
    ((Bool.and_eq_true _ _).mp hbodyC).1
  have hIffW : WellScopedChora (d + 1) 2 (iffF (.m (var 0) (liftTerm 1 W))
      (andF (.m (var 0) (liftTerm 1 u))
        (existsF (andF (origHenkinAtEnvF (liftTerm 2 u) (var 0) (var 1))
          (origFormSatAtF (.s .z) (liftTerm 2 kArg) (liftTerm 2 fc) (var 0)))))) = true :=
    ((Bool.and_eq_true _ _).mp hbodyC).2
  have hIffC : (WellScopedChora (d + 1) 2 (impF (.m (var 0) (liftTerm 1 W))
        (andF (.m (var 0) (liftTerm 1 u))
          (existsF (andF (origHenkinAtEnvF (liftTerm 2 u) (var 0) (var 1))
            (origFormSatAtF (.s .z) (liftTerm 2 kArg) (liftTerm 2 fc) (var 0)))))) &&
      WellScopedChora (d + 1) 2 (impF
        (andF (.m (var 0) (liftTerm 1 u))
          (existsF (andF (origHenkinAtEnvF (liftTerm 2 u) (var 0) (var 1))
            (origFormSatAtF (.s .z) (liftTerm 2 kArg) (liftTerm 2 fc) (var 0)))))
        (.m (var 0) (liftTerm 1 W)))) = true :=
    hIffW
  have hImpPQ := ((Bool.and_eq_true _ _).mp hIffC).1
  have hMemW := wf_impF_left' hImpPQ
  have hAnd := wf_impF_right' hImpPQ
  have hAndC : (WellScopedChora (d + 1) 2 (.m (var 0) (liftTerm 1 u)) &&
      WellScopedChora (d + 1) 2 (existsF (andF (origHenkinAtEnvF (liftTerm 2 u) (var 0) (var 1))
        (origFormSatAtF (.s .z) (liftTerm 2 kArg) (liftTerm 2 fc) (var 0))))) = true := hAnd
  have hMemU : WellScopedChora (d + 1) 2 (.m (var 0) (liftTerm 1 u)) = true :=
    ((Bool.and_eq_true _ _).mp hAndC).1
  have hEx : WellScopedChora (d + 1) 2 (existsF (andF
      (origHenkinAtEnvF (liftTerm 2 u) (var 0) (var 1))
      (origFormSatAtF (.s .z) (liftTerm 2 kArg) (liftTerm 2 fc) (var 0)))) = true :=
    ((Bool.and_eq_true _ _).mp hAndC).2
  have hExBody := wf_existsF_body' hEx
  have hExC : (WellScopedChora (d + 1 + 1) 2
        (origHenkinAtEnvF (liftTerm 2 u) (var 0) (var 1)) &&
      WellScopedChora (d + 1 + 1) 2
        (origFormSatAtF (.s .z) (liftTerm 2 kArg) (liftTerm 2 fc) (var 0))) = true := hExBody
  have hEnv : WellScopedChora (d + 2) 2 (origHenkinAtEnvF (liftTerm 2 u) (var 0) (var 1)) = true :=
    ((Bool.and_eq_true _ _).mp hExC).1
  have hFs : WellScopedChora (d + 2) 2
      (origFormSatAtF (.s .z) (liftTerm 2 kArg) (liftTerm 2 fc) (var 0)) = true :=
    ((Bool.and_eq_true _ _).mp hExC).2
  have hv0_1 : WellScopedChoraTerm (d + 1) (var 0) = true :=
    wellScoped_var (d := d + 1) (k := 0) (by omega)
  have hL1W : WellScopedChoraTerm (d + 1) (liftTerm 1 W) = true := wellScoped_liftTerm 1 hW
  have hL1u : WellScopedChoraTerm (d + 1) (liftTerm 1 u) = true := wellScoped_liftTerm 1 hu
  have hv0_2 : WellScopedChoraTerm (d + 2) (var 0) = true :=
    wellScoped_var (d := d + 2) (k := 0) (by omega)
  have hv1_2 : WellScopedChoraTerm (d + 2) (var 1) = true :=
    wellScoped_var (d := d + 2) (k := 1) (by omega)
  have hL2u : WellScopedChoraTerm (d + 2) (liftTerm 2 u) = true := wellScoped_liftTerm 2 hu
  have hL2k : WellScopedChoraTerm (d + 2) (liftTerm 2 kArg) = true := wellScoped_liftTerm 2 hk
  have hL2fc : WellScopedChoraTerm (d + 2) (liftTerm 2 fc) = true := wellScoped_liftTerm 2 hfc
  rw [forallF_eval_canon M trPred (impF (baseF (var 0))
      (iffF (.m (var 0) (liftTerm 1 W))
        (andF (.m (var 0) (liftTerm 1 u))
          (existsF (andF (origHenkinAtEnvF (liftTerm 2 u) (var 0) (var 1))
            (origFormSatAtF (.s .z) (liftTerm 2 kArg) (liftTerm 2 fc) (var 0))))))) h hbody a env cEnv]
  constructor
  · intro H xv
    let y : HigherObj M.Carrier := baseObj M xv
    have hbaseE : ChoraEvalWith M trPred (baseF (var 0)) hBaseW a
        (choraPushEnv y env) cEnv := by
      have hBase0 : WellScopedChora (d + 1) 0 (baseF (var 0)) = true :=
        baseF_wellScoped hv0_1
      rw [choraEvalWith_cd_drop M trPred (baseF (var 0)) hBase0 hBaseW a
        (choraPushEnv y env) cEnv]
      rw [baseF_eval M trPred (var 0) hBase0 hv0_1 a _ Fin.elim0]
      simp [y, baseObj, choraEvalTerm_var_zero M _ a env hv0_1]
    have hyIff := (impF_eval_canon M trPred (baseF (var 0))
      (iffF (.m (var 0) (liftTerm 1 W))
        (andF (.m (var 0) (liftTerm 1 u))
          (existsF (andF (origHenkinAtEnvF (liftTerm 2 u) (var 0) (var 1))
            (origFormSatAtF (.s .z) (liftTerm 2 kArg) (liftTerm 2 fc) (var 0))))))
      hbody hBaseW hIffW a
      (choraPushEnv y env) cEnv).1 (H y) hbaseE
    rw [iffF_eval_canon M trPred (.m (var 0) (liftTerm 1 W))
      (andF (.m (var 0) (liftTerm 1 u))
        (existsF (andF (origHenkinAtEnvF (liftTerm 2 u) (var 0) (var 1))
          (origFormSatAtF (.s .z) (liftTerm 2 kArg) (liftTerm 2 fc) (var 0)))))
      hIffW hMemW hAnd a (choraPushEnv y env) cEnv] at hyIff
    have hMemWE : ChoraEvalWith M trPred (.m (var 0) (liftTerm 1 W)) hMemW a
        (choraPushEnv y env) cEnv ↔ M.mem xv Wv := by
      rw [memF_eval_canon M trPred (var 0) (liftTerm 1 W) hv0_1 hL1W hMemW a
        (choraPushEnv y env) cEnv]
      simp [y, baseObj, choraEvalTerm_var_zero M _ a env hv0_1,
        choraEvalTerm_liftTerm_succ, choraEvalTerm_liftTerm_zero_auto,
        choraEvalTerm_proof_irrel M d W _ hW, hWv]
    have hAndE : ChoraEvalWith M trPred
        (andF (.m (var 0) (liftTerm 1 u))
          (existsF (andF (origHenkinAtEnvF (liftTerm 2 u) (var 0) (var 1))
            (origFormSatAtF (.s .z) (liftTerm 2 kArg) (liftTerm 2 fc) (var 0)))))
        hAnd a (choraPushEnv y env) cEnv ↔
        M.mem xv uv ∧ ∃ E : HigherObj M.Carrier,
          HenkinAtEnvSem M uv xv E ∧
            OrigFormSatAtSem M (cEnv 1) kv (M.natEmbed fcv) E := by
      rw [andF_eval_canon M trPred (.m (var 0) (liftTerm 1 u))
        (existsF (andF (origHenkinAtEnvF (liftTerm 2 u) (var 0) (var 1))
          (origFormSatAtF (.s .z) (liftTerm 2 kArg) (liftTerm 2 fc) (var 0))))
        hAnd hMemU hEx a (choraPushEnv y env) cEnv]
      constructor
      · rintro ⟨hmemUe, hExE⟩
        have hmU : M.mem xv uv := by
          have hmem := (memF_eval_canon M trPred (var 0) (liftTerm 1 u) hv0_1 hL1u
            hMemU a (choraPushEnv y env) cEnv).1 hmemUe
          rw [choraEvalTerm_var_zero M y a env hv0_1,
            eval_lift1 M u hL1u y a env hu, huv] at hmem
          exact (higherMem_base M xv uv).1 hmem
        rcases (existsF_eval_canon M trPred
          (andF (origHenkinAtEnvF (liftTerm 2 u) (var 0) (var 1))
            (origFormSatAtF (.s .z) (liftTerm 2 kArg) (liftTerm 2 fc) (var 0)))
          hEx hExBody a (choraPushEnv y env) cEnv).1 hExE with ⟨z, hz⟩
        rw [andF_eval_canon M trPred _ _ hExBody hEnv hFs a
          (choraPushEnv z (choraPushEnv y env)) cEnv] at hz
        rcases hz with ⟨hEnvE, hFsE⟩
        have hxe : ChoraEvalTerm M (var 1) hv1_2 a
            (choraPushEnv z (choraPushEnv y env)) = baseObj M xv := by
          rw [choraEvalTerm_var_succ_auto M z a (choraPushEnv y env) hv1_2]
          exact choraEvalTerm_var_zero M y a env (wellScoped_var (d := d + 1) (k := 0) (by omega))
        have hEnvR := (origHenkinAtEnvF_eval_cd M trPred (liftTerm 2 u) (var 0) (var 1)
          hL2u hv0_2 hv1_2 hEnv a (choraPushEnv z (choraPushEnv y env)) cEnv xv hxe).1 hEnvE
        rcases hEnvR with ⟨uv', huv', hsem⟩
        have heval_u : ChoraEvalTerm M (liftTerm 2 u) hL2u a
            (choraPushEnv z (choraPushEnv y env)) = baseObj M uv := by
          rw [eval_lift2 M u hL2u z y a env hu]; exact huv
        have huvEq : uv' = uv := baseObj_injective M (huv'.symm.trans heval_u)
        subst uv'
        have hsemZ : HenkinAtEnvSem M uv xv z := by
          simpa [choraEvalTerm_var_zero M z a (choraPushEnv y env) hv0_2] using hsem
        have hFsR := (origFormSatAtF_eval M trPred (d := d + 2)
          (cd := 2) (cIdx := .s .z) (cnfCode := liftTerm 2 kArg) (fc := liftTerm 2 fc)
          (E := var 0) hL2k hL2fc hv0_2 s_z_lt_two hFs a
          (choraPushEnv z (choraPushEnv y env)) cEnv).1 hFsE
        rcases hFsR with ⟨cf, fcv0, hcfE, hfcv0E, r, hrec, hmemC⟩
        have hcfEq : cf = M.natEmbed kv := by
          have he : ChoraEvalTerm M (liftTerm 2 kArg) hL2k a
              (choraPushEnv z (choraPushEnv y env)) = baseObj M (M.natEmbed kv) := by
            rw [eval_lift2 M kArg hL2k z y a env hk]; exact hkv
          exact baseObj_injective M (hcfE.symm.trans he)
        have hfcvEq : fcv0 = M.natEmbed fcv := by
          have he : ChoraEvalTerm M (liftTerm 2 fc) hL2fc a
              (choraPushEnv z (choraPushEnv y env)) = baseObj M (M.natEmbed fcv) := by
            rw [eval_lift2 M fc hL2fc z y a env hfc]; exact hfcv
          exact baseObj_injective M (hfcv0E.symm.trans he)
        have hmemC' : cEnv 1 r := by
          simpa [ChoraIndex.toNat] using hmemC
        have hrec' : Rec5Sem M r (M.natEmbed 1) (M.natEmbed kv) (M.natEmbed fcv)
            (M.natEmbed 0) (M.natEmbed 0) z := by
          rw [hcfEq, hfcvEq, choraEvalTerm_var_zero M z a (choraPushEnv y env) hv0_2] at hrec
          exact hrec
        exact ⟨hmU, z, hsemZ, r, hrec', hmemC'⟩
      · rintro ⟨hmU, E, hEnvSem, hFsSem⟩
        have hmemUe : ChoraEvalWith M trPred (.m (var 0) (liftTerm 1 u)) hMemU a
            (choraPushEnv y env) cEnv := by
          rw [memF_eval_canon M trPred (var 0) (liftTerm 1 u) hv0_1 hL1u hMemU a
            (choraPushEnv y env) cEnv]
          rw [choraEvalTerm_var_zero M y a env hv0_1,
            eval_lift1 M u hL1u y a env hu, huv]
          exact (higherMem_base M xv uv).2 hmU
        have hxe : ChoraEvalTerm M (var 1) hv1_2 a
            (choraPushEnv E (choraPushEnv y env)) = baseObj M xv := by
          rw [choraEvalTerm_var_succ_auto M E a (choraPushEnv y env) hv1_2]
          exact choraEvalTerm_var_zero M y a env (wellScoped_var (d := d + 1) (k := 0) (by omega))
        have heval_u : ChoraEvalTerm M (liftTerm 2 u) hL2u a
            (choraPushEnv E (choraPushEnv y env)) = baseObj M uv := by
          rw [eval_lift2 M u hL2u E y a env hu]; exact huv
        have hEnvE : ChoraEvalWith M trPred
            (origHenkinAtEnvF (liftTerm 2 u) (var 0) (var 1)) hEnv a
            (choraPushEnv E (choraPushEnv y env)) cEnv := by
          refine (origHenkinAtEnvF_eval_cd M trPred (liftTerm 2 u) (var 0) (var 1)
            hL2u hv0_2 hv1_2 hEnv a (choraPushEnv E (choraPushEnv y env)) cEnv xv hxe).2
            ⟨uv, heval_u, ?_⟩
          simpa [choraEvalTerm_var_zero M E a (choraPushEnv y env) hv0_2] using hEnvSem
        rcases hFsSem with ⟨r, hrec, hmemC⟩
        have hmemC' : cEnv ⟨(ChoraIndex.s ChoraIndex.z).toNat, s_z_lt_two⟩ r := by
          simpa [ChoraIndex.toNat] using hmemC
        have hrec' : Rec5Sem M r (M.natEmbed 1) (M.natEmbed kv) (M.natEmbed fcv)
            (M.natEmbed 0) (M.natEmbed 0)
            (ChoraEvalTerm M (var 0) hv0_2 a (choraPushEnv E (choraPushEnv y env))) := by
          rw [choraEvalTerm_var_zero M E a (choraPushEnv y env) hv0_2]
          exact hrec
        have hFsE : ChoraEvalWith M trPred
            (origFormSatAtF (.s .z) (liftTerm 2 kArg) (liftTerm 2 fc) (var 0)) hFs a
            (choraPushEnv E (choraPushEnv y env)) cEnv := by
          refine (origFormSatAtF_eval M trPred (d := d + 2)
            (cd := 2) (cIdx := .s .z) (cnfCode := liftTerm 2 kArg) (fc := liftTerm 2 fc)
            (E := var 0) hL2k hL2fc hv0_2 s_z_lt_two hFs a
            (choraPushEnv E (choraPushEnv y env)) cEnv).2
            ⟨M.natEmbed kv, M.natEmbed fcv, ?_, ?_, r, hrec', hmemC'⟩
          · rw [eval_lift2 M kArg hL2k E y a env hk]; exact hkv
          · rw [eval_lift2 M fc hL2fc E y a env hfc]; exact hfcv
        have hExE : ChoraEvalWith M trPred
            (existsF (andF (origHenkinAtEnvF (liftTerm 2 u) (var 0) (var 1))
              (origFormSatAtF (.s .z) (liftTerm 2 kArg) (liftTerm 2 fc) (var 0))))
            hEx a (choraPushEnv y env) cEnv :=
          (existsF_eval_canon M trPred _ hEx hExBody a (choraPushEnv y env) cEnv).2
            ⟨E, (andF_eval_canon M trPred _ _ hExBody hEnv hFs a
              (choraPushEnv E (choraPushEnv y env)) cEnv).2 ⟨hEnvE, hFsE⟩⟩
        exact ⟨hmemUe, hExE⟩
    rw [← hAndE]
    rw [← hMemWE]
    exact hyIff
  · intro H y
    rw [impF_eval_canon M trPred (baseF (var 0))
      (iffF (.m (var 0) (liftTerm 1 W))
        (andF (.m (var 0) (liftTerm 1 u))
          (existsF (andF (origHenkinAtEnvF (liftTerm 2 u) (var 0) (var 1))
            (origFormSatAtF (.s .z) (liftTerm 2 kArg) (liftTerm 2 fc) (var 0))))))
      hbody hBaseW hIffW a (choraPushEnv y env) cEnv]
    intro hbaseE
    have hBase0 : WellScopedChora (d + 1) 0 (baseF (var 0)) = true :=
      baseF_wellScoped hv0_1
    have hbase0E : ChoraEvalWith M trPred (baseF (var 0)) hBase0 a
        (choraPushEnv y env) Fin.elim0 :=
      (choraEvalWith_cd_drop M trPred (baseF (var 0)) hBase0 hBaseW a
        (choraPushEnv y env) cEnv).1 hbaseE
    have hy1 : (ChoraEvalTerm M (var 0) hv0_1 a (choraPushEnv y env)).1 = 0 :=
      (baseF_eval M trPred (var 0) hBase0 hv0_1 a (choraPushEnv y env) Fin.elim0).1 hbase0E
    have hyv : y.1 = 0 := by
      rw [← choraEvalTerm_var_zero M y a env hv0_1]
      exact hy1
    rcases exists_baseObj_of_zero hyv with ⟨xv, rfl⟩
    rw [iffF_eval_canon M trPred (.m (var 0) (liftTerm 1 W))
      (andF (.m (var 0) (liftTerm 1 u))
        (existsF (andF (origHenkinAtEnvF (liftTerm 2 u) (var 0) (var 1))
          (origFormSatAtF (.s .z) (liftTerm 2 kArg) (liftTerm 2 fc) (var 0)))))
      hIffW hMemW hAnd a (choraPushEnv (baseObj M xv) env) cEnv]
    have hMemWE : ChoraEvalWith M trPred (.m (var 0) (liftTerm 1 W)) hMemW a
        (choraPushEnv (baseObj M xv) env) cEnv ↔ M.mem xv Wv := by
      rw [memF_eval_canon M trPred (var 0) (liftTerm 1 W) hv0_1 hL1W hMemW a
        (choraPushEnv (baseObj M xv) env) cEnv]
      simp [baseObj, choraEvalTerm_var_zero M _ a env hv0_1,
        choraEvalTerm_liftTerm_succ, choraEvalTerm_liftTerm_zero_auto,
        choraEvalTerm_proof_irrel M d W _ hW, hWv]
    rw [hMemWE]
    have hAndE : ChoraEvalWith M trPred
        (andF (.m (var 0) (liftTerm 1 u))
          (existsF (andF (origHenkinAtEnvF (liftTerm 2 u) (var 0) (var 1))
            (origFormSatAtF (.s .z) (liftTerm 2 kArg) (liftTerm 2 fc) (var 0)))))
        hAnd a (choraPushEnv (baseObj M xv) env) cEnv ↔
        M.mem xv uv ∧ ∃ E : HigherObj M.Carrier,
          HenkinAtEnvSem M uv xv E ∧
            OrigFormSatAtSem M (cEnv 1) kv (M.natEmbed fcv) E := by
      rw [andF_eval_canon M trPred _ _ hAnd hMemU hEx a (choraPushEnv (baseObj M xv) env) cEnv]
      constructor
      · rintro ⟨hmemUe, hExE⟩
        have hmU : M.mem xv uv := by
          have hmem := (memF_eval_canon M trPred (var 0) (liftTerm 1 u) hv0_1 hL1u
            hMemU a (choraPushEnv (baseObj M xv) env) cEnv).1 hmemUe
          rw [choraEvalTerm_var_zero M (baseObj M xv) a env hv0_1,
            eval_lift1 M u hL1u (baseObj M xv) a env hu, huv] at hmem
          exact (higherMem_base M xv uv).1 hmem
        rcases (existsF_eval_canon M trPred
          (andF (origHenkinAtEnvF (liftTerm 2 u) (var 0) (var 1))
            (origFormSatAtF (.s .z) (liftTerm 2 kArg) (liftTerm 2 fc) (var 0)))
          hEx hExBody a (choraPushEnv (baseObj M xv) env) cEnv).1 hExE with ⟨z, hz⟩
        rw [andF_eval_canon M trPred _ _ hExBody hEnv hFs a
          (choraPushEnv z (choraPushEnv (baseObj M xv) env)) cEnv] at hz
        rcases hz with ⟨hEnvE, hFsE⟩
        have hxe : ChoraEvalTerm M (var 1) hv1_2 a
            (choraPushEnv z (choraPushEnv (baseObj M xv) env)) = baseObj M xv := by
          rw [choraEvalTerm_var_succ_auto M z a (choraPushEnv (baseObj M xv) env) hv1_2]
          exact choraEvalTerm_var_zero M (baseObj M xv) a env
            (wellScoped_var (d := d + 1) (k := 0) (by omega))
        have hEnvR := (origHenkinAtEnvF_eval_cd M trPred (liftTerm 2 u) (var 0) (var 1)
          hL2u hv0_2 hv1_2 hEnv a (choraPushEnv z (choraPushEnv (baseObj M xv) env)) cEnv xv hxe).1 hEnvE
        rcases hEnvR with ⟨uv', huv', hsem⟩
        have heval_u : ChoraEvalTerm M (liftTerm 2 u) hL2u a
            (choraPushEnv z (choraPushEnv (baseObj M xv) env)) = baseObj M uv := by
          rw [eval_lift2 M u hL2u z (baseObj M xv) a env hu]; exact huv
        have huvEq : uv' = uv := baseObj_injective M (huv'.symm.trans heval_u)
        subst uv'
        have hsemZ : HenkinAtEnvSem M uv xv z := by
          simpa [choraEvalTerm_var_zero M z a (choraPushEnv (baseObj M xv) env) hv0_2] using hsem
        have hFsR := (origFormSatAtF_eval M trPred (d := d + 2)
          (cd := 2) (cIdx := .s .z) (cnfCode := liftTerm 2 kArg) (fc := liftTerm 2 fc)
          (E := var 0) hL2k hL2fc hv0_2 s_z_lt_two hFs a
          (choraPushEnv z (choraPushEnv (baseObj M xv) env)) cEnv).1 hFsE
        rcases hFsR with ⟨cf, fcv0, hcfE, hfcv0E, r, hrec, hmemC⟩
        have hcfEq : cf = M.natEmbed kv := by
          have he : ChoraEvalTerm M (liftTerm 2 kArg) hL2k a
              (choraPushEnv z (choraPushEnv (baseObj M xv) env)) = baseObj M (M.natEmbed kv) := by
            rw [eval_lift2 M kArg hL2k z (baseObj M xv) a env hk]; exact hkv
          exact baseObj_injective M (hcfE.symm.trans he)
        have hfcvEq : fcv0 = M.natEmbed fcv := by
          have he : ChoraEvalTerm M (liftTerm 2 fc) hL2fc a
              (choraPushEnv z (choraPushEnv (baseObj M xv) env)) = baseObj M (M.natEmbed fcv) := by
            rw [eval_lift2 M fc hL2fc z (baseObj M xv) a env hfc]; exact hfcv
          exact baseObj_injective M (hfcv0E.symm.trans he)
        have hmemC' : cEnv 1 r := by
          simpa [ChoraIndex.toNat] using hmemC
        have hrec' : Rec5Sem M r (M.natEmbed 1) (M.natEmbed kv) (M.natEmbed fcv)
            (M.natEmbed 0) (M.natEmbed 0) z := by
          rw [hcfEq, hfcvEq,
            choraEvalTerm_var_zero M z a (choraPushEnv (baseObj M xv) env) hv0_2] at hrec
          exact hrec
        exact ⟨hmU, z, hsemZ, r, hrec', hmemC'⟩
      · rintro ⟨hmU, E, hEnvSem, hFsSem⟩
        have hmemUe : ChoraEvalWith M trPred (.m (var 0) (liftTerm 1 u)) hMemU a
            (choraPushEnv (baseObj M xv) env) cEnv := by
          rw [memF_eval_canon M trPred (var 0) (liftTerm 1 u) hv0_1 hL1u hMemU a
            (choraPushEnv (baseObj M xv) env) cEnv]
          rw [choraEvalTerm_var_zero M (baseObj M xv) a env hv0_1,
            eval_lift1 M u hL1u (baseObj M xv) a env hu, huv]
          exact (higherMem_base M xv uv).2 hmU
        have hxe : ChoraEvalTerm M (var 1) hv1_2 a
            (choraPushEnv E (choraPushEnv (baseObj M xv) env)) = baseObj M xv := by
          rw [choraEvalTerm_var_succ_auto M E a (choraPushEnv (baseObj M xv) env) hv1_2]
          exact choraEvalTerm_var_zero M (baseObj M xv) a env
            (wellScoped_var (d := d + 1) (k := 0) (by omega))
        have heval_u : ChoraEvalTerm M (liftTerm 2 u) hL2u a
            (choraPushEnv E (choraPushEnv (baseObj M xv) env)) = baseObj M uv := by
          rw [eval_lift2 M u hL2u E (baseObj M xv) a env hu]; exact huv
        have hEnvE : ChoraEvalWith M trPred
            (origHenkinAtEnvF (liftTerm 2 u) (var 0) (var 1)) hEnv a
            (choraPushEnv E (choraPushEnv (baseObj M xv) env)) cEnv := by
          refine (origHenkinAtEnvF_eval_cd M trPred (liftTerm 2 u) (var 0) (var 1)
            hL2u hv0_2 hv1_2 hEnv a
            (choraPushEnv E (choraPushEnv (baseObj M xv) env)) cEnv xv hxe).2
            ⟨uv, heval_u, ?_⟩
          simpa [choraEvalTerm_var_zero M E a (choraPushEnv (baseObj M xv) env) hv0_2] using hEnvSem
        rcases hFsSem with ⟨r, hrec, hmemC⟩
        have hmemC' : cEnv ⟨(ChoraIndex.s ChoraIndex.z).toNat, s_z_lt_two⟩ r := by
          simpa [ChoraIndex.toNat] using hmemC
        have hrec' : Rec5Sem M r (M.natEmbed 1) (M.natEmbed kv) (M.natEmbed fcv)
            (M.natEmbed 0) (M.natEmbed 0)
            (ChoraEvalTerm M (var 0) hv0_2 a
              (choraPushEnv E (choraPushEnv (baseObj M xv) env))) := by
          rw [choraEvalTerm_var_zero M E a (choraPushEnv (baseObj M xv) env) hv0_2]
          exact hrec
        have hFsE : ChoraEvalWith M trPred
            (origFormSatAtF (.s .z) (liftTerm 2 kArg) (liftTerm 2 fc) (var 0)) hFs a
            (choraPushEnv E (choraPushEnv (baseObj M xv) env)) cEnv := by
          refine (origFormSatAtF_eval M trPred (d := d + 2)
            (cd := 2) (cIdx := .s .z) (cnfCode := liftTerm 2 kArg) (fc := liftTerm 2 fc)
            (E := var 0) hL2k hL2fc hv0_2 s_z_lt_two hFs a
            (choraPushEnv E (choraPushEnv (baseObj M xv) env)) cEnv).2
            ⟨M.natEmbed kv, M.natEmbed fcv, ?_, ?_, r, hrec', hmemC'⟩
          · rw [eval_lift2 M kArg hL2k E (baseObj M xv) a env hk]; exact hkv
          · rw [eval_lift2 M fc hL2fc E (baseObj M xv) a env hfc]; exact hfcv
        have hExE : ChoraEvalWith M trPred
            (existsF (andF (origHenkinAtEnvF (liftTerm 2 u) (var 0) (var 1))
              (origFormSatAtF (.s .z) (liftTerm 2 kArg) (liftTerm 2 fc) (var 0))))
            hEx a (choraPushEnv (baseObj M xv) env) cEnv :=
          (existsF_eval_canon M trPred _ hEx hExBody a (choraPushEnv (baseObj M xv) env) cEnv).2
            ⟨E, (andF_eval_canon M trPred _ _ hExBody hEnv hFs a
              (choraPushEnv E (choraPushEnv (baseObj M xv) env)) cEnv).2 ⟨hEnvE, hFsE⟩⟩
        exact ⟨hmemUe, hExE⟩
    rw [hAndE]
    exact H xv
