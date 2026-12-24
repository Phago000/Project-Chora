/-
Copyright (c) 2026 Project Chora. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Project Chora
-/
module
public import Chora.OrigStepDef
public import Chora.OrigSatClosedInU
/-!
# Evaluation of the `DefIn` layers and the candidate predicate

The private `_eval_gen` theorems evaluate the composite formulas over free
term parameters, and the public `_eval_nat` theorems specialize them to
`OrigDefIn` and `OrigCandidates`.
-/
set_option linter.style.longLine false
set_option linter.unusedSimpArgs false
set_option linter.style.multiGoal false
set_option linter.style.numericProjections false
set_option linter.longDeclaration false
@[expose] public section

private theorem wf_iffF_left {d cd : ℕ} {φ ψ : ChoraFormula}
    (h : WellScopedChora d cd (iffF φ ψ) = true) :
    WellScopedChora d cd φ = true := by
  have hh := h
  simp only [iffF, andF, impF, WellScopedChora, Bool.and_eq_true] at hh
  exact hh.1.1

private theorem wf_iffF_right {d cd : ℕ} {φ ψ : ChoraFormula}
    (h : WellScopedChora d cd (iffF φ ψ) = true) :
    WellScopedChora d cd ψ = true := by
  have hh := h
  simp only [iffF, andF, impF, WellScopedChora, Bool.and_eq_true] at hh
  exact hh.1.2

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

private theorem eqF_eval_canon (M : UniverseModel.{u})
    (trPred : HigherObj M.Carrier → HigherObj M.Carrier → Prop) {d cd : ℕ}
    (u v : ChoraTerm) (hu : WellScopedChoraTerm d u = true)
    (hv : WellScopedChoraTerm d v = true)
    (h : WellScopedChora d cd (.e u v) = true)
    (a : HigherObj M.Carrier) (env : Fin d → HigherObj M.Carrier)
    (cEnv : Fin cd → MetaClass M.Carrier) :
    ChoraEvalWith M trPred (.e u v) h a env cEnv ↔
      ChoraEvalTerm M u hu a env = ChoraEvalTerm M v hv a env := by
  change ChoraEvalTerm M u ((Bool.and_eq_true _ _).mp h).1 a env =
    ChoraEvalTerm M v ((Bool.and_eq_true _ _).mp h).2 a env ↔ _
  rw [choraEvalTerm_proof_irrel M d u _ hu,
    choraEvalTerm_proof_irrel M d v _ hv]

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

private theorem stdNatF_eval_cd (M : UniverseModel.{u})
    (trPred : HigherObj M.Carrier → HigherObj M.Carrier → Prop) {d cd : ℕ}
    (t : ChoraTerm) (h : WellScopedChora d cd (stdNatF t) = true)
    (ht : WellScopedChoraTerm d t = true)
    (x : HigherObj M.Carrier) (env : Fin d → HigherObj M.Carrier)
    (cEnv : Fin cd → MetaClass M.Carrier) :
    ChoraEvalWith M trPred (stdNatF t) h x env cEnv ↔
      ∃ k : ℕ, ChoraEvalTerm M t ht x env = baseObj M (M.natEmbed k) := by
  have h0 : WellScopedChora d 0 (stdNatF t) = true := stdNatF_wellScoped ht
  rw [choraEvalWith_cd_drop M trPred (stdNatF t) h0 h x env cEnv]
  exact stdNatF_eval M trPred t h0 ht x env Fin.elim0

theorem origFormAtUpdatedF_eval_gen.{u} (M : UniverseModel.{u})
    (trPred : HigherObj M.Carrier → HigherObj M.Carrier → Prop) {d cd : ℕ}
    (hcd : 0 < cd) (kArg c a E : ChoraTerm)
    (hk : WellScopedChoraTerm d kArg = true) (hc : WellScopedChoraTerm d c = true)
    (ha : WellScopedChoraTerm d a = true) (hE : WellScopedChoraTerm d E = true)
    (h : WellScopedChora d cd (origFormAtUpdatedF kArg c a E) = true)
    (x : HigherObj M.Carrier) (env : Fin d → HigherObj M.Carrier)
    (cEnv : Fin cd → MetaClass M.Carrier) (iv : ℕ) (P : OrigFormula)
    (av : M.Carrier)
    (hkv : ChoraEvalTerm M kArg hk x env = baseObj M (M.natEmbed iv))
    (hcv : ChoraEvalTerm M c hc x env = baseObj M (M.natEmbed (origMetaCode P)))
    (hav : ChoraEvalTerm M a ha x env = baseObj M av) :
    ChoraEvalWith M trPred (origFormAtUpdatedF kArg c a E) h x env cEnv ↔
      ∃ E' : HigherObj M.Carrier, E'.1 = 1 ∧ IsLayer12Like M E' ∧
        EnvUpdateSem M (ChoraEvalTerm M E hE x env) 0 av E' ∧
        OrigFormSatSem M (cEnv ⟨0, hcd⟩) iv P E' := by
  unfold origFormAtUpdatedF at h ⊢
  have hC1 := wf_existsF_body h
  have hC2 := wf_existsF_body hC1
  have hZero := wf_andF_left hC2
  have hAnd2 := wf_andF_right hC2
  have hBlk := wf_andF_left hAnd2
  have hAnd3 := wf_andF_right hAnd2
  have hLay := wf_andF_left hAnd3
  have hAnd4 := wf_andF_right hAnd3
  have hUpd := wf_andF_left hAnd4
  have hForm := wf_andF_right hAnd4
  have hvar1 : WellScopedChoraTerm (d + 2) (var 1) = true :=
    wellScoped_var (d := d + 2) (k := 1) (by omega)
  have hvar0 : WellScopedChoraTerm (d + 2) (var 0) = true :=
    wellScoped_var (d := d + 2) (by omega)
  have hlk : WellScopedChoraTerm (d + 2) (liftTerm 2 kArg) = true :=
    wellScoped_liftTerm 2 hk
  have hlc : WellScopedChoraTerm (d + 2) (liftTerm 2 c) = true :=
    wellScoped_liftTerm 2 hc
  have hla : WellScopedChoraTerm (d + 2) (liftTerm 2 a) = true :=
    wellScoped_liftTerm 2 ha
  have hlEw : WellScopedChoraTerm (d + 2) (liftTerm 2 E) = true :=
    wellScoped_liftTerm 2 hE
  have hz0W : WellScopedChora (d + 2) 0 (zeroF (var 1)) = true :=
    zeroF_wellScoped hvar1
  have hb0W : WellScopedChora (d + 2) 0 (isBlock1F (var 0)) = true :=
    isBlock1F_wellScoped hvar0
  have hl0W : WellScopedChora (d + 2) 0 (isLayer12LikeF (var 0)) = true :=
    isLayer12LikeF_wellScoped hvar0
  have hzW : WellScopedChora (d + 2) cd (zeroF (var 1)) = true :=
    wellScopedChora_mono_cd (Nat.zero_le cd) hz0W
  have hbW : WellScopedChora (d + 2) cd (isBlock1F (var 0)) = true :=
    wellScopedChora_mono_cd (Nat.zero_le cd) hb0W
  have hlW : WellScopedChora (d + 2) cd (isLayer12LikeF (var 0)) = true :=
    wellScopedChora_mono_cd (Nat.zero_le cd) hl0W
  have hu0W : WellScopedChora (d + 2) 0
      (envUpdateF (liftTerm 2 E) (var 1) (liftTerm 2 a) (var 0)) = true :=
    envUpdateF_wellScoped hlEw hvar1 hla hvar0
  have huW : WellScopedChora (d + 2) cd
      (envUpdateF (liftTerm 2 E) (var 1) (liftTerm 2 a) (var 0)) = true := by
    exact wellScopedChora_mono_cd (Nat.zero_le cd) hu0W
  have hfW : WellScopedChora (d + 2) cd
      (origFormSatAtF .z (liftTerm 2 kArg) (liftTerm 2 c) (var 0)) = true :=
    origFormSatAtF_wellScoped (d := d + 2) (cd := cd) (cIdx := .z) hcd hlk hlc hvar0
  rw [existsF_eval_canon M trPred _ h hC1 x env cEnv]
  constructor
  · rintro ⟨z0, hz⟩
    rw [existsF_eval_canon M trPred _ hC1 hC2 x (choraPushEnv z0 env) cEnv] at hz
    rcases hz with ⟨E', hbody⟩
    rw [andF_eval_canon M trPred _ _ hC2 hZero hAnd2 x
      (choraPushEnv E' (choraPushEnv z0 env)) cEnv] at hbody
    rcases hbody with ⟨hzE, hrest⟩
    rw [andF_eval_canon M trPred _ _ hAnd2 hBlk hAnd3 x _ cEnv] at hrest
    rcases hrest with ⟨hbE, hrest⟩
    rw [andF_eval_canon M trPred _ _ hAnd3 hLay hAnd4 x _ cEnv] at hrest
    rcases hrest with ⟨hlE, hrest⟩
    rw [andF_eval_canon M trPred _ _ hAnd4 hUpd hForm x _ cEnv] at hrest
    rcases hrest with ⟨huE, hfE⟩
    have hzE0 : ChoraEvalWith M trPred (zeroF (var 1)) hz0W x
        (choraPushEnv E' (choraPushEnv z0 env)) Fin.elim0 :=
      (choraEvalWith_cd_drop M trPred (zeroF (var 1)) hz0W hzW x _ cEnv).1 hzE
    have hbE0 : ChoraEvalWith M trPred (isBlock1F (var 0)) hb0W x
        (choraPushEnv E' (choraPushEnv z0 env)) Fin.elim0 :=
      (choraEvalWith_cd_drop M trPred (isBlock1F (var 0)) hb0W hbW x _ cEnv).1 hbE
    have hlE0 : ChoraEvalWith M trPred (isLayer12LikeF (var 0)) hl0W x
        (choraPushEnv E' (choraPushEnv z0 env)) Fin.elim0 :=
      (choraEvalWith_cd_drop M trPred (isLayer12LikeF (var 0)) hl0W hlW x _ cEnv).1 hlE
    have huE0 : ChoraEvalWith M trPred
        (envUpdateF (liftTerm 2 E) (var 1) (liftTerm 2 a) (var 0)) hu0W x
        (choraPushEnv E' (choraPushEnv z0 env)) Fin.elim0 :=
      (choraEvalWith_cd_drop M trPred
        (envUpdateF (liftTerm 2 E) (var 1) (liftTerm 2 a) (var 0)) hu0W huW x _ cEnv).1 huE
    have hz0 : z0 = baseObj M (M.natEmbed 0) := by
      have hh := (zeroF_eval M trPred (var 1) hz0W hvar1 x _ Fin.elim0).1 hzE0
      simpa [choraEvalTerm_var_succ_auto, choraEvalTerm_var_zero] using hh
    have hE1 : E'.1 = 1 := by
      have hh := (isBlock1F_eval M trPred (var 0) hvar0 hb0W x _ Fin.elim0).1 hbE0
      simpa [choraEvalTerm_var_zero] using hh
    have hEL : IsLayer12Like M E' := by
      have hh := (isLayer12LikeF_eval M trPred (var 0) hvar0 hl0W x _ Fin.elim0).1 hlE0
      simpa [choraEvalTerm_var_zero] using hh
    rcases (envUpdateF_eval M trPred (liftTerm 2 E) (var 1) (liftTerm 2 a) (var 0)
      hlEw hvar1 hla hvar0 hu0W x (choraPushEnv E' (choraPushEnv z0 env)) Fin.elim0).1 huE0 with
      ⟨iv0, yv, hiv0, hyv, hsem⟩
    have hiv0' : iv0 = 0 := by
      have hh : z0 = baseObj M (M.natEmbed iv0) := by
        simpa [choraEvalTerm_var_succ_auto, choraEvalTerm_var_zero] using hiv0
      exact M.natEmbed_inj (baseObj_injective M (hh.symm.trans hz0))
    have hyv' : yv = av := by
      have hh : ChoraEvalTerm M a ha x env = baseObj M yv := by
        simpa [eval_lift2 M a hla E' z0 x env ha] using hyv
      exact baseObj_injective M (hh.symm.trans hav)
    have hsem' : EnvUpdateSem M (ChoraEvalTerm M E hE x env) 0 av E' := by
      have hEev : ChoraEvalTerm M (liftTerm 2 E) hlEw x
          (choraPushEnv E' (choraPushEnv z0 env)) = ChoraEvalTerm M E hE x env :=
        eval_lift2 M E hlEw E' z0 x env hE
      have hE'ev : ChoraEvalTerm M (var 0) hvar0 x
          (choraPushEnv E' (choraPushEnv z0 env)) = E' :=
        choraEvalTerm_var_zero M E' x (choraPushEnv z0 env) hvar0
      rw [hEev, hE'ev, hiv0', hyv'] at hsem
      exact hsem
    have hform : OrigFormSatSem M (cEnv ⟨0, hcd⟩) iv P E' := by
      rcases (origFormSatAtF_eval M trPred (d := d + 2) (cd := cd) (cIdx := .z)
        (liftTerm 2 kArg) (liftTerm 2 c) (var 0) hlk hlc hvar0 hcd hfW x
        (choraPushEnv E' (choraPushEnv z0 env)) cEnv).1 hfE with
        ⟨cf, fcv, hcf, hfcv, r, hrec, hmem⟩
      have hcf' : cf = M.natEmbed iv := by
        have hh : ChoraEvalTerm M kArg hk x env = baseObj M cf := by
          simpa [eval_lift2 M kArg hlk E' z0 x env hk] using hcf
        exact baseObj_injective M (hh.symm.trans hkv)
      have hfcv' : fcv = M.natEmbed (origMetaCode P) := by
        have hh : ChoraEvalTerm M c hc x env = baseObj M fcv := by
          simpa [eval_lift2 M c hlc E' z0 x env hc] using hfcv
        exact baseObj_injective M (hh.symm.trans hcv)
      have hE'ev : ChoraEvalTerm M (var 0) hvar0 x
          (choraPushEnv E' (choraPushEnv z0 env)) = E' :=
        choraEvalTerm_var_zero M E' x (choraPushEnv z0 env) hvar0
      rw [hE'ev] at hrec
      rw [hcf', hfcv'] at hrec
      exact ⟨r, hrec, hmem⟩
    exact ⟨E', hE1, hEL, hsem', hform⟩
  · rintro ⟨E', hE1, hEL, hsem, r, hrec, hmem⟩
    refine ⟨baseObj M (M.natEmbed 0), ?_⟩
    rw [existsF_eval_canon M trPred _ hC1 hC2 x _ cEnv]
    refine ⟨E', ?_⟩
    rw [andF_eval_canon M trPred _ _ hC2 hZero hAnd2 x _ cEnv]
    constructor
    · refine (choraEvalWith_cd_drop M trPred (zeroF (var 1)) hz0W hzW x _ cEnv).2 ?_
      refine (zeroF_eval M trPred (var 1) hz0W hvar1 x _ Fin.elim0).2 ?_
      rw [choraEvalTerm_var_succ_auto M E' x (choraPushEnv (baseObj M (M.natEmbed 0)) env) hvar1]
      exact choraEvalTerm_var_zero M _ x env _
    rw [andF_eval_canon M trPred _ _ hAnd2 hBlk hAnd3 x _ cEnv]
    constructor
    · refine (choraEvalWith_cd_drop M trPred (isBlock1F (var 0)) hb0W hbW x _ cEnv).2 ?_
      refine (isBlock1F_eval M trPred (var 0) hvar0 hb0W x _ Fin.elim0).2 ?_
      rw [choraEvalTerm_var_zero M E' x _ hvar0]
      exact hE1
    rw [andF_eval_canon M trPred _ _ hAnd3 hLay hAnd4 x _ cEnv]
    constructor
    · refine (choraEvalWith_cd_drop M trPred (isLayer12LikeF (var 0)) hl0W hlW x _ cEnv).2 ?_
      refine (isLayer12LikeF_eval M trPred (var 0) hvar0 hl0W x _ Fin.elim0).2 ?_
      rw [choraEvalTerm_var_zero M E' x _ hvar0]
      exact hEL
    rw [andF_eval_canon M trPred _ _ hAnd4 hUpd hForm x _ cEnv]
    constructor
    · refine (choraEvalWith_cd_drop M trPred
        (envUpdateF (liftTerm 2 E) (var 1) (liftTerm 2 a) (var 0)) hu0W huW x _ cEnv).2 ?_
      refine (envUpdateF_eval M trPred (liftTerm 2 E) (var 1) (liftTerm 2 a) (var 0)
        hlEw hvar1 hla hvar0 hu0W x _ Fin.elim0).2 ⟨0, av, ?_, ?_, ?_⟩
      · rw [choraEvalTerm_var_succ_auto M E' x (choraPushEnv (baseObj M (M.natEmbed 0)) env) hvar1]
        exact choraEvalTerm_var_zero M (baseObj M (M.natEmbed 0)) x env _
      · rw [eval_lift2 M a hla E' (baseObj M (M.natEmbed 0)) x env ha]
        exact hav
      · rw [eval_lift2 M E hlEw E' (baseObj M (M.natEmbed 0)) x env hE]
        rw [choraEvalTerm_var_zero M E' x _ hvar0]
        exact hsem
    · refine (origFormSatAtF_eval M trPred (d := d + 2) (cd := cd) (cIdx := .z)
        (liftTerm 2 kArg) (liftTerm 2 c) (var 0) hlk hlc hvar0 hcd hfW x _ cEnv).2 ?_
      refine ⟨M.natEmbed iv, M.natEmbed (origMetaCode P), ?_, ?_, r, ?_, hmem⟩
      · rw [eval_lift2 M kArg hlk E' (baseObj M (M.natEmbed 0)) x env hk]
        exact hkv
      · rw [eval_lift2 M c hlc E' (baseObj M (M.natEmbed 0)) x env hc]
        exact hcv
      · rw [choraEvalTerm_var_zero M E' x _ hvar0]
        exact hrec

/-- Semantic content of `origFormAtUpdatedF`: the environment `E` updated at
`0` by `av` satisfies the formula `P` at level `k` in class `S`. -/
def OrigFormAtUpdatedSem.{u} (M : UniverseModel.{u}) (S : MetaClass M.Carrier)
    (E : HigherObj M.Carrier) (av : M.Carrier) (k : ℕ) (P : OrigFormula) : Prop :=
  ∃ E' : HigherObj M.Carrier, E'.1 = 1 ∧ IsLayer12Like M E' ∧
    EnvUpdateSem M E 0 av E' ∧ OrigFormSatSem M S k P E'

private theorem origDefCheckBodyF_eval_gen.{u} (M : UniverseModel.{u})
    (trPred : HigherObj M.Carrier → HigherObj M.Carrier → Prop) {d cd : ℕ}
    (hcd : 0 < cd) (kArg c m a E : ChoraTerm)
    (hk : WellScopedChoraTerm d kArg = true) (hc : WellScopedChoraTerm d c = true)
    (hm : WellScopedChoraTerm d m = true) (ha : WellScopedChoraTerm d a = true)
    (hE : WellScopedChoraTerm d E = true)
    (h : WellScopedChora d cd (origDefCheckBodyF kArg c m a E) = true)
    (x : HigherObj M.Carrier) (env : Fin d → HigherObj M.Carrier)
    (cEnv : Fin cd → MetaClass M.Carrier) (iv : ℕ) (P : OrigFormula)
    (av mv : M.Carrier)
    (hkv : ChoraEvalTerm M kArg hk x env = baseObj M (M.natEmbed iv))
    (hcv : ChoraEvalTerm M c hc x env = baseObj M (M.natEmbed (origMetaCode P)))
    (hav : ChoraEvalTerm M a ha x env = baseObj M av)
    (hmv : ChoraEvalTerm M m hm x env = baseObj M mv) :
    ChoraEvalWith M trPred (origDefCheckBodyF kArg c m a E) h x env cEnv ↔
      (OrigFormAtUpdatedSem M (cEnv ⟨0, hcd⟩) (ChoraEvalTerm M E hE x env) av iv P ↔
        av = mv) := by
  unfold origDefCheckBodyF at h ⊢
  have hF := wf_iffF_left h
  have hE' := wf_iffF_right h
  rw [iffF_eval_canon M trPred _ _ h hF hE' x env cEnv]
  rw [origFormAtUpdatedF_eval_gen M trPred hcd kArg c a E hk hc ha hE hF x env
    cEnv iv P av hkv hcv hav]
  rw [eqF_eval_canon M trPred a m ha hm hE' x env cEnv, hav, hmv]
  rw [show (baseObj M av = baseObj M mv) ↔ av = mv from (baseObj_injective M).eq_iff]
  rfl

/-- `a` is `m` exactly when the formula code `c` defines `a` at level `kArg`
for every base member `a` of the universe element `u`. -/
private theorem origDefAllAF_eval_gen.{u} (M : UniverseModel.{u})
    (trPred : HigherObj M.Carrier → HigherObj M.Carrier → Prop) {d cd : ℕ}
    (hcd : 0 < cd) (kArg u c m E : ChoraTerm)
    (hk : WellScopedChoraTerm d kArg = true) (hu : WellScopedChoraTerm d u = true)
    (hc : WellScopedChoraTerm d c = true) (hm : WellScopedChoraTerm d m = true)
    (hE : WellScopedChoraTerm d E = true)
    (h : WellScopedChora d cd (origDefAllAF kArg u c m E) = true)
    (x : HigherObj M.Carrier) (env : Fin d → HigherObj M.Carrier)
    (cEnv : Fin cd → MetaClass M.Carrier) (iv : ℕ) (P : OrigFormula)
    (mv : M.Carrier)
    (hkv : ChoraEvalTerm M kArg hk x env = baseObj M (M.natEmbed iv))
    (hcv : ChoraEvalTerm M c hc x env = baseObj M (M.natEmbed (origMetaCode P)))
    (hmv : ChoraEvalTerm M m hm x env = baseObj M mv) :
    ChoraEvalWith M trPred (origDefAllAF kArg u c m E) h x env cEnv ↔
      ∀ av : M.Carrier,
        higherMem M (baseObj M av) (ChoraEvalTerm M u hu x env) →
        (OrigFormAtUpdatedSem M (cEnv ⟨0, hcd⟩) (ChoraEvalTerm M E hE x env) av iv P ↔
          av = mv) := by
  unfold origDefAllAF at h ⊢
  have hFor := wf_forallF_body h
  have hImp := hFor
  have hAnt := wf_impF_left hFor
  have hBase := wf_andF_left hAnt
  have hMem := wf_andF_right hAnt
  have hBody := wf_impF_right hFor
  have hvar0 : WellScopedChoraTerm (d + 1) (var 0) = true :=
    wellScoped_var (d := d + 1) (by omega)
  have hk1 : WellScopedChoraTerm (d + 1) (liftTerm 1 kArg) = true :=
    wellScoped_liftTerm 1 hk
  have hu1 : WellScopedChoraTerm (d + 1) (liftTerm 1 u) = true :=
    wellScoped_liftTerm 1 hu
  have hc1 : WellScopedChoraTerm (d + 1) (liftTerm 1 c) = true :=
    wellScoped_liftTerm 1 hc
  have hm1 : WellScopedChoraTerm (d + 1) (liftTerm 1 m) = true :=
    wellScoped_liftTerm 1 hm
  have hE1 : WellScopedChoraTerm (d + 1) (liftTerm 1 E) = true :=
    wellScoped_liftTerm 1 hE
  have hBase0 : WellScopedChora (d + 1) 0 (baseF (var 0)) = true :=
    baseF_wellScoped hvar0
  rw [forallF_eval_canon M trPred _ h hFor x env cEnv]
  constructor
  · intro H av hmem
    let a : HigherObj M.Carrier := baseObj M av
    have hbase0 : ChoraEvalWith M trPred (baseF (var 0)) hBase0 x
        (choraPushEnv a env) Fin.elim0 :=
      (baseF_eval M trPred (var 0) hBase0 hvar0 x _ Fin.elim0).2 (by
        rw [choraEvalTerm_var_zero M a x env hvar0]
        rfl)
    have hbase : ChoraEvalWith M trPred (baseF (var 0)) hBase x
        (choraPushEnv a env) cEnv :=
      (choraEvalWith_cd_drop M trPred (baseF (var 0)) hBase0 hBase x _ cEnv).2 hbase0
    have hmemE : ChoraEvalWith M trPred (.m (var 0) (liftTerm 1 u)) hMem x
        (choraPushEnv a env) cEnv := by
      refine (memF_eval_canon M trPred (var 0) (liftTerm 1 u) hvar0 hu1 hMem x _
        cEnv).2 ?_
      rw [choraEvalTerm_var_zero M a x env hvar0]
      rw [eval_lift1 M u hu1 a x env hu]
      exact hmem
    have hImpE := ((impF_eval_canon M trPred _ _ hImp hAnt hBody x
      (choraPushEnv a env) cEnv).1 (H a)) (by
        refine (andF_eval_canon M trPred _ _ hAnt hBase hMem x
          (choraPushEnv a env) cEnv).2 ⟨hbase, hmemE⟩)
    have hBodyE := (origDefCheckBodyF_eval_gen M trPred hcd
      (liftTerm 1 kArg) (liftTerm 1 c) (liftTerm 1 m) (var 0) (liftTerm 1 E)
      hk1 hc1 hm1 hvar0 hE1 hBody x (choraPushEnv a env) cEnv iv P av mv
      (by rw [eval_lift1 M kArg hk1 a x env hk]; exact hkv)
      (by rw [eval_lift1 M c hc1 a x env hc]; exact hcv)
      (by rw [choraEvalTerm_var_zero M a x env hvar0])
      (by rw [eval_lift1 M m hm1 a x env hm]; exact hmv)).1 hImpE
    rw [eval_lift1 M E hE1 a x env hE] at hBodyE
    exact hBodyE
  · intro H y
    rw [impF_eval_canon M trPred _ _ hImp hAnt hBody x (choraPushEnv y env) cEnv]
    intro hant
    rw [andF_eval_canon M trPred _ _ hAnt hBase hMem x (choraPushEnv y env) cEnv] at hant
    have hbase0 := (baseF_eval M trPred (var 0) hBase0 hvar0 x
      (choraPushEnv y env) Fin.elim0).1
      ((choraEvalWith_cd_drop M trPred (baseF (var 0)) hBase0 hBase x
        (choraPushEnv y env) cEnv).1 hant.1)
    have hbase' : y.1 = 0 := by
      simpa [choraEvalTerm_var_zero] using hbase0
    rcases exists_baseObj_of_zero hbase' with ⟨av, rfl⟩
    have hmem : higherMem M (baseObj M av) (ChoraEvalTerm M u hu x env) := by
      have hh := (memF_eval_canon M trPred (var 0) (liftTerm 1 u) hvar0 hu1 hMem x
        (choraPushEnv (baseObj M av) env) cEnv).1 hant.2
      rw [choraEvalTerm_var_zero, eval_lift1 M u hu1 (baseObj M av) x env hu] at hh
      exact hh
    have hsem := H av hmem
    have hsem' : (OrigFormAtUpdatedSem M (cEnv ⟨0, hcd⟩)
        (ChoraEvalTerm M (liftTerm 1 E) hE1 x (choraPushEnv (baseObj M av) env))
        av iv P ↔ av = mv) := by
      rw [eval_lift1 M E hE1 (baseObj M av) x env hE]
      exact hsem
    have hBodyE := (origDefCheckBodyF_eval_gen M trPred hcd
      (liftTerm 1 kArg) (liftTerm 1 c) (liftTerm 1 m) (var 0) (liftTerm 1 E)
      hk1 hc1 hm1 hvar0 hE1 hBody x (choraPushEnv (baseObj M av) env) cEnv iv P
      av mv
      (by rw [eval_lift1 M kArg hk1 (baseObj M av) x env hk]; exact hkv)
      (by rw [eval_lift1 M c hc1 (baseObj M av) x env hc]; exact hcv)
      (by rw [choraEvalTerm_var_zero])
      (by rw [eval_lift1 M m hm1 (baseObj M av) x env hm]; exact hmv)).2 hsem'
    exact hBodyE

/-- `E` ranges over total environments in `u`; for every base member of `u`,
`c` defines it at level `kArg` exactly when it equals `m`. -/
private theorem origDefAllEF_eval_gen.{u} (M : UniverseModel.{u})
    (trPred : HigherObj M.Carrier → HigherObj M.Carrier → Prop) {d cd : ℕ}
    (hcd : 0 < cd) (kArg u c m : ChoraTerm)
    (hk : WellScopedChoraTerm d kArg = true) (hu : WellScopedChoraTerm d u = true)
    (hc : WellScopedChoraTerm d c = true) (hm : WellScopedChoraTerm d m = true)
    (h : WellScopedChora d cd (origDefAllEF kArg u c m) = true)
    (x : HigherObj M.Carrier) (env : Fin d → HigherObj M.Carrier)
    (cEnv : Fin cd → MetaClass M.Carrier) (iv : ℕ) (P : OrigFormula)
    (mv : M.Carrier)
    (hkv : ChoraEvalTerm M kArg hk x env = baseObj M (M.natEmbed iv))
    (hcv : ChoraEvalTerm M c hc x env = baseObj M (M.natEmbed (origMetaCode P)))
    (hmv : ChoraEvalTerm M m hm x env = baseObj M mv) :
    ChoraEvalWith M trPred (origDefAllEF kArg u c m) h x env cEnv ↔
      ∀ E : HigherObj M.Carrier,
        (∃ uv : M.Carrier, ChoraEvalTerm M u hu x env = baseObj M uv ∧
          IsTotalFuncEnvInUSem M E uv) →
        ∀ av : M.Carrier, higherMem M (baseObj M av) (ChoraEvalTerm M u hu x env) →
          (OrigFormAtUpdatedSem M (cEnv ⟨0, hcd⟩) E av iv P ↔ av = mv) := by
  unfold origDefAllEF at h ⊢
  have hFor := wf_forallF_body h
  have hImp := hFor
  have hGuard := wf_impF_left hFor
  have hBody := wf_impF_right hFor
  have hvar0 : WellScopedChoraTerm (d + 1) (var 0) = true :=
    wellScoped_var (d := d + 1) (by omega)
  have hk1 : WellScopedChoraTerm (d + 1) (liftTerm 1 kArg) = true :=
    wellScoped_liftTerm 1 hk
  have hu1 : WellScopedChoraTerm (d + 1) (liftTerm 1 u) = true :=
    wellScoped_liftTerm 1 hu
  have hc1 : WellScopedChoraTerm (d + 1) (liftTerm 1 c) = true :=
    wellScoped_liftTerm 1 hc
  have hm1 : WellScopedChoraTerm (d + 1) (liftTerm 1 m) = true :=
    wellScoped_liftTerm 1 hm
  have hGuard0 : WellScopedChora (d + 1) 0 (isTotalFuncEnvInUF (liftTerm 1 u) (var 0)) = true :=
    isTotalFuncEnvInUF_wellScoped hu1 hvar0
  rw [forallF_eval_canon M trPred _ h hFor x env cEnv]
  constructor
  · intro H E hE
    have hGuardE : ChoraEvalWith M trPred (isTotalFuncEnvInUF (liftTerm 1 u) (var 0))
        hGuard x (choraPushEnv E env) cEnv := by
      refine (choraEvalWith_cd_drop M trPred
        (isTotalFuncEnvInUF (liftTerm 1 u) (var 0)) hGuard0 hGuard x
        (choraPushEnv E env) cEnv).2 ?_
      refine (isTotalFuncEnvInUF_eval M trPred (liftTerm 1 u) (var 0) hu1 hvar0
        hGuard0 x (choraPushEnv E env) Fin.elim0).2 ?_
      rcases hE with ⟨uv, huv, hsem⟩
      exact ⟨uv, by rw [eval_lift1 M u hu1 E x env hu]; exact huv, hsem⟩
    have hAf := ((impF_eval_canon M trPred _ _ hImp hGuard hBody x
      (choraPushEnv E env) cEnv).1 (H E)) hGuardE
    intro av hmem
    have hsem := (origDefAllAF_eval_gen M trPred hcd (liftTerm 1 kArg)
      (liftTerm 1 u) (liftTerm 1 c) (liftTerm 1 m) (var 0)
      hk1 hu1 hc1 hm1 hvar0 hBody x (choraPushEnv E env) cEnv iv P mv
      (by rw [eval_lift1 M kArg hk1 E x env hk]; exact hkv)
      (by rw [eval_lift1 M c hc1 E x env hc]; exact hcv)
      (by rw [eval_lift1 M m hm1 E x env hm]; exact hmv)).1 hAf av ?_
    · rw [choraEvalTerm_var_zero M E x env hvar0] at hsem
      exact hsem
    · rw [eval_lift1 M u hu1 E x env hu]
      exact hmem
  · intro H E
    rw [impF_eval_canon M trPred _ _ hImp hGuard hBody x (choraPushEnv E env) cEnv]
    intro hG0
    have hG : ChoraEvalWith M trPred (isTotalFuncEnvInUF (liftTerm 1 u) (var 0)) hGuard0 x
        (choraPushEnv E env) Fin.elim0 :=
      (choraEvalWith_cd_drop M trPred (isTotalFuncEnvInUF (liftTerm 1 u) (var 0))
        hGuard0 hGuard x (choraPushEnv E env) cEnv).1 hG0
    rcases (isTotalFuncEnvInUF_eval M trPred (liftTerm 1 u) (var 0) hu1 hvar0 hGuard0 x
      (choraPushEnv E env) Fin.elim0).1 hG with ⟨uv, huv, hsem⟩
    have huv' : ChoraEvalTerm M u hu x env = baseObj M uv := by
      rw [eval_lift1 M u hu1 E x env hu] at huv
      exact huv
    refine (origDefAllAF_eval_gen M trPred hcd (liftTerm 1 kArg)
      (liftTerm 1 u) (liftTerm 1 c) (liftTerm 1 m) (var 0)
      hk1 hu1 hc1 hm1 hvar0 hBody x (choraPushEnv E env) cEnv iv P mv
      (by rw [eval_lift1 M kArg hk1 E x env hk]; exact hkv)
      (by rw [eval_lift1 M c hc1 E x env hc]; exact hcv)
      (by rw [eval_lift1 M m hm1 E x env hm]; exact hmv)).2 ?_
    intro av hmem
    have hsem' := H E ⟨uv, huv', hsem⟩ av ?_
    · exact hsem'
    · rw [eval_lift1 M u hu1 E x env hu] at hmem
      exact hmem

/-- On a functional total environment, the updated-satisfaction predicate is
the full-ordinal evaluation of `P` at the updated environment. -/
private theorem origFormAtUpdatedSem_iff_evalFull (M : LNGNAdmissibleModel.{1})
    (hDom : OrigDomModel h M) {cd : ℕ}
    (hcd : 0 < cd) (cEnv : Fin cd → MetaClass M.Carrier)
    {S_minus : MetaClass M.Carrier} (hS : OrigSatClosedInU hDom true S_minus (cEnv ⟨0, hcd⟩))
    (iv : ℕ) (P : OrigFormula) (E : HigherObj M.Carrier) (e : ℕ → M.Carrier)
    (av : M.Carrier) (he : TotalEnvMatches M.toUniverseModel E e)
    (hInU : ∀ j : ℕ, M.mem (e j) (univCarrier M (origCnf iv)))
    (hAv : M.mem av (univCarrier M (origCnf iv))) :
    OrigFormAtUpdatedSem M.toUniverseModel (cEnv ⟨0, hcd⟩) E av iv P ↔
      OrigEvalFull h (origLevel iv) P
        (Function.update (fun k => hDom.val (e k)) 0 (hDom.val av)) := by
  constructor
  · rintro ⟨E', h1, hL, hU, hSat⟩
    have hmat : TotalEnvMatches M.toUniverseModel E' (Function.update e 0 av) :=
      envUpdateSem_matches he h1 hL hU
    have hInU' : ∀ j : ℕ, M.mem (Function.update e 0 av j) (univCarrier M (origCnf iv)) := by
      intro j
      by_cases hj : j = 0
      · subst hj; simpa [Function.update] using hAv
      · simpa [Function.update, hj] using hInU j
    have hcan : OrigFormSatSem M.toUniverseModel (origSatMetaClass hDom true) iv P E' :=
      ((origSat_unique_of_closed_inU_metaClass hDom true hS).2 P iv E'
        (Function.update e 0 av) hmat hInU' (fun hf => by simp at hf)).1 hSat
    have htr : OrigFormTruth hDom true iv P E' :=
      (origFormSatSem_metaClass_iff hDom true iv P E' hmat.1 hmat.2.1).1 hcan
    rcases (origFormTruth_iff hDom hmat).1 htr with ⟨_, hev⟩
    have hfun : (fun i => hDom.val (Function.update e 0 av i)) =
        Function.update (fun k => hDom.val (e k)) 0 (hDom.val av) := by
      funext i
      by_cases hi : i = 0 <;> simp [Function.update, hi]
    rw [hfun] at hev
    simpa [OrigEvalFull, origThetaFn] using hev
  · intro hev
    let e' : ℕ → M.Carrier := Function.update e 0 av
    let E' : HigherObj M.Carrier := totalEnvObj M.toUniverseModel e'
    have hmat : TotalEnvMatches M.toUniverseModel E' e' :=
      totalEnvMatches_totalEnvObj M.toUniverseModel e'
    have hInU' : ∀ j : ℕ, M.mem (e' j) (univCarrier M (origCnf iv)) := by
      intro j
      by_cases hj : j = 0
      · subst hj; simpa [e', Function.update] using hAv
      · simpa [e', Function.update, hj] using hInU j
    refine ⟨E', rfl, totalEnvObj_layer12Like M.toUniverseModel e', ?_, ?_⟩
    · intro k z
      rw [hmat.2.2 k z, he.2.2 k z]
      simp only [e', Function.update]
      by_cases hk : k = 0
      · subst hk
        simp
      · simp [hk]
    · have htr : OrigFormTruth hDom true iv P E' := by
        refine (origFormTruth_iff hDom hmat).2 ⟨fun hf => by simp at hf, ?_⟩
        have hfun : (fun i => hDom.val (e' i)) =
            Function.update (fun k => hDom.val (e k)) 0 (hDom.val av) := by
          funext i
          by_cases hi : i = 0 <;> simp [e', Function.update, hi]
        rw [hfun]
        simpa [OrigEvalFull, origThetaFn] using hev
      have hcan : OrigFormSatSem M.toUniverseModel (origSatMetaClass hDom true) iv P E' :=
        (origFormSatSem_metaClass_iff hDom true iv P E' hmat.1 hmat.2.1).2 htr
      exact ((origSat_unique_of_closed_inU_metaClass hDom true hS).2 P iv E' e' hmat
        hInU' (fun hf => by simp at hf)).2 hcan

theorem stdNatF_eval_cd_export (M : UniverseModel.{u})
    (trPred : HigherObj M.Carrier → HigherObj M.Carrier → Prop) {d cd : ℕ}
    (t : ChoraTerm) (h : WellScopedChora d cd (stdNatF t) = true)
    (ht : WellScopedChoraTerm d t = true)
    (x : HigherObj M.Carrier) (env : Fin d → HigherObj M.Carrier)
    (cEnv : Fin cd → MetaClass M.Carrier) :
    ChoraEvalWith M trPred (stdNatF t) h x env cEnv ↔
      ∃ k : ℕ, ChoraEvalTerm M t ht x env = baseObj M (M.natEmbed k) :=
  stdNatF_eval_cd M trPred t h ht x env cEnv

theorem origDefAllEF_eval_gen_export.{u} (M : UniverseModel.{u})
    (trPred : HigherObj M.Carrier → HigherObj M.Carrier → Prop) {d cd : ℕ}
    (hcd : 0 < cd) (kArg u c m : ChoraTerm)
    (hk : WellScopedChoraTerm d kArg = true) (hu : WellScopedChoraTerm d u = true)
    (hc : WellScopedChoraTerm d c = true) (hm : WellScopedChoraTerm d m = true)
    (h : WellScopedChora d cd (origDefAllEF kArg u c m) = true)
    (x : HigherObj M.Carrier) (env : Fin d → HigherObj M.Carrier)
    (cEnv : Fin cd → MetaClass M.Carrier) (iv : ℕ) (P : OrigFormula)
    (mv : M.Carrier)
    (hkv : ChoraEvalTerm M kArg hk x env = baseObj M (M.natEmbed iv))
    (hcv : ChoraEvalTerm M c hc x env = baseObj M (M.natEmbed (origMetaCode P)))
    (hmv : ChoraEvalTerm M m hm x env = baseObj M mv) :
    ChoraEvalWith M trPred (origDefAllEF kArg u c m) h x env cEnv ↔
      ∀ E : HigherObj M.Carrier,
        (∃ uv : M.Carrier, ChoraEvalTerm M u hu x env = baseObj M uv ∧
          IsTotalFuncEnvInUSem M E uv) →
        ∀ av : M.Carrier, higherMem M (baseObj M av) (ChoraEvalTerm M u hu x env) →
          (OrigFormAtUpdatedSem M (cEnv ⟨0, hcd⟩) E av iv P ↔ av = mv) :=
  origDefAllEF_eval_gen M trPred hcd kArg u c m hk hu hc hm h x env cEnv iv P mv hkv hcv hmv
theorem origFormAtUpdatedSem_iff_evalFull_export (M : LNGNAdmissibleModel.{1})
    (hDom : OrigDomModel h M) {cd : ℕ}
    (hcd : 0 < cd) (cEnv : Fin cd → MetaClass M.Carrier)
    {S_minus : MetaClass M.Carrier} (hS : OrigSatClosedInU hDom true S_minus (cEnv ⟨0, hcd⟩))
    (iv : ℕ) (P : OrigFormula) (E : HigherObj M.Carrier) (e : ℕ → M.Carrier)
    (av : M.Carrier) (he : TotalEnvMatches M.toUniverseModel E e)
    (hInU : ∀ j : ℕ, M.mem (e j) (univCarrier M (origCnf iv)))
    (hAv : M.mem av (univCarrier M (origCnf iv))) :
    OrigFormAtUpdatedSem M.toUniverseModel (cEnv ⟨0, hcd⟩) E av iv P ↔
      OrigEvalFull h (origLevel iv) P
        (Function.update (fun k => hDom.val (e k)) 0 (hDom.val av)) :=
  origFormAtUpdatedSem_iff_evalFull M hDom hcd cEnv hS iv P E e av he hInU hAv
theorem memF_eval_canon_export (M : UniverseModel.{u})
    (trPred : HigherObj M.Carrier → HigherObj M.Carrier → Prop) {d cd : ℕ}
    (u v : ChoraTerm) (hu : WellScopedChoraTerm d u = true)
    (hv : WellScopedChoraTerm d v = true)
    (h : WellScopedChora d cd (.m u v) = true)
    (a : HigherObj M.Carrier) (env : Fin d → HigherObj M.Carrier)
    (cEnv : Fin cd → MetaClass M.Carrier) :
    ChoraEvalWith M trPred (.m u v) h a env cEnv ↔
      higherMem M (ChoraEvalTerm M u hu a env) (ChoraEvalTerm M v hv a env) :=
  memF_eval_canon M trPred u v hu hv h a env cEnv
